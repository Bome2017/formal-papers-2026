module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.FractionalL1
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2609_33406.SingularQuadrature
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Symmetric Multi-Singularity Graded Mesh, Complementary Kernels, and L1 Error Bounds

Formalizes the symmetric multi-singularity graded temporal mesh, step-size estimates,
complementary kernel bounds, and piecewise-$C^2$ L1 Caputo truncation error estimates from
Section 3.1 (and the multi-term local error extension in Section 4) of Dakang Cen, Caixia Ou,
Seakweng Vong, and Zhibo Wang, *Some new numerical schemes for delay sub-diffusion equations via
the idea of symmetry*, `arXiv:2609.33406v1`:

1. **Symmetric graded mesh (`symGradedNode`, `symGradedRho`)**: piecewise graded temporal grid on
   $[-\tau, K\tau]$ concentrated near every delay singularity $t = m\tau$, periodicity
   $t_{n + 2N} = t_n + \tau$, strict monotonicity, and two-sided block and step-size estimates.
2. **Repaired `Lemma P`**: pointwise positivity and sharp upper bound
   $0 < P_{n-k}^{(n)} \le \Gamma(2 - \beta)\rho_k^\beta$ (with equality at $k = n$ and strict
   inequality for $k < n$), together with the weighted block power-sum bound
   $\sum_{k = 2\ell N + 1}^n P_{n-k}^{(n)} (t_k - (\ell - 1)\tau)^{-\beta} \le \Gamma(1 - \beta)$.
3. **L1 Caputo truncation error estimates (`l1CaputoError`)**: pointwise, multi-term Section 4,
   and $P$-kernel-weighted truncation error bounds on piecewise-$C^2$ Banach-space-valued solutions
   with singular derivatives near each delay point $t = (l - 1)\tau$, plus non-degenerate
   witnesses on $w(t) = t^{\beta}$.

## Main declarations

- `Papers.«arxiv-2609.33406».symGradedNode`, `symGradedRho`: symmetric multi-singularity graded
  temporal mesh and smallest step size.
- `Papers.«arxiv-2609.33406».strictMono_symGradedNode`, `symGradedNode_sub_block_bounds`,
  `symGradedStep_le`, `symGradedStep_delay_periodic`, `symGradedStep_ratio_le`: mesh geometry
  and step-size ratio bounds.
- `Papers.«arxiv-2609.33406».l1CompKernelP_pos_and_le`,
  `Papers.«arxiv-2609.33406».sum_l1CompKernelP_mul_block_rpow_le`: repaired complementary kernel
  bounds.
- `Papers.«arxiv-2609.33406».l1CaputoError`, `l1CaputoError_symGraded_le_multi`,
  `l1CaputoError_symGraded_le_pointwise`, `sum_l1CompKernelP_mul_l1CaputoError_le`,
  `l1CaputoError_symGraded_power_witness`: Section 3.1 / Section 4 truncation error estimates.

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 3.1, Preliminary, and Section 4,
  multi-term truncation error expansion).

## Formalization Notes

- In `Lemma P` of `arXiv:2609.33406v1`, the pointwise bound is written with strict inequality
  $P_{n-k}^{(n)} < \Gamma(2-\beta)\rho_k^\beta$ for all $2N + 1 \le k \le n$. At $k = n$,
  however, $P_0^{(n)} = (A_0^{(n)})^{-1} = \Gamma(2-\beta)\rho_n^\beta$, so equality holds at
  $k = n$ and strict inequality holds for $2N + 1 \le k < n$. Both `l1CompKernelP_pos_and_le`
  and `l1CompKernelP_lt_of_lt` state and prove this repaired form.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Symmetric Multi-Singularity Graded Mesh and Estimates -/

section GradedMesh

/-- Symmetric multi-singularity graded temporal mesh node `t_n` with delay `τ`, grading exponent
`γ`, and half-block partition parameter `N`. Returns `-τ` at `n = 0` and mirrors a graded mesh
toward both endpoints of each delay block `[(m - 1) * τ, m * τ]`. -/
noncomputable def symGradedNode (τ γ : ℝ) (N n : ℕ) : ℝ :=
  if n = 0 then -τ
  else
    let m := (n - 1) / (2 * N)
    let j := n - 2 * m * N
    if j < N then ((m : ℝ) - 1) * τ + (τ / 2) * ((j : ℝ) / N) ^ γ
    else (m : ℝ) * τ - (τ / 2) * (((2 * N - j : ℕ) : ℝ) / N) ^ γ

/-- Definitional unfolding of `symGradedNode`. -/
lemma symGradedNode_def (τ γ : ℝ) (N n : ℕ) :
    symGradedNode τ γ N n =
      if n = 0 then -τ
      else
        let m := (n - 1) / (2 * N)
        let j := n - 2 * m * N
        if j < N then ((m : ℝ) - 1) * τ + (τ / 2) * ((j : ℝ) / N) ^ γ
        else (m : ℝ) * τ - (τ / 2) * (((2 * N - j : ℕ) : ℝ) / N) ^ γ := rfl

@[simp, grind =]
lemma symGradedNode_zero (τ γ : ℝ) (N : ℕ) : symGradedNode τ γ N 0 = -τ := rfl

/-- Smallest mesh step `ρ = (τ / 2) * N ^ (-γ)` on `symGradedNode`. -/
noncomputable def symGradedRho (τ γ : ℝ) (N : ℕ) : ℝ := (τ / 2) * (N : ℝ) ^ (-γ)

/-- Definitional unfolding of `symGradedRho`. -/
lemma symGradedRho_def (τ γ : ℝ) (N : ℕ) :
    symGradedRho τ γ N = (τ / 2) * (N : ℝ) ^ (-γ) := rfl

/-- Positivity of `symGradedRho` for `0 < τ` and `1 ≤ N`. -/
lemma symGradedRho_pos {τ γ : ℝ} {N : ℕ} (hτ : 0 < τ) (hN : 1 ≤ N) :
    0 < symGradedRho τ γ N :=
  mul_pos (half_pos hτ) (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)

private lemma div_two_mul_eq {N n m : ℕ} (hN : 1 ≤ N) (hlo : 2 * m * N + 1 ≤ n)
    (hhi : n ≤ 2 * (m + 1) * N) : (n - 1) / (2 * N) = m := by
  have h2N : 0 < 2 * N := by omega
  have hmul : 2 * (m + 1) * N = 2 * m * N + 2 * N := by ring
  have h1 : n - 1 = (2 * N) * m + (n - 1 - 2 * m * N) := by
    have : (2 * N) * m = 2 * m * N := by ring
    omega
  have h2 : n - 1 - 2 * m * N < 2 * N := by omega
  rw [h1, Nat.mul_add_div h2N, Nat.div_eq_of_lt h2, add_zero]

/-- Exact evaluation on the left half `p * N + 1 ≤ n < (p + 1) * N` for `p = 2 * m`. -/
theorem symGradedNode_eq_left_half (τ γ : ℝ) {N m p n : ℕ} (hN : 1 ≤ N) (hp : p = 2 * m)
    (hlo : p * N + 1 ≤ n) (hhi : n < (p + 1) * N) :
    symGradedNode τ γ N n =
      (τ / 2) * (((n - p * N : ℕ) : ℝ) / N) ^ γ + ((p : ℝ) / 2 - 1) * τ := by
  subst hp
  have h_e1 : (2 * m + 1) * N = 2 * m * N + N := by ring
  have h_e2 : 2 * (m + 1) * N = 2 * m * N + 2 * N := by ring
  have hn0 : n ≠ 0 := by omega
  have hdiv : (n - 1) / (2 * N) = m := div_two_mul_eq hN hlo (by omega)
  have hj_lt : n - 2 * m * N < N := by omega
  rw [symGradedNode_def, ite_eq_right hn0]
  dsimp only
  rw [hdiv, ite_eq_left hj_lt]
  push_cast
  ring

/-- Exact evaluation on the right half `(p + 1) * N ≤ n ≤ (p + 2) * N` for `p = 2 * m`. -/
theorem symGradedNode_eq_right_half (τ γ : ℝ) {N m p n : ℕ} (hN : 1 ≤ N) (hp : p = 2 * m)
    (hlo : (p + 1) * N ≤ n) (hhi : n ≤ (p + 2) * N) :
    symGradedNode τ γ N n =
      -(τ / 2) * ((((2 + p) * N - n : ℕ) : ℝ) / N) ^ γ + ((p : ℝ) / 2) * τ := by
  subst hp
  have h_e1 : (2 * m + 1) * N = 2 * m * N + N := by ring
  have h_e2 : (2 * m + 2) * N = 2 * m * N + 2 * N := by ring
  have h_e3 : (2 + 2 * m) * N = 2 * m * N + 2 * N := by ring
  have h_e4 : 2 * (m + 1) * N = 2 * m * N + 2 * N := by ring
  have hn0 : n ≠ 0 := by omega
  have hdiv : (n - 1) / (2 * N) = m := div_two_mul_eq hN (by omega) (by omega)
  have hj_ge : ¬ n - 2 * m * N < N := by omega
  rw [symGradedNode_def, ite_eq_right hn0]
  dsimp only
  rw [hdiv, ite_eq_right hj_ge, show (2 + 2 * m) * N - n = 2 * N - (n - 2 * m * N) by omega]
  push_cast
  ring

/-- Block-endpoint evaluation: `symGradedNode τ γ N (2 * ℓ * N) = ((ℓ : ℝ) - 1) * τ` for `1 ≤ N`
and `γ ≠ 0`. -/
theorem symGradedNode_two_mul_mul (τ : ℝ) {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0) (ℓ : ℕ) :
    symGradedNode τ γ N (2 * ℓ * N) = ((ℓ : ℝ) - 1) * τ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp [symGradedNode_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ
    have h_e1 : (2 * m + 1) * N = 2 * m * N + N := by ring
    have h_e2 : 2 * m.succ * N = 2 * m * N + 2 * N := by rw [Nat.succ_eq_add_one]; ring
    have h_e3 : (2 * m + 2) * N = 2 * m * N + 2 * N := by ring
    have h_e4 : (2 + 2 * m) * N = 2 * m * N + 2 * N := by ring
    rw [symGradedNode_eq_right_half τ γ hN (m := m) (p := 2 * m) rfl (by omega) (by omega)]
    have hzero : (2 + 2 * m) * N - 2 * m.succ * N = 0 := by omega
    simp only [hzero, Nat.cast_zero, zero_div, Real.zero_rpow hγ, mul_zero, zero_add]
    push_cast; ring

@[simp]
theorem symGradedNode_two_mul (τ : ℝ) {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0) :
    symGradedNode τ γ N (2 * N) = 0 := by
  simpa using symGradedNode_two_mul_mul τ hN hγ 1

/-- Delay-periodicity of the mesh nodes: `t_{n + 2N} = t_n + τ` for all `n : ℕ`. -/
theorem symGradedNode_add_two_mul (τ : ℝ) {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0) (n : ℕ) :
    symGradedNode τ γ N (n + 2 * N) = symGradedNode τ γ N n + τ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [symGradedNode_two_mul τ hN hγ]
  · have h2N : 0 < 2 * N := by omega
    let m := (n - 1) / (2 * N)
    let j := n - 2 * m * N
    have hm_comm : m * (2 * N) = 2 * m * N := by ring
    have hj_lo : 1 ≤ j := by
      have hmul : m * (2 * N) ≤ n - 1 := Nat.div_mul_le_self (n - 1) (2 * N)
      omega
    have hj_hi : j ≤ 2 * N := by
      have hlt : n - 1 < (n - 1) / (2 * N) * (2 * N) + 2 * N := Nat.lt_div_mul_add h2N
      change n - 1 < m * (2 * N) + 2 * N at hlt
      omega
    have hm' : (n + 2 * N - 1) / (2 * N) = m + 1 := by
      rw [show n + 2 * N - 1 = (n - 1) + 1 * (2 * N) by omega, Nat.add_mul_div_right _ _ h2N]
    have hj' : n + 2 * N - 2 * (m + 1) * N = j := by
      have : 2 * (m + 1) * N = 2 * m * N + 2 * N := by ring
      omega
    have hn'0 : n + 2 * N ≠ 0 := by omega
    rw [symGradedNode_def, symGradedNode_def, ite_eq_right hn'0, ite_eq_right hn0]
    dsimp only
    rw [hm', hj']
    by_cases hj : j < N
    · rw [ite_eq_left hj, ite_eq_left hj]; push_cast; ring
    · rw [ite_eq_right hj, ite_eq_right hj]; push_cast; ring

/-- Backward delay-shift identity: `t_{n - 2N} = t_n - τ` for `2 * N ≤ n`. -/
theorem symGradedNode_sub_two_mul (τ : ℝ) {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0)
    {n : ℕ} (hn : 2 * N ≤ n) :
    symGradedNode τ γ N (n - 2 * N) = symGradedNode τ γ N n - τ := by
  have h := symGradedNode_add_two_mul τ hN hγ (n - 2 * N)
  rw [Nat.sub_add_cancel hn] at h
  linarith

/-- Evaluation at `n = 1`: `symGradedNode τ γ N 1 = -τ + symGradedRho τ γ N`. -/
theorem symGradedNode_one (τ γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    symGradedNode τ γ N 1 = -τ + symGradedRho τ γ N := by
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  by_cases hN1 : N = 1
  · subst hN1
    rw [symGradedNode_eq_right_half τ γ le_rfl (m := 0) (p := 0) rfl (by omega) (by omega),
      symGradedRho_def]
    norm_num; ring
  · have h1N : 1 < N := lt_of_le_of_ne hN (Ne.symm hN1)
    rw [symGradedNode_eq_left_half τ γ hN (m := 0) (p := 0) rfl (by omega) (by omega),
      symGradedRho_def, zero_mul, Nat.sub_zero, Nat.cast_one, one_div, Real.inv_rpow hNpos,
      Real.rpow_neg hNpos]
    norm_num; ring

/-- First mesh step size: `l1Step (symGradedNode τ γ N) 1 = symGradedRho τ γ N`. -/
theorem symGradedNode_step_first (τ γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) 1 = symGradedRho τ γ N := by
  rw [NumericalAnalysis.l1Step_def, Nat.sub_self, symGradedNode_zero, symGradedNode_one τ γ hN]
  ring

/-- Evaluation at `n = 2 * N + 1`: `symGradedNode τ γ N (2 * N + 1) = symGradedRho τ γ N`. -/
theorem symGradedNode_two_mul_add_one (τ : ℝ) {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0) :
    symGradedNode τ γ N (2 * N + 1) = symGradedRho τ γ N := by
  rw [add_comm (2 * N) 1, symGradedNode_add_two_mul τ hN hγ 1, symGradedNode_one τ γ hN]
  ring

/-- Delay periodicity of `l1Step`: `l1Step (symGradedNode τ γ N) (n + 2 * N) = l1Step ... n`
for `1 ≤ n`. -/
theorem l1Step_symGradedNode_add_two_mul (τ : ℝ) {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) (n + 2 * N) =
      NumericalAnalysis.l1Step (symGradedNode τ γ N) n := by
  rw [NumericalAnalysis.l1Step_def, NumericalAnalysis.l1Step_def,
    show n + 2 * N - 1 = (n - 1) + 2 * N by omega,
    symGradedNode_add_two_mul τ hN hγ n, symGradedNode_add_two_mul τ hN hγ (n - 1)]
  ring

/-- Delay periodicity of the first step in every delay block:
`l1Step (symGradedNode τ γ N) (2 * ℓ * N + 1) = symGradedRho τ γ N`. -/
theorem symGradedStep_delay_periodic (τ : ℝ) {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0) (ℓ : ℕ) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) (2 * ℓ * N + 1) = symGradedRho τ γ N := by
  induction ℓ with
  | zero => simpa using symGradedNode_step_first τ γ hN
  | succ ℓ ih =>
    rw [show 2 * (ℓ + 1) * N + 1 = (2 * ℓ * N + 1) + 2 * N by ring,
      l1Step_symGradedNode_add_two_mul τ hN hγ (by omega), ih]

/-- Exact node offset on the first half of block `ℓ` (`1 ≤ j ≤ N`):
`symGradedNode τ γ N (2 * ℓ * N + j) - symGradedNode τ γ N (2 * ℓ * N) = ρ * j ^ γ`. -/
theorem symGradedNode_sub_block_eq (τ : ℝ) {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0)
    (ℓ : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    symGradedNode τ γ N (2 * ℓ * N + j) - symGradedNode τ γ N (2 * ℓ * N) =
      symGradedRho τ γ N * (j : ℝ) ^ γ := by
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjpos : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h_e1 : (2 * ℓ + 1) * N = 2 * ℓ * N + N := by ring
  have h_e2 : (2 * ℓ + 2) * N = 2 * ℓ * N + 2 * N := by ring
  have h_e3 : (2 + 2 * ℓ) * N = 2 * ℓ * N + 2 * N := by ring
  rw [symGradedNode_two_mul_mul τ hN hγ ℓ]
  rcases lt_or_eq_of_le hjN with hj_lt | hj_eq
  · rw [symGradedNode_eq_left_half τ γ hN (m := ℓ) (p := 2 * ℓ) rfl (by omega) (by omega),
      show 2 * ℓ * N + j - 2 * ℓ * N = j by omega, symGradedRho_def, Real.div_rpow hjpos hNpos,
      Real.rpow_neg hNpos]
    push_cast; field_simp [hN_ne]; ring
  · subst j
    rw [symGradedNode_eq_right_half τ γ hN (m := ℓ) (p := 2 * ℓ) rfl (by omega) (by omega),
      show (2 + 2 * ℓ) * N - (2 * ℓ * N + N) = N by omega,
      div_self hN_ne, Real.one_rpow, mul_one, symGradedRho_def, Real.rpow_neg hNpos,
      mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (by exact_mod_cast hN) γ).ne', mul_one]
    push_cast; ring

/-- Strict monotonicity of `symGradedNode τ γ N` on `ℕ` for `0 < τ`, `0 < γ`, and `1 ≤ N`. -/
theorem strictMono_symGradedNode {τ γ : ℝ} {N : ℕ} (hτ : 0 < τ) (hγ : 0 < γ) (hN : 1 ≤ N) :
    StrictMono (symGradedNode τ γ N) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [symGradedNode_zero, symGradedNode_one τ γ hN]
    linarith [symGradedRho_pos (γ := γ) hτ hN]
  · let m := (n - 1) / (2 * N)
    let j := n - 2 * m * N
    have h2N : 0 < 2 * N := by omega
    have hm_comm : (n - 1) / (2 * N) * (2 * N) = 2 * m * N := by dsimp [m]; ring
    have hj_lo : 1 ≤ j := by
      have := Nat.div_mul_le_self (n - 1) (2 * N); omega
    have hj_hi : j ≤ 2 * N := by
      have := Nat.lt_div_mul_add h2N (a := n - 1); omega
    have hn_eq : n = 2 * m * N + j := by omega
    have h_e1 : (2 * m + 1) * N = 2 * m * N + N := by ring
    have h_e2 : (2 * m + 2) * N = 2 * m * N + 2 * N := by ring
    have h_e3 : (2 + 2 * m) * N = 2 * m * N + 2 * N := by ring
    have h_e4 : 2 * (m + 1) * N = 2 * m * N + 2 * N := by ring
    rcases lt_or_eq_of_le hj_hi with hj_lt2N | hj_eq2N
    · rcases lt_or_ge (j + 1) N with hj1_ltN | hj1_geN
      · rw [hn_eq, show 2 * m * N + j + 1 = 2 * m * N + (j + 1) by omega,
          symGradedNode_eq_left_half τ γ hN (m := m) (p := 2 * m) rfl (by omega) (by omega),
          symGradedNode_eq_left_half τ γ hN (m := m) (p := 2 * m) rfl (by omega) (by omega)]
        simp only [Nat.add_sub_cancel_left]
        have hlt : ((j : ℝ) / N) ^ γ < (((j + 1 : ℕ) : ℝ) / N) ^ γ := by
          refine Real.rpow_lt_rpow (by positivity) ?_ hγ
          rw [div_lt_div_iff_of_pos_right hN_pos]; exact_mod_cast Nat.lt_succ_self j
        push_cast at hlt ⊢; nlinarith [half_pos hτ]
      · rcases eq_or_lt_of_le hj1_geN with hj1_eqN | hj1_gtN
        · have hjN : j < N := by omega
          rw [hn_eq, show 2 * m * N + j + 1 = 2 * m * N + (j + 1) by omega,
            symGradedNode_eq_left_half τ γ hN (m := m) (p := 2 * m) rfl (by omega) (by omega),
            symGradedNode_eq_right_half τ γ hN (m := m) (p := 2 * m) rfl (by omega) (by omega)]
          have hsub1 : 2 * m * N + j - 2 * m * N = j := by omega
          have hsub2 : (2 + 2 * m) * N - (2 * m * N + (j + 1)) = N := by omega
          rw [hsub1, hsub2, div_self hN_pos.ne', Real.one_rpow]
          have hj_lt1 : ((j : ℝ) / N) ^ γ < 1 := by
            rw [← Real.one_rpow γ]
            refine Real.rpow_lt_rpow (by positivity) ?_ hγ
            rw [div_lt_one hN_pos]; exact_mod_cast hjN
          push_cast; nlinarith [half_pos hτ]
        · have hj_geN : N ≤ j := by omega
          rw [hn_eq, show 2 * m * N + j + 1 = 2 * m * N + (j + 1) by omega,
            symGradedNode_eq_right_half τ γ hN (m := m) (p := 2 * m) rfl (by omega) (by omega),
            symGradedNode_eq_right_half τ γ hN (m := m) (p := 2 * m) rfl (by omega) (by omega)]
          have hlt : ((((2 + 2 * m) * N - (2 * m * N + (j + 1)) : ℕ) : ℝ) / N) ^ γ <
              ((((2 + 2 * m) * N - (2 * m * N + j) : ℕ) : ℝ) / N) ^ γ := by
            refine Real.rpow_lt_rpow (by positivity) ?_ hγ
            rw [div_lt_div_iff_of_pos_right hN_pos]
            exact_mod_cast show (2 + 2 * m) * N - (2 * m * N + (j + 1)) <
              (2 + 2 * m) * N - (2 * m * N + j) by omega
          push_cast; nlinarith [half_pos hτ]
    · have hn_block : n = 2 * (m + 1) * N := by omega
      rw [hn_block, symGradedNode_two_mul_mul τ hN hγ.ne' (m + 1),
        show 2 * (m + 1) * N + 1 = (2 * (m + 1) * N) + 1 by ring]
      have hdiff := symGradedStep_delay_periodic τ hN hγ.ne' (m + 1)
      rw [NumericalAnalysis.l1Step_def, Nat.add_sub_cancel,
        symGradedNode_two_mul_mul τ hN hγ.ne' (m + 1)] at hdiff
      linarith [symGradedRho_pos (γ := γ) hτ hN]

/-- Strict monotonicity of `symGradedNode` on `Set.Ici n₀`. -/
theorem strictMonoOn_symGradedNode_Ici {τ γ : ℝ} {N : ℕ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hN : 1 ≤ N) (n₀ : ℕ) : StrictMonoOn (symGradedNode τ γ N) (Set.Ici n₀) :=
  (strictMono_symGradedNode hτ hγ hN).strictMonoOn _

/-- Two-sided block offset bounds on `symGradedNode`: for `0 < τ`, `1 ≤ γ`, `1 ≤ N`, `1 ≤ ℓ`,
`1 ≤ j ≤ 2 * N`,
`(2 : ℝ) ^ (-γ) * (ρ * j ^ γ) ≤ t_{2ℓN + j} - t_{2ℓN} ≤ 2 * (ρ * j ^ γ)`. -/
theorem symGradedNode_sub_block_bounds {τ γ : ℝ} {N ℓ j : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (_hℓ : 1 ≤ ℓ) (hj1 : 1 ≤ j) (hj2N : j ≤ 2 * N) :
    (2 : ℝ) ^ (-γ) * (symGradedRho τ γ N * (j : ℝ) ^ γ) ≤
        symGradedNode τ γ N (2 * ℓ * N + j) - symGradedNode τ γ N (2 * ℓ * N) ∧
      symGradedNode τ γ N (2 * ℓ * N + j) - symGradedNode τ γ N (2 * ℓ * N) ≤
        2 * (symGradedRho τ γ N * (j : ℝ) ^ γ) := by
  have hγ0 : 0 < γ := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h_e1 : (2 * ℓ + 1) * N = 2 * ℓ * N + N := by ring
  have h_e2 : (2 * ℓ + 2) * N = 2 * ℓ * N + 2 * N := by ring
  have h_e3 : (2 + 2 * ℓ) * N = 2 * ℓ * N + 2 * N := by ring
  rcases le_or_gt j N with hjN | hNj
  · rw [symGradedNode_sub_block_eq τ hN hγ0.ne' ℓ hj1 hjN]
    have hX_nn : 0 ≤ symGradedRho τ γ N * (j : ℝ) ^ γ :=
      mul_nonneg (symGradedRho_pos hτ hN).le (Real.rpow_nonneg (Nat.cast_nonneg j) _)
    have h2m : (2 : ℝ) ^ (-γ) ≤ 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩
  · have hblock : symGradedNode τ γ N (2 * ℓ * N + j) - symGradedNode τ γ N (2 * ℓ * N) =
        τ - (τ / 2) * ((((2 * N - j : ℕ) : ℝ) / N) ^ γ) := by
      rw [symGradedNode_two_mul_mul τ hN hγ0.ne' ℓ,
        symGradedNode_eq_right_half τ γ hN (m := ℓ) (p := 2 * ℓ) rfl (by omega) (by omega),
        show (2 + 2 * ℓ) * N - (2 * ℓ * N + j) = 2 * N - j by omega]
      push_cast; ring
    have hrho_j : symGradedRho τ γ N * (j : ℝ) ^ γ = (τ / 2) * ((j : ℝ) / N) ^ γ := by
      rw [symGradedRho_def, Real.div_rpow (Nat.cast_nonneg j) hNpos.le, Real.rpow_neg hNpos.le]
      ring
    have hj_gt1 : (1 : ℝ) ≤ (j : ℝ) / N := by
      rw [one_le_div hNpos]; exact_mod_cast hNj.le
    have hj_le2 : (j : ℝ) / N ≤ 2 := by
      rw [div_le_iff₀ hNpos]; exact_mod_cast hj2N
    have hk_le1 : (((2 * N - j : ℕ) : ℝ) / N) ^ γ ≤ 1 := by
      rw [← Real.one_rpow γ]
      refine Real.rpow_le_rpow (by positivity) ?_ hγ0.le
      rw [div_le_one hNpos]; exact_mod_cast show 2 * N - j ≤ N by omega
    have hj_ge1_pow : 1 ≤ ((j : ℝ) / N) ^ γ := by
      rw [← Real.one_rpow γ]
      exact Real.rpow_le_rpow zero_le_one hj_gt1 hγ0.le
    have hhalf_le1 : (2 : ℝ) ^ (-γ) * ((j : ℝ) / N) ^ γ ≤ 1 := by
      rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two,
        ← Real.mul_rpow (by positivity) (by positivity), ← div_eq_inv_mul, ← Real.one_rpow γ]
      refine Real.rpow_le_rpow (by positivity) ?_ hγ0.le
      linarith
    rw [hblock, hrho_j]
    constructor
    · nlinarith [half_pos hτ]
    · have hk_nn : 0 ≤ ((((2 * N - j : ℕ) : ℝ) / N) ^ γ) := by positivity
      nlinarith [half_pos hτ]

private lemma rpow_succ_sub_le {γ : ℝ} (hγ : 1 ≤ γ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ ≤ γ * ((m + 1 : ℕ) : ℝ) ^ (γ - 1) := by
  have hγ0 : γ ≠ 0 := by linarith
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hγ, hγ0]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
    have hdiff : ∀ x ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) x := fun x hx ↦ by
      have hx0 : x ≠ 0 := (hm_pos.trans_le hx.1).ne'
      simpa [mul_comm] using (hasDerivAt_id' x).rpow_const (p := γ) (Or.inl hx0)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
      (fun t ↦ γ * t ^ (γ - 1)) hlt
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hm_pos.trans_le hx.1).ne')
      fun x hx ↦ hdiff x ⟨hx.1.le, hx.2.le⟩
    have hdenom : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hdenom, div_one] at hmv
    rw [← hmv]
    have hr := Real.rpow_le_rpow (hm_pos.trans hc.1).le hc.2.le (by linarith : 0 ≤ γ - 1)
    exact mul_le_mul_of_nonneg_left hr (by linarith)

private lemma rpow_succ_sub_ge {γ : ℝ} (hγ : 1 ≤ γ) {m : ℕ} (hm : 1 ≤ m) :
    γ * (m : ℝ) ^ (γ - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  have hdiff : ∀ x ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (hm_pos.trans_le hx.1).ne'
    simpa [mul_comm] using (hasDerivAt_id' x).rpow_const (p := γ) (Or.inl hx0)
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
    (fun t ↦ γ * t ^ (γ - 1)) hlt
    (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hm_pos.trans_le hx.1).ne')
    fun x hx ↦ hdiff x ⟨hx.1.le, hx.2.le⟩
  have hdenom : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  rw [hdenom, div_one] at hmv
  rw [← hmv]
  have hr := Real.rpow_le_rpow hm_pos.le hc.1.le (by linarith : 0 ≤ γ - 1)
  exact mul_le_mul_of_nonneg_left hr (by linarith)

/-- Exact formula for `l1Step (symGradedNode τ γ N) (2 * ℓ * N + j)` on `1 ≤ j ≤ N`. -/
private lemma l1Step_symGradedNode_left_half {τ γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0)
    (ℓ : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) (2 * ℓ * N + j) =
      symGradedRho τ γ N * ((j : ℝ) ^ γ - ((j - 1 : ℕ) : ℝ) ^ γ) := by
  rw [NumericalAnalysis.l1Step_def, show 2 * ℓ * N + j - 1 = 2 * ℓ * N + (j - 1) by omega]
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp only [Nat.sub_self, add_zero, Nat.cast_one, Real.one_rpow, Nat.cast_zero,
      Real.zero_rpow hγ, sub_zero, mul_one]
    exact symGradedStep_delay_periodic τ hN hγ ℓ
  · have h1 := symGradedNode_sub_block_eq τ hN hγ ℓ hj1 hjN
    have h2 := symGradedNode_sub_block_eq τ hN hγ ℓ (by omega) (by omega : j - 1 ≤ N)
    linarith

/-- Exact formula for `l1Step (symGradedNode τ γ N) (2 * ℓ * N + j)` on `N + 1 ≤ j ≤ 2 * N`. -/
private lemma l1Step_symGradedNode_right_half {τ γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (ℓ : ℕ)
    {j : ℕ} (hNj : N < j) (hj2N : j ≤ 2 * N) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) (2 * ℓ * N + j) =
      symGradedRho τ γ N *
        ((((2 * N - j + 1 : ℕ) : ℝ)) ^ γ - ((2 * N - j : ℕ) : ℝ) ^ γ) := by
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_e1 : (2 * ℓ + 1) * N = 2 * ℓ * N + N := by ring
  have h_e2 : (2 * ℓ + 2) * N = 2 * ℓ * N + 2 * N := by ring
  have h_e3 : (2 + 2 * ℓ) * N = 2 * ℓ * N + 2 * N := by ring
  rw [NumericalAnalysis.l1Step_def, show 2 * ℓ * N + j - 1 = 2 * ℓ * N + (j - 1) by omega,
    symGradedNode_eq_right_half τ γ hN (m := ℓ) (p := 2 * ℓ) rfl (by omega) (by omega),
    symGradedNode_eq_right_half τ γ hN (m := ℓ) (p := 2 * ℓ) rfl (by omega) (by omega),
    show (2 + 2 * ℓ) * N - (2 * ℓ * N + j) = 2 * N - j by omega,
    show (2 + 2 * ℓ) * N - (2 * ℓ * N + (j - 1)) = 2 * N - j + 1 by omega,
    symGradedRho_def, Real.div_rpow (Nat.cast_nonneg _) hNpos,
    Real.div_rpow (Nat.cast_nonneg _) hNpos, Real.rpow_neg hNpos]
  push_cast
  field_simp [hN_ne]
  ring

/-- Mesh step upper bound (`t-2`, `L606`): for `0 < τ`, `1 ≤ γ`, `1 ≤ N`, `1 ≤ ℓ`, and
`2 * ℓ * N + 1 ≤ k ≤ 2 * (ℓ + 1) * N`,
`l1Step (symGradedNode τ γ N) k ≤ γ * ρ ^ (1 / γ) * (t k - (ℓ - 1) * τ) ^ (1 - 1 / γ)`. -/
theorem symGradedStep_le {τ γ : ℝ} {N ℓ k : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ) (hN : 1 ≤ N)
    (_hℓ : 1 ≤ ℓ) (hk1 : 2 * ℓ * N + 1 ≤ k) (hk2 : k ≤ 2 * (ℓ + 1) * N) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) k ≤
      γ * symGradedRho τ γ N ^ (1 / γ) *
        (symGradedNode τ γ N k - ((ℓ : ℝ) - 1) * τ) ^ (1 - 1 / γ) := by
  have hγ0 : 0 < γ := by linarith
  have hrho_pos : 0 < symGradedRho τ γ N := symGradedRho_pos hτ hN
  let j := k - 2 * ℓ * N
  have hk_eq : k = 2 * ℓ * N + j := by omega
  have h_e1 : 2 * (ℓ + 1) * N = 2 * ℓ * N + 2 * N := by ring
  have hj1 : 1 ≤ j := by omega
  have hj2N : j ≤ 2 * N := by omega
  rw [hk_eq]
  rcases le_or_gt j N with hjN | hNj
  · rw [l1Step_symGradedNode_left_half hN hγ0.ne' ℓ hj1 hjN,
      ← symGradedNode_two_mul_mul τ hN hγ0.ne' ℓ,
      symGradedNode_sub_block_eq τ hN hγ0.ne' ℓ hj1 hjN]
    have hdiff := rpow_succ_sub_le hγ (j - 1)
    rw [show j - 1 + 1 = j by omega] at hdiff
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hmul_pow : symGradedRho τ γ N ^ (1 / γ) *
        (symGradedRho τ γ N * (j : ℝ) ^ γ) ^ (1 - 1 / γ) =
        symGradedRho τ γ N * (j : ℝ) ^ (γ - 1) := by
      rw [Real.mul_rpow hrho_pos.le (Real.rpow_nonneg hj_pos.le _), ← mul_assoc,
        ← Real.rpow_add hrho_pos, show 1 / γ + (1 - 1 / γ) = 1 by ring, Real.rpow_one,
        ← Real.rpow_mul hj_pos.le,
        show γ * (1 - 1 / γ) = γ - 1 by field_simp [hγ0.ne']]
    rw [mul_assoc, hmul_pow]
    calc symGradedRho τ γ N * ((j : ℝ) ^ γ - ((j - 1 : ℕ) : ℝ) ^ γ)
        ≤ symGradedRho τ γ N * (γ * (j : ℝ) ^ (γ - 1)) :=
          mul_le_mul_of_nonneg_left hdiff hrho_pos.le
      _ = γ * (symGradedRho τ γ N * (j : ℝ) ^ (γ - 1)) := by ring
  · rw [l1Step_symGradedNode_right_half hN ℓ hNj hj2N]
    let m := 2 * N - j
    have hmN : m + 1 ≤ N := by omega
    have hdiff := rpow_succ_sub_le hγ m
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hm1_leN : (((m + 1 : ℕ) : ℝ) ^ (γ - 1)) ≤ (N : ℝ) ^ (γ - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmN) (by linarith)
    have hstep_le : symGradedRho τ γ N * (((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ) ≤
        γ * (symGradedRho τ γ N * (N : ℝ) ^ (γ - 1)) := by
      calc symGradedRho τ γ N * (((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ)
          ≤ symGradedRho τ γ N * (γ * ((m + 1 : ℕ) : ℝ) ^ (γ - 1)) :=
            mul_le_mul_of_nonneg_left hdiff hrho_pos.le
        _ ≤ symGradedRho τ γ N * (γ * (N : ℝ) ^ (γ - 1)) := by gcongr
        _ = γ * (symGradedRho τ γ N * (N : ℝ) ^ (γ - 1)) := by ring
    have htk_ge : symGradedRho τ γ N * (N : ℝ) ^ γ ≤
        symGradedNode τ γ N (2 * ℓ * N + j) - ((ℓ : ℝ) - 1) * τ := by
      rw [← symGradedNode_two_mul_mul τ hN hγ0.ne' ℓ,
        ← symGradedNode_sub_block_eq τ hN hγ0.ne' ℓ hN le_rfl]
      exact sub_le_sub_right
        ((strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)) _
    have hexp_nn : 0 ≤ 1 - 1 / γ := by
      rw [sub_nonneg, div_le_one hγ0]; exact hγ
    have hrpow_ge := Real.rpow_le_rpow
      (mul_nonneg hrho_pos.le (Real.rpow_nonneg hN_pos.le _)) htk_ge hexp_nn
    have hmul_pow : symGradedRho τ γ N ^ (1 / γ) *
        (symGradedRho τ γ N * (N : ℝ) ^ γ) ^ (1 - 1 / γ) =
        symGradedRho τ γ N * (N : ℝ) ^ (γ - 1) := by
      rw [Real.mul_rpow hrho_pos.le (Real.rpow_nonneg hN_pos.le _), ← mul_assoc,
        ← Real.rpow_add hrho_pos, show 1 / γ + (1 - 1 / γ) = 1 by ring, Real.rpow_one,
        ← Real.rpow_mul hN_pos.le,
        show γ * (1 - 1 / γ) = γ - 1 by field_simp [hγ0.ne']]
    have hrhs_ge : γ * (symGradedRho τ γ N * (N : ℝ) ^ (γ - 1)) ≤
        γ * symGradedRho τ γ N ^ (1 / γ) *
          (symGradedNode τ γ N (2 * ℓ * N + j) - ((ℓ : ℝ) - 1) * τ) ^ (1 - 1 / γ) := by
      rw [← hmul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrpow_ge (Real.rpow_nonneg hrho_pos.le _)) hγ0.le
    exact hstep_le.trans hrhs_ge

/-- Helper for `symGradedStep_ratio_le`: ratio bound on the base period `1 ≤ n ≤ 2 * N`. -/
private lemma symGradedStep_ratio_le_base {τ γ : ℝ} {N n : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hn1 : 1 ≤ n) (hn2N : n ≤ 2 * N) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) n /
        NumericalAnalysis.l1Step (symGradedNode τ γ N) (n + 1) ≤ (3 : ℝ) ^ γ := by
  have hγ0 : 0 < γ := by linarith
  have hrho_pos : 0 < symGradedRho τ γ N := symGradedRho_pos hτ hN
  have hstep_next_pos : 0 < NumericalAnalysis.l1Step (symGradedNode τ γ N) (n + 1) :=
    NumericalAnalysis.l1Step_pos (strictMonoOn_symGradedNode_Ici hτ hγ0 hN 0) (by omega)
  rw [div_le_iff₀ hstep_next_pos]
  have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ γ := by
    rw [← Real.one_rpow γ]; exact Real.rpow_le_rpow zero_le_one (by norm_num) hγ0.le
  rcases lt_or_ge n N with hn_ltN | hn_geN
  · rw [show n = 2 * 0 * N + n by simp, show 2 * 0 * N + n + 1 = 2 * 0 * N + (n + 1) by ring,
      l1Step_symGradedNode_left_half hN hγ0.ne' 0 hn1 hn_ltN.le,
      l1Step_symGradedNode_left_half hN hγ0.ne' 0 (by omega) (by omega)]
    have hle : (n : ℝ) ^ γ - ((n - 1 : ℕ) : ℝ) ^ γ ≤ ((n + 1 : ℕ) : ℝ) ^ γ - (n : ℝ) ^ γ := by
      have h1 := rpow_succ_sub_le hγ (n - 1)
      rw [show n - 1 + 1 = n by omega] at h1
      exact h1.trans (rpow_succ_sub_ge hγ hn1)
    calc symGradedRho τ γ N * ((n : ℝ) ^ γ - ((n - 1 : ℕ) : ℝ) ^ γ)
        ≤ symGradedRho τ γ N * (((n + 1 : ℕ) : ℝ) ^ γ - (n : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_left hle hrho_pos.le
      _ ≤ (3 : ℝ) ^ γ * (symGradedRho τ γ N * (((n + 1 : ℕ) : ℝ) ^ γ - (n : ℝ) ^ γ)) :=
          le_mul_of_one_le_left (mul_nonneg hrho_pos.le (sub_nonneg.mpr (Real.rpow_le_rpow
            (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ n) hγ0.le))) h3ge1
  · rcases eq_or_lt_of_le hn_geN with rfl | hn_gtN
    · conv_lhs => arg 2; rw [show N = 2 * 0 * N + N by simp]
      rw [l1Step_symGradedNode_left_half hN hγ0.ne' 0 hN le_rfl]
      by_cases hN1 : N = 1
      · subst hN1
        conv_rhs => arg 2; rw [show (1 : ℕ) + 1 = 2 * 0 * 1 + 2 by simp]
        rw [l1Step_symGradedNode_right_half le_rfl 0 (by omega) (by omega)]
        norm_num [hγ0.ne']
        exact le_mul_of_one_le_left hrho_pos.le h3ge1
      · conv_rhs => arg 2; rw [show N + 1 = 2 * 0 * N + (N + 1) by simp]
        rw [l1Step_symGradedNode_right_half hN 0 (by omega) (by omega),
          show 2 * N - (N + 1) + 1 = N by omega, show 2 * N - (N + 1) = N - 1 by omega]
        have hnn : 0 ≤ symGradedRho τ γ N * ((N : ℝ) ^ γ - ((N - 1 : ℕ) : ℝ) ^ γ) :=
          mul_nonneg hrho_pos.le (sub_nonneg.mpr (Real.rpow_le_rpow
            (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) hγ0.le))
        exact le_mul_of_one_le_left hnn h3ge1
    · rcases lt_or_eq_of_le hn2N with hn_lt2N | rfl
      · let m := 2 * N - n
        have hm1 : 1 ≤ m := by omega
        rw [show n = 2 * 0 * N + n by simp,
          show 2 * 0 * N + n + 1 = 2 * 0 * N + (n + 1) by ring,
          l1Step_symGradedNode_right_half hN 0 hn_gtN hn_lt2N.le,
          l1Step_symGradedNode_right_half hN 0 (by omega) (by omega),
          show 2 * N - n = m by rfl, show 2 * N - (n + 1) + 1 = m by omega,
          show 2 * N - (n + 1) = m - 1 by omega]
        rcases eq_or_lt_of_le hm1 with hm_eq1 | hm_ge2
        · rw [← hm_eq1]
          simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, Real.one_rpow, Nat.sub_self,
            Nat.cast_zero, Real.zero_rpow hγ0.ne', sub_zero, mul_one]
          have h2le3 : (2 : ℝ) ^ γ - 1 ≤ (3 : ℝ) ^ γ := by
            linarith [Real.rpow_le_rpow (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) hγ0.le]
          calc symGradedRho τ γ N * ((2 : ℝ) ^ γ - 1)
              ≤ symGradedRho τ γ N * (3 : ℝ) ^ γ := mul_le_mul_of_nonneg_left h2le3 hrho_pos.le
            _ = (3 : ℝ) ^ γ * symGradedRho τ γ N := by ring
        · have hup := rpow_succ_sub_le hγ m
          have hlo := rpow_succ_sub_ge hγ (m := m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega] at hlo
          have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast show 1 ≤ m - 1 by omega
          have hratio : ((m + 1 : ℕ) : ℝ) ≤ 3 * ((m - 1 : ℕ) : ℝ) := by
            have hnat : m + 1 ≤ 3 * (m - 1) := by omega
            exact_mod_cast hnat
          have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (γ - 1) ≤ (3 : ℝ) ^ γ * ((m - 1 : ℕ) : ℝ) ^ (γ - 1) :=
            calc ((m + 1 : ℕ) : ℝ) ^ (γ - 1)
                ≤ (3 * ((m - 1 : ℕ) : ℝ)) ^ (γ - 1) :=
                  Real.rpow_le_rpow (by positivity) hratio (by linarith)
              _ = (3 : ℝ) ^ (γ - 1) * ((m - 1 : ℕ) : ℝ) ^ (γ - 1) :=
                  Real.mul_rpow (by norm_num) hm1_pos.le
              _ ≤ (3 : ℝ) ^ γ * ((m - 1 : ℕ) : ℝ) ^ (γ - 1) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                    (Real.rpow_nonneg hm1_pos.le _)
          calc symGradedRho τ γ N * (((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ)
              ≤ symGradedRho τ γ N * (γ * ((m + 1 : ℕ) : ℝ) ^ (γ - 1)) :=
                mul_le_mul_of_nonneg_left hup hrho_pos.le
            _ ≤ symGradedRho τ γ N * (γ * ((3 : ℝ) ^ γ * ((m - 1 : ℕ) : ℝ) ^ (γ - 1))) := by
                gcongr
            _ = (3 : ℝ) ^ γ * (symGradedRho τ γ N * (γ * ((m - 1 : ℕ) : ℝ) ^ (γ - 1))) := by ring
            _ ≤ (3 : ℝ) ^ γ * (symGradedRho τ γ N * ((m : ℝ) ^ γ - ((m - 1 : ℕ) : ℝ) ^ γ)) := by
                gcongr
      · conv_lhs => arg 2; rw [show 2 * N = 2 * 0 * N + 2 * N by simp]
        conv_rhs => arg 2; rw [show 2 * N + 1 = 2 * 1 * N + 1 by ring]
        rw [l1Step_symGradedNode_right_half hN 0 (by omega) le_rfl,
          symGradedStep_delay_periodic τ hN hγ0.ne' 1]
        simp only [Nat.sub_self, Nat.cast_zero, Real.zero_rpow hγ0.ne', sub_zero, Nat.zero_add,
          Nat.cast_one, Real.one_rpow, mul_one]
        exact le_mul_of_one_le_left hrho_pos.le h3ge1

/-- Adjacent step-size ratio bound (`L610`): for `0 < τ`, `1 ≤ γ`, `1 ≤ N`, and `2 * N + 1 ≤ n`,
`l1Step (symGradedNode τ γ N) n / l1Step (symGradedNode τ γ N) (n + 1) ≤ (3 : ℝ) ^ γ`. -/
theorem symGradedStep_ratio_le {τ γ : ℝ} {N n : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ) (hN : 1 ≤ N)
    (hn : 2 * N + 1 ≤ n) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) n /
        NumericalAnalysis.l1Step (symGradedNode τ γ N) (n + 1) ≤ (3 : ℝ) ^ γ := by
  have hγ0 : 0 < γ := by linarith
  have h2N : 0 < 2 * N := by omega
  let m := (n - 1) / (2 * N)
  let j := n - 2 * m * N
  have hm_comm : (n - 1) / (2 * N) * (2 * N) = 2 * m * N := by dsimp [m]; ring
  have hj1 : 1 ≤ j := by
    have := Nat.div_mul_le_self (n - 1) (2 * N); omega
  have hj2N : j ≤ 2 * N := by
    have := Nat.lt_div_mul_add h2N (a := n - 1); omega
  have hn_eq : n = j + 2 * m * N := by omega
  have hstep_per : ∀ k ≥ 1, ∀ q : ℕ,
      NumericalAnalysis.l1Step (symGradedNode τ γ N) (k + 2 * q * N) =
        NumericalAnalysis.l1Step (symGradedNode τ γ N) k := fun k hk q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show k + 2 * (q + 1) * N = (k + 2 * q * N) + 2 * N by ring,
        l1Step_symGradedNode_add_two_mul τ hN hγ0.ne' (by omega), ih]
  rw [hn_eq, show j + 2 * m * N + 1 = (j + 1) + 2 * m * N by ring,
    hstep_per j hj1 m, hstep_per (j + 1) (by omega) m]
  exact symGradedStep_ratio_le_base hτ hγ hN hj1 hj2N

end GradedMesh

/-! ### 2. Repaired `Lemma P` on Graded and Arbitrary Strictly Monotone Meshes -/

section LemmaP

/-- Base-index congruence for `l1CompKernelP`: when `n₀ ≤ n₁ < j`, shifting the base index from
`n₀` to `n₁` leaves `l1CompKernelP` unchanged. -/
theorem l1CompKernelP_congr_base (t : ℕ → ℝ) (β : ℝ) {n₀ n₁ n j : ℕ}
    (h01 : n₀ ≤ n₁) (h1j : n₁ < j) :
    NumericalAnalysis.l1CompKernelP t β n₀ n j =
      NumericalAnalysis.l1CompKernelP t β n₁ n j := by
  rcases lt_or_ge n j with hnj | hjn
  · rw [NumericalAnalysis.l1CompKernelP_of_lt t β hnj,
      NumericalAnalysis.l1CompKernelP_of_lt t β hnj]
  · obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le hjn
    induction d using Nat.strong_induction_on generalizing j with
    | ind d ih =>
      rcases eq_or_lt_of_le hjn with rfl | hj_lt
      · rw [NumericalAnalysis.l1CompKernelP_self t β (by omega),
          NumericalAnalysis.l1CompKernelP_self t β h1j]
      · rw [NumericalAnalysis.l1CompKernelP_rec t β (by omega) hj_lt,
          NumericalAnalysis.l1CompKernelP_rec t β h1j hj_lt]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_mem := Finset.mem_Ioc.mp hk
        rw [ih (n - k) (by omega) (h1j.trans hk_mem.1) hk_mem.2 (by omega)]

/-- Strict inequality in `Lemma P` (`L651`) when `2 * N + 1 ≤ k < n`. -/
theorem l1CompKernelP_lt_of_lt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {t : ℕ → ℝ} {N k n : ℕ}
    (ht : StrictMonoOn t (Set.Ici (2 * N))) (hk0 : 2 * N + 1 ≤ k) (hkn : k < n) :
    NumericalAnalysis.l1CompKernelP t β (2 * N) n k <
      Real.Gamma (2 - β) * NumericalAnalysis.l1Step t k ^ β := by
  have hk_gt : 2 * N < k := by omega
  have hdual := NumericalAnalysis.sum_l1CompKernelP_mul_l1MeshWeight hβ1 ht hk_gt hkn.le
  rw [show Finset.Icc k n = insert k (Finset.Ioc k n) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega,
    Finset.sum_insert (by simp)] at hdual
  have htail_pos : 0 < ∑ j ∈ Finset.Ioc k n,
      NumericalAnalysis.l1CompKernelP t β (2 * N) n j * NumericalAnalysis.l1MeshWeight t β j k :=
    Finset.sum_pos (fun j hj ↦ mul_pos
      (NumericalAnalysis.l1CompKernelP_pos hβ0 hβ1 ht (hk_gt.trans (Finset.mem_Ioc.mp hj).1)
        (Finset.mem_Ioc.mp hj).2)
      (NumericalAnalysis.l1MeshWeight_pos hβ1 ht hk_gt (Finset.mem_Ioc.mp hj).1.le))
      ⟨n, Finset.mem_Ioc.mpr ⟨hkn, le_rfl⟩⟩
  have hstep : 0 < t k - t (k - 1) := NumericalAnalysis.l1Step_pos ht hk_gt
  rw [NumericalAnalysis.l1Step_def, ← show (NumericalAnalysis.l1MeshWeight t β k k)⁻¹ =
      Real.Gamma (2 - β) * (t k - t (k - 1)) ^ β from by
    rw [NumericalAnalysis.l1MeshWeight_self hβ1 (sub_pos.mp hstep), inv_div, div_eq_mul_inv,
      Real.rpow_neg hstep.le, inv_inv, mul_comm], ← one_div]
  exact (lt_div_iff₀ (NumericalAnalysis.l1MeshWeight_pos hβ1 ht hk_gt le_rfl)).mpr (by linarith)

/-- Exact equality in `Lemma P` at the diagonal `k = n`. -/
theorem l1CompKernelP_eq_of_eq {β : ℝ} (hβ1 : β < 1) {t : ℕ → ℝ} {N n : ℕ}
    (ht : StrictMonoOn t (Set.Ici (2 * N))) (hn : 2 * N + 1 ≤ n) :
    NumericalAnalysis.l1CompKernelP t β (2 * N) n n =
      Real.Gamma (2 - β) * NumericalAnalysis.l1Step t n ^ β := by
  have hn_gt : 2 * N < n := by omega
  have hstep : 0 < t n - t (n - 1) := NumericalAnalysis.l1Step_pos ht hn_gt
  rw [NumericalAnalysis.l1CompKernelP_self t β hn_gt,
    NumericalAnalysis.l1MeshWeight_self hβ1 (sub_pos.mp hstep), inv_div, div_eq_mul_inv,
    Real.rpow_neg hstep.le, inv_inv, NumericalAnalysis.l1Step_def]

/-- Repaired `Lemma P` pointwise bound (`L651`): `0 < P_{n-k}^{(n)} ≤ Γ(2 - β) * ρ_k ^ β` for
`2 * N + 1 ≤ k ≤ n` (with equality at `k = n` and strict inequality at `k < n`). -/
theorem l1CompKernelP_pos_and_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {t : ℕ → ℝ} {N k n : ℕ}
    (ht : StrictMonoOn t (Set.Ici (2 * N))) (hk0 : 2 * N + 1 ≤ k) (hkn : k ≤ n) :
    0 < NumericalAnalysis.l1CompKernelP t β (2 * N) n k ∧
      NumericalAnalysis.l1CompKernelP t β (2 * N) n k ≤
        Real.Gamma (2 - β) * NumericalAnalysis.l1Step t k ^ β :=
  ⟨NumericalAnalysis.l1CompKernelP_pos hβ0 hβ1 ht (by omega) hkn, by
    simpa [NumericalAnalysis.l1Step_def] using
      NumericalAnalysis.l1CompKernelP_le hβ0.le hβ1 ht (by omega) hkn⟩

/-- Counterexample showing that strict upper inequality `<` in `Lemma P` (`L651`) fails at the
diagonal `k = n` (`n = 5`, `N = 2`, `τ = 1`, `γ = 2`, `β = 1 / 2`) on `symGradedNode 1 2 2`,
where equality holds instead (`l1CompKernelP_eq_of_eq`). -/
theorem not_l1CompKernelP_lt_self :
    ¬ (NumericalAnalysis.l1CompKernelP (symGradedNode 1 2 2) (1 / 2) (2 * 2) 5 5 <
        Real.Gamma (2 - 1 / 2) *
          NumericalAnalysis.l1Step (symGradedNode 1 2 2) 5 ^ (1 / 2 : ℝ)) := by
  have heq := l1CompKernelP_eq_of_eq (β := 1 / 2) (N := 2) (n := 5) (by norm_num)
    ((strictMono_symGradedNode one_pos two_pos (by omega : 1 ≤ 2)).strictMonoOn _) (by omega)
  exact heq ▸ lt_irrefl _

/-- Weighted block power-sum bound of `Lemma P` (`L653`) on any strictly monotone mesh `t` on
`Set.Ici (2 * N)` satisfying `t (2 * ℓ * N) = ((ℓ : ℝ) - 1) * τ`. -/
theorem sum_l1CompKernelP_mul_block_rpow_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {t : ℕ → ℝ} {τ : ℝ} {N ℓ n : ℕ} (ht : StrictMonoOn t (Set.Ici (2 * N)))
    (hℓ : 1 ≤ ℓ) (ht_block : t (2 * ℓ * N) = ((ℓ : ℝ) - 1) * τ) (hn : 2 * ℓ * N + 1 ≤ n) :
    ∑ k ∈ Finset.Icc (2 * ℓ * N + 1) n,
      NumericalAnalysis.l1CompKernelP t β (2 * N) n k * (t k - ((ℓ : ℝ) - 1) * τ) ^ (-β) ≤
        Real.Gamma (1 - β) := by
  let n₁ := 2 * ℓ * N
  have h2N_le : 2 * N ≤ n₁ := by dsimp [n₁]; nlinarith
  have ht₁ : StrictMonoOn t (Set.Ici n₁) := ht.mono (Set.Ici_subset_Ici.mpr h2N_le)
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hterm : ∀ k ∈ Finset.Icc (n₁ + 1) n,
      NumericalAnalysis.l1CompKernelP t β (2 * N) n k * (t k - ((ℓ : ℝ) - 1) * τ) ^ (-β) ≤
        Real.Gamma (1 - β) *
          (NumericalAnalysis.l1CompKernelP t β n₁ n k *
            NumericalAnalysis.l1MeshWeight t β k (n₁ + 1)) := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    have hk_gt : n₁ < k := hk_mem.1
    rw [l1CompKernelP_congr_base t β h2N_le hk_gt]
    have hw := NumericalAnalysis.l1MeshWeight_ge_div_gamma hβ0 hβ1 ht₁ (by omega : n₁ < n₁ +
      1) hk_gt
    rw [Nat.add_sub_cancel, ht_block, div_le_iff₀ hG1] at hw
    calc NumericalAnalysis.l1CompKernelP t β n₁ n k * (t k - ((ℓ : ℝ) - 1) * τ) ^ (-β)
        ≤ NumericalAnalysis.l1CompKernelP t β n₁ n k *
            (NumericalAnalysis.l1MeshWeight t β k (n₁ + 1) * Real.Gamma (1 - β)) :=
          mul_le_mul_of_nonneg_left hw (NumericalAnalysis.l1CompKernelP_nonneg hβ0 hβ1 ht₁)
      _ = Real.Gamma (1 - β) *
            (NumericalAnalysis.l1CompKernelP t β n₁ n k *
              NumericalAnalysis.l1MeshWeight t β k (n₁ + 1)) := by ring
  calc ∑ k ∈ Finset.Icc (n₁ + 1) n,
        NumericalAnalysis.l1CompKernelP t β (2 * N) n k * (t k - ((ℓ : ℝ) - 1) * τ) ^ (-β)
      ≤ ∑ k ∈ Finset.Icc (n₁ + 1) n, Real.Gamma (1 - β) *
          (NumericalAnalysis.l1CompKernelP t β n₁ n k *
            NumericalAnalysis.l1MeshWeight t β k (n₁ + 1)) := Finset.sum_le_sum hterm
    _ = Real.Gamma (1 - β) * ∑ k ∈ Finset.Icc (n₁ + 1) n,
          NumericalAnalysis.l1CompKernelP t β n₁ n k *
            NumericalAnalysis.l1MeshWeight t β k (n₁ + 1) := (Finset.mul_sum ..).symm
    _ = Real.Gamma (1 - β) := by
      rw [NumericalAnalysis.sum_l1CompKernelP_mul_l1MeshWeight hβ1 ht₁ (Nat.lt_succ_self n₁) hn,
        mul_one]

/-- Specialization of `sum_l1CompKernelP_mul_block_rpow_le` to `symGradedNode τ γ N`. -/
theorem sum_l1CompKernelP_mul_symGraded_block_rpow_le {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N ℓ n : ℕ} (hN : 1 ≤ N) (hℓ : 1 ≤ ℓ)
    (hn : 2 * ℓ * N + 1 ≤ n) :
    ∑ k ∈ Finset.Icc (2 * ℓ * N + 1) n,
      NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) n k *
        (symGradedNode τ γ N k - ((ℓ : ℝ) - 1) * τ) ^ (-β) ≤ Real.Gamma (1 - β) :=
  sum_l1CompKernelP_mul_block_rpow_le hβ0 hβ1 (strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N))
    hℓ (symGradedNode_two_mul_mul τ hN hγ.ne' ℓ) hn

end LemmaP

/-! ### 3. Additional Step Geometry and L1 Caputo Truncation Error -/

section StepGeometry

private lemma symGradedRho_le_l1Step {τ γ : ℝ} {N k : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hk : 1 ≤ k) :
    symGradedRho τ γ N ≤ NumericalAnalysis.l1Step (symGradedNode τ γ N) k := by
  have hγ0 : 0 < γ := by linarith
  have hrho : 0 < symGradedRho τ γ N := symGradedRho_pos hτ hN
  let m := (k - 1) / (2 * N)
  let j := k - 2 * m * N
  have h2N : 0 < 2 * N := by omega
  have hm_mul : (k - 1) / (2 * N) * (2 * N) = 2 * m * N := by dsimp [m]; ring
  have hj1 : 1 ≤ j := by have := Nat.div_mul_le_self (k - 1) (2 * N); omega
  have hj2N : j ≤ 2 * N := by have := Nat.lt_div_mul_add h2N (a := k - 1); omega
  have hk_eq : k = 2 * m * N + j := by omega
  rw [hk_eq]
  rcases le_or_gt j N with hjN | hNj
  · rw [l1Step_symGradedNode_left_half hN hγ0.ne' m hj1 hjN]
    rcases eq_or_lt_of_le hj1 with hj_eq | hj2
    · rw [← hj_eq]; simp [Real.zero_rpow hγ0.ne']
    · have hge := rpow_succ_sub_ge hγ (m := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at hge
      have h1le : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ (γ - 1) :=
        Real.one_le_rpow (by exact_mod_cast show 1 ≤ j - 1 by omega) (by linarith)
      have h1diff : (1 : ℝ) ≤ (j : ℝ) ^ γ - ((j - 1 : ℕ) : ℝ) ^ γ := by nlinarith
      nlinarith
  · rw [l1Step_symGradedNode_right_half hN m hNj hj2N]
    let q := 2 * N - j
    rcases eq_or_ne q 0 with hq0 | hq_ne
    · have hq0' : 2 * N - j = 0 := hq0
      simp [hq0', Real.zero_rpow hγ0.ne']
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_ne
      have hge := rpow_succ_sub_ge hγ (m := q) hq1
      have h1le : (1 : ℝ) ≤ (q : ℝ) ^ (γ - 1) :=
        Real.one_le_rpow (by exact_mod_cast hq1) (by linarith)
      have h1diff : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ γ - (q : ℝ) ^ γ := by nlinarith
      change symGradedRho τ γ N ≤
        symGradedRho τ γ N * (((q + 1 : ℕ) : ℝ) ^ γ - (q : ℝ) ^ γ)
      nlinarith

private lemma l1Step_symGradedNode_le_const_div_N {τ γ : ℝ} {N l k : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hN : 1 ≤ N) (hl : 1 ≤ l)
    (hk1 : 2 * l * N + 1 ≤ k) (hk2 : k ≤ 2 * (l + 1) * N) :
    NumericalAnalysis.l1Step (symGradedNode τ γ N) k ≤ γ * τ * (N : ℝ)⁻¹ := by
  have hγ0 : 0 < γ := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hstep := symGradedStep_le hτ hγ hN hl hk1 hk2
  have htk_nn : 0 ≤ symGradedNode τ γ N k - ((l : ℝ) - 1) * τ := by
    have hlt := strictMono_symGradedNode hτ hγ0 hN (by omega : 2 * l * N < k)
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' l] at hlt
    linarith
  have htk_le : symGradedNode τ γ N k - ((l : ℝ) - 1) * τ ≤ τ := by
    have hle := (strictMono_symGradedNode hτ hγ0 hN).monotone hk2
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (l + 1)] at hle
    push_cast at hle; linarith
  have hexp_nn : 0 ≤ 1 - 1 / γ := by rw [sub_nonneg, div_le_one hγ0]; exact hγ
  have hrho_le : symGradedRho τ γ N ≤ τ * (N : ℝ) ^ (-γ) := by
    rw [symGradedRho_def]; gcongr; linarith
  have hrpow1 : symGradedRho τ γ N ^ (1 / γ) ≤ τ ^ (1 / γ) * (N : ℝ)⁻¹ := by
    calc symGradedRho τ γ N ^ (1 / γ)
        ≤ (τ * (N : ℝ) ^ (-γ)) ^ (1 / γ) :=
          Real.rpow_le_rpow (symGradedRho_pos hτ hN).le hrho_le (by positivity)
      _ = τ ^ (1 / γ) * ((N : ℝ) ^ (-γ)) ^ (1 / γ) :=
          Real.mul_rpow hτ.le (Real.rpow_nonneg hN_pos.le _)
      _ = τ ^ (1 / γ) * (N : ℝ)⁻¹ := by
          rw [← Real.rpow_mul hN_pos.le,
            show -γ * (1 / γ) = -1 by field_simp [hγ0.ne'], Real.rpow_neg_one]
  have hrpow2 : (symGradedNode τ γ N k - ((l : ℝ) - 1) * τ) ^ (1 - 1 / γ) ≤
      τ ^ (1 - 1 / γ) := Real.rpow_le_rpow htk_nn htk_le hexp_nn
  have hmul_tau : τ ^ (1 / γ) * τ ^ (1 - 1 / γ) = τ := by
    rw [← Real.rpow_add hτ, show 1 / γ + (1 - 1 / γ) = 1 by ring, Real.rpow_one]
  calc NumericalAnalysis.l1Step (symGradedNode τ γ N) k
      ≤ γ * symGradedRho τ γ N ^ (1 / γ) *
          (symGradedNode τ γ N k - ((l : ℝ) - 1) * τ) ^ (1 - 1 / γ) := hstep
    _ ≤ γ * (τ ^ (1 / γ) * (N : ℝ)⁻¹) * τ ^ (1 - 1 / γ) := by gcongr
    _ = γ * (τ ^ (1 / γ) * τ ^ (1 - 1 / γ)) * (N : ℝ)⁻¹ := by ring
    _ = γ * τ * (N : ℝ)⁻¹ := by rw [hmul_tau]

private lemma symGradedNode_sub_block_mono_step_left {τ γ : ℝ} {N l j : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hN : 1 ≤ N)
    (hj1 : 2 * l * N + 2 ≤ j) (hjN : j ≤ 2 * l * N + N) :
    (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ ≤
        (2 : ℝ) ^ γ * (symGradedNode τ γ N (j - 1) - ((l : ℝ) - 1) * τ)) ∧
      (γ * (2 : ℝ) ^ (1 - γ) * symGradedRho τ γ N ^ (1 / γ) *
          (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (1 - 1 / γ) ≤
        NumericalAnalysis.l1Step (symGradedNode τ γ N) j) ∧
      (∀ m, 2 * l * N + 1 ≤ m → m ≤ j →
        NumericalAnalysis.l1Step (symGradedNode τ γ N) m ≤
          NumericalAnalysis.l1Step (symGradedNode τ γ N) j) := by
  have hγ0 : 0 < γ := by linarith
  have hrho : 0 < symGradedRho τ γ N := symGradedRho_pos hτ hN
  let i := j - 2 * l * N
  have hi2 : 2 ≤ i := by omega
  have hiN : i ≤ N := by omega
  have hj_eq : j = 2 * l * N + i := by omega
  have hj1_eq : j - 1 = 2 * l * N + (i - 1) := by omega
  have ht_l : symGradedNode τ γ N (2 * l * N) = ((l : ℝ) - 1) * τ :=
    symGradedNode_two_mul_mul τ hN hγ0.ne' l
  have htj : symGradedNode τ γ N j - ((l : ℝ) - 1) * τ = symGradedRho τ γ N * (i : ℝ) ^ γ := by
    rw [← ht_l, hj_eq]; exact symGradedNode_sub_block_eq τ hN hγ0.ne' l (by omega) hiN
  have htj1 : symGradedNode τ γ N (j - 1) - ((l : ℝ) - 1) * τ =
      symGradedRho τ γ N * ((i - 1 : ℕ) : ℝ) ^ γ := by
    rw [← ht_l, hj1_eq]; exact symGradedNode_sub_block_eq τ hN hγ0.ne' l (by omega) (by omega)
  have hi_le_2 : (i : ℝ) ≤ 2 * ((i - 1 : ℕ) : ℝ) := by
    have hnat : i ≤ 2 * (i - 1) := by omega
    exact_mod_cast hnat
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast show 1 ≤ i by omega
  have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by exact_mod_cast show 1 ≤ i - 1 by omega
  have hstep_j : NumericalAnalysis.l1Step (symGradedNode τ γ N) j =
      symGradedRho τ γ N * ((i : ℝ) ^ γ - ((i - 1 : ℕ) : ℝ) ^ γ) := by
    rw [hj_eq]; exact l1Step_symGradedNode_left_half hN hγ0.ne' l (by omega) hiN
  refine ⟨?_, ?_, ?_⟩
  · rw [htj, htj1]
    have hpow : (i : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * ((i - 1 : ℕ) : ℝ) ^ γ := by
      rw [← Real.mul_rpow zero_le_two hi1_pos.le]
      exact Real.rpow_le_rpow hi_pos.le hi_le_2 hγ0.le
    nlinarith
  · rw [htj, hstep_j]
    have hge := rpow_succ_sub_ge hγ (m := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hge
    have hi_pow_le : (2 : ℝ) ^ (1 - γ) * (i : ℝ) ^ (γ - 1) ≤ ((i - 1 : ℕ) : ℝ) ^ (γ - 1) := by
      have hmul : (i : ℝ) ^ (γ - 1) ≤ (2 : ℝ) ^ (γ - 1) * ((i - 1 : ℕ) : ℝ) ^ (γ - 1) := by
        rw [← Real.mul_rpow zero_le_two hi1_pos.le]
        exact Real.rpow_le_rpow hi_pos.le hi_le_2 (by linarith)
      have hinv : (2 : ℝ) ^ (1 - γ) = ((2 : ℝ) ^ (γ - 1))⁻¹ := by
        rw [← Real.rpow_neg zero_le_two]; congr 1; ring
      rw [hinv, mul_comm ((2 : ℝ) ^ (γ - 1))⁻¹]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)).mpr (by linarith)
    have hmul_pow : symGradedRho τ γ N ^ (1 / γ) *
        (symGradedRho τ γ N * (i : ℝ) ^ γ) ^ (1 - 1 / γ) =
        symGradedRho τ γ N * (i : ℝ) ^ (γ - 1) := by
      rw [Real.mul_rpow hrho.le (Real.rpow_nonneg hi_pos.le _), ← mul_assoc,
        ← Real.rpow_add hrho, show 1 / γ + (1 - 1 / γ) = 1 by ring, Real.rpow_one,
        ← Real.rpow_mul hi_pos.le,
        show γ * (1 - 1 / γ) = γ - 1 by field_simp [hγ0.ne']]
    calc γ * (2 : ℝ) ^ (1 - γ) * symGradedRho τ γ N ^ (1 / γ) *
          (symGradedRho τ γ N * (i : ℝ) ^ γ) ^ (1 - 1 / γ)
        = γ * (2 : ℝ) ^ (1 - γ) * (symGradedRho τ γ N * (i : ℝ) ^ (γ - 1)) := by
          rw [mul_assoc (γ * _), hmul_pow]
      _ = symGradedRho τ γ N * (γ * ((2 : ℝ) ^ (1 - γ) * (i : ℝ) ^ (γ - 1))) := by ring
      _ ≤ symGradedRho τ γ N * (γ * ((i - 1 : ℕ) : ℝ) ^ (γ - 1)) := by gcongr
      _ ≤ symGradedRho τ γ N * ((i : ℝ) ^ γ - ((i - 1 : ℕ) : ℝ) ^ γ) := by gcongr
  · intro m hm1 hmj
    let i' := m - 2 * l * N
    have hi'1 : 1 ≤ i' := by omega
    have hi'i : i' ≤ i := by omega
    have hm_eq : m = 2 * l * N + i' := by omega
    rcases eq_or_lt_of_le hi'i with hi'eq | hi'lt
    · have : m = j := by omega
      subst this; exact le_rfl
    · rw [hm_eq, l1Step_symGradedNode_left_half hN hγ0.ne' l hi'1 (hi'i.trans hiN), hstep_j]
      rcases eq_or_lt_of_le hi'1 with hi'eq1 | hi'ge2
      · rw [← hi'eq1]
        simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
          Real.zero_rpow hγ0.ne', sub_zero, mul_one]
        rw [← hstep_j]
        exact symGradedRho_le_l1Step hτ hγ hN (by omega)
      · have hup := rpow_succ_sub_le hγ (m := i' - 1)
        rw [show i' - 1 + 1 = i' by omega] at hup
        have hlo := rpow_succ_sub_ge hγ (m := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at hlo
        have hi'le : (i' : ℝ) ^ (γ - 1) ≤ ((i - 1 : ℕ) : ℝ) ^ (γ - 1) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast show i' ≤ i - 1 by omega) (by linarith)
        exact mul_le_mul_of_nonneg_left (hup.trans ((mul_le_mul_of_nonneg_left hi'le
          hγ0.le).trans hlo)) hrho.le

private lemma symGradedNode_end_sub_right_half {τ γ : ℝ} {N l j : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hN : 1 ≤ N)
    (hj1 : 2 * l * N + N + 1 ≤ j) (hj2 : j < 2 * (l + 1) * N) :
    ((l : ℝ) * τ - symGradedNode τ γ N (j - 1) ≤
        (2 : ℝ) ^ γ * ((l : ℝ) * τ - symGradedNode τ γ N j)) ∧
      (γ * symGradedRho τ γ N ^ (1 / γ) *
          ((l : ℝ) * τ - symGradedNode τ γ N j) ^ (1 - 1 / γ) ≤
        NumericalAnalysis.l1Step (symGradedNode τ γ N) j) ∧
      (NumericalAnalysis.l1Step (symGradedNode τ γ N) j ≤
        γ * (2 : ℝ) ^ (γ - 1) * symGradedRho τ γ N ^ (1 / γ) *
          ((l : ℝ) * τ - symGradedNode τ γ N j) ^ (1 - 1 / γ)) := by
  have hγ0 : 0 < γ := by linarith
  have hrho : 0 < symGradedRho τ γ N := symGradedRho_pos hτ hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let i := j - 2 * l * N
  let m := 2 * N - i
  have h_e1 : 2 * (l + 1) * N = 2 * l * N + 2 * N := by ring
  have h_e2 : (2 + 2 * l) * N = 2 * l * N + 2 * N := by ring
  have h_e3 : (2 * l + 1) * N = 2 * l * N + N := by ring
  have h_e4 : (2 * l + 2) * N = 2 * l * N + 2 * N := by ring
  have hj_eq : j = 2 * l * N + i := by omega
  have hj1_eq : j - 1 = 2 * l * N + (i - 1) := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm1_le2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have hnat : m + 1 ≤ 2 * m := by omega
    exact_mod_cast hnat
  have hdiff_j : (l : ℝ) * τ - symGradedNode τ γ N j = symGradedRho τ γ N * (m : ℝ) ^ γ := by
    rw [symGradedNode_eq_right_half τ γ hN (m := l) (p := 2 * l) rfl (by omega) (by omega),
      show (2 + 2 * l) * N - j = m by omega, symGradedRho_def,
      Real.div_rpow hm_pos.le hN_pos.le, Real.rpow_neg hN_pos.le]
    push_cast; ring
  have hdiff_j1 : (l : ℝ) * τ - symGradedNode τ γ N (j - 1) =
      symGradedRho τ γ N * ((m + 1 : ℕ) : ℝ) ^ γ := by
    rw [symGradedNode_eq_right_half τ γ hN (m := l) (p := 2 * l) rfl (by omega) (by omega),
      show (2 + 2 * l) * N - (j - 1) = m + 1 by omega, symGradedRho_def,
      Real.div_rpow (Nat.cast_nonneg _) hN_pos.le, Real.rpow_neg hN_pos.le]
    push_cast; ring
  have hstep_j : NumericalAnalysis.l1Step (symGradedNode τ γ N) j =
      symGradedRho τ γ N * (((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ) := by
    rw [hj_eq, l1Step_symGradedNode_right_half hN l (by omega) (by omega)]
  have hmul_pow : symGradedRho τ γ N ^ (1 / γ) *
      (symGradedRho τ γ N * (m : ℝ) ^ γ) ^ (1 - 1 / γ) =
      symGradedRho τ γ N * (m : ℝ) ^ (γ - 1) := by
    rw [Real.mul_rpow hrho.le (Real.rpow_nonneg hm_pos.le _), ← mul_assoc,
      ← Real.rpow_add hrho, show 1 / γ + (1 - 1 / γ) = 1 by ring, Real.rpow_one,
      ← Real.rpow_mul hm_pos.le,
      show γ * (1 - 1 / γ) = γ - 1 by field_simp [hγ0.ne']]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff_j, hdiff_j1]
    have hpow : ((m + 1 : ℕ) : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * (m : ℝ) ^ γ := by
      rw [← Real.mul_rpow zero_le_two hm_pos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hm1_le2m hγ0.le
    nlinarith
  · rw [hdiff_j, hstep_j, mul_assoc, hmul_pow]
    have hge := rpow_succ_sub_ge hγ hm1
    calc γ * (symGradedRho τ γ N * (m : ℝ) ^ (γ - 1))
        = symGradedRho τ γ N * (γ * (m : ℝ) ^ (γ - 1)) := by ring
      _ ≤ symGradedRho τ γ N * (((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_left hge hrho.le
  · rw [hdiff_j, hstep_j, mul_assoc (γ * _), hmul_pow]
    have hup := rpow_succ_sub_le hγ m
    have hpow : ((m + 1 : ℕ) : ℝ) ^ (γ - 1) ≤ (2 : ℝ) ^ (γ - 1) * (m : ℝ) ^ (γ - 1) := by
      rw [← Real.mul_rpow zero_le_two hm_pos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hm1_le2m (by linarith)
    calc symGradedRho τ γ N * (((m + 1 : ℕ) : ℝ) ^ γ - (m : ℝ) ^ γ)
        ≤ symGradedRho τ γ N * (γ * ((m + 1 : ℕ) : ℝ) ^ (γ - 1)) :=
          mul_le_mul_of_nonneg_left hup hrho.le
      _ ≤ symGradedRho τ γ N * (γ * ((2 : ℝ) ^ (γ - 1) * (m : ℝ) ^ (γ - 1))) := by gcongr
      _ = γ * (2 : ℝ) ^ (γ - 1) * (symGradedRho τ γ N * (m : ℝ) ^ (γ - 1)) := by ring

private lemma symGradedNode_midpoint {τ γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≠ 0) (l : ℕ) :
    symGradedNode τ γ N (2 * l * N + N) = ((l : ℝ) - 1) * τ + τ / 2 := by
  have h := symGradedNode_sub_block_eq τ hN hγ l hN le_rfl
  rw [symGradedNode_two_mul_mul τ hN hγ l, symGradedRho_def, Real.rpow_neg (Nat.cast_nonneg N),
    mul_assoc (τ / 2), inv_mul_cancel₀ (Real.rpow_pos_of_pos (by exact_mod_cast hN) γ).ne',
    mul_one] at h
  linarith

end StepGeometry

/-! ### 4. L1 Caputo Truncation Error Representation and Bounds -/

section L1TruncationError

/-- Pointwise L1 Caputo truncation error
`R_w^n = ∂_t^β w(t_n) - \bar∂_t^β w^n` at mesh node `n` on `symGradedNode τ γ N`, anchored
at `t_{2N} = 0`. -/
noncomputable def l1CaputoError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ γ β : ℝ) (N n : ℕ) (w : ℝ → E) : E :=
  MeasureTheory.caputoDeriv β 0 w (symGradedNode τ γ N n) -
    NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
      (fun k ↦ w (symGradedNode τ γ N k)) n

lemma l1CaputoError_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ γ β : ℝ) (N n : ℕ) (w : ℝ → E) :
    l1CaputoError τ γ β N n w =
      MeasureTheory.caputoDeriv β 0 w (symGradedNode τ γ N n) -
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
          (fun k ↦ w (symGradedNode τ γ N k)) n := rfl

private lemma sum_intervalIntegral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℕ → ℝ} {f : ℝ → E} {n₀ n : ℕ} (hn : n₀ ≤ n)
    (hf : ∀ k ∈ Finset.Icc (n₀ + 1) n, IntervalIntegrable f volume (t (k - 1)) (t k)) :
    IntervalIntegrable f volume (t n₀) (t n) ∧
      ∑ k ∈ Finset.Icc (n₀ + 1) n, ∫ s in t (k - 1)..t k, f s = ∫ s in t n₀..t n, f s := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hf_m : ∀ k ∈ Finset.Icc (n₀ + 1) m, IntervalIntegrable f volume (t (k - 1)) (t k) :=
      fun k hk ↦ hf k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ m)⟩)
    obtain ⟨hm_int, hm_eq⟩ := ih hf_m
    have hm1_int := hf (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simp only [Nat.add_sub_cancel] at hm1_int
    have hIcc : Finset.Icc (n₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (n₀ + 1) m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    refine ⟨hm_int.trans hm1_int, ?_⟩
    rw [hIcc, Finset.sum_insert (by simp), hm_eq, Nat.add_sub_cancel, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hm_int hm1_int

/-- Block-by-block interval error decomposition of `l1CaputoError` across the active time blocks
`p = 1, …, ℓ` for `2 * ℓ * N + 1 ≤ n ≤ 2 * (ℓ + 1) * N`. -/
lemma norm_l1CaputoError_le_sum_blocks {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {τ γ β C : ℝ} {K N ℓ n : ℕ} {σ : ℕ → ℝ} {w : ℝ → E}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ1 : β < 1) (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K) (hn1 : 2 * ℓ * N + 1 ≤ n) (hn2 : n ≤ 2 * (ℓ + 1) * N)
    (hσ : ∀ l ∈ Finset.Icc 1 K, 0 < σ l)
    (hw_c2 : ∀ l ∈ Finset.Icc 1 K,
      ContDiffOn ℝ 2 w (Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ)))
    (hw_d1 : ∀ l ∈ Finset.Icc 1 K, ∀ r ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ‖deriv w r‖ ≤ C * (1 + (r - ((l : ℝ) - 1) * τ) ^ (σ l - 1))) :
    ‖l1CaputoError τ γ β N n w‖ ≤
      (Real.Gamma (1 - β))⁻¹ *
        ∑ p ∈ Finset.Icc 1 ℓ, ∑ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
          ‖∫ s in symGradedNode τ γ N (j - 1)..symGradedNode τ γ N j,
            (symGradedNode τ γ N n - s) ^ (-β) •
              (deriv w s - (symGradedNode τ γ N j - symGradedNode τ γ N (j - 1))⁻¹ •
                (w (symGradedNode τ γ N j) - w (symGradedNode τ γ N (j - 1))))‖ := by
  let t := symGradedNode τ γ N
  have ht_mono := strictMono_symGradedNode hτ hγ hN
  have ht_mono_Ici := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have ht_0 : t (2 * N) = 0 := symGradedNode_two_mul τ hN hγ.ne'
  have h2N_lt_n : 2 * N < n := by nlinarith
  have h0_lt_tn : 0 < t n := by
    rw [← ht_0]; exact ht_mono h2N_lt_n
  have hint_k : ∀ k ∈ Finset.Icc (2 * N + 1) n,
      IntervalIntegrable (fun s : ℝ ↦ (t n - s) ^ (-β) • deriv w s) volume
        (t (k - 1)) (t k) := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    let p := (k - 1) / (2 * N)
    have h2N_pos : 0 < 2 * N := by omega
    have hp1 : 1 ≤ p := Nat.le_div_iff_mul_le h2N_pos |>.mpr (by omega)
    have hpn : k ≤ 2 * (p + 1) * N := by
      have hdiv := Nat.lt_div_mul_add h2N_pos (a := k - 1)
      have hcomm : (k - 1) / (2 * N) * (2 * N) = 2 * p * N := by dsimp [p]; ring
      have hmul : 2 * (p + 1) * N = 2 * p * N + 2 * N := by ring
      omega
    have hp_lo : 2 * p * N + 1 ≤ k := by
      have hmul := Nat.div_mul_le_self (k - 1) (2 * N)
      have hcomm : (k - 1) / (2 * N) * (2 * N) = 2 * p * N := by dsimp [p]; ring
      omega
    have hpK : p ≤ K := by
      by_contra hlt
      have hge : K + 1 ≤ p := by omega
      have hle_n : 2 * (ℓ + 1) * N < 2 * p * N + 1 := by
        have h1 : ℓ + 1 ≤ p := by omega
        nlinarith
      omega
    have hp_mem : p ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hp1, hpK⟩
    have ha_le_c : ((p : ℝ) - 1) * τ ≤ t (k - 1) := by
      rw [← symGradedNode_two_mul_mul τ hN hγ.ne' p]
      exact ht_mono.monotone (by omega)
    have hc_le_d : t (k - 1) ≤ t k := ht_mono.monotone (by omega)
    have hd_le_b : t k ≤ (p : ℝ) * τ := by
      rw [show (p : ℝ) * τ = (((p + 1 : ℕ) : ℝ) - 1) * τ by push_cast; ring,
        ← symGradedNode_two_mul_mul τ hN hγ.ne' (p + 1)]
      exact ht_mono.monotone hpn
    have hd_le_tn : t k ≤ t n := ht_mono.monotone hk_mem.2
    exact intervalIntegrable_rpow_smul_deriv_of_sing_bound hβ1 hC (hσ p hp_mem)
      ha_le_c hc_le_d hd_le_b hd_le_tn (hw_c2 p hp_mem) (hw_d1 p hp_mem)
  obtain ⟨_, hsum_der⟩ := sum_intervalIntegral_Icc (Nat.le_of_lt h2N_lt_n) hint_k
  rw [ht_0] at hsum_der
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hcap_eq : MeasureTheory.caputoDeriv β 0 w (t n) =
      (Real.Gamma (1 - β))⁻¹ •
        ∑ k ∈ Finset.Icc (2 * N + 1) n,
          ∫ s in t (k - 1)..t k, (t n - s) ^ (-β) • deriv w s := by
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
      show (1 - β) - 1 = -β by ring]
    have hsmul : ∫ s in Ioo 0 (t n), ((t n - s) ^ (-β) / Real.Gamma (1 - β)) • deriv w s =
        (Real.Gamma (1 - β))⁻¹ • ∫ s in Ioo 0 (t n), (t n - s) ^ (-β) • deriv w s := by
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [div_eq_mul_inv, mul_comm ((t n - s) ^ (-β)), mul_smul]
    rw [hsmul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h0_lt_tn.le, ← hsum_der]
  have hl1_eq : NumericalAnalysis.l1CaputoDiff t β (2 * N) (fun k ↦ w (t k)) n =
      (Real.Gamma (1 - β))⁻¹ •
        ∑ k ∈ Finset.Icc (2 * N + 1) n,
          ∫ s in t (k - 1)..t k,
            (t n - s) ^ (-β) • ((t k - t (k - 1))⁻¹ • (w (t k) - w (t (k - 1)))) := by
    rw [NumericalAnalysis.l1CaputoDiff_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_gt : 2 * N < k := (Finset.mem_Icc.mp hk).1
    have hstep_pos : 0 < t k - t (k - 1) := NumericalAnalysis.l1Step_pos ht_mono_Ici hk_gt
    rw [NumericalAnalysis.l1MeshWeight_eq_integral hβ1 ht_mono_Ici hk_gt n,
      intervalIntegral.integral_smul_const, smul_smul, smul_smul]
    congr 1
    dsimp only [t]
    field_simp [hG1.ne', hstep_pos.ne']
  have hsub_eq : l1CaputoError τ γ β N n w =
      (Real.Gamma (1 - β))⁻¹ •
        ∑ k ∈ Finset.Icc (2 * N + 1) n,
          ∫ s in t (k - 1)..t k,
            (t n - s) ^ (-β) •
              (deriv w s - (t k - t (k - 1))⁻¹ • (w (t k) - w (t (k - 1)))) := by
    rw [l1CaputoError_def, hcap_eq, hl1_eq, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_gt : 2 * N < k := (Finset.mem_Icc.mp hk).1
    have hconst_int : IntervalIntegrable
        (fun s : ℝ ↦ (t n - s) ^ (-β) • ((t k - t (k - 1))⁻¹ • (w (t k) - w (t (k - 1)))))
        volume (t (k - 1)) (t k) := by
      have hpow_int : IntervalIntegrable (fun s : ℝ ↦ (t n - s) ^ (-β))
          volume (t (k - 1)) (t k) := by
        simpa using (intervalIntegral.intervalIntegrable_rpow'
          (a := t n - t k) (b := t n - t (k - 1)) (r := -β) (by linarith)).comp_sub_left (t n)
          |>.symm
      exact ⟨hpow_int.1.smul_const _, hpow_int.2.smul_const _⟩
    rw [← intervalIntegral.integral_sub (hint_k k hk) hconst_int]
    refine intervalIntegral.integral_congr fun s _ ↦ (smul_sub _ _ _).symm
  have hpart :
      ∑ p ∈ Finset.Icc 1 ℓ, ∑ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
        ‖∫ s in t (j - 1)..t j, (t n - s) ^ (-β) •
          (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1))))‖ =
      ∑ k ∈ Finset.Icc (2 * N + 1) n,
        ‖∫ s in t (k - 1)..t k, (t n - s) ^ (-β) •
          (deriv w s - (t k - t (k - 1))⁻¹ • (w (t k) - w (t (k - 1))))‖ := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨p, ⟨hp1, _⟩, hk1, hk2⟩
        exact ⟨by nlinarith, hk2.trans (min_le_left _ _)⟩
      · rintro ⟨hk1, hk2⟩
        let p := (k - 1) / (2 * N)
        have h2N_pos : 0 < 2 * N := by omega
        have hp1 : 1 ≤ p := Nat.le_div_iff_mul_le h2N_pos |>.mpr (by omega)
        have hp_lo : 2 * p * N + 1 ≤ k := by
          have hmul := Nat.div_mul_le_self (k - 1) (2 * N)
          have hcomm : (k - 1) / (2 * N) * (2 * N) = 2 * p * N := by dsimp [p]; ring
          omega
        have hp_hi : k ≤ 2 * (p + 1) * N := by
          have hdiv := Nat.lt_div_mul_add h2N_pos (a := k - 1)
          have hcomm : (k - 1) / (2 * N) * (2 * N) = 2 * p * N := by dsimp [p]; ring
          have hmul : 2 * (p + 1) * N = 2 * p * N + 2 * N := by ring
          omega
        have hpℓ : p ≤ ℓ := by
          by_contra hlt
          have hle_n : 2 * (ℓ + 1) * N < 2 * p * N + 1 := by
            have : ℓ + 1 ≤ p := by omega
            nlinarith
          omega
        exact ⟨p, ⟨hp1, hpℓ⟩, hp_lo, le_min hk2 hp_hi⟩
    · intro p _ q _ hpq
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hkp hkq
      simp only [Finset.mem_Icc] at hkp hkq
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have : 2 * (p + 1) * N < 2 * q * N + 1 := by nlinarith
        omega
      · have : 2 * (q + 1) * N < 2 * p * N + 1 := by nlinarith
        omega
  rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG1.le), hpart]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hG1.le)

end L1TruncationError

end Papers.arxiv_2609_33406
