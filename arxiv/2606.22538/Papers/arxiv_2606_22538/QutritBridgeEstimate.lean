module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "The Quantum
   Hamming Bound in Arbitrary Local Dimension", arXiv:2606.22538,
   https://arxiv.org/abs/2606.22538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22538.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Order.IntermediateValue

/-!
# Qutrit Bridge Estimate (Theorem 3 of `arXiv:2606.22538`)

This module proves **Theorem 3 (`thm:qutrit-bridge`, `main.tex:166-169`)** of Yu-Xuan Zhang and
Jing-Ling Chen, *"The Quantum Hamming Bound in Arbitrary Local Dimension"* (`arXiv:2606.22538`):

For every integer triple $(t, n, s)$ in the qutrit bridge window
$\frac{72}{17} t < n < 1 + \frac{373}{84} t$ (`IsBridgeWindow t n`) with $1 \le s \le 2t$,
there exists a unique $z \ge 0$ solving the saddle equation
$t = s \frac{1 + 7z}{2 + 7z} + (n - 1 - s) \frac{8 z^2}{1 + 8 z^2}$ (`saddleRHS n s z = t`),
moreover $z \in [0, 1/5)$, and setting
$G(x) = (1 + (1 + 7z) x)^{s - 1} (1 + 8 z^2 x)^{n - 1 - s}$ (`bridgePoly n s z`), we have
$[x^{t - 1}] G(x) > 0$ and
$$\frac{[x^t] G(x)}{[x^{t - 1}] G(x)} \ge 1 - \frac{2 + 7z}{2s + 1}.$$

## Proof overview

1. **Saddle-point location**: strict monotonicity and continuity of `saddleRHS n s` on $[0, \infty)$
   together with `saddleRHS n s 0 = s / 2 ≤ t < saddleRHS n s (1 / 5)` give existence, uniqueness,
   and $z \in [0, 1/5)$ (with $z = 0 \iff s = 2t$).
2. **Noncentral hypergeometric & Stein-tangent reduction**: writing
   $w_k = \binom{s}{k}(1 + 7z)^k \binom{N}{t - k}(8z^2)^{t - k}$ ($N = n - 1 - s$), the target
   ratio inequality is equivalent to $\sum_{k=0}^t (k - \mu) w_k \le 0$ for
   $\mu = \frac{(1 + 7z)(2s + 1)}{2(2 + 7z)}$. The telescoping Stein identity
   $\sum_{k=0}^t (a(k) F(k + 1) - b(k) F(k)) w_k = 0$ with an affine tangent test function
   $F(x) = c_0 + c_1 x$ reduces the inequality to three polynomial positivity conditions
   ($-u(\mu) > 0$, $\Delta > 0$, $L(\min(s, t)) \ge 0$), each certified on $y = 5z \in (0, 1)$ via
   explicit all-positive Bernstein expansions in `(y, 1 - y)` for all $s < t$ and all
   $t \le s < 2t$ with $t \ge 4$.
3. **Small finite triples**: the 9 remaining triples with $t \in \{1, 2, 3\}$ and $t \le s < 2t$
   are closed directly by monotonicity of $[x^k] G(x)$ in $z$ on explicit rational enclosures
   $[z_L, z_U]$.

## Main results

* `Papers.arxiv_2606_22538.existsUnique_saddleRHS`
* `Papers.arxiv_2606_22538.qutrit_bridge_estimate` (Theorem 3, `thm:qutrit-bridge`)
-/

public section

namespace Papers.arxiv_2606_22538

open Finset Polynomial

/-! ### 1. Saddle Equation Monotonicity, Existence, Uniqueness, and Bounds -/

section SaddlePoint

/-- Strict monotonicity of `saddleRHS n s` on `[0, ∞)` whenever `1 ≤ s`. -/
theorem saddleRHS_strictMonoOn {n s : ℕ} (hs1 : 1 ≤ s) :
    StrictMonoOn (saddleRHS n s) (Set.Ici (0 : ℝ)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [Set.mem_Ici] at hz₁ hz₂
  simp only [saddleRHS_eq]
  have h1 : (1 + 7 * z₁) / (2 + 7 * z₁) < (1 + 7 * z₂) / (2 + 7 * z₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h2 : (8 * z₁ ^ 2) / (1 + 8 * z₁ ^ 2) ≤ (8 * z₂ ^ 2) / (1 + 8 * z₂ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_nn : (0 : ℝ) ≤ ((n - 1 - s : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Evaluation of `saddleRHS` at `z = 0`. -/
theorem saddleRHS_zero (n s : ℕ) : saddleRHS n s 0 = (s : ℝ) / 2 := by
  rw [saddleRHS_eq]; ring

/-- Strict lower bound `t < saddleRHS n s (1 / 5)` on the qutrit bridge window (`1 ≤ s ≤ 2 * t`). -/
theorem lt_saddleRHS_one_fifth {t n s : ℕ} (hwin : IsBridgeWindow t n) (hs1 : 1 ≤ s)
    (hs2t : s ≤ 2 * t) :
    (t : ℝ) < saddleRHS n s (1 / 5) := by
  rcases hwin with ⟨ht, hlo, _⟩
  have hn_ge : 4 * t + 1 ≤ n := by omega
  have hN_cast : ((n - 1 - s : ℕ) : ℝ) = (n : ℝ) - 1 - (s : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  simp only [saddleRHS_eq]
  rw [hN_cast]
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1
  have hlo_r : 72 * (t : ℝ) + 1 ≤ 17 * (n : ℝ) := by exact_mod_cast hlo
  have hval : (s : ℝ) * ((1 + 7 * (1 / 5 : ℝ)) / (2 + 7 * (1 / 5 : ℝ))) +
      ((n : ℝ) - 1 - (s : ℝ)) * ((8 * (1 / 5 : ℝ) ^ 2) / (1 + 8 * (1 / 5 : ℝ) ^ 2)) =
      (260 * (s : ℝ) + 136 * ((n : ℝ) - 1)) / 561 := by ring
  rw [hval]
  linarith

/-- Continuity of `saddleRHS n s` on `[0, ∞)`. -/
theorem continuousOn_saddleRHS (n s : ℕ) : ContinuousOn (saddleRHS n s) (Set.Ici (0 : ℝ)) := by
  have hfn : saddleRHS n s = fun z : ℝ ↦
      (s : ℝ) * ((1 + 7 * z) / (2 + 7 * z)) +
        ((n - 1 - s : ℕ) : ℝ) * ((8 * z ^ 2) / (1 + 8 * z ^ 2)) :=
    funext (saddleRHS_eq n s)
  rw [hfn]
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun z hz ↦ ?_)
    · fun_prop
    · fun_prop
    · rw [Set.mem_Ici] at hz; linarith
  · refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun z _ ↦ ?_)
    · fun_prop
    · fun_prop
    · positivity

/-- **Existence, uniqueness, and range `[0, 1/5)`** of the nonnegative saddle solution `z` to
`saddleRHS n s z = t` in the qutrit bridge window (`1 ≤ s ≤ 2 * t`). -/
theorem existsUnique_saddleRHS {t n s : ℕ} (hwin : IsBridgeWindow t n) (hs1 : 1 ≤ s)
    (hs2t : s ≤ 2 * t) :
    ∃! z : ℝ, 0 ≤ z ∧ saddleRHS n s z = (t : ℝ) := by
  have h0 : saddleRHS n s 0 ≤ (t : ℝ) := by
    rw [saddleRHS_zero]
    have : (s : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hs2t
    linarith
  have h5 : (t : ℝ) < saddleRHS n s (1 / 5) := lt_saddleRHS_one_fifth hwin hs1 hs2t
  have hcont : ContinuousOn (saddleRHS n s) (Set.Icc (0 : ℝ) (1 / 5)) :=
    (continuousOn_saddleRHS n s).mono fun z hz ↦ hz.1
  have hmem : (t : ℝ) ∈ Set.Icc (saddleRHS n s 0) (saddleRHS n s (1 / 5)) := ⟨h0, h5.le⟩
  obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 5) hcont hmem
  refine ⟨z, ⟨hz_icc.1, hz_eq⟩, ?_⟩
  intro z' ⟨hz'0, hz'eq⟩
  exact (saddleRHS_strictMonoOn hs1).injOn hz'0 hz_icc.1 (hz'eq.trans hz_eq.symm)

/-- Any nonnegative solution `z` of `saddleRHS n s z = t` on the bridge window satisfies
`z < 1 / 5`, and `0 < z` whenever `s < 2 * t`. -/
theorem saddleRHS_solution_bounds {t n s : ℕ} {z : ℝ} (hwin : IsBridgeWindow t n) (hs1 : 1 ≤ s)
    (hs2t : s ≤ 2 * t) (hz0 : 0 ≤ z) (hsad : saddleRHS n s z = (t : ℝ)) :
    z < 1 / 5 ∧ (s < 2 * t → 0 < z) := by
  have hmono := saddleRHS_strictMonoOn (n := n) hs1
  have h5 : (t : ℝ) < saddleRHS n s (1 / 5) := lt_saddleRHS_one_fifth hwin hs1 hs2t
  refine ⟨?_, fun hlt ↦ ?_⟩
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have := hmono (by norm_num : (0 : ℝ) ≤ 1 / 5) hz0 hgt
      linarith
  · by_contra hle
    have hz_eq : z = 0 := le_antisymm (not_lt.mp hle) hz0
    rw [hz_eq, saddleRHS_zero] at hsad
    have : (s : ℝ) < 2 * (t : ℝ) := by exact_mod_cast hlt
    linarith

end SaddlePoint

/-! ### 2. Coefficient Expansion and Noncentral Hypergeometric Stein Identity -/

section SteinReduction

private lemma coeff_one_add_C_mul_X_pow (a : ℝ) (m r : ℕ) :
    ((1 + Polynomial.C a * Polynomial.X) ^ m).coeff r = (m.choose r : ℝ) * a ^ r := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i,
      ((Polynomial.C a * Polynomial.X) ^ i * 1 ^ (m - i) * (m.choose i : ℝ[X])).coeff r =
      if i = r then (m.choose r : ℝ) * a ^ r else 0 := fun i ↦ by
    rw [one_pow, mul_one, mul_pow, ← map_pow, Polynomial.coeff_mul_natCast,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : i = r
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hrm : r ∈ Finset.range (m + 1)
  · simp [hrm]
  · have hlt : m < r := by rw [Finset.mem_range] at hrm; omega
    simp [hrm, Nat.choose_eq_zero_of_lt hlt]

/-- Explicit binomial expansion of `(bridgePoly n s z).coeff k`. -/
theorem bridgePoly_coeff (n s k : ℕ) (z : ℝ) :
    (bridgePoly n s z).coeff k =
      ∑ j ∈ Finset.range (k + 1),
        ((s - 1).choose j : ℝ) * (1 + 7 * z) ^ j *
          (((n - 1 - s).choose (k - j) : ℝ) * (8 * z ^ 2) ^ (k - j)) := by
  rw [bridgePoly_eq]
  have hsum := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    ((1 + Polynomial.C (1 + 7 * z) * Polynomial.X) ^ (s - 1)).coeff i *
      ((1 + Polynomial.C (8 * z ^ 2) * Polynomial.X) ^ (n - 1 - s)).coeff j) k
  rw [Polynomial.coeff_mul, hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow]

/-- Monotonicity of `(bridgePoly n s z).coeff k` in `z ≥ 0`. -/
theorem bridgePoly_coeff_mono {n s k : ℕ} {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hle : z₁ ≤ z₂) :
    (bridgePoly n s z₁).coeff k ≤ (bridgePoly n s z₂).coeff k := by
  rw [bridgePoly_coeff, bridgePoly_coeff]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : (1 + 7 * z₁) ^ j ≤ (1 + 7 * z₂) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
  have h2 : (8 * z₁ ^ 2) ^ (k - j) ≤ (8 * z₂ ^ 2) ^ (k - j) :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) (k - j)
  have hA : ((s - 1).choose j : ℝ) * (1 + 7 * z₁) ^ j ≤
      ((s - 1).choose j : ℝ) * (1 + 7 * z₂) ^ j :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hB : ((n - 1 - s).choose (k - j) : ℝ) * (8 * z₁ ^ 2) ^ (k - j) ≤
      ((n - 1 - s).choose (k - j) : ℝ) * (8 * z₂ ^ 2) ^ (k - j) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  exact mul_le_mul hA hB (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))

/-- Positivity of `(bridgePoly n s z).coeff (t - 1)` for `1 ≤ t`, `1 ≤ s`, `s + t ≤ n`, `z ≥ 0`
(strictly positive whenever `z > 0` or `t - 1 ≤ s - 1`). -/
theorem bridgePoly_coeff_pos {n s t : ℕ} {z : ℝ} (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hN : t ≤ n - 1 - s)
    (hz0 : 0 ≤ z) (hcase : 0 < z ∨ t ≤ s) :
    0 < (bridgePoly n s z).coeff (t - 1) := by
  rw [bridgePoly_coeff]
  have hnn : ∀ j ∈ Finset.range (t - 1 + 1),
      0 ≤ ((s - 1).choose j : ℝ) * (1 + 7 * z) ^ j *
        (((n - 1 - s).choose (t - 1 - j) : ℝ) * (8 * z ^ 2) ^ (t - 1 - j)) := fun j _ ↦ by
    have h1 : 0 ≤ (1 + 7 * z) ^ j := pow_nonneg (by linarith) j
    positivity
  rcases hcase with hzpos | hts
  · have h0 : 0 < ((s - 1).choose 0 : ℝ) * (1 + 7 * z) ^ 0 *
        (((n - 1 - s).choose (t - 1 - 0) : ℝ) * (8 * z ^ 2) ^ (t - 1 - 0)) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
      have hch : (0 : ℝ) < ((n - 1 - s).choose (t - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      positivity
    exact lt_of_lt_of_le h0 (Finset.single_le_sum
      (f := fun j ↦ ((s - 1).choose j : ℝ) * (1 + 7 * z) ^ j *
        (((n - 1 - s).choose (t - 1 - j) : ℝ) * (8 * z ^ 2) ^ (t - 1 - j)))
      hnn (Finset.mem_range.mpr (Nat.succ_pos _)))
  · have ht1 : 0 < ((s - 1).choose (t - 1) : ℝ) * (1 + 7 * z) ^ (t - 1) *
        (((n - 1 - s).choose (t - 1 - (t - 1)) : ℝ) * (8 * z ^ 2) ^ (t - 1 - (t - 1))) := by
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      have hch : (0 : ℝ) < ((s - 1).choose (t - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h1 : 0 < (1 + 7 * z) ^ (t - 1) := pow_pos (by linarith) _
      positivity
    exact lt_of_lt_of_le ht1 (Finset.single_le_sum
      (f := fun j ↦ ((s - 1).choose j : ℝ) * (1 + 7 * z) ^ j *
        (((n - 1 - s).choose (t - 1 - j) : ℝ) * (8 * z ^ 2) ^ (t - 1 - j)))
      hnn (Finset.mem_range.mpr (Nat.lt_succ_self _)))

private noncomputable def hypWeight (n s t : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  (s.choose k : ℝ) * (1 + 7 * z) ^ k * (((n - 1 - s).choose (t - k) : ℝ) * (8 * z ^ 2) ^ (t - k))

private lemma sum_hypWeight_eq (n s t : ℕ) (ht : 1 ≤ t) (hs1 : 1 ≤ s) (z : ℝ) :
    ∑ k ∈ Finset.range (t + 1), hypWeight n s t z k =
      (bridgePoly n s z).coeff t + (1 + 7 * z) * (bridgePoly n s z).coeff (t - 1) := by
  -- Both sides equal `[x^t] ((1 + (1 + 7z) x) * bridgePoly n s z)`
  let H : ℝ[X] := (1 + Polynomial.C (1 + 7 * z) * Polynomial.X) * bridgePoly n s z
  have hH_eq : H = (1 + Polynomial.C (1 + 7 * z) * Polynomial.X) ^ s *
      (1 + Polynomial.C (8 * z ^ 2) * Polynomial.X) ^ (n - 1 - s) := by
    dsimp only [H]; rw [bridgePoly_eq]
    rw [← mul_assoc]
    congr 1
    conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
  have h1 : H.coeff t =
      (bridgePoly n s z).coeff t + (1 + 7 * z) * (bridgePoly n s z).coeff (t - 1) := by
    dsimp only [H]
    rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul]
    congr 2
    conv_lhs => rw [show t = (t - 1) + 1 by omega, coeff_X_mul]
  have h2 : H.coeff t = ∑ k ∈ Finset.range (t + 1), hypWeight n s t z k := by
    have hsum := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      ((1 + Polynomial.C (1 + 7 * z) * Polynomial.X) ^ s).coeff i *
        ((1 + Polynomial.C (8 * z ^ 2) * Polynomial.X) ^ (n - 1 - s)).coeff j) t
    rw [hH_eq, Polynomial.coeff_mul, hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow]; rfl
  rw [← h2, h1]

private lemma sum_k_mul_hypWeight_eq (n s t : ℕ) (ht : 1 ≤ t) (hs1 : 1 ≤ s) (z : ℝ) :
    ∑ k ∈ Finset.range (t + 1), (k : ℝ) * hypWeight n s t z k =
      (s : ℝ) * (1 + 7 * z) * (bridgePoly n s z).coeff (t - 1) := by
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero, bridgePoly_coeff, Finset.mul_sum]
  have ht_eq : t = (t - 1) + 1 := by omega
  conv_lhs => rw [ht_eq]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  unfold hypWeight
  have hch_nat : s.choose (j + 1) * (j + 1) = (s - 1).choose j * s := by
    by_cases hjs : j ≤ s - 1
    · have h1 := Nat.choose_mul_factorial_mul_factorial hjs
      have h2 := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ s by omega)
      rw [show s - (j + 1) = s - 1 - j by omega] at h2
      have hpos : 0 < j.factorial * (s - 1 - j).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc s.choose (j + 1) * (j + 1) * (j.factorial * (s - 1 - j).factorial)
          = s.choose (j + 1) * ((j + 1) * j.factorial) * (s - 1 - j).factorial := by ring
        _ = s.choose (j + 1) * (j + 1).factorial * (s - 1 - j).factorial := by
            rw [Nat.factorial_succ]
        _ = s.factorial := h2
        _ = s * (s - 1).factorial := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, Nat.factorial_succ]
            rw [show s - 1 + 1 = s by omega]
        _ = s * ((s - 1).choose j * j.factorial * (s - 1 - j).factorial) := by rw [h1]
        _ = (s - 1).choose j * s * (j.factorial * (s - 1 - j).factorial) := by ring
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; ring
  have hch : (s.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      ((s - 1).choose j : ℝ) * (s : ℝ) := by exact_mod_cast hch_nat
  have hsub : t - 1 + 1 - (j + 1) = (t - 1) - j := by omega
  rw [hsub, pow_succ]
  calc ((j + 1 : ℕ) : ℝ) *
        ((s.choose (j + 1) : ℝ) * ((1 + 7 * z) ^ j * (1 + 7 * z)) *
          (((n - 1 - s).choose (t - 1 - j) : ℝ) * (8 * z ^ 2) ^ (t - 1 - j)))
      = ((s.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (1 + 7 * z) ^ j * (1 + 7 * z) *
          (((n - 1 - s).choose (t - 1 - j) : ℝ) * (8 * z ^ 2) ^ (t - 1 - j)) := by ring
    _ = (((s - 1).choose j : ℝ) * (s : ℝ)) * (1 + 7 * z) ^ j * (1 + 7 * z) *
          (((n - 1 - s).choose (t - 1 - j) : ℝ) * (8 * z ^ 2) ^ (t - 1 - j)) := by rw [hch]
    _ = (s : ℝ) * (1 + 7 * z) *
          (((s - 1).choose j : ℝ) * (1 + 7 * z) ^ j *
            (((n - 1 - s).choose (t - 1 - j) : ℝ) * (8 * z ^ 2) ^ (t - 1 - j))) := by ring

private lemma stein_identity (n s t : ℕ) (hN : t ≤ n - 1 - s) (z : ℝ) (F : ℝ → ℝ) :
    ∑ k ∈ Finset.range (t + 1),
      ((1 + 7 * z) * ((s : ℝ) - (k : ℝ)) * ((t : ℝ) - (k : ℝ)) * F ((k : ℝ) + 1) -
        (8 * z ^ 2) * (k : ℝ) * (((n - 1 - s : ℕ) : ℝ) - (t : ℝ) + (k : ℝ)) * F (k : ℝ)) *
        hypWeight n s t z k = 0 := by
  set N := n - 1 - s
  have hstep : ∀ k < t,
      ((1 + 7 * z) * ((s : ℝ) - (k : ℝ)) * ((t : ℝ) - (k : ℝ))) * hypWeight n s t z k =
      ((8 * z ^ 2) * ((k + 1 : ℕ) : ℝ) * ((N : ℝ) - (t : ℝ) + ((k + 1 : ℕ) : ℝ))) *
        hypWeight n s t z (k + 1) := by
    intro k hkt
    unfold hypWeight
    by_cases hks : k < s
    · have hch1 : (s.choose k : ℝ) * ((s : ℝ) - (k : ℝ)) =
          (s.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        have h := Nat.choose_succ_right_eq s k
        have hc : (s.choose (k + 1) * (k + 1) : ℕ) = s.choose k * (s - k) := h
        have hR : (s.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
            (s.choose k : ℝ) * ((s - k : ℕ) : ℝ) := by exact_mod_cast hc
        rw [Nat.cast_sub (by omega : k ≤ s)] at hR; linarith
      have hch2 : (N.choose (t - k) : ℝ) * ((t : ℝ) - (k : ℝ)) =
          (N.choose (t - (k + 1)) : ℝ) * ((N : ℝ) - (t : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
        have h := Nat.choose_succ_right_eq N (t - (k + 1))
        have h1 : t - (k + 1) + 1 = t - k := by omega
        have h2 : N - (t - (k + 1)) = N - t + (k + 1) := by omega
        rw [h1, h2] at h
        have hR : (N.choose (t - k) : ℝ) * ((t - k : ℕ) : ℝ) =
            (N.choose (t - (k + 1)) : ℝ) * ((N - t + (k + 1) : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_sub (by omega : k ≤ t), Nat.cast_add, Nat.cast_sub hN] at hR
        linarith
      have hpow1 : (1 + 7 * z) * (1 + 7 * z) ^ k = (1 + 7 * z) ^ (k + 1) := by rw [pow_succ']
      have hpow2 : (8 * z ^ 2) ^ (t - k) = (8 * z ^ 2) * (8 * z ^ 2) ^ (t - (k + 1)) := by
        conv_lhs => rw [show t - k = (t - (k + 1)) + 1 by omega, pow_succ']
      calc (1 + 7 * z) * ((s : ℝ) - (k : ℝ)) * ((t : ℝ) - (k : ℝ)) *
            ((s.choose k : ℝ) * (1 + 7 * z) ^ k *
              ((N.choose (t - k) : ℝ) * (8 * z ^ 2) ^ (t - k)))
          = ((s.choose k : ℝ) * ((s : ℝ) - (k : ℝ))) * ((1 + 7 * z) * (1 + 7 * z) ^ k) *
              (((N.choose (t - k) : ℝ) * ((t : ℝ) - (k : ℝ))) * (8 * z ^ 2) ^ (t - k)) := by ring
        _ = ((s.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (1 + 7 * z) ^ (k + 1) *
              (((N.choose (t - (k + 1)) : ℝ) * ((N : ℝ) - (t : ℝ) + ((k + 1 : ℕ) : ℝ))) *
                ((8 * z ^ 2) * (8 * z ^ 2) ^ (t - (k + 1)))) := by rw [hch1, hch2, hpow1, hpow2]
        _ = 8 * z ^ 2 * ((k + 1 : ℕ) : ℝ) * ((N : ℝ) - (t : ℝ) + ((k + 1 : ℕ) : ℝ)) *
              ((s.choose (k + 1) : ℝ) * (1 + 7 * z) ^ (k + 1) *
                ((N.choose (t - (k + 1)) : ℝ) * (8 * z ^ 2) ^ (t - (k + 1)))) := by ring
    · rcases eq_or_lt_of_le (not_lt.mp hks) with hks_eq | hsk
      · subst hks_eq
        rw [sub_self, mul_zero, zero_mul, zero_mul, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)]
        simp
      · rw [Nat.choose_eq_zero_of_lt hsk, Nat.choose_eq_zero_of_lt (by omega : s < k + 1)]
        simp
  -- Telescope!
  have hsplit : ∑ k ∈ Finset.range (t + 1),
      ((1 + 7 * z) * ((s : ℝ) - (k : ℝ)) * ((t : ℝ) - (k : ℝ)) * F ((k : ℝ) + 1) -
        (8 * z ^ 2) * (k : ℝ) * ((N : ℝ) - (t : ℝ) + (k : ℝ)) * F (k : ℝ)) *
        hypWeight n s t z k =
      (∑ k ∈ Finset.range (t + 1),
        (1 + 7 * z) * ((s : ℝ) - (k : ℝ)) * ((t : ℝ) - (k : ℝ)) * F ((k : ℝ) + 1) *
          hypWeight n s t z k) -
      (∑ k ∈ Finset.range (t + 1),
        (8 * z ^ 2) * (k : ℝ) * ((N : ℝ) - (t : ℝ) + (k : ℝ)) * F (k : ℝ) *
          hypWeight n s t z k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [sub_self, mul_zero, zero_mul, add_zero, Nat.cast_zero]
  have heq : ∑ k ∈ Finset.range t,
      (1 + 7 * z) * ((s : ℝ) - (k : ℝ)) * ((t : ℝ) - (k : ℝ)) * F ((k : ℝ) + 1) *
        hypWeight n s t z k =
      ∑ k ∈ Finset.range t,
        (8 * z ^ 2) * ((k + 1 : ℕ) : ℝ) * ((N : ℝ) - (t : ℝ) + ((k + 1 : ℕ) : ℝ)) *
          F ((k + 1 : ℕ) : ℝ) * hypWeight n s t z (k + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hs := hstep k hk
    rw [Nat.cast_add, Nat.cast_one]
    calc (1 + 7 * z) * ((s : ℝ) - (k : ℝ)) * ((t : ℝ) - (k : ℝ)) * F ((k : ℝ) + 1) *
            hypWeight n s t z k
        = F ((k : ℝ) + 1) *
            (((1 + 7 * z) * ((s : ℝ) - (k : ℝ)) * ((t : ℝ) - (k : ℝ))) * hypWeight n s t z k) := by
          ring
      _ = F ((k : ℝ) + 1) *
            (((8 * z ^ 2) * ((k + 1 : ℕ) : ℝ) * ((N : ℝ) - (t : ℝ) + ((k + 1 : ℕ) : ℝ))) *
              hypWeight n s t z (k + 1)) := by rw [hs]
      _ = (8 * z ^ 2) * ((k : ℝ) + 1) * ((N : ℝ) - (t : ℝ) + ((k : ℝ) + 1)) *
            F ((k : ℝ) + 1) * hypWeight n s t z (k + 1) := by push_cast; ring
  rw [heq, sub_self]

private def steinU (y s t : ℝ) : ℝ :=
  let p5 := 5 + 7 * y
  let p10 := 10 + 7 * y
  let D0 := 8 * y ^ 2 * p10
  let C_Nt := 25 * t * p10 - (25 + 8 * y ^ 2) * s * p5
  let M_num := p5 * (2 * s + 1)
  let M_den := 2 * p10
  5 * p5 * p10 * (M_den * s - M_num) * (M_den * t - M_num) -
    M_num * (M_den * C_Nt + D0 * M_num)

private def steinDelta (y s t : ℝ) : ℝ :=
  let p5 := 5 + 7 * y
  let p10 := 10 + 7 * y
  let D0 := 8 * y ^ 2 * p10
  let C_Nt := 25 * t * p10 - (25 + 8 * y ^ 2) * s * p5
  let M_num := p5 * (2 * s + 1)
  let M_den := 2 * p10
  let A := 5 * p5 * p10 * (M_den * s - M_num) * (M_den * t - M_num)
  let B := M_num * (M_den * C_Nt + D0 * M_num)
  let Ap := 5 * p5 * p10 * (2 * M_num - M_den * (s + t))
  let Bp := M_den * C_Nt + 2 * D0 * M_num
  (A - B) ^ 2 + M_den * (A * Bp - B * Ap)

private def steinL (y s t x : ℝ) : ℝ :=
  let p5 := 5 + 7 * y
  let p10 := 10 + 7 * y
  let D0 := 8 * y ^ 2 * p10
  let C_Nt := 25 * t * p10 - (25 + 8 * y ^ 2) * s * p5
  let M_num := p5 * (2 * s + 1)
  let M_den := 2 * p10
  let A := 5 * p5 * p10 * (M_den * s - M_num) * (M_den * t - M_num)
  let B := M_num * (M_den * C_Nt + D0 * M_num)
  let U := A - B
  let a2 := 5 * p5 * p10
  let u2 := a2 - D0
  let u1 := -(a2 * (s + t) + C_Nt)
  U * u2 * (M_den * x + M_num) + M_den * (U * (u1 + a2) - A * u2)

private lemma stein_pointwise (a2 D0 C_Nt M_num M_den s t x A B U Ap Bp Delta u2 u1 : ℝ)
    (hMden : M_den ≠ 0) (hDelta : Delta ≠ 0)
    (hA : A = a2 * (M_den * s - M_num) * (M_den * t - M_num))
    (hB : B = M_num * (M_den * C_Nt + D0 * M_num))
    (hU : U = A - B)
    (hAp : Ap = a2 * (2 * M_num - M_den * (s + t)))
    (hBp : Bp = M_den * C_Nt + 2 * D0 * M_num)
    (hDelta_eq : Delta = U ^ 2 + M_den * (A * Bp - B * Ap))
    (hu2 : u2 = a2 - D0)
    (hu1 : u1 = -(a2 * (s + t) + C_Nt)) :
    M_den * (a2 * (s - x) * (t - x) * (-(M_den * A + M_num * U) + M_den * U * (x + 1)) -
        x * (C_Nt + D0 * x) * (-(M_den * A + M_num * U) + M_den * U * x)) / Delta -
      (x - M_num / M_den) =
    M_den * (x - M_num / M_den) ^ 2 *
      (U * u2 * (M_den * x + M_num) + M_den * (U * (u1 + a2) - A * u2)) / Delta := by
  field_simp [hDelta, hMden]
  subst hDelta_eq hU hA hB hAp hBp hu2 hu1
  ring

private lemma bridge_of_stein_aux {t n s : ℕ} {z : ℝ}
    (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hN : t ≤ n - 1 - s)
    (hz0 : 0 < z) (hz5 : z < 1 / 5)
    (y p5 p10 D0 C_Nt M_num M_den a2 u2 u1 A B U Ap Bp Delta : ℝ)
    (hy : y = 5 * z) (hp5_eq : p5 = 5 + 7 * y) (hp10_eq : p10 = 10 + 7 * y)
    (hD0_eq : D0 = 8 * y ^ 2 * p10)
    (hCNt_eq : C_Nt = D0 * (((n - 1 - s : ℕ) : ℝ) - (t : ℝ)))
    (hMnum_eq : M_num = p5 * (2 * (s : ℝ) + 1)) (hMden_eq : M_den = 2 * p10)
    (ha2_eq : a2 = 5 * p5 * p10) (hu2_eq : u2 = a2 - D0)
    (hu1_eq : u1 = -(a2 * ((s : ℝ) + (t : ℝ)) + C_Nt))
    (hA_eq : A = a2 * (M_den * (s : ℝ) - M_num) * (M_den * (t : ℝ) - M_num))
    (hB_eq : B = M_num * (M_den * C_Nt + D0 * M_num))
    (hU_eq : U = A - B)
    (hAp_eq : Ap = a2 * (2 * M_num - M_den * ((s : ℝ) + (t : ℝ))))
    (hBp_eq : Bp = M_den * C_Nt + 2 * D0 * M_num)
    (hDelta_eq : Delta = U ^ 2 + M_den * (A * Bp - B * Ap))
    (hU_neg : U < 0) (hDelta_pos : 0 < Delta)
    (hLM' : 0 ≤ U * u2 * (M_den * ((min s t : ℕ) : ℝ) + M_num) +
      M_den * (U * (u1 + a2) - A * u2)) :
    1 - (2 + 7 * z) / (2 * (s : ℝ) + 1) ≤
      (bridgePoly n s z).coeff t / (bridgePoly n s z).coeff (t - 1) := by
  have hy0 : 0 < y := by linarith only [hz0, hy]
  have hy1 : y < 1 := by linarith only [hz5, hy]
  have hp5 : 0 < p5 := by linarith only [hy0, hp5_eq]
  have hp10 : 0 < p10 := by linarith only [hy0, hp10_eq]
  have hMden_pos : 0 < M_den := by linarith only [hp10, hMden_eq]
  have hu2_pos : 0 < u2 := by
    have h1 : u2 = p10 * (25 + 35 * y - 8 * y ^ 2) := by
      rw [hu2_eq, ha2_eq, hD0_eq, hp5_eq]; ring
    have h2 : 0 < 25 + 35 * y - 8 * y ^ 2 := by nlinarith only [hy0, hy1]
    rw [h1]; exact mul_pos hp10 h2
  let μ : ℝ := M_num / M_den
  let F : ℝ → ℝ := fun x ↦
    (25 * p10 * M_den * (-(M_den * A + M_num * U) + M_den * U * x)) / Delta
  have hstein := stein_identity n s t hN z F
  have h17 : (1 + 7 * z) * (25 * p10) = a2 := by rw [ha2_eq, hp5_eq, hy]; ring
  have h8z : (8 * z ^ 2) * (25 * p10) = D0 := by rw [hD0_eq, hy]; ring
  have h8zN : (8 * z ^ 2) * (25 * p10) * (((n - 1 - s : ℕ) : ℝ) - (t : ℝ)) = C_Nt := by
    rw [h8z, hCNt_eq]
  have hpoint : ∀ x : ℝ,
      ((1 + 7 * z) * ((s : ℝ) - x) * ((t : ℝ) - x) * F (x + 1) -
        (8 * z ^ 2) * x * (((n - 1 - s : ℕ) : ℝ) - (t : ℝ) + x) * F x) - (x - μ) =
      M_den * (x - μ) ^ 2 *
        (U * u2 * (M_den * x + M_num) + M_den * (U * (u1 + a2) - A * u2)) / Delta := by
    intro x
    dsimp only [F, μ]
    have hlhs : (1 + 7 * z) * ((s : ℝ) - x) * ((t : ℝ) - x) *
          (25 * p10 * M_den * (-(M_den * A + M_num * U) + M_den * U * (x + 1)) / Delta) -
        8 * z ^ 2 * x * (((n - 1 - s : ℕ) : ℝ) - (t : ℝ) + x) *
          (25 * p10 * M_den * (-(M_den * A + M_num * U) + M_den * U * x) / Delta) =
        M_den * (a2 * ((s : ℝ) - x) * ((t : ℝ) - x) *
            (-(M_den * A + M_num * U) + M_den * U * (x + 1)) -
          x * (C_Nt + D0 * x) * (-(M_den * A + M_num * U) + M_den * U * x)) / Delta := by
      rw [← h17, ← h8zN, ← h8z]; ring
    rw [hlhs]
    exact stein_pointwise a2 D0 C_Nt M_num M_den (s : ℝ) (t : ℝ) x A B U Ap Bp Delta u2 u1
      hMden_pos.ne' hDelta_pos.ne' hA_eq hB_eq hU_eq hAp_eq hBp_eq hDelta_eq hu2_eq hu1_eq
  have hterm_le : ∀ k ∈ Finset.range (t + 1),
      ((k : ℝ) - μ) * hypWeight n s t z k ≤
      ((1 + 7 * z) * ((s : ℝ) - (k : ℝ)) * ((t : ℝ) - (k : ℝ)) * F ((k : ℝ) + 1) -
        (8 * z ^ 2) * (k : ℝ) * (((n - 1 - s : ℕ) : ℝ) - (t : ℝ) + (k : ℝ)) * F (k : ℝ)) *
        hypWeight n s t z k := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hks : k ≤ s
    · have hkM : (k : ℝ) ≤ ((min s t : ℕ) : ℝ) := Nat.cast_le.mpr (le_min hks (by omega))
      have hLk : 0 ≤ U * u2 * (M_den * (k : ℝ) + M_num) +
          M_den * (U * (u1 + a2) - A * u2) := by
        have hslope : U * u2 < 0 := mul_neg_of_neg_of_pos hU_neg hu2_pos
        have hmon : M_den * (k : ℝ) ≤ M_den * ((min s t : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hkM hMden_pos.le
        nlinarith only [hLM', hslope, hmon]
      have hdiff_nn : 0 ≤
          ((1 + 7 * z) * ((s : ℝ) - (k : ℝ)) * ((t : ℝ) - (k : ℝ)) * F ((k : ℝ) + 1) -
            (8 * z ^ 2) * (k : ℝ) * (((n - 1 - s : ℕ) : ℝ) - (t : ℝ) + (k : ℝ)) * F (k : ℝ)) -
          ((k : ℝ) - μ) := by
        rw [hpoint (k : ℝ)]
        exact div_nonneg (mul_nonneg (mul_nonneg hMden_pos.le (sq_nonneg _)) hLk) hDelta_pos.le
      have hw_nn : 0 ≤ hypWeight n s t z k := by unfold hypWeight; positivity
      exact le_of_sub_nonneg (by rw [← sub_mul]; exact mul_nonneg hdiff_nn hw_nn)
    · have hw0 : hypWeight n s t z k = 0 := by
        unfold hypWeight; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [hw0, mul_zero, mul_zero]
  have hsum_le : ∑ k ∈ Finset.range (t + 1), ((k : ℝ) - μ) * hypWeight n s t z k ≤ 0 := by
    rw [← hstein]; exact Finset.sum_le_sum hterm_le
  have hexp : ∑ k ∈ Finset.range (t + 1), ((k : ℝ) - μ) * hypWeight n s t z k =
      (∑ k ∈ Finset.range (t + 1), (k : ℝ) * hypWeight n s t z k) -
      μ * (∑ k ∈ Finset.range (t + 1), hypWeight n s t z k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, sum_k_mul_hypWeight_eq n s t ht hs1 z, sum_hypWeight_eq n s t ht hs1 z] at hsum_le
  have hGpos : 0 < (bridgePoly n s z).coeff (t - 1) :=
    bridgePoly_coeff_pos ht hs1 hN hz0.le (Or.inl hz0)
  have h17_pos : 0 < 1 + 7 * z := by linarith only [hz0]
  have h27_pos : 0 < 2 + 7 * z := by linarith only [hz0]
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) + 1 := by positivity
  have hμ_eq : μ = (1 + 7 * z) * (2 * (s : ℝ) + 1) / (2 * (2 + 7 * z)) := by
    dsimp only [μ]; rw [hMnum_eq, hMden_eq, hp5_eq, hp10_eq, hy]
    field_simp [h27_pos.ne']; ring
  rw [hμ_eq] at hsum_le
  rw [le_div_iff₀ hGpos]
  have hclear := mul_le_mul_of_nonneg_left (sub_nonpos.mp hsum_le)
    (show (0 : ℝ) ≤ 2 * (2 + 7 * z) by linarith only [hz0])
  have halg : (2 * (2 + 7 * z)) *
      ((s : ℝ) * (1 + 7 * z) * (bridgePoly n s z).coeff (t - 1)) =
      (1 + 7 * z) * (2 * (s : ℝ) + 1) * ((bridgePoly n s z).coeff (t - 1) *
        (1 + 7 * z + (1 - (2 + 7 * z) / (2 * (s : ℝ) + 1)))) := by
    field_simp [h2s1_pos.ne']; ring
  have halg2 : (2 * (2 + 7 * z)) *
      ((1 + 7 * z) * (2 * (s : ℝ) + 1) / (2 * (2 + 7 * z)) *
        ((bridgePoly n s z).coeff t + (1 + 7 * z) * (bridgePoly n s z).coeff (t - 1))) =
      (1 + 7 * z) * (2 * (s : ℝ) + 1) *
        ((bridgePoly n s z).coeff t + (1 + 7 * z) * (bridgePoly n s z).coeff (t - 1)) := by
    field_simp [h27_pos.ne']
  have hfac_pos : 0 < (1 + 7 * z) * (2 * (s : ℝ) + 1) := mul_pos h17_pos h2s1_pos
  nlinarith only [hclear, halg, halg2, hfac_pos]

/-- Master Stein-tangent reduction: if at `(t, n, s, z)` (with `0 < y = 5 z < 1` solving
`saddleRHS n s z = t`), the scaled polynomial invariants satisfy `-steinU > 0`, `steinDelta > 0`,
and `steinL ≥ 0` at `M = min s t`, then Theorem 3 holds. -/
private lemma bridge_of_stein_signs {t n s : ℕ} {z : ℝ}
    (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hN : t ≤ n - 1 - s)
    (hz0 : 0 < z) (hz5 : z < 1 / 5) (hsad : saddleRHS n s z = (t : ℝ))
    (hnegU : 0 < -steinU (5 * z) (s : ℝ) (t : ℝ))
    (hDelta : 0 < steinDelta (5 * z) (s : ℝ) (t : ℝ))
    (hLM : 0 ≤ steinL (5 * z) (s : ℝ) (t : ℝ) ((min s t : ℕ) : ℝ)) :
    1 - (2 + 7 * z) / (2 * (s : ℝ) + 1) ≤
      (bridgePoly n s z).coeff t / (bridgePoly n s z).coeff (t - 1) := by
  have hCNt_eq : 25 * (t : ℝ) * (10 + 7 * (5 * z)) -
      (25 + 8 * (5 * z) ^ 2) * (s : ℝ) * (5 + 7 * (5 * z)) =
      8 * (5 * z) ^ 2 * (10 + 7 * (5 * z)) * (((n - 1 - s : ℕ) : ℝ) - (t : ℝ)) := by
    rw [saddleRHS_eq] at hsad
    have hp10 : 0 < 10 + 7 * (5 * z) := by linarith only [hz0]
    have h1 : (s : ℝ) * ((1 + 7 * z) / (2 + 7 * z)) +
        ((n - 1 - s : ℕ) : ℝ) * (8 * z ^ 2 / (1 + 8 * z ^ 2)) =
        ((s : ℝ) * (5 + 7 * (5 * z)) * (25 + 8 * (5 * z) ^ 2) +
          ((n - 1 - s : ℕ) : ℝ) * (8 * (5 * z) ^ 2) * (10 + 7 * (5 * z))) /
          ((10 + 7 * (5 * z)) * (25 + 8 * (5 * z) ^ 2)) := by
      have h27 : 2 + 7 * z ≠ 0 := by linarith only [hz0]
      have h18 : 1 + 8 * z ^ 2 ≠ 0 := by positivity
      have h25 : 25 + 8 * (5 * z) ^ 2 ≠ 0 := by positivity
      field_simp [h27, h18, hp10.ne', h25]; ring
    rw [h1] at hsad
    have hden_p : (10 + 7 * (5 * z)) * (25 + 8 * (5 * z) ^ 2) ≠ 0 := by positivity
    have heq := ((div_eq_iff hden_p).mp hsad).symm
    linarith only [heq]
  have hU_neg : steinU (5 * z) (s : ℝ) (t : ℝ) < 0 := by linarith only [hnegU]
  exact bridge_of_stein_aux ht hs1 hN hz0 hz5
    (5 * z) (5 + 7 * (5 * z)) (10 + 7 * (5 * z)) (8 * (5 * z) ^ 2 * (10 + 7 * (5 * z)))
    (25 * (t : ℝ) * (10 + 7 * (5 * z)) - (25 + 8 * (5 * z) ^ 2) * (s : ℝ) * (5 + 7 * (5 * z)))
    ((5 + 7 * (5 * z)) * (2 * (s : ℝ) + 1)) (2 * (10 + 7 * (5 * z)))
    (5 * (5 + 7 * (5 * z)) * (10 + 7 * (5 * z)))
    (5 * (5 + 7 * (5 * z)) * (10 + 7 * (5 * z)) - 8 * (5 * z) ^ 2 * (10 + 7 * (5 * z)))
    (-(5 * (5 + 7 * (5 * z)) * (10 + 7 * (5 * z)) * ((s : ℝ) + (t : ℝ)) +
      (25 * (t : ℝ) * (10 + 7 * (5 * z)) -
        (25 + 8 * (5 * z) ^ 2) * (s : ℝ) * (5 + 7 * (5 * z)))))
    (5 * (5 + 7 * (5 * z)) * (10 + 7 * (5 * z)) *
      (2 * (10 + 7 * (5 * z)) * (s : ℝ) - (5 + 7 * (5 * z)) * (2 * (s : ℝ) + 1)) *
      (2 * (10 + 7 * (5 * z)) * (t : ℝ) - (5 + 7 * (5 * z)) * (2 * (s : ℝ) + 1)))
    ((5 + 7 * (5 * z)) * (2 * (s : ℝ) + 1) *
      (2 * (10 + 7 * (5 * z)) * (25 * (t : ℝ) * (10 + 7 * (5 * z)) -
        (25 + 8 * (5 * z) ^ 2) * (s : ℝ) * (5 + 7 * (5 * z))) +
        8 * (5 * z) ^ 2 * (10 + 7 * (5 * z)) * ((5 + 7 * (5 * z)) * (2 * (s : ℝ) + 1))))
    (steinU (5 * z) (s : ℝ) (t : ℝ))
    (5 * (5 + 7 * (5 * z)) * (10 + 7 * (5 * z)) *
      (2 * ((5 + 7 * (5 * z)) * (2 * (s : ℝ) + 1)) - 2 * (10 + 7 * (5 * z)) * ((s : ℝ) + (t : ℝ))))
    (2 * (10 + 7 * (5 * z)) * (25 * (t : ℝ) * (10 + 7 * (5 * z)) -
      (25 + 8 * (5 * z) ^ 2) * (s : ℝ) * (5 + 7 * (5 * z))) +
      2 * (8 * (5 * z) ^ 2 * (10 + 7 * (5 * z))) * ((5 + 7 * (5 * z)) * (2 * (s : ℝ) + 1)))
    (steinDelta (5 * z) (s : ℝ) (t : ℝ))
    rfl rfl rfl rfl hCNt_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hU_neg hDelta hLM

end SteinReduction

/-! ### 3. Factored Bernstein Positivity Certificates (`0 < y = 5 z < 1`) -/

section BernsteinCertificates

private lemma cert_univ_negU {y s t m : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hm : 0 ≤ m) (hs1 : 1 ≤ s)
    (ht_eq : 25 * (10 + 7 * y) * t =
      (25 + 8 * y ^ 2) * s * (5 + 7 * y) + 8 * y ^ 2 * (10 + 7 * y) * m) :
    0 < -steinU y s t := by
  set p5 : ℝ := 5 + 7 * y
  set p10 : ℝ := 10 + 7 * y
  set s1 : ℝ := s - 1
  set w : ℝ := 1 - y
  have hs1_nn : 0 ≤ s1 := sub_nonneg.mpr hs1
  have hw : 0 < w := by dsimp [w]; linarith
  have hp5 : 0 < p5 := by dsimp [p5]; linarith
  have hp10 : 0 < p10 := by dsimp [p10]; linarith
  have hT_pos : 0 < 25 * p10 := by linarith
  set t_num : ℝ := (25 + 8 * y ^ 2) * s * p5 + 8 * y ^ 2 * p10 * m
  set M_num : ℝ := p5 * (2 * s + 1)
  set a : ℝ := (2 * p10 * s - M_num) * (2 * t_num - 25 * M_num)
  set b : ℝ := 40 * y ^ 2 * (2 * s + 1) * (2 * p10 * m + M_num)
  have hscale : (25 * p10) * (-steinU y s t) = 5 * p5 * p10 ^ 2 * (b - a) := by
    unfold steinU
    have hCNt : 25 * t * p10 - (25 + 8 * y ^ 2) * s * p5 = 8 * y ^ 2 * p10 * m := by
      dsimp only [p5, p10] at ht_eq ⊢; linarith
    have ht_num_eq : 25 * p10 * t = t_num := ht_eq
    dsimp only [a, b, M_num]
    change (25 * p10) * -(5 * p5 * p10 * (2 * p10 * s - p5 * (2 * s + 1)) *
        (2 * p10 * t - p5 * (2 * s + 1)) -
      p5 * (2 * s + 1) * (2 * p10 * (25 * t * p10 - (25 + 8 * y ^ 2) * s * p5) +
        8 * y ^ 2 * p10 * (p5 * (2 * s + 1)))) = _
    rw [hCNt]
    linear_combination -10 * p5 * p10 ^ 2 * (2 * p10 * s - p5 * (2 * s + 1)) * ht_num_eq
  have hred : b - a =
      (625 * w ^ 4 + 1250 * w ^ 4 * s1) +
      (2500 * y * w ^ 3 + 6750 * y * w ^ 3 * s1) +
      (3925 * y ^ 2 * w ^ 2 + 13950 * y ^ 2 * w ^ 2 * s1 + 1600 * y ^ 2 * w ^ 2 * m) +
      (5370 * y ^ 3 * w + 14890 * y ^ 3 * w * s1 + 5440 * y ^ 3 * w * m) +
      (4104 * y ^ 4 + 7224 * y ^ 4 * s1 + 4624 * y ^ 4 * m) := by
    have hs_eq : s = s1 + 1 := by dsimp [s1]; ring
    dsimp only [a, b, t_num, M_num, p5, p10, w]
    rw [hs_eq]; ring
  have hba_pos : 0 < b - a := by
    rw [hred]
    have g0 : 0 < 625 * w ^ 4 + 1250 * w ^ 4 * s1 := by positivity
    have g1 : 0 ≤ 2500 * y * w ^ 3 + 6750 * y * w ^ 3 * s1 := by positivity
    have g2 : 0 ≤ 3925 * y ^ 2 * w ^ 2 + 13950 * y ^ 2 * w ^ 2 * s1 +
        1600 * y ^ 2 * w ^ 2 * m := by positivity
    have g3 : 0 ≤ 5370 * y ^ 3 * w + 14890 * y ^ 3 * w * s1 + 5440 * y ^ 3 * w * m := by
      positivity
    have g4 : 0 ≤ 4104 * y ^ 4 + 7224 * y ^ 4 * s1 + 4624 * y ^ 4 * m := by positivity
    linarith only [g0, g1, g2, g3, g4]
  have hprod_pos : 0 < (25 * p10) * (-steinU y s t) := by
    rw [hscale]; positivity
  exact pos_of_mul_pos_right hprod_pos hT_pos.le

private lemma sum7_nonneg {a0 a1 a2 a3 a4 a5 a6 : ℝ}
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) :
    0 ≤ a0 + a1 + a2 + a3 + a4 + a5 + a6 := by linarith

private lemma sum8_pos {a0 a1 a2 a3 a4 a5 a6 a7 : ℝ}
    (h0 : 0 < a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7) :
    0 < a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 := by linarith

private lemma sum10_pos {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ}
    (h0 : 0 < a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7) (h8 : 0 ≤ a8) (h9 : 0 ≤ a9) :
    0 < a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 := by linarith

private lemma cert_univ_Delta {y s t m : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hm : 0 ≤ m) (hs2 : 2 ≤ s)
    (ht_eq : 25 * (10 + 7 * y) * t =
      (25 + 8 * y ^ 2) * s * (5 + 7 * y) + 8 * y ^ 2 * (10 + 7 * y) * m) :
    0 < steinDelta y s t := by
  set p5 : ℝ := 5 + 7 * y
  set p10 : ℝ := 10 + 7 * y
  set s2 : ℝ := s - 2
  set w : ℝ := 1 - y
  have hs2_nn : 0 ≤ s2 := sub_nonneg.mpr hs2
  have hw : 0 < w := by dsimp [w]; linarith
  have hp5 : 0 < p5 := by dsimp [p5]; linarith
  have hp10 : 0 < p10 := by dsimp [p10]; linarith
  have hT2_pos : 0 < (25 * p10) ^ 2 := by positivity
  set t_num : ℝ := (25 + 8 * y ^ 2) * s * p5 + 8 * y ^ 2 * p10 * m
  set M_num : ℝ := p5 * (2 * s + 1)
  set a : ℝ := (2 * p10 * s - M_num) * (2 * t_num - 25 * M_num)
  set b : ℝ := 40 * y ^ 2 * (2 * s + 1) * (2 * p10 * m + M_num)
  set ap : ℝ := p5 * (25 * M_num - 25 * p10 * s - t_num)
  set bp : ℝ := 40 * y ^ 2 * (p10 * m + M_num)
  have hscale : (25 * p10) ^ 2 * steinDelta y s t =
      25 * p5 * p10 ^ 4 * (p5 * (a - b) ^ 2 + 4 * p10 * (a * bp - b * ap)) := by
    unfold steinDelta
    have hCNt : 25 * t * p10 - (25 + 8 * y ^ 2) * s * p5 = 8 * y ^ 2 * p10 * m := by
      dsimp only [p5, p10] at ht_eq ⊢; linarith
    have ht_eq' : t = t_num / (25 * p10) := by
      rw [eq_div_iff (show 25 * p10 ≠ 0 by positivity)]
      dsimp only [t_num]; linarith
    set A := 5 * p5 * p10 * (2 * p10 * s - M_num) * (2 * p10 * t - M_num)
    set B := M_num * (2 * p10 * (25 * t * p10 - (25 + 8 * y ^ 2) * s * p5) +
      8 * y ^ 2 * p10 * M_num)
    set Ap := 5 * p5 * p10 * (2 * M_num - 2 * p10 * (s + t))
    set Bp := 2 * p10 * (25 * t * p10 - (25 + 8 * y ^ 2) * s * p5) +
      2 * (8 * y ^ 2 * p10) * M_num
    have hA : (25 * p10) * A = 5 * p5 * p10 ^ 2 * a := by
      dsimp only [A, a]; rw [ht_eq']; field_simp [hp10.ne']
    have hB : (25 * p10) * B = 5 * p5 * p10 ^ 2 * b := by
      dsimp only [B, b]; rw [hCNt]; dsimp only [M_num]; ring
    have hAp : (25 * p10) * Ap = 10 * p10 ^ 2 * ap := by
      dsimp only [Ap, ap]; rw [ht_eq']; field_simp [hp10.ne']; ring
    have hBp : (25 * p10) * Bp = 10 * p10 ^ 2 * bp := by
      dsimp only [Bp, bp]; rw [hCNt]; ring
    change (25 * p10) ^ 2 * ((A - B) ^ 2 + 2 * p10 * (A * Bp - B * Ap)) = _
    calc (25 * p10) ^ 2 * ((A - B) ^ 2 + 2 * p10 * (A * Bp - B * Ap))
        = ((25 * p10) * A - (25 * p10) * B) ^ 2 +
            2 * p10 * (((25 * p10) * A) * ((25 * p10) * Bp) -
              ((25 * p10) * B) * ((25 * p10) * Ap)) := by ring
      _ = (5 * p5 * p10 ^ 2 * a - 5 * p5 * p10 ^ 2 * b) ^ 2 +
            2 * p10 * ((5 * p5 * p10 ^ 2 * a) * (10 * p10 ^ 2 * bp) -
              (5 * p5 * p10 ^ 2 * b) * (10 * p10 ^ 2 * ap)) := by rw [hA, hB, hAp, hBp]
      _ = 25 * p5 * p10 ^ 4 * (p5 * (a - b) ^ 2 + 4 * p10 * (a * bp - b * ap)) := by ring
  set g0 : ℝ := 17578125 * w ^ 9 + 23437500 * w ^ 9 * s2 + 7812500 * w ^ 9 * s2 ^ 2
  set g1 : ℝ := 215625000 * y * w ^ 8 + 298437500 * y * w ^ 8 * s2 +
    103125000 * y * w ^ 8 * s2 ^ 2
  set g2 : ℝ := 1229218750 * y ^ 2 * w ^ 7 + 1835625000 * y ^ 2 * w ^ 7 * s2 +
    704687500 * y ^ 2 * w ^ 7 * s2 ^ 2 + 20000000 * y ^ 2 * w ^ 7 * s2 ^ 3 +
    100000000 * y ^ 2 * w ^ 7 * m + 140000000 * y ^ 2 * w ^ 7 * m * s2 +
    40000000 * y ^ 2 * w ^ 7 * m * s2 ^ 2
  set g3 : ℝ := 4249437500 * y ^ 3 * w ^ 6 + 7088375000 * y ^ 3 * w ^ 6 * s2 +
    3115000000 * y ^ 3 * w ^ 6 * s2 ^ 2 + 210000000 * y ^ 3 * w ^ 6 * s2 ^ 3 +
    882000000 * y ^ 3 * w ^ 6 * m + 1344000000 * y ^ 3 * w ^ 6 * m * s2 +
    392000000 * y ^ 3 * w ^ 6 * m * s2 ^ 2
  set g4 : ℝ := 9705978125 * y ^ 4 * w ^ 5 + 18501787500 * y ^ 4 * w ^ 5 * s2 +
    9222587500 * y ^ 4 * w ^ 5 * s2 ^ 2 + 937600000 * y ^ 4 * w ^ 5 * s2 ^ 3 +
    3463000000 * y ^ 4 * w ^ 5 * m + 5676600000 * y ^ 4 * w ^ 5 * m * s2 +
    1674000000 * y ^ 4 * w ^ 5 * m * s2 ^ 2 + 115200000 * y ^ 4 * w ^ 5 * m ^ 2 +
    51200000 * y ^ 4 * w ^ 5 * m ^ 2 * s2
  set g5 : ℝ := 15398982500 * y ^ 5 * w ^ 4 + 33565087500 * y ^ 5 * w ^ 4 * s2 +
    18443705000 * y ^ 5 * w ^ 4 * s2 ^ 2 + 2341600000 * y ^ 5 * w ^ 4 * s2 ^ 3 +
    8469660000 * y ^ 5 * w ^ 4 * m + 14136040000 * y ^ 5 * w ^ 4 * m * s2 +
    4132480000 * y ^ 5 * w ^ 4 * m * s2 ^ 2 + 916480000 * y ^ 5 * w ^ 4 * m ^ 2 +
    399360000 * y ^ 5 * w ^ 4 * m ^ 2 * s2
  set g6 : ℝ := 18098614000 * y ^ 6 * w ^ 3 + 43016638000 * y ^ 6 * w ^ 3 * s2 +
    25021384500 * y ^ 6 * w ^ 3 * s2 ^ 2 + 3597024000 * y ^ 6 * w ^ 3 * s2 ^ 3 +
    14684592000 * y ^ 6 * w ^ 3 * m + 22958856000 * y ^ 6 * w ^ 3 * m * s2 +
    6487072000 * y ^ 6 * w ^ 3 * m * s2 ^ 2 + 2902784000 * y ^ 6 * w ^ 3 * m ^ 2 +
    1235968000 * y ^ 6 * w ^ 3 * m ^ 2 * s2
  set g7 : ℝ := 16397392000 * y ^ 7 * w ^ 2 + 38412148000 * y ^ 7 * w ^ 2 * s2 +
    22538416400 * y ^ 7 * w ^ 2 * s2 ^ 2 + 3448937600 * y ^ 7 * w ^ 2 * s2 ^ 3 +
    17538984800 * y ^ 7 * w ^ 2 * m + 24278059200 * y ^ 7 * w ^ 2 * m * s2 +
    6498048000 * y ^ 7 * w ^ 2 * m * s2 ^ 2 + 4572211200 * y ^ 7 * w ^ 2 * m ^ 2 +
    1893990400 * y ^ 7 * w ^ 2 * m ^ 2 * s2
  set g8 : ℝ := 10232855040 * y ^ 8 * w + 21641387520 * y ^ 8 * w * s2 +
    12287855040 * y ^ 8 * w * s2 ^ 2 + 1917496320 * y ^ 8 * w * s2 ^ 3 +
    12388816640 * y ^ 8 * w * m + 15078374400 * y ^ 8 * w * m * s2 +
    3791386240 * y ^ 8 * w * m * s2 ^ 2 + 3578236160 * y ^ 8 * w * m ^ 2 +
    1433809920 * y ^ 8 * w * m ^ 2 * s2
  set g9 : ℝ := 3040017408 * y ^ 9 + 5672037888 * y ^ 9 * s2 + 3048383232 * y ^ 9 * s2 ^ 2 +
    471582720 * y ^ 9 * s2 ^ 3 + 3762974208 * y ^ 9 * m + 4104336384 * y ^ 9 * m * s2 +
    969930240 * y ^ 9 * m * s2 ^ 2 + 1111831552 * y ^ 9 * m ^ 2 + 427627520 * y ^ 9 * m ^ 2 * s2
  have hcert : p5 * (a - b) ^ 2 + 4 * p10 * (a * bp - b * ap) =
      g0 + g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8 + g9 := by
    have hs_eq : s = s2 + 2 := by dsimp [s2]; ring
    dsimp only [a, b, ap, bp, t_num, M_num, p5, p10, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, w]
    rw [hs_eq]; ring
  have hinner : 0 < p5 * (a - b) ^ 2 + 4 * p10 * (a * bp - b * ap) := by
    rw [hcert]
    exact sum10_pos (by dsimp [g0]; positivity) (by dsimp [g1]; positivity)
      (by dsimp [g2]; positivity) (by dsimp [g3]; positivity) (by dsimp [g4]; positivity)
      (by dsimp [g5]; positivity) (by dsimp [g6]; positivity) (by dsimp [g7]; positivity)
      (by dsimp [g8]; positivity) (by dsimp [g9]; positivity)
  have hprod_pos : 0 < (25 * p10) ^ 2 * steinDelta y s t := by
    rw [hscale]; positivity
  exact pos_of_mul_pos_right hprod_pos hT2_pos.le

private lemma cert_B2_Delta {y s t : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hs1 : 1 ≤ s) (hst : s + 1 ≤ t) :
    0 < steinDelta y s t := by
  set p5 : ℝ := 5 + 7 * y
  set p10 : ℝ := 10 + 7 * y
  set s1 : ℝ := s - 1
  set h1 : ℝ := t - s - 1
  set w : ℝ := 1 - y
  have hs1_nn : 0 ≤ s1 := sub_nonneg.mpr hs1
  have hh1_nn : 0 ≤ h1 := by dsimp [h1]; linarith
  have hw : 0 < w := by dsimp [w]; linarith
  have hp5 : 0 < p5 := by dsimp [p5]; linarith
  have hp10 : 0 < p10 := by dsimp [p10]; linarith
  set C_Nt : ℝ := 25 * t * p10 - (25 + 8 * y ^ 2) * s * p5
  set M_num : ℝ := p5 * (2 * s + 1)
  set a : ℝ := 5 * (2 * p10 * s - M_num) * (2 * p10 * t - M_num)
  set b : ℝ := (2 * s + 1) * (2 * C_Nt + 8 * y ^ 2 * M_num)
  set ap : ℝ := 5 * p5 * (2 * M_num - 2 * p10 * (s + t))
  set bp : ℝ := 2 * C_Nt + 16 * y ^ 2 * M_num
  have hfac_eq : steinDelta y s t =
      p5 * p10 ^ 2 * (p5 * (a - b) ^ 2 + 2 * p10 * (a * bp - b * ap)) := by
    unfold steinDelta
    dsimp only [a, b, ap, bp, M_num, C_Nt]; ring
  set g0 : ℝ := 56328125 * w ^ 7 + 75000000 * w ^ 7 * h1 + 25000000 * w ^ 7 * h1 ^ 2 +
    94062500 * w ^ 7 * s1 + 92500000 * w ^ 7 * s1 * h1 + 20000000 * w ^ 7 * s1 * h1 ^ 2 +
    47812500 * w ^ 7 * s1 ^ 2 + 25000000 * w ^ 7 * s1 ^ 2 * h1 + 7500000 * w ^ 7 * s1 ^ 3
  set g1 : ℝ := 528281250 * y * w ^ 6 + 729750000 * y * w ^ 6 * h1 +
    252000000 * y * w ^ 6 * h1 ^ 2 + 864062500 * y * w ^ 6 * s1 +
    878500000 * y * w ^ 6 * s1 * h1 + 196000000 * y * w ^ 6 * s1 * h1 ^ 2 +
    427875000 * y * w ^ 6 * s1 ^ 2 + 231000000 * y * w ^ 6 * s1 ^ 2 * h1 +
    64750000 * y * w ^ 6 * s1 ^ 3
  set g2 : ℝ := 2104940625 * y ^ 2 * w ^ 5 + 3018200000 * y ^ 2 * w ^ 5 * h1 +
    1080100000 * y ^ 2 * w ^ 5 * h1 ^ 2 + 3370750000 * y ^ 2 * w ^ 5 * s1 +
    3541125000 * y ^ 2 * w ^ 5 * s1 * h1 + 814800000 * y ^ 2 * w ^ 5 * s1 * h1 ^ 2 +
    1624937500 * y ^ 2 * w ^ 5 * s1 ^ 2 + 904250000 * y ^ 2 * w ^ 5 * s1 ^ 2 * h1 +
    236700000 * y ^ 2 * w ^ 5 * s1 ^ 3
  set g3 : ℝ := 4626805000 * y ^ 3 * w ^ 4 + 6882397500 * y ^ 3 * w ^ 4 * h1 +
    2550380000 * y ^ 3 * w ^ 4 * h1 ^ 2 + 7254020000 * y ^ 3 * w ^ 4 * s1 +
    7859600000 * y ^ 3 * w ^ 4 * s1 * h1 + 1861440000 * y ^ 3 * w ^ 4 * s1 * h1 ^ 2 +
    3403730000 * y ^ 3 * w ^ 4 * s1 ^ 2 + 1946020000 * y ^ 3 * w ^ 4 * s1 ^ 2 * h1 +
    476430000 * y ^ 3 * w ^ 4 * s1 ^ 3
  set g4 : ℝ := 6070652500 * y ^ 4 * w ^ 3 + 9352135000 * y ^ 4 * w ^ 3 * h1 +
    3581126500 * y ^ 4 * w ^ 3 * h1 ^ 2 + 9323267500 * y ^ 4 * w ^ 3 * s1 +
    10386110000 * y ^ 4 * w ^ 3 * s1 * h1 + 2522562000 * y ^ 4 * w ^ 3 * s1 * h1 ^ 2 +
    4259439500 * y ^ 4 * w ^ 3 * s1 ^ 2 + 2490500000 * y ^ 4 * w ^ 3 * s1 ^ 2 * h1 +
    572004000 * y ^ 4 * w ^ 3 * s1 ^ 3
  set g5 : ℝ := 4763495400 * y ^ 5 * w ^ 2 + 7579938700 * y ^ 5 * w ^ 2 * h1 +
    2988780200 * y ^ 5 * w ^ 2 * h1 ^ 2 + 7174271900 * y ^ 5 * w ^ 2 * s1 +
    8183565600 * y ^ 5 * w ^ 2 * s1 * h1 + 2027046000 * y ^ 5 * w ^ 2 * s1 * h1 ^ 2 +
    3193580600 * y ^ 5 * w ^ 2 * s1 ^ 2 + 1898977600 * y ^ 5 * w ^ 2 * s1 ^ 2 * h1 +
    410682000 * y ^ 5 * w ^ 2 * s1 ^ 3
  set g6 : ℝ := 2073172080 * y ^ 6 * w + 3396330720 * y ^ 6 * w * h1 +
    1372200900 * y ^ 6 * w * h1 ^ 2 + 3067573280 * y ^ 6 * w * s1 +
    3565844520 * y ^ 6 * w * s1 * h1 + 894166000 * y ^ 6 * w * s1 * h1 ^ 2 +
    1331825860 * y ^ 6 * w * s1 ^ 2 + 800285200 * y ^ 6 * w * s1 ^ 2 * h1 +
    163572000 * y ^ 6 * w * s1 ^ 3
  set g7 : ℝ := 386709248 * y ^ 7 + 649579520 * y ^ 7 * h1 + 267267200 * y ^ 7 * h1 ^ 2 +
    563562304 * y ^ 7 * s1 + 663913920 * y ^ 7 * s1 * h1 + 167042000 * y ^ 7 * s1 * h1 ^ 2 +
    238917568 * y ^ 7 * s1 ^ 2 + 144037600 * y ^ 7 * s1 ^ 2 * h1 + 27914000 * y ^ 7 * s1 ^ 3
  have hcert : p5 * (a - b) ^ 2 + 2 * p10 * (a * bp - b * ap) =
      g0 + g1 + g2 + g3 + g4 + g5 + g6 + g7 := by
    have hs_eq : s = s1 + 1 := by dsimp [s1]; ring
    have ht_eq : t = s1 + h1 + 2 := by dsimp [s1, h1]; ring
    dsimp only [a, b, ap, bp, C_Nt, M_num, p5, p10, g0, g1, g2, g3, g4, g5, g6, g7, w]
    rw [hs_eq, ht_eq]; ring
  have hinner : 0 < p5 * (a - b) ^ 2 + 2 * p10 * (a * bp - b * ap) := by
    rw [hcert]
    exact sum8_pos (by dsimp [g0]; positivity) (by dsimp [g1]; positivity)
      (by dsimp [g2]; positivity) (by dsimp [g3]; positivity) (by dsimp [g4]; positivity)
      (by dsimp [g5]; positivity) (by dsimp [g6]; positivity) (by dsimp [g7]; positivity)
  rw [hfac_eq]; positivity

private lemma steinL_factor (y s t x : ℝ) :
    let p5 := 5 + 7 * y; let p10 := 10 + 7 * y
    let C_Nt := 25 * t * p10 - (25 + 8 * y ^ 2) * s * p5
    let M_num := p5 * (2 * s + 1); let M_den := 2 * p10
    let a := 5 * (M_den * s - M_num) * (M_den * t - M_num)
    let b := (2 * s + 1) * (2 * C_Nt + 8 * y ^ 2 * M_num)
    let u2f := 5 * p5 - 8 * y ^ 2
    let u1p := -(5 * p5 * p10 * (s + t) + C_Nt) + 5 * p5 * p10
    steinL y s t x = p5 * p10 ^ 2 *
      ((a - b) * u2f * (M_den * x + M_num) + 2 * ((a - b) * u1p - a * u2f * p10)) := by
  unfold steinL; dsimp only; ring

private lemma steinL_nonneg_of_inner {y s t x : ℝ} (hy0 : 0 < y)
    (hinner :
      let p5 := 5 + 7 * y; let p10 := 10 + 7 * y
      let C_Nt := 25 * t * p10 - (25 + 8 * y ^ 2) * s * p5
      let M_num := p5 * (2 * s + 1); let M_den := 2 * p10
      let a := 5 * (M_den * s - M_num) * (M_den * t - M_num)
      let b := (2 * s + 1) * (2 * C_Nt + 8 * y ^ 2 * M_num)
      let u2f := 5 * p5 - 8 * y ^ 2
      let u1p := -(5 * p5 * p10 * (s + t) + C_Nt) + 5 * p5 * p10
      0 ≤ (a - b) * u2f * (M_den * x + M_num) + 2 * ((a - b) * u1p - a * u2f * p10)) :
    0 ≤ steinL y s t x := by
  rw [steinL_factor]
  have hp5 : 0 < 5 + 7 * y := by linarith
  have hp10 : 0 < 10 + 7 * y := by linarith
  exact mul_nonneg (by positivity) hinner

private lemma cert_B2_Ls {y s t : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hs1 : 1 ≤ s) (hst : s + 1 ≤ t) :
    0 ≤ steinL y s t s := by
  refine steinL_nonneg_of_inner hy0 ?_
  intro p5 p10 C_Nt M_num M_den a b u2f u1p
  set s1 : ℝ := s - 1; set h1 : ℝ := t - s - 1; set w : ℝ := 1 - y
  have hs1_nn : 0 ≤ s1 := sub_nonneg.mpr hs1
  have hh1_nn : 0 ≤ h1 := by dsimp [h1]; linarith
  have hw : 0 < w := by dsimp [w]; linarith
  set g0 : ℝ := 1109375 * w ^ 6 + 2250000 * w ^ 6 * h1 + 1000000 * w ^ 6 * h1 ^ 2 +
    718750 * w ^ 6 * s1 + 750000 * w ^ 6 * s1 * h1 + 125000 * w ^ 6 * s1 ^ 2
  set g1 : ℝ := 8450000 * y * w ^ 5 + 18750000 * y * w ^ 5 * h1 + 8800000 * y * w ^ 5 * h1 ^ 2 +
    5056250 * y * w ^ 5 * s1 + 5900000 * y * w ^ 5 * s1 * h1 + 837500 * y * w ^ 5 * s1 ^ 2
  set g2 : ℝ := 27119375 * y ^ 2 * w ^ 4 + 64932500 * y ^ 2 * w ^ 4 * h1 +
    31940000 * y ^ 2 * w ^ 4 * h1 ^ 2 + 15341250 * y ^ 2 * w ^ 4 * s1 +
    19507500 * y ^ 2 * w ^ 4 * s1 * h1 + 2552500 * y ^ 2 * w ^ 4 * s1 ^ 2
  set g3 : ℝ := 47192250 * y ^ 3 * w ^ 3 + 119729000 * y ^ 3 * w ^ 3 * h1 +
    61132000 * y ^ 3 * w ^ 3 * h1 ^ 2 + 26239750 * y ^ 3 * w ^ 3 * s1 +
    34985500 * y ^ 3 * w ^ 3 * s1 * h1 + 4671000 * y ^ 3 * w ^ 3 * s1 ^ 2
  set g4 : ℝ := 47058700 * y ^ 4 * w ^ 2 + 124091700 * y ^ 4 * w ^ 2 * h1 +
    64996100 * y ^ 4 * w ^ 2 * h1 ^ 2 + 26919400 * y ^ 4 * w ^ 2 * s1 +
    36171100 * y ^ 4 * w ^ 2 * s1 * h1 + 5328400 * y ^ 4 * w ^ 2 * s1 ^ 2
  set g5 : ℝ := 25450720 * y ^ 5 * w + 68586160 * y ^ 5 * w * h1 +
    36356200 * y ^ 5 * w * h1 ^ 2 + 15591960 * y ^ 5 * w * s1 +
    20525460 * y ^ 5 * w * s1 * h1 + 3443180 * y ^ 5 * w * s1 ^ 2
  set g6 : ℝ := 5833744 * y ^ 6 + 15790960 * y ^ 6 * h1 + 8352100 * y ^ 6 * h1 ^ 2 +
    3946192 * y ^ 6 * s1 + 4982360 * y ^ 6 * s1 * h1 + 958324 * y ^ 6 * s1 ^ 2
  have hcert : (a - b) * u2f * (M_den * s + M_num) + 2 * ((a - b) * u1p - a * u2f * p10) =
      g0 + g1 + g2 + g3 + g4 + g5 + g6 := by
    have hs_eq : s = s1 + 1 := by dsimp [s1]; ring
    have ht_eq : t = s1 + h1 + 2 := by dsimp [s1, h1]; ring
    dsimp only [a, b, u2f, u1p, C_Nt, M_num, M_den, p5, p10, g0, g1, g2, g3, g4, g5, g6, w]
    rw [hs_eq, ht_eq]; ring
  rw [hcert]
  exact sum7_nonneg (by dsimp [g0]; positivity) (by dsimp [g1]; positivity)
    (by dsimp [g2]; positivity) (by dsimp [g3]; positivity)
    (by dsimp [g4]; positivity) (by dsimp [g5]; positivity) (by dsimp [g6]; positivity)

private lemma cert_B1_Lt_u3 {y s t : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hu3 : t + 3 ≤ s) (hr1 : s + 1 ≤ 2 * t) :
    0 ≤ steinL y s t t := by
  refine steinL_nonneg_of_inner hy0 ?_
  intro p5 p10 C_Nt M_num M_den a b u2f u1p
  set u3 : ℝ := s - t - 3; set r1 : ℝ := 2 * t - s - 1; set w : ℝ := 1 - y
  have hu3_nn : 0 ≤ u3 := by dsimp [u3]; linarith
  have hr1_nn : 0 ≤ r1 := by dsimp [r1]; linarith
  have hw : 0 < w := by dsimp [w]; linarith
  set g0 : ℝ := 2109375 * w ^ 6 + 343750 * w ^ 6 * r1 + 125000 * w ^ 6 * r1 ^ 2 +
    1500000 * w ^ 6 * u3 + 125000 * w ^ 6 * u3 * r1 + 250000 * w ^ 6 * u3 ^ 2
  set g1 : ℝ := 19481250 * y * w ^ 5 + 1668750 * y * w ^ 5 * r1 + 837500 * y * w ^ 5 * r1 ^ 2 +
    14118750 * y * w ^ 5 * u3 + 837500 * y * w ^ 5 * u3 * r1 + 2375000 * y * w ^ 5 * u3 ^ 2
  set g2 : ℝ := 79626875 * y ^ 2 * w ^ 4 + 4946250 * y ^ 2 * w ^ 4 * r1 +
    2552500 * y ^ 2 * w ^ 4 * r1 ^ 2 + 57030000 * y ^ 2 * w ^ 4 * u3 +
    3037500 * y ^ 2 * w ^ 4 * u3 * r1 + 9510000 * y ^ 2 * w ^ 4 * u3 ^ 2
  set g3 : ℝ := 171783500 * y ^ 3 * w ^ 3 + 12105750 * y ^ 3 * w ^ 3 * r1 +
    4671000 * y ^ 3 * w ^ 3 * r1 ^ 2 + 120476250 * y ^ 3 * w ^ 3 * u3 +
    6950500 * y ^ 3 * w ^ 3 * u3 * r1 + 19804500 * y ^ 3 * w ^ 3 * u3 ^ 2
  set g4 : ℝ := 198629700 * y ^ 4 * w ^ 2 + 18360600 * y ^ 4 * w ^ 2 * r1 +
    5328400 * y ^ 4 * w ^ 2 * r1 ^ 2 + 136889100 * y ^ 4 * w ^ 2 * u3 +
    9204100 * y ^ 4 * w ^ 2 * u3 * r1 + 22222300 * y ^ 4 * w ^ 2 * u3 ^ 2
  set g5 : ℝ := 115250320 * y ^ 5 * w + 13951380 * y ^ 5 * w * r1 +
    3443180 * y ^ 5 * w * r1 ^ 2 + 78761460 * y ^ 5 * w * u3 +
    6294960 * y ^ 5 * w * u3 * r1 + 12694980 * y ^ 5 * w * u3 ^ 2
  set g6 : ℝ := 26572480 * y ^ 6 + 4225808 * y ^ 6 * r1 + 958324 * y ^ 6 * r1 ^ 2 +
    18144336 * y ^ 6 * u3 + 1753992 * y ^ 6 * u3 * r1 + 2917268 * y ^ 6 * u3 ^ 2
  have hcert : (a - b) * u2f * (M_den * t + M_num) + 2 * ((a - b) * u1p - a * u2f * p10) =
      g0 + g1 + g2 + g3 + g4 + g5 + g6 := by
    have ht_eq : t = r1 + 1 + (u3 + 3) := by dsimp [r1, u3]; ring
    have hs_eq : s = r1 + 1 + 2 * (u3 + 3) := by dsimp [r1, u3]; ring
    dsimp only [a, b, u2f, u1p, C_Nt, M_num, M_den, p5, p10, g0, g1, g2, g3, g4, g5, g6, w]
    rw [hs_eq, ht_eq]; ring
  rw [hcert]
  exact sum7_nonneg (by dsimp [g0]; positivity) (by dsimp [g1]; positivity)
    (by dsimp [g2]; positivity) (by dsimp [g3]; positivity)
    (by dsimp [g4]; positivity) (by dsimp [g5]; positivity) (by dsimp [g6]; positivity)

private lemma cert_B1_Lt_of_sum7 {y s t g0 g1 g2 g3 g4 g5 g6 : ℝ} (hy0 : 0 < y)
    (hcert :
      let p5 := 5 + 7 * y; let p10 := 10 + 7 * y
      let C_Nt := 25 * t * p10 - (25 + 8 * y ^ 2) * s * p5
      let M_num := p5 * (2 * s + 1); let M_den := 2 * p10
      let a := 5 * (M_den * s - M_num) * (M_den * t - M_num)
      let b := (2 * s + 1) * (2 * C_Nt + 8 * y ^ 2 * M_num)
      let u2f := 5 * p5 - 8 * y ^ 2
      let u1p := -(5 * p5 * p10 * (s + t) + C_Nt) + 5 * p5 * p10
      (a - b) * u2f * (M_den * t + M_num) + 2 * ((a - b) * u1p - a * u2f * p10) =
        g0 + g1 + g2 + g3 + g4 + g5 + g6)
    (h0 : 0 ≤ g0) (h1 : 0 ≤ g1) (h2 : 0 ≤ g2) (h3 : 0 ≤ g3)
    (h4 : 0 ≤ g4) (h5 : 0 ≤ g5) (h6 : 0 ≤ g6) :
    0 ≤ steinL y s t t :=
  steinL_nonneg_of_inner hy0 (by dsimp only at hcert ⊢; rw [hcert]; linarith)

private lemma cert_B1_Lt_u0 {y t : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (ht4 : 4 ≤ t) :
    0 ≤ steinL y t t t := by
  set r4 : ℝ := t - 4; set w : ℝ := 1 - y
  have hr4_nn : 0 ≤ r4 := sub_nonneg.mpr ht4
  have hw : 0 < w := by dsimp [w]; linarith
  refine cert_B1_Lt_of_sum7 hy0 (g0 := 890625 * w ^ 6 + 718750 * w ^ 6 * r4 +
      125000 * w ^ 6 * r4 ^ 2)
    (g1 := 3506250 * y * w ^ 5 + 4181250 * y * w ^ 5 * r4 + 837500 * y * w ^ 5 * r4 ^ 2)
    (g2 := 4600625 * y ^ 2 * w ^ 4 + 11148750 * y ^ 2 * w ^ 4 * r4 +
      2552500 * y ^ 2 * w ^ 4 * r4 ^ 2)
    (g3 := 4397000 * y ^ 3 * w ^ 3 + 19280250 * y ^ 3 * w ^ 3 * r4 +
      4671000 * y ^ 3 * w ^ 3 * r4 ^ 2)
    (g4 := 8163600 * y ^ 4 * w ^ 2 + 22718700 * y ^ 4 * w ^ 2 * r4 +
      5328400 * y ^ 4 * w ^ 2 * r4 ^ 2)
    (g5 := 9408880 * y ^ 5 * w + 15725580 * y ^ 5 * w * r4 + 3443180 * y ^ 5 * w * r4 ^ 2)
    (g6 := 3911296 * y ^ 6 + 4713776 * y ^ 6 * r4 + 958324 * y ^ 6 * r4 ^ 2) ?_
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
  dsimp only [w]; rw [show t = r4 + 4 by dsimp [r4]; ring]; ring

private lemma cert_B1_Lt_u1 {y t : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (ht4 : 4 ≤ t) :
    0 ≤ steinL y (t + 1) t t := by
  set r3 : ℝ := t - 4; set w : ℝ := 1 - y
  have hr3_nn : 0 ≤ r3 := sub_nonneg.mpr ht4
  have hw : 0 < w := by dsimp [w]; linarith
  refine cert_B1_Lt_of_sum7 hy0 (g0 := 796875 * w ^ 6 + 593750 * w ^ 6 * r3 +
      125000 * w ^ 6 * r3 ^ 2)
    (g1 := 4081250 * y * w ^ 5 + 3343750 * y * w ^ 5 * r3 + 837500 * y * w ^ 5 * r3 ^ 2)
    (g2 := 11559375 * y ^ 2 * w ^ 4 + 9081250 * y ^ 2 * w ^ 4 * r3 +
      2552500 * y ^ 2 * w ^ 4 * r3 ^ 2)
    (g3 := 25142500 * y ^ 3 * w ^ 3 + 16888750 * y ^ 3 * w ^ 3 * r3 +
      4671000 * y ^ 3 * w ^ 3 * r3 ^ 2)
    (g4 := 34959100 * y ^ 4 * w ^ 2 + 21266000 * y ^ 4 * w ^ 2 * r3 +
      5328400 * y ^ 4 * w ^ 2 * r3 ^ 2)
    (g5 := 25002960 * y ^ 5 * w + 15134180 * y ^ 5 * w * r3 + 3443180 * y ^ 5 * w * r3 ^ 2)
    (g6 := 7221824 * y ^ 6 + 4551120 * y ^ 6 * r3 + 958324 * y ^ 6 * r3 ^ 2) ?_
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
  dsimp only [w]; rw [show t = r3 + 4 by dsimp [r3]; ring]; ring

private lemma cert_B1_Lt_u2 {y t : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (ht4 : 4 ≤ t) :
    0 ≤ steinL y (t + 2) t t := by
  set r2 : ℝ := t - 4; set w : ℝ := 1 - y
  have hr2_nn : 0 ≤ r2 := sub_nonneg.mpr ht4
  have hw : 0 < w := by dsimp [w]; linarith
  refine cert_B1_Lt_of_sum7 hy0 (g0 := 1203125 * w ^ 6 + 468750 * w ^ 6 * r2 +
      125000 * w ^ 6 * r2 ^ 2)
    (g1 := 9406250 * y * w ^ 5 + 2506250 * y * w ^ 5 * r2 + 837500 * y * w ^ 5 * r2 ^ 2)
    (g2 := 36568125 * y ^ 2 * w ^ 4 + 7013750 * y ^ 2 * w ^ 4 * r2 +
      2552500 * y ^ 2 * w ^ 4 * r2 ^ 2)
    (g3 := 80938000 * y ^ 3 * w ^ 3 + 14497250 * y ^ 3 * w ^ 3 * r2 +
      4671000 * y ^ 3 * w ^ 3 * r2 ^ 2)
    (g4 := 98447800 * y ^ 4 * w ^ 2 + 19813300 * y ^ 4 * w ^ 2 * r2 +
      5328400 * y ^ 4 * w ^ 2 * r2 ^ 2)
    (g5 := 60283440 * y ^ 5 * w + 14542780 * y ^ 5 * w * r2 + 3443180 * y ^ 5 * w * r2 ^ 2)
    (g6 := 14775552 * y ^ 6 + 4388464 * y ^ 6 * r2 + 958324 * y ^ 6 * r2 ^ 2) ?_
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
  dsimp only [w]; rw [show t = r2 + 4 by dsimp [r2]; ring]; ring

end BernsteinCertificates

/-! ### 4. Small-Triple Rational Enclosure Helper and Theorem 3 (`thm:qutrit-bridge`) -/

section Theorem3

private lemma bridge_of_interval_pos {t n s : ℕ} {z zL zU : ℝ}
    (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hN : t ≤ n - 1 - s)
    (hz0 : 0 ≤ z) (hzL0 : 0 < zL) (hzU0 : 0 ≤ zU) (hsad : saddleRHS n s z = (t : ℝ))
    (hlo : saddleRHS n s zL ≤ (t : ℝ)) (hhi : (t : ℝ) ≤ saddleRHS n s zU)
    (hrhs_nn : 0 ≤ 1 - (2 + 7 * zL) / (2 * (s : ℝ) + 1))
    (hgoal : (1 - (2 + 7 * zL) / (2 * (s : ℝ) + 1)) * (bridgePoly n s zU).coeff (t - 1) ≤
      (bridgePoly n s zL).coeff t) :
    1 - (2 + 7 * z) / (2 * (s : ℝ) + 1) ≤
      (bridgePoly n s z).coeff t / (bridgePoly n s z).coeff (t - 1) := by
  have hmono := saddleRHS_strictMonoOn (n := n) hs1
  have hzL_le : zL ≤ z := by
    by_contra hlt; push Not at hlt
    have := hmono hz0 hzL0.le hlt; linarith
  have hz_leU : z ≤ zU := by
    by_contra hlt; push Not at hlt
    have := hmono hzU0 hz0 hlt; linarith
  have hGt : (bridgePoly n s zL).coeff t ≤ (bridgePoly n s z).coeff t :=
    bridgePoly_coeff_mono hzL0.le hzL_le
  have hGtm : (bridgePoly n s z).coeff (t - 1) ≤ (bridgePoly n s zU).coeff (t - 1) :=
    bridgePoly_coeff_mono hz0 hz_leU
  have hGpos_z : 0 < (bridgePoly n s z).coeff (t - 1) :=
    bridgePoly_coeff_pos ht hs1 hN hz0 (Or.inl (lt_of_lt_of_le hzL0 hzL_le))
  have hrhs_le : 1 - (2 + 7 * z) / (2 * (s : ℝ) + 1) ≤ 1 - (2 + 7 * zL) / (2 * (s : ℝ) + 1) := by
    have h2s : (0 : ℝ) < 2 * (s : ℝ) + 1 := by positivity
    linarith [div_le_div_of_nonneg_right (by linarith : 2 + 7 * zL ≤ 2 + 7 * z) h2s.le]
  rw [le_div_iff₀ hGpos_z]
  calc (1 - (2 + 7 * z) / (2 * (s : ℝ) + 1)) * (bridgePoly n s z).coeff (t - 1)
      ≤ (1 - (2 + 7 * zL) / (2 * (s : ℝ) + 1)) * (bridgePoly n s z).coeff (t - 1) :=
        mul_le_mul_of_nonneg_right hrhs_le hGpos_z.le
    _ ≤ (1 - (2 + 7 * zL) / (2 * (s : ℝ) + 1)) * (bridgePoly n s zU).coeff (t - 1) :=
        mul_le_mul_of_nonneg_left hGtm hrhs_nn
    _ ≤ (bridgePoly n s zL).coeff t := hgoal
    _ ≤ (bridgePoly n s z).coeff t := hGt

private lemma qutrit_bridge_small {t n s : ℕ} {z : ℝ} (hwin : IsBridgeWindow t n)
    (ht3 : t ≤ 3) (hst : t ≤ s) (hlt2t : s < 2 * t)
    (hz0 : 0 ≤ z) (hsad : saddleRHS n s z = (t : ℝ)) :
    1 - (2 + 7 * z) / (2 * (s : ℝ) + 1) ≤
      (bridgePoly n s z).coeff t / (bridgePoly n s z).coeff (t - 1) := by
  rcases hwin with ⟨ht, hlo, hhi⟩
  have hs1 : 1 ≤ s := by omega
  have hN : t ≤ n - 1 - s := by omega
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc62 : Nat.choose 6 2 = 15 := by decide
  have hc72 : Nat.choose 7 2 = 21 := by decide
  have hc82 : Nat.choose 8 2 = 28 := by decide
  have hc92 : Nat.choose 9 2 = 36 := by decide
  have hc102 : Nat.choose 10 2 = 45 := by decide
  have hc73 : Nat.choose 7 3 = 35 := by decide
  have hc83 : Nat.choose 8 3 = 56 := by decide
  have hc93 : Nat.choose 9 3 = 84 := by decide
  have hc103 : Nat.choose 10 3 = 120 := by decide
  interval_cases t
  · have hn5 : n = 5 := by omega
    have hs1' : s = 1 := by omega
    subst hn5; subst hs1'
    refine bridge_of_interval_pos (zL := 1 / 10) (zU := 1 / 5) ht hs1 hN hz0
      (by norm_num) (by norm_num) hsad
      (by rw [saddleRHS_eq]; norm_num) (by rw [saddleRHS_eq]; norm_num) (by norm_num) ?_
    simp only [bridgePoly_coeff, Finset.sum_range_succ]; norm_num
  · have hn9 : n = 9 := by omega
    subst hn9
    interval_cases s
    · refine bridge_of_interval_pos (zL := 3 / 25) (zU := 7 / 50) ht hs1 hN hz0
        (by norm_num) (by norm_num) hsad
        (by rw [saddleRHS_eq]; norm_num) (by rw [saddleRHS_eq]; norm_num) (by norm_num) ?_
      simp only [bridgePoly_coeff, Finset.sum_range_succ]; norm_num [hc62]
    · refine bridge_of_interval_pos (zL := 3 / 50) (zU := 2 / 25) ht hs1 hN hz0
        (by norm_num) (by norm_num) hsad
        (by rw [saddleRHS_eq]; norm_num) (by rw [saddleRHS_eq]; norm_num) (by norm_num) ?_
      simp only [bridgePoly_coeff, Finset.sum_range_succ]; norm_num [hc52]
  · have hn_lo : 13 ≤ n := by omega
    have hn_hi : n ≤ 14 := by omega
    interval_cases n
    · interval_cases s
      · refine bridge_of_interval_pos (zL := 3 / 25) (zU := 13 / 100) ht hs1 hN hz0
          (by norm_num) (by norm_num) hsad
          (by rw [saddleRHS_eq]; norm_num) (by rw [saddleRHS_eq]; norm_num) (by norm_num) ?_
        simp only [bridgePoly_coeff, Finset.sum_range_succ]; norm_num [hc92, hc93]
      · refine bridge_of_interval_pos (zL := 9 / 100) (zU := 1 / 10) ht hs1 hN hz0
          (by norm_num) (by norm_num) hsad
          (by rw [saddleRHS_eq]; norm_num) (by rw [saddleRHS_eq]; norm_num) (by norm_num) ?_
        simp only [bridgePoly_coeff, Finset.sum_range_succ]; norm_num [hc82, hc83]
      · refine bridge_of_interval_pos (zL := 1 / 25) (zU := 1 / 20) ht hs1 hN hz0
          (by norm_num) (by norm_num) hsad
          (by rw [saddleRHS_eq]; norm_num) (by rw [saddleRHS_eq]; norm_num) (by norm_num) ?_
        simp only [bridgePoly_coeff, Finset.sum_range_succ]; norm_num [hc42, hc72, hc73]
    · interval_cases s
      · refine bridge_of_interval_pos (zL := 3 / 25) (zU := 13 / 100) ht hs1 hN hz0
          (by norm_num) (by norm_num) hsad
          (by rw [saddleRHS_eq]; norm_num) (by rw [saddleRHS_eq]; norm_num) (by norm_num) ?_
        simp only [bridgePoly_coeff, Finset.sum_range_succ]; norm_num [hc102, hc103]
      · refine bridge_of_interval_pos (zL := 17 / 200) (zU := 9 / 100) ht hs1 hN hz0
          (by norm_num) (by norm_num) hsad
          (by rw [saddleRHS_eq]; norm_num) (by rw [saddleRHS_eq]; norm_num) (by norm_num) ?_
        simp only [bridgePoly_coeff, Finset.sum_range_succ]; norm_num [hc92, hc93]
      · refine bridge_of_interval_pos (zL := 1 / 25) (zU := 1 / 20) ht hs1 hN hz0
          (by norm_num) (by norm_num) hsad
          (by rw [saddleRHS_eq]; norm_num) (by rw [saddleRHS_eq]; norm_num) (by norm_num) ?_
        simp only [bridgePoly_coeff, Finset.sum_range_succ]; norm_num [hc42, hc82, hc83]

/-- **Theorem 3 (`thm:qutrit-bridge`, `main.tex:166-169`) — Qutrit Bridge Estimate**:
for every integer triple `(t, n, s)` in the qutrit bridge window (`IsBridgeWindow t n`) with
`1 ≤ s ≤ 2 * t`, and the unique `z ≥ 0` solving `saddleRHS n s z = t`, the generating polynomial
`G(x) = bridgePoly n s z = (1 + (1 + 7z) x)^(s - 1) * (1 + 8z^2 x)^(n - 1 - s)` satisfies
`0 < G.coeff (t - 1)` and `G.coeff t / G.coeff (t - 1) ≥ 1 - (2 + 7z) / (2s + 1)`. -/
theorem qutrit_bridge_estimate {t n s : ℕ} {z : ℝ} (hwin : IsBridgeWindow t n)
    (hs1 : 1 ≤ s) (hs2t : s ≤ 2 * t) (hz0 : 0 ≤ z) (hsad : saddleRHS n s z = (t : ℝ)) :
    0 < (bridgePoly n s z).coeff (t - 1) ∧
      1 - (2 + 7 * z) / (2 * (s : ℝ) + 1) ≤
        (bridgePoly n s z).coeff t / (bridgePoly n s z).coeff (t - 1) := by
  have ht : 1 ≤ t := hwin.1
  have hn_ge : 4 * t + 1 ≤ n := by rcases hwin with ⟨_, hlo, _⟩; omega
  have hN : t ≤ n - 1 - s := by omega
  obtain ⟨hz5, hstrict_z⟩ := saddleRHS_solution_bounds hwin hs1 hs2t hz0 hsad
  -- Endpoint `s = 2 * t`: unique solution is `z = 0`, ratio equals `1`
  rcases eq_or_lt_of_le hs2t with rfl | hlt2t
  · have hz_eq : z = 0 := by
      have h0eq : saddleRHS n (2 * t) 0 = (t : ℝ) := by rw [saddleRHS_zero]; push_cast; ring
      exact (existsUnique_saddleRHS hwin hs1 le_rfl).unique ⟨hz0, hsad⟩ ⟨le_rfl, h0eq⟩
    subst hz_eq
    have hGpos : 0 < (bridgePoly n (2 * t) 0).coeff (t - 1) :=
      bridgePoly_coeff_pos ht hs1 hN le_rfl (Or.inr (by omega))
    refine ⟨hGpos, ?_⟩
    have hGt : (bridgePoly n (2 * t) 0).coeff t = ((2 * t - 1).choose t : ℝ) := by
      rw [bridgePoly_coeff, Finset.sum_eq_single t]
      · simp
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have hpos : t - j ≠ 0 := by omega
        simp [zero_pow hpos]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) hm
    have hGtm : (bridgePoly n (2 * t) 0).coeff (t - 1) = ((2 * t - 1).choose (t - 1) : ℝ) := by
      rw [bridgePoly_coeff, Finset.sum_eq_single (t - 1)]
      · simp
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have hpos : t - 1 - j ≠ 0 := by omega
        simp [zero_pow hpos]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (t - 1))) hm
    have hsym : (2 * t - 1).choose (t - 1) = (2 * t - 1).choose t := by
      rw [← Nat.choose_symm (by omega : t ≤ 2 * t - 1), show 2 * t - 1 - t = t - 1 by omega]
    rw [hGt, hGtm, hsym, div_self (by rw [← hsym, ← hGtm]; exact hGpos.ne')]
    have : (0 : ℝ) ≤ (2 + 7 * (0 : ℝ)) / (2 * ((2 * t : ℕ) : ℝ) + 1) := by positivity
    linarith
  -- Now `s < 2 * t`, hence `0 < z < 1 / 5`
  have hz_pos : 0 < z := hstrict_z hlt2t
  have hGpos : 0 < (bridgePoly n s z).coeff (t - 1) :=
    bridgePoly_coeff_pos ht hs1 hN hz0 (Or.inl hz_pos)
  refine ⟨hGpos, ?_⟩
  set y : ℝ := 5 * z
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy1 : y < 1 := by dsimp [y]; linarith
  set p5 : ℝ := 5 + 7 * y
  set p10 : ℝ := 10 + 7 * y
  have hp5 : 0 < p5 := by dsimp [p5]; linarith
  have hp10 : 0 < p10 := by dsimp [p10]; linarith
  -- Derive universal `m = N - t ≥ 0` relation from `saddleRHS n s z = t`
  set m : ℝ := ((n - 1 - s : ℕ) : ℝ) - (t : ℝ)
  have hm_nn : 0 ≤ m := by dsimp [m]; exact sub_nonneg.mpr (Nat.cast_le.mpr hN)
  have ht_saddle_eq : 25 * p10 * (t : ℝ) =
      (25 + 8 * y ^ 2) * (s : ℝ) * p5 + 8 * y ^ 2 * p10 * m := by
    rw [saddleRHS_eq] at hsad
    have h17 : (1 + 7 * z) = p5 / 5 := by dsimp [p5, y]; ring
    have h27 : (2 + 7 * z) = p10 / 5 := by dsimp [p10, y]; ring
    have h8z : 8 * z ^ 2 = 8 * y ^ 2 / 25 := by dsimp [y]; ring
    rw [h17, h27, h8z] at hsad
    have h1 : (s : ℝ) * (p5 / 5 / (p10 / 5)) +
        ((n - 1 - s : ℕ) : ℝ) * (8 * y ^ 2 / 25 / (1 + 8 * y ^ 2 / 25)) =
        ((s : ℝ) * p5 * (25 + 8 * y ^ 2) + ((n - 1 - s : ℕ) : ℝ) * (8 * y ^ 2) * p10) /
          (p10 * (25 + 8 * y ^ 2)) := by
      field_simp [hp10.ne', show 25 + 8 * y ^ 2 ≠ 0 by positivity]
    rw [h1] at hsad
    have hclear := ((div_eq_iff (show p10 * (25 + 8 * y ^ 2) ≠ 0 by positivity)).mp hsad).symm
    dsimp only [m]; linarith
  -- Universal `-steinU > 0` for all `s ≥ 1`
  have ht_saddle_eq' : 25 * (10 + 7 * y) * (t : ℝ) =
      (25 + 8 * y ^ 2) * (s : ℝ) * (5 + 7 * y) + 8 * y ^ 2 * (10 + 7 * y) * m := ht_saddle_eq
  have hnegU : 0 < -steinU (5 * z) (s : ℝ) (t : ℝ) :=
    cert_univ_negU hy0 hy1 hm_nn (Nat.one_le_cast.mpr hs1) ht_saddle_eq'
  -- Split into Branch 2 (`s < t`), Branch 1 (`t ≤ s < 2t ∧ 4 ≤ t`), and 9 small triples (`t ≤ 3`)
  by_cases hst : s < t
  · -- Branch 2: `1 ≤ s < t`, `min s t = s`
    have hst_r : (s : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hst
    refine bridge_of_stein_signs ht hs1 hN hz_pos hz5 hsad hnegU
      (cert_B2_Delta hy0 hy1 (Nat.one_le_cast.mpr hs1) hst_r) ?_
    rw [min_eq_left hst.le]
    exact cert_B2_Ls hy0 hy1 (Nat.one_le_cast.mpr hs1) hst_r
  · push Not at hst
    by_cases ht4 : 4 ≤ t
    · -- Branch 1: `4 ≤ t ≤ s < 2 * t`, `min s t = t`, `s ≥ 2`
      refine bridge_of_stein_signs ht hs1 hN hz_pos hz5 hsad hnegU
        (cert_univ_Delta hy0 hy1 hm_nn (by exact_mod_cast (by omega : 2 ≤ s)) ht_saddle_eq') ?_
      rw [min_eq_right hst]
      by_cases hu3 : t + 3 ≤ s
      · exact cert_B1_Lt_u3 hy0 hy1 (by exact_mod_cast hu3) (by exact_mod_cast hlt2t)
      · have hcases : s = t ∨ s = t + 1 ∨ s = t + 2 := by omega
        have ht4_r : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
        rcases hcases with rfl | rfl | rfl
        · exact cert_B1_Lt_u0 hy0 hy1 ht4_r
        · simpa only [Nat.cast_add, Nat.cast_one] using cert_B1_Lt_u1 hy0 hy1 ht4_r
        · simpa only [Nat.cast_add, Nat.cast_ofNat] using cert_B1_Lt_u2 hy0 hy1 ht4_r
    · -- Remaining 9 small finite triples: `t ∈ {1, 2, 3}`, `IsBridgeWindow t n`, `t ≤ s < 2 * t`
      exact qutrit_bridge_small hwin (by omega) hst hlt2t hz0 hsad

end Theorem3

end Papers.arxiv_2606_22538
