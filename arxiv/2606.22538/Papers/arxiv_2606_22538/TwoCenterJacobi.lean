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
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

/-!
# Length Monotonicity, Finite-`t` Riccati Bounds, and Node–Edge Comparison

This module develops the analytical and combinatorial machinery underlying Theorems 1 and 2 of
Yu-Xuan Zhang and Jing-Ling Chen, *"The Quantum Hamming Bound in Arbitrary Local Dimension"*
(`arXiv:2606.22538`):

1. **Geometric-series volume bounds**: exact adjacent sphere-volume ratios and upper bounds on
   `TauCeti.hammingBallVolume` and `twoBallInter`.
2. **Newton log-concavity and length monotonicity**: real-rootedness of the Krawtchouk generating
   polynomial implies $P_k^2 \ge P_{k-1} P_{k+1}$, monotonicity of $L_{t-1}/L_t$ in separation `s`,
   and monotonicity of `twoCenterRatio Q n t s` in block length `n` (`twoCenterRatio_le_of_le_n`).
3. **Finite-`t` Riccati comparison**: the three-term Krawtchouk recurrence yields an exact rational
   Riccati barrier $u_1 = t (B^2 - 2 A t) / (B (B^2 - 3 A t))$ certifying $L_t^{(Q,n)} > 0$
   and the lower bound $L_t^{(Q,n)}(s+1)/L_t^{(Q,n)}(s) \ge (1 - u)/(1 + (Q-1)u)$.

## Main results

* `Papers.arxiv_2606_22538.hammingBallVolume_le_geom`
* `Papers.arxiv_2606_22538.krawtchouk_log_concave`
* `Papers.arxiv_2606_22538.twoCenterRatio_le_of_le_n`
* `Papers.arxiv_2606_22538.krawtchouk_riccati_bound`
* `Papers.arxiv_2606_22538.krawtchouk_riccati_u1`
* `Papers.arxiv_2606_22538.lloydSum_succ_s_ratio_of_riccati`
-/

public section

namespace Papers.arxiv_2606_22538

open Finset Polynomial

/-! ### 1. Geometric-Series and Ratio Bounds on Ball Volumes -/

section VolumeBounds

/-- Adjacent sphere-volume identity: for `1 ≤ Q` and `1 ≤ k ≤ m`,
`((m - k + 1) * (Q - 1)) * M_{k - 1}(m) = k * M_k(m)`. -/
theorem hammingSphereVolume_prev_eq {Q m k : ℕ} (hQ : 1 ≤ Q) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (((m - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) *
        (TauCeti.hammingSphereVolume Q m (k - 1) : ℝ) =
      (k : ℝ) * (TauCeti.hammingSphereVolume Q m k : ℝ) := by
  have hnat : (m - k + 1) * (Q - 1) * TauCeti.hammingSphereVolume Q m (k - 1) =
      k * TauCeti.hammingSphereVolume Q m k := by
    simp only [TauCeti.hammingSphereVolume_def]
    have hch := Nat.choose_succ_right_eq m (k - 1)
    have hk_eq : k - 1 + 1 = k := by omega
    have hsub : m - (k - 1) = m - k + 1 := by omega
    rw [hk_eq, hsub] at hch
    have hpow : (Q - 1) ^ k = (Q - 1) * (Q - 1) ^ (k - 1) := by
      conv_lhs => rw [← hk_eq, pow_succ']
    rw [hpow]
    calc (m - k + 1) * (Q - 1) * (m.choose (k - 1) * (Q - 1) ^ (k - 1))
        = (m.choose (k - 1) * (m - k + 1)) * ((Q - 1) * (Q - 1) ^ (k - 1)) := by ring
      _ = (m.choose k * k) * ((Q - 1) * (Q - 1) ^ (k - 1)) := by rw [← hch]
      _ = k * (m.choose k * ((Q - 1) * (Q - 1) ^ (k - 1))) := by ring
  have hreal : (((m - k + 1) * (Q - 1) * TauCeti.hammingSphereVolume Q m (k - 1) : ℕ) : ℝ) =
      ((k * TauCeti.hammingSphereVolume Q m k : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hQ, Nat.cast_one] at hreal
  exact hreal

/-- Monotonicity of the adjacent sphere ratio `j / ((m - j + 1) * (Q - 1))` in `j ≤ k ≤ m`. -/
theorem sphereRatio_mono {Q m j k : ℕ} (hQ : 2 ≤ Q) (hjk : j ≤ k) (hkm : k ≤ m) :
    (j : ℝ) / (((m - j + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤
      (k : ℝ) / (((m - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
  have h1 : (0 : ℝ) < ((m - j + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) := by positivity
  have h2 : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have hle_jk : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  have hle_sub : ((m - k + 1 : ℕ) : ℝ) ≤ ((m - j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hprod : (j : ℝ) * ((m - k + 1 : ℕ) : ℝ) ≤ (k : ℝ) * ((m - j + 1 : ℕ) : ℝ) :=
    mul_le_mul hle_jk hle_sub (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  nlinarith

/-- Geometric-series upper bound on `TauCeti.hammingBallVolume`: if `2 ≤ Q`, `k ≤ m`, and
`k / ((m - k + 1) * (Q - 1)) ≤ θ`, then `(1 - θ) * V_k^{(Q)}(m) ≤ M_k^{(Q)}(m)`. -/
theorem hammingBallVolume_le_geom {Q m k : ℕ} {θ : ℝ}
    (hQ : 2 ≤ Q) (hkm : k ≤ m)
    (hθ_ge : (k : ℝ) / (((m - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤ θ) :
    (1 - θ) * (TauCeti.hammingBallVolume Q m k : ℝ) ≤
      (TauCeti.hammingSphereVolume Q m k : ℝ) := by
  induction k with
  | zero =>
    simp only [TauCeti.hammingBallVolume_zero_right, TauCeti.hammingSphereVolume_zero_right,
      Nat.cast_one, mul_one]
    have hθ0 : 0 ≤ θ := by
      have h0 : (0 : ℝ) = (0 : ℕ) / (((m - 0 + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) := by simp
      linarith
    linarith
  | succ k ih =>
    have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
    have hden_pos : (0 : ℝ) < ((m - (k + 1) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) := by positivity
    have hθ_k : (k : ℝ) / (((m - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤ θ :=
      (sphereRatio_mono hQ (Nat.le_succ k) hkm).trans hθ_ge
    have hih := ih (by omega) hθ_k
    have hratio := hammingSphereVolume_prev_eq (Q := Q) (m := m) (k := k + 1) (by omega)
      (Nat.succ_pos k) hkm
    simp only [Nat.add_sub_cancel] at hratio
    have hMprev : (TauCeti.hammingSphereVolume Q m k : ℝ) ≤
        θ * (TauCeti.hammingSphereVolume Q m (k + 1) : ℝ) := by
      have h1 : (TauCeti.hammingSphereVolume Q m k : ℝ) =
          (((k + 1 : ℕ) : ℝ) / (((m - (k + 1) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))) *
            (TauCeti.hammingSphereVolume Q m (k + 1) : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
        linarith
      rw [h1]
      exact mul_le_mul_of_nonneg_right hθ_ge (Nat.cast_nonneg _)
    rw [TauCeti.hammingBallVolume_succ, Nat.cast_add]
    linarith

/-- Adjacent ball-volume ratio bound: for `2 ≤ Q` and `1 ≤ k ≤ m`,
`((m - k + 1) * (Q - 1)) * V_{k - 1}^{(Q)}(m) ≤ k * V_k^{(Q)}(m)`. -/
theorem hammingBallVolume_prev_le {Q m k : ℕ} (hQ : 2 ≤ Q) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (((m - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) *
        (TauCeti.hammingBallVolume Q m (k - 1) : ℝ) ≤
      (k : ℝ) * (TauCeti.hammingBallVolume Q m k : ℝ) := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one] at hk'
  subst hk'
  simp only [Nat.add_sub_cancel, TauCeti.hammingBallVolume_eq_sum_hammingSphereVolume, Nat.cast_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_range_succ']
  have hterm : ∀ j ∈ Finset.range (k' + 1),
      (((m - (k' + 1) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) *
          (TauCeti.hammingSphereVolume Q m j : ℝ) ≤
        ((k' + 1 : ℕ) : ℝ) * (TauCeti.hammingSphereVolume Q m (j + 1) : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have heq := hammingSphereVolume_prev_eq (Q := Q) (m := m) (k := j + 1) (by omega)
      (Nat.succ_pos j) (by omega)
    simp only [Nat.add_sub_cancel] at heq
    have h1 : (((m - (k' + 1) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤
        (((m - (j + 1) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) := by
      refine mul_le_mul_of_nonneg_right ?_ hQ1.le
      exact Nat.cast_le.mpr (by omega)
    have h2 : ((j + 1 : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hM1 : (0 : ℝ) ≤ (TauCeti.hammingSphereVolume Q m j : ℝ) := Nat.cast_nonneg _
    have hM2 : (0 : ℝ) ≤ (TauCeti.hammingSphereVolume Q m (j + 1) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  have h0_nn : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) * (TauCeti.hammingSphereVolume Q m 0 : ℝ) := by
    positivity
  linarith

/-- Two-center intersection radius-ratio bound: for `2 ≤ Q`, `1 ≤ t`, `2 * t ≤ n`, `s ≤ n`,
`((n - t) * (Q - 1)) * c_{t - 1}^{(Q)}(n, s) ≤ t * c_t^{(Q)}(n, s)`. -/
theorem twoBallInter_prev_le {Q n t s : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) (h2t : 2 * t ≤ n)
    (hsn : s ≤ n) :
    (((n - t : ℕ) : ℝ) * ((Q : ℝ) - 1)) * (twoBallInter Q n (t - 1) s : ℝ) ≤
      (t : ℝ) * (twoBallInter Q n t s : ℝ) := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
  simp only [twoBallInter_eq_asym, twoBallInterAsym_eq_sum, Nat.cast_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  rw [Finset.mem_range] at ha hb
  by_cases h0 : s ≤ t - 1 + a ∧ s ≤ t - 1 + b
  · have h1 : s ≤ t + a ∧ s ≤ t + b := by omega
    simp only [h0, h1, and_self, ↓reduceIte, Nat.cast_mul]
    set k : ℕ := min (t + a - s) (t + b - s)
    have hk_pos : 1 ≤ k := by dsimp [k]; omega
    have hk_sub : min (t - 1 + a - s) (t - 1 + b - s) = k - 1 := by dsimp [k]; omega
    have hkm : k ≤ n - s := by dsimp [k]; omega
    rw [hk_sub]
    have hV := hammingBallVolume_prev_le (Q := Q) (m := n - s) (k := k) hQ hk_pos hkm
    -- Check `k * (n - t) ≤ t * (n - s - k + 1)`
    have h2min : 2 * min a b ≤ s := by omega
    have hk_eq : k = t + min a b - s := by dsimp [k]; omega
    have hcross_nat : k * (n - t) ≤ t * (n - s - k + 1) := by
      have hts : t * s ≤ (s - min a b) * n + t := by
        have h1' : s ≤ 2 * (s - min a b) := by omega
        nlinarith
      have h1' : k + (s - min a b) = t := by omega
      have h2' : n - s - k + 1 = (n - t) + (1 - 0) - min a b + 0 := by omega
      zify [show t ≤ n by omega, show k ≤ n - s by omega, show s ≤ n by omega,
        show min a b ≤ s by omega] at hts h1' ⊢
      nlinarith
    have hcross : (k : ℝ) * ((n - t : ℕ) : ℝ) ≤ (t : ℝ) * ((n - s - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcross_nat
    have hW_nn : (0 : ℝ) ≤ (s.choose a : ℝ) * ((s - a).choose b : ℝ) *
        (((Q - 2) ^ (s - a - b) : ℕ) : ℝ) := by positivity
    have hV0_nn : (0 : ℝ) ≤ (TauCeti.hammingBallVolume Q (n - s) (k - 1) : ℝ) := Nat.cast_nonneg _
    have hden_pos : (0 : ℝ) < ((n - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) := by
      have : 1 ≤ n - s - k + 1 := by omega
      positivity
    have hstep : (((n - t : ℕ) : ℝ) * ((Q : ℝ) - 1)) *
        (TauCeti.hammingBallVolume Q (n - s) (k - 1) : ℝ) ≤
        (t : ℝ) * (TauCeti.hammingBallVolume Q (n - s) k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hV (Nat.cast_nonneg (α := ℝ) (n - t))
      have hmul2 := mul_le_mul_of_nonneg_left hcross
        (mul_nonneg hQ1.le hV0_nn)
      have hden_pos' : (0 : ℝ) < ((n - s - k + 1 : ℕ) : ℝ) := by positivity
      -- Multiply both sides by `(n - s - k + 1) > 0`.
      have hgoal_mul : ((n - s - k + 1 : ℕ) : ℝ) *
          ((((n - t : ℕ) : ℝ) * ((Q : ℝ) - 1)) *
            (TauCeti.hammingBallVolume Q (n - s) (k - 1) : ℝ)) ≤
          ((n - s - k + 1 : ℕ) : ℝ) *
            ((t : ℝ) * (TauCeti.hammingBallVolume Q (n - s) k : ℝ)) := by
        calc ((n - s - k + 1 : ℕ) : ℝ) *
              ((((n - t : ℕ) : ℝ) * ((Q : ℝ) - 1)) *
                (TauCeti.hammingBallVolume Q (n - s) (k - 1) : ℝ))
            = ((n - t : ℕ) : ℝ) * ((((n - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) *
                (TauCeti.hammingBallVolume Q (n - s) (k - 1) : ℝ)) := by ring
          _ ≤ ((n - t : ℕ) : ℝ) * ((k : ℝ) * (TauCeti.hammingBallVolume Q (n - s) k : ℝ)) :=
              mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)
          _ = ((k : ℝ) * ((n - t : ℕ) : ℝ)) * (TauCeti.hammingBallVolume Q (n - s) k : ℝ) := by
              ring
          _ ≤ ((t : ℝ) * ((n - s - k + 1 : ℕ) : ℝ)) *
                (TauCeti.hammingBallVolume Q (n - s) k : ℝ) :=
              mul_le_mul_of_nonneg_right hcross (Nat.cast_nonneg _)
          _ = ((n - s - k + 1 : ℕ) : ℝ) *
                ((t : ℝ) * (TauCeti.hammingBallVolume Q (n - s) k : ℝ)) := by ring
      exact le_of_mul_le_mul_left hgoal_mul hden_pos'
    have hmulW := mul_le_mul_of_nonneg_left hstep hW_nn
    linarith
  · simp only [h0, ↓reduceIte, Nat.cast_zero, mul_zero]
    positivity

end VolumeBounds

/-! ### 2. Newton Log-Concavity and Length Monotonicity -/

section LengthMonotonicity

private lemma natDegree_derivative_real {p : ℝ[X]} (hp : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  have hle : p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
  have hne : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega]
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hp; omega
    have hdeg_ne : ((p.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero hlc hdeg_ne
  have hge : p.natDegree - 1 ≤ p.derivative.natDegree := Polynomial.le_natDegree_of_ne_zero hne
  omega

private lemma natDegree_iterate_derivative_real {p : ℝ[X]} {m : ℕ} (hm : m ≤ p.natDegree) :
    (derivative^[m] p).natDegree = p.natDegree - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 : (derivative^[m] p).natDegree = p.natDegree - m := ih (by omega)
    rw [natDegree_derivative_real (by omega), h1]
    omega

private lemma coeff_iterate_derivative_real (p : ℝ[X]) (m k : ℕ) :
    (derivative^[m] p).coeff k = ((k + m).descFactorial m : ℝ) * p.coeff (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (k + 1)]
    have hdesc : (k + (m + 1)).descFactorial (m + 1) =
        (k + 1) * (k + 1 + m).descFactorial m := by
      have h1 : k + (m + 1) = (k + 1 + m) := by omega
      rw [h1, Nat.descFactorial_succ]
      have h2 : k + 1 + m - m = k + 1 := by omega
      rw [h2, mul_comm]
    rw [hdesc, show k + 1 + m = k + (m + 1) by omega]
    push_cast; ring

private lemma splits_derivative_real {p : ℝ[X]} (hp : p.Splits) : p.derivative.Splits := by
  by_cases hdeg : p.natDegree ≤ 1
  · exact Polynomial.Splits.of_natDegree_le_one
      ((Polynomial.natDegree_derivative_le p).trans (by omega))
  · have hdeg1 : 1 ≤ p.natDegree := by omega
    have hdp_deg : p.derivative.natDegree = p.natDegree - 1 := natDegree_derivative_real hdeg1
    have hroots_p : p.roots.card = p.natDegree := Polynomial.splits_iff_card_roots.mp hp
    have hrolle := Polynomial.card_roots_le_derivative p
    have hle := Polynomial.card_roots' p.derivative
    exact Polynomial.splits_iff_card_roots.mpr (by omega)

private lemma splits_iterate_derivative_real {p : ℝ[X]} (hp : p.Splits) (m : ℕ) :
    (derivative^[m] p).Splits := by
  induction m with
  | zero => simpa using hp
  | succ m ih => rw [Function.iterate_succ_apply']; exact splits_derivative_real ih

private lemma discr_nonneg_of_splits_deg_two {h : ℝ[X]} (hs : h.Splits) (hdeg : h.natDegree = 2) :
    0 ≤ (h.coeff 1) ^ 2 - 4 * h.coeff 2 * h.coeff 0 := by
  have hcard : h.roots.card = 2 := by rw [Polynomial.splits_iff_card_roots.mp hs, hdeg]
  obtain ⟨r₁, r₂, hr⟩ := Multiset.card_eq_two.mp hcard
  have heq := hs.eq_prod_roots
  simp only [hr, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at heq
  set a : ℝ := h.leadingCoeff
  have heq' : h = C a * X ^ 2 + C (-a * (r₁ + r₂)) * X + C (a * (r₁ * r₂)) := by
    rw [heq]; simp only [map_mul, map_neg, map_add]; ring
  have hc0 : h.coeff 0 = a * (r₁ * r₂) := by rw [heq']; simp
  have hc1 : h.coeff 1 = -a * (r₁ + r₂) := by rw [heq']; simp
  have hc2 : h.coeff 2 = a := by rw [← hdeg]; rfl
  rw [hc0, hc1, hc2]
  have : (-a * (r₁ + r₂)) ^ 2 - 4 * a * (a * (r₁ * r₂)) = (a * (r₁ - r₂)) ^ 2 := by ring
  rw [this]
  exact sq_nonneg _

private lemma splits_reverse_of_splits {p : ℝ[X]} (hp : p.Splits) : p.reverse.Splits := by
  have heq := hp.eq_prod_roots
  have hrev_prod : ∀ s : Multiset ℝ, (s.map (X - C ·)).prod.reverse.Splits := by
    intro s
    refine Multiset.induction_on s ?_ ?_
    · simp only [Multiset.map_zero, Multiset.prod_zero]
      rw [show (1 : ℝ[X]) = C 1 from rfl, Polynomial.reverse_C]
      exact Polynomial.Splits.C 1
    · intro a s ih
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain]
      refine Polynomial.Splits.mul ?_ ih
      refine Polynomial.Splits.of_natDegree_le_one ?_
      exact (Polynomial.reverse_natDegree_le (X - C a)).trans (by compute_degree!)
  rw [heq, Polynomial.reverse_mul_of_domain, Polynomial.reverse_C]
  exact (Polynomial.Splits.C _).mul (hrev_prod p.roots)

private lemma krawtchouk_gen_real (Q m w : ℕ) :
    let p : ℝ[X] := (1 + C ((Q : ℝ) - 1) * X) ^ (m - w) * (1 - X) ^ w
    ∀ k : ℕ, p.coeff k = (TauCeti.krawtchouk Q m k w : ℝ) := by
  intro p k
  have hgen := TauCeti.coeff_krawtchouk_generating Q m k w
  have hmap : (((1 + ((Q : ℕ) - 1 : Polynomial ℤ) * X) ^ (m - w) *
      (1 - X) ^ w).map (Int.castRingHom ℝ)) = p := by
    dsimp only [p]
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_natCast, Polynomial.map_one, Polynomial.map_X, map_sub]
  rw [← hgen, ← hmap, Polynomial.coeff_map]
  rfl

/-- **Newton log-concavity of Krawtchouk evaluations**: for every `Q ≥ 2`, `w ≤ m`, and `1 ≤ k`,
$P_{k - 1}^{(Q)}(w; m) P_{k + 1}^{(Q)}(w; m) \le P_k^{(Q)}(w; m)^2$. -/
theorem krawtchouk_log_concave {Q m w k : ℕ} (hQ : 2 ≤ Q) (hwm : w ≤ m) (hk : 1 ≤ k) :
    (TauCeti.krawtchouk Q m (k - 1) w : ℝ) * (TauCeti.krawtchouk Q m (k + 1) w : ℝ) ≤
      (TauCeti.krawtchouk Q m k w : ℝ) ^ 2 := by
  let p : ℝ[X] := (1 + C ((Q : ℝ) - 1) * X) ^ (m - w) * (1 - X) ^ w
  have hcoeff : ∀ j, p.coeff j = (TauCeti.krawtchouk Q m j w : ℝ) := krawtchouk_gen_real Q m w
  rw [← hcoeff (k - 1), ← hcoeff (k + 1), ← hcoeff k]
  have hQ1 : ((Q : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
  have hdeg1 : (1 + C ((Q : ℝ) - 1) * X : ℝ[X]).natDegree = 1 := by
    have hle : (1 + C ((Q : ℝ) - 1) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    have hge : 1 ≤ (1 + C ((Q : ℝ) - 1) * X : ℝ[X]).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
        simpa using hQ1)
    omega
  have hdeg2 : (1 - X : ℝ[X]).natDegree = 1 := by
    compute_degree!
  have hne1 : (1 + C ((Q : ℝ) - 1) * X : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg natDegree h; rw [hdeg1, natDegree_zero] at this; exact one_ne_zero this
  have hne2 : (1 - X : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg natDegree h; rw [hdeg2, natDegree_zero] at this; exact one_ne_zero this
  have hpdeg : p.natDegree = m := by
    dsimp only [p]
    rw [natDegree_mul (pow_ne_zero _ hne1) (pow_ne_zero _ hne2),
      natDegree_pow, natDegree_pow, hdeg1, hdeg2]
    omega
  by_cases hkm : k + 1 ≤ m
  · have hp_splits : p.Splits :=
      ((Polynomial.Splits.of_natDegree_le_one (by rw [hdeg1])).pow _).mul
        ((Polynomial.Splits.of_natDegree_le_one (by rw [hdeg2])).pow _)
    let q : ℝ[X] := derivative^[k - 1] p
    have hq_splits : q.Splits := splits_iterate_derivative_real hp_splits (k - 1)
    have hq_deg : q.natDegree = m - (k - 1) := by
      dsimp only [q]
      rw [natDegree_iterate_derivative_real (by rw [hpdeg]; omega), hpdeg]
    by_cases hq0 : q.coeff 0 = 0
    · have hpk : p.coeff (k - 1) = 0 := by
        rw [coeff_iterate_derivative_real, zero_add] at hq0
        have hdesc : ((k - 1).descFactorial (k - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr le_rfl).ne'
        exact (mul_eq_zero.mp hq0).resolve_left hdesc
      rw [hpk, zero_mul]
      exact sq_nonneg _
    · have hr_splits : q.reverse.Splits := splits_reverse_of_splits hq_splits
      have htrail : q.natTrailingDegree = 0 :=
        Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hq0)
      have hr_deg : q.reverse.natDegree = m - (k - 1) := by
        rw [Polynomial.reverse_natDegree, htrail, Nat.sub_zero, hq_deg]
      set d : ℕ := m - (k - 1)
      have hd2 : 2 ≤ d := by omega
      let h : ℝ[X] := derivative^[d - 2] q.reverse
      have hh_splits : h.Splits := splits_iterate_derivative_real hr_splits (d - 2)
      have hh_deg : h.natDegree = 2 := by
        dsimp only [h]
        rw [natDegree_iterate_derivative_real (by rw [hr_deg]; omega), hr_deg]
        omega
      have hh_disc : 0 ≤ (h.coeff 1) ^ 2 - 4 * h.coeff 2 * h.coeff 0 :=
        discr_nonneg_of_splits_deg_two hh_splits hh_deg
      -- Compute h.coeff 0, h.coeff 1, h.coeff 2 in terms of p.coeff (k-1), p.coeff k, p.coeff (k+1)
      have hrev_coeff : ∀ j ≤ d, q.reverse.coeff j = q.coeff (d - j) := fun j hj ↦ by
        rw [Polynomial.coeff_reverse, hq_deg, Polynomial.revAt_le hj]
      have hc0 : h.coeff 0 = ((d - 2).descFactorial (d - 2) : ℝ) *
          (((k + 1).descFactorial (k - 1) : ℝ) * p.coeff (k + 1)) := by
        dsimp only [h]
        rw [coeff_iterate_derivative_real, zero_add, hrev_coeff (d - 2) (by omega),
          show d - (d - 2) = 2 by omega]
        dsimp only [q]
        rw [coeff_iterate_derivative_real, show 2 + (k - 1) = k + 1 by omega]
      have hc1 : h.coeff 1 = ((d - 1).descFactorial (d - 2) : ℝ) *
          ((k.descFactorial (k - 1) : ℝ) * p.coeff k) := by
        dsimp only [h]
        rw [coeff_iterate_derivative_real, show 1 + (d - 2) = d - 1 by omega,
          hrev_coeff (d - 1) (by omega), show d - (d - 1) = 1 by omega]
        dsimp only [q]
        rw [coeff_iterate_derivative_real, show 1 + (k - 1) = k by omega]
      have hc2 : h.coeff 2 = (d.descFactorial (d - 2) : ℝ) *
          (((k - 1).descFactorial (k - 1) : ℝ) * p.coeff (k - 1)) := by
        dsimp only [h]
        rw [coeff_iterate_derivative_real, show 2 + (d - 2) = d by omega,
          hrev_coeff d le_rfl, Nat.sub_self]
        dsimp only [q]
        rw [coeff_iterate_derivative_real, zero_add]
      rw [hc0, hc1, hc2] at hh_disc
      -- Rewrite descending factorials via factorials:
      --   (d-2).descFactorial (d-2) = (d-2)!
      --   (d-1).descFactorial (d-2) = (d-1)!
      --   d.descFactorial (d-2)     = d! / 2  (i.e. 2 * d.descFactorial (d-2) = d * (d-1)!)
      --   (k-1).descFactorial (k-1) = (k-1)!
      --   k.descFactorial (k-1)     = k!
      --   (k+1).descFactorial (k-1) = (k+1)! / 2
      have hd_f0 : (d - 2).descFactorial (d - 2) = (d - 2).factorial := Nat.descFactorial_self _
      have hd_f1 : (d - 1).descFactorial (d - 2) = (d - 1) * (d - 2).factorial := by
        have h1 := Nat.factorial_mul_descFactorial (show d - 2 ≤ d - 1 by omega)
        have hsub : d - 1 - (d - 2) = 1 := by omega
        rw [hsub, Nat.factorial_one, one_mul] at h1
        rw [h1, ← Nat.mul_factorial_pred (show d - 1 ≠ 0 by omega),
          show d - 1 - 1 = d - 2 by omega]
      have hd_f2 : 2 * d.descFactorial (d - 2) = d * (d - 1) * (d - 2).factorial := by
        have h1 := Nat.factorial_mul_descFactorial (show d - 2 ≤ d by omega)
        have hsub : d - (d - 2) = 2 := by omega
        rw [hsub, Nat.factorial_two] at h1
        rw [h1, ← Nat.mul_factorial_pred (show d ≠ 0 by omega),
          ← Nat.mul_factorial_pred (show d - 1 ≠ 0 by omega),
          show d - 1 - 1 = d - 2 by omega]
        ring
      have hk_f0 : (k - 1).descFactorial (k - 1) = (k - 1).factorial := Nat.descFactorial_self _
      have hk_f1 : k.descFactorial (k - 1) = k * (k - 1).factorial := by
        have h1 := Nat.factorial_mul_descFactorial (show k - 1 ≤ k by omega)
        have hsub : k - (k - 1) = 1 := by omega
        rw [hsub, Nat.factorial_one, one_mul] at h1
        rw [h1, ← Nat.mul_factorial_pred (show k ≠ 0 by omega)]
      have hk_f2 : 2 * (k + 1).descFactorial (k - 1) = (k + 1) * k * (k - 1).factorial := by
        have h1 := Nat.factorial_mul_descFactorial (show k - 1 ≤ k + 1 by omega)
        have hsub : k + 1 - (k - 1) = 2 := by omega
        rw [hsub, Nat.factorial_two] at h1
        rw [h1, Nat.factorial_succ, ← Nat.mul_factorial_pred (show k ≠ 0 by omega)]
        ring
      have hfd : (d.descFactorial (d - 2) : ℝ) * ((d - 2).descFactorial (d - 2) : ℝ) * 2 =
          (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ((d - 2).factorial : ℝ) ^ 2 := by
        have : (2 * d.descFactorial (d - 2) * (d - 2).descFactorial (d - 2) : ℕ) =
            d * (d - 1) * (d - 2).factorial ^ 2 := by
          rw [hd_f2, hd_f0]; ring
        have hcast : ((2 * d.descFactorial (d - 2) * (d - 2).descFactorial (d - 2) : ℕ) : ℝ) =
            ((d * (d - 1) * (d - 2).factorial ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hfk : ((k + 1).descFactorial (k - 1) : ℝ) * ((k - 1).descFactorial (k - 1) : ℝ) * 2 =
          ((k + 1 : ℕ) : ℝ) * (k : ℝ) * ((k - 1).factorial : ℝ) ^ 2 := by
        have : (2 * (k + 1).descFactorial (k - 1) * (k - 1).descFactorial (k - 1) : ℕ) =
            (k + 1) * k * (k - 1).factorial ^ 2 := by
          rw [hk_f2, hk_f0]; ring
        have hcast : ((2 * (k + 1).descFactorial (k - 1) * (k - 1).descFactorial (k - 1) : ℕ) : ℝ) =
            (((k + 1) * k * (k - 1).factorial ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat] at hcast
        linarith
      have hdisc_simp :
          (((d - 2).factorial : ℝ) ^ 2 * ((k - 1).factorial : ℝ) ^ 2) *
            (((d - 1 : ℕ) : ℝ) * (k : ℝ)) *
            (((d - 1 : ℕ) : ℝ) * (k : ℝ) * (p.coeff k) ^ 2 -
              (d : ℝ) * ((k + 1 : ℕ) : ℝ) * (p.coeff (k - 1) * p.coeff (k + 1))) ≥ 0 := by
        have hfd1 : ((d - 1).descFactorial (d - 2) : ℝ) =
            ((d - 1 : ℕ) : ℝ) * ((d - 2).factorial : ℝ) := by exact_mod_cast hd_f1
        have hfk1 : (k.descFactorial (k - 1) : ℝ) =
            (k : ℝ) * ((k - 1).factorial : ℝ) := by exact_mod_cast hk_f1
        have h4 : 4 * ((d.descFactorial (d - 2) : ℝ) *
              (((k - 1).descFactorial (k - 1) : ℝ) * p.coeff (k - 1))) *
              (((d - 2).descFactorial (d - 2) : ℝ) *
                (((k + 1).descFactorial (k - 1) : ℝ) * p.coeff (k + 1))) =
            ((d.descFactorial (d - 2) : ℝ) * ((d - 2).descFactorial (d - 2) : ℝ) * 2) *
              (((k + 1).descFactorial (k - 1) : ℝ) * ((k - 1).descFactorial (k - 1) : ℝ) * 2) *
              (p.coeff (k - 1) * p.coeff (k + 1)) := by ring
        rw [h4, hfd, hfk, hfd1, hfk1] at hh_disc
        linarith
      have hfac_pos : (0 : ℝ) <
          (((d - 2).factorial : ℝ) ^ 2 * ((k - 1).factorial : ℝ) ^ 2) *
            (((d - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hf1 : (0 : ℝ) < ((d - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hf2 : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        positivity
      have hnewton : (d : ℝ) * ((k + 1 : ℕ) : ℝ) * (p.coeff (k - 1) * p.coeff (k + 1)) ≤
          ((d - 1 : ℕ) : ℝ) * (k : ℝ) * (p.coeff k) ^ 2 := by
        nlinarith
      have hcoeff_lt : ((d - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (d : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        have h1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
        have h2 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) (d - 1), Nat.cast_nonneg (α := ℝ) k]
      have hdk_pos : (0 : ℝ) < (d : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
      by_cases hprod : 0 ≤ p.coeff (k - 1) * p.coeff (k + 1)
      · nlinarith [sq_nonneg (p.coeff k)]
      · linarith [sq_nonneg (p.coeff k)]
  · have hzero : p.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hpdeg]; omega)
    rw [hzero, mul_zero]
    exact sq_nonneg _

/-- Monotonicity of the Lloyd ratio `L_{t - 1}^{(Q, n)}(s) / L_t^{(Q, n)}(s)` in separation `s`. -/
theorem lloydSum_ratio_mono_s {Q n t s : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) (hs1 : 1 ≤ s)
    (hsn : s + 1 ≤ n) (hL1 : 0 < lloydSum Q n t s) (hL2 : 0 < lloydSum Q n t (s + 1)) :
    lloydSum Q n (t - 1) s / lloydSum Q n t s ≤
      lloydSum Q n (t - 1) (s + 1) / lloydSum Q n t (s + 1) := by
  rw [div_le_div_iff₀ hL1 hL2]
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp only [Nat.sub_self, lloydSum_zero_t, one_mul]
    rw [lloydSum_succ_s hs1 hsn, lloydSum_zero_t]
    have hL1' : lloydSum Q n 1 s =
        lloydSum Q (n - 1) 1 s + ((Q : ℝ) - 1) * lloydSum Q (n - 1) 0 s := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1]
      exact lloydSum_succ_n hs1 (by omega)
    rw [hL1', lloydSum_zero_t]
    have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ
    linarith
  · obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - 1 ≠ 0)
    have ht_eq : t = t' + 2 := by omega
    rw [ht_eq, show t' + 2 - 1 = t' + 1 by omega]
    have hn_eq : n = (n - 1) + 1 := by omega
    have hLs1 : lloydSum Q n (t' + 2) s =
        lloydSum Q (n - 1) (t' + 2) s + ((Q : ℝ) - 1) * lloydSum Q (n - 1) (t' + 1) s := by
      conv_lhs => rw [hn_eq]; exact lloydSum_succ_n hs1 (by omega)
    have hLs0 : lloydSum Q n (t' + 1) s =
        lloydSum Q (n - 1) (t' + 1) s + ((Q : ℝ) - 1) * lloydSum Q (n - 1) t' s := by
      conv_lhs => rw [hn_eq]; exact lloydSum_succ_n hs1 (by omega)
    have hLsp1 : lloydSum Q n (t' + 2) (s + 1) =
        lloydSum Q (n - 1) (t' + 2) s - lloydSum Q (n - 1) (t' + 1) s :=
      lloydSum_succ_s hs1 hsn
    have hLsp0 : lloydSum Q n (t' + 1) (s + 1) =
        lloydSum Q (n - 1) (t' + 1) s - lloydSum Q (n - 1) t' s :=
      lloydSum_succ_s hs1 hsn
    rw [hLs1, hLs0, hLsp1, hLsp0]
    have hlc := krawtchouk_log_concave (Q := Q) (m := n - 2) (w := s - 1) (k := t' + 1) hQ
      (by omega) (Nat.succ_pos t')
    simp only [Nat.add_sub_cancel] at hlc
    have h1 : lloydSum Q (n - 1) (t' + 2) s =
        (TauCeti.krawtchouk Q (n - 2) (t' + 2) (s - 1) : ℝ) := by
      rw [lloydSum_eq_krawtchouk hs1 (by omega), show n - 1 - 1 = n - 2 by omega]
    have h2 : lloydSum Q (n - 1) (t' + 1) s =
        (TauCeti.krawtchouk Q (n - 2) (t' + 1) (s - 1) : ℝ) := by
      rw [lloydSum_eq_krawtchouk hs1 (by omega), show n - 1 - 1 = n - 2 by omega]
    have h3 : lloydSum Q (n - 1) t' s =
        (TauCeti.krawtchouk Q (n - 2) t' (s - 1) : ℝ) := by
      rw [lloydSum_eq_krawtchouk hs1 (by omega), show n - 1 - 1 = n - 2 by omega]
    rw [h1, h2, h3]
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith

/-- Lower bound on `L_{t - 1}^{(Q, n)}(s) / L_t^{(Q, n)}(s)` from its value at `s = 1`. -/
theorem lloydSum_ratio_ge_one {Q n t s : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) (htn : t + 1 ≤ n)
    (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hL : ∀ r, 1 ≤ r → r ≤ s → 0 < lloydSum Q n t r) :
    (t : ℝ) / (((n - t : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤
      lloydSum Q n (t - 1) s / lloydSum Q n t s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [lloydSum_one (by omega) (by omega), lloydSum_one (by omega) (by omega)]
      have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
      have hch_pos : (0 : ℝ) < ((n - 1).choose t : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hpow_pos : (0 : ℝ) < ((Q : ℝ) - 1) ^ t := pow_pos hQ1 t
      have hden_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) * ((Q : ℝ) - 1) := by
        have : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have heq := hammingSphereVolume_prev_eq (Q := Q) (m := n - 1) (k := t) (by omega) ht
        (by omega)
      simp only [TauCeti.hammingSphereVolume_def, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (show 1 ≤ Q by omega), Nat.cast_one,
        show n - 1 - t + 1 = n - t by omega] at heq
      rw [div_le_div_iff₀ hden_pos (mul_pos hch_pos hpow_pos)]
      linarith
    · have hs1' : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have h1 := ih hs1' (by omega) (fun r hr1 hrs ↦ hL r hr1 (by omega))
      have h2 := lloydSum_ratio_mono_s hQ ht hs1' hsn (hL s hs1' (by omega)) (hL (s + 1) hs1 le_rfl)
      exact h1.trans h2

/-- Upper bound on the adjacent Lloyd ratio `L_t^{(Q, n)}(s + 1) / L_t^{(Q, n)}(s)` from `s = 1`. -/
theorem lloydSum_succ_s_le_ratio_one {Q n t s : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) (htn : t + 2 ≤ n)
    (hs1 : 1 ≤ s) (hsn : s + 1 ≤ n)
    (hLprev : ∀ r, 1 ≤ r → r ≤ s → 0 < lloydSum Q (n - 1) t r) :
    0 < lloydSum Q n t s ∧
      lloydSum Q n t (s + 1) / lloydSum Q n t s ≤
        (1 - (t : ℝ) / (((n - 1 - t : ℕ) : ℝ) * ((Q : ℝ) - 1))) /
          (1 + ((Q : ℝ) - 1) * ((t : ℝ) / (((n - 1 - t : ℕ) : ℝ) * ((Q : ℝ) - 1)))) := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
  have hr_ge := lloydSum_ratio_ge_one (Q := Q) (n := n - 1) (t := t) (s := s) hQ ht (by omega)
    hs1 (by omega) hLprev
  set r₁ : ℝ := (t : ℝ) / (((n - 1 - t : ℕ) : ℝ) * ((Q : ℝ) - 1))
  have hr1_pos : 0 < r₁ := by
    dsimp [r₁]
    have : (0 : ℝ) < ((n - 1 - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hLpos_prev : 0 < lloydSum Q (n - 1) t s := hLprev s hs1 le_rfl
  set r : ℝ := lloydSum Q (n - 1) (t - 1) s / lloydSum Q (n - 1) t s
  have hr_pos : 0 < r := hr1_pos.trans_le hr_ge
  have hLcurr : lloydSum Q n t s = lloydSum Q (n - 1) t s * (1 + ((Q : ℝ) - 1) * r) := by
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_eq_add_one] at ht'; subst ht'
    have hn1 : n = (n - 1) + 1 := by omega
    have hrec : lloydSum Q n (t' + 1) s =
        lloydSum Q (n - 1) (t' + 1) s + ((Q : ℝ) - 1) * lloydSum Q (n - 1) t' s := by
      conv_lhs => rw [hn1]; exact lloydSum_succ_n hs1 (by omega)
    rw [hrec]
    dsimp only [r]; simp only [Nat.add_sub_cancel]
    field_simp [hLpos_prev.ne']
  have hLnext : lloydSum Q n t (s + 1) = lloydSum Q (n - 1) t s * (1 - r) := by
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_eq_add_one] at ht'; subst ht'
    rw [lloydSum_succ_s hs1 hsn]
    dsimp only [r]; simp only [Nat.add_sub_cancel]
    field_simp [hLpos_prev.ne']
  have hLcurr_pos : 0 < lloydSum Q n t s := by
    rw [hLcurr]; exact mul_pos hLpos_prev (by nlinarith)
  refine ⟨hLcurr_pos, ?_⟩
  rw [hLnext, hLcurr, mul_div_mul_left _ _ hLpos_prev.ne',
    div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

/-- One-step length monotonicity of `twoCenterRatio`: for `2 ≤ Q`, `1 ≤ t`, `2 * t ≤ n`,
`1 ≤ s ≤ n`, if `L_t^{(Q, n)}(r) > 0` for all `1 ≤ r ≤ s`, then `L_t^{(Q, n + 1)}(s) > 0` and
`R_{Q; n + 1, t}(s) ≤ R_{Q; n, t}(s)`. -/
theorem twoCenterRatio_succ_n_le {Q n t s : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) (h2t : 2 * t ≤ n)
    (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hL : ∀ r, 1 ≤ r → r ≤ s → 0 < lloydSum Q n t r) :
    0 < lloydSum Q (n + 1) t s ∧ twoCenterRatio Q (n + 1) t s ≤ twoCenterRatio Q n t s := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
  have hLpos : 0 < lloydSum Q n t s := hL s hs1 le_rfl
  have hrL := lloydSum_ratio_ge_one hQ ht (by omega) hs1 hsn hL
  set αL : ℝ := ((Q : ℝ) - 1) * (lloydSum Q n (t - 1) s / lloydSum Q n t s)
  have hαL_pos : 0 < αL := by
    have h1 : (0 : ℝ) < (t : ℝ) / (((n - t : ℕ) : ℝ) * ((Q : ℝ) - 1)) := by
      have : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    exact mul_pos hQ1 (h1.trans_le hrL)
  obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [Nat.succ_eq_add_one] at ht'; subst ht'
  have hL_succ : lloydSum Q (n + 1) (t' + 1) s = lloydSum Q n (t' + 1) s * (1 + αL) := by
    rw [lloydSum_succ_n hs1 hsn]
    dsimp only [αL]; simp only [Nat.add_sub_cancel]
    field_simp [hLpos.ne']
  have hL_succ_pos : 0 < lloydSum Q (n + 1) (t' + 1) s := by
    rw [hL_succ]; exact mul_pos hLpos (by linarith)
  refine ⟨hL_succ_pos, ?_⟩
  -- V_{t'+1}(n+1) ≤ V_{t'+1}(n) * (1 + αL)
  have hV_le : (TauCeti.hammingBallVolume Q (n + 1) (t' + 1) : ℝ) ≤
      (TauCeti.hammingBallVolume Q n (t' + 1) : ℝ) * (1 + αL) := by
    rw [hammingBallVolume_succ_n, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hVprev := hammingBallVolume_prev_le (Q := Q) (m := n) (k := t' + 1) hQ (Nat.succ_pos t')
      (by omega)
    simp only [Nat.add_sub_cancel] at hVprev
    have hVprev' : (((n - (t' + 1) : ℕ) : ℝ) * ((Q : ℝ) - 1)) *
        (TauCeti.hammingBallVolume Q n t' : ℝ) ≤
        ((t' + 1 : ℕ) : ℝ) * (TauCeti.hammingBallVolume Q n (t' + 1) : ℝ) := by
      have hle : ((n - (t' + 1) : ℕ) : ℝ) ≤ ((n - (t' + 1) + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      have hprod := mul_le_mul_of_nonneg_right hle
        (mul_nonneg hQ1.le (Nat.cast_nonneg (α := ℝ) (TauCeti.hammingBallVolume Q n t')))
      linarith
    have hden : (0 : ℝ) < ((n - (t' + 1) : ℕ) : ℝ) * ((Q : ℝ) - 1) := by
      have : (0 : ℝ) < ((n - (t' + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hratio_V : (TauCeti.hammingBallVolume Q n t' : ℝ) ≤
        (((t' + 1 : ℕ) : ℝ) / (((n - (t' + 1) : ℕ) : ℝ) * ((Q : ℝ) - 1))) *
          (TauCeti.hammingBallVolume Q n (t' + 1) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith
    have hstep : ((Q : ℝ) - 1) * (TauCeti.hammingBallVolume Q n t' : ℝ) ≤
        αL * (TauCeti.hammingBallVolume Q n (t' + 1) : ℝ) := by
      dsimp only [αL]
      calc ((Q : ℝ) - 1) * (TauCeti.hammingBallVolume Q n t' : ℝ)
          ≤ ((Q : ℝ) - 1) * ((((t' + 1 : ℕ) : ℝ) / (((n - (t' + 1) : ℕ) : ℝ) * ((Q : ℝ) - 1))) *
              (TauCeti.hammingBallVolume Q n (t' + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio_V hQ1.le
        _ = (((Q : ℝ) - 1) * (((t' + 1 : ℕ) : ℝ) / (((n - (t' + 1) : ℕ) : ℝ) * ((Q : ℝ) - 1)))) *
              (TauCeti.hammingBallVolume Q n (t' + 1) : ℝ) := by ring
        _ ≤ (((Q : ℝ) - 1) * (lloydSum Q n (t' + 1 - 1) s / lloydSum Q n (t' + 1) s)) *
              (TauCeti.hammingBallVolume Q n (t' + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrL hQ1.le) (Nat.cast_nonneg _)
    linarith
  -- c_{t'+1}(n+1, s) ≤ c_{t'+1}(n, s) * (1 + αL)
  have hc_le : (twoBallInter Q (n + 1) (t' + 1) s : ℝ) ≤
      (twoBallInter Q n (t' + 1) s : ℝ) * (1 + αL) := by
    rw [twoBallInter_succ_n hsn, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hcprev := twoBallInter_prev_le (Q := Q) (n := n) (t := t' + 1) (s := s) hQ
      (Nat.succ_pos t') h2t hsn
    simp only [Nat.add_sub_cancel] at hcprev
    have hden : (0 : ℝ) < ((n - (t' + 1) : ℕ) : ℝ) * ((Q : ℝ) - 1) := by
      have : (0 : ℝ) < ((n - (t' + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hratio_c : (twoBallInter Q n t' s : ℝ) ≤
        (((t' + 1 : ℕ) : ℝ) / (((n - (t' + 1) : ℕ) : ℝ) * ((Q : ℝ) - 1))) *
          (twoBallInter Q n (t' + 1) s : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith
    have hstep : ((Q : ℝ) - 1) * (twoBallInter Q n t' s : ℝ) ≤
        αL * (twoBallInter Q n (t' + 1) s : ℝ) := by
      dsimp only [αL]
      calc ((Q : ℝ) - 1) * (twoBallInter Q n t' s : ℝ)
          ≤ ((Q : ℝ) - 1) * ((((t' + 1 : ℕ) : ℝ) / (((n - (t' + 1) : ℕ) : ℝ) * ((Q : ℝ) - 1))) *
              (twoBallInter Q n (t' + 1) s : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio_c hQ1.le
        _ = (((Q : ℝ) - 1) * (((t' + 1 : ℕ) : ℝ) / (((n - (t' + 1) : ℕ) : ℝ) * ((Q : ℝ) - 1)))) *
              (twoBallInter Q n (t' + 1) s : ℝ) := by ring
        _ ≤ (((Q : ℝ) - 1) * (lloydSum Q n (t' + 1 - 1) s / lloydSum Q n (t' + 1) s)) *
              (twoBallInter Q n (t' + 1) s : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrL hQ1.le) (Nat.cast_nonneg _)
    linarith
  rw [twoCenterRatio_eq, twoCenterRatio_eq]
  rw [hL_succ, mul_pow]
  have hnum : (TauCeti.hammingBallVolume Q (n + 1) (t' + 1) : ℝ) *
      (twoBallInter Q (n + 1) (t' + 1) s : ℝ) ≤
      ((TauCeti.hammingBallVolume Q n (t' + 1) : ℝ) * (twoBallInter Q n (t' + 1) s : ℝ)) *
        (1 + αL) ^ 2 := by
    have hmul := mul_le_mul hV_le hc_le (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    linarith
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hLpos) (sq_pos_of_pos (by linarith)))
    (sq_pos_of_pos hLpos)]
  nlinarith [sq_pos_of_pos hLpos]

/-- Iterated length monotonicity of `twoCenterRatio` for all `n₀ ≤ n`. -/
theorem twoCenterRatio_le_of_le_n {Q n₀ n t s : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) (h2t : 2 * t ≤ n₀)
    (hs1 : 1 ≤ s) (hsn : s ≤ n₀) (hn : n₀ ≤ n)
    (hL : ∀ r, 1 ≤ r → r ≤ s → 0 < lloydSum Q n₀ t r) :
    (∀ r, 1 ≤ r → r ≤ s → 0 < lloydSum Q n t r) ∧
      twoCenterRatio Q n t s ≤ twoCenterRatio Q n₀ t s := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨hL, le_rfl⟩
  | succ m hm ih =>
    refine ⟨fun r hr1 hrs ↦ (twoCenterRatio_succ_n_le hQ ht (by omega) hr1 (by omega)
      (fun r' hr1' hr' ↦ ih.1 r' hr1' (by omega))).1, ?_⟩
    exact (twoCenterRatio_succ_n_le hQ ht (by omega) hs1 (by omega) ih.1).2.trans ih.2

end LengthMonotonicity

/-! ### 3. Krawtchouk Three-Term Recurrence and Finite-`t` Riccati Bounds -/

section RiccatiBounds

/-- Three-term Krawtchouk recurrence: for `w ≤ m` and `k ≥ 1`,
`(k + 1) P_{k + 1} = ((Q - 1) m - Q w - (Q - 2) k) P_k - (Q - 1) (m - k + 1) P_{k - 1}`. -/
theorem krawtchouk_three_term {Q m w k : ℕ} (hwm : w ≤ m) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) * (TauCeti.krawtchouk Q m (k + 1) w : ℝ) =
      (((Q : ℝ) - 1) * (m : ℝ) - (Q : ℝ) * (w : ℝ) - ((Q : ℝ) - 2) * (k : ℝ)) *
          (TauCeti.krawtchouk Q m k w : ℝ) -
        ((Q : ℝ) - 1) * ((m : ℝ) - (k : ℝ) + 1) *
          (TauCeti.krawtchouk Q m (k - 1) w : ℝ) := by
  let a : ℝ[X] := 1 + C ((Q : ℝ) - 1) * X
  let b : ℝ[X] := 1 - X
  let G : ℝ[X] := a ^ (m - w) * b ^ w
  have hda : derivative a = C ((Q : ℝ) - 1) := by dsimp [a]; simp
  have hdb : derivative b = -1 := by dsimp [b]; simp
  -- Generating-function ODE: a * b * G' = ((m - w)*(Q - 1)*b - w*a) * G
  have hode : a * b * derivative G =
      (C (((m - w : ℕ) : ℝ) * ((Q : ℝ) - 1)) * b - C (w : ℝ) * a) * G := by
    dsimp only [G]
    rw [derivative_mul, derivative_pow, derivative_pow, hda, hdb]
    have h1 : a * b * (C ((m - w : ℕ) : ℝ) * a ^ (m - w - 1) * C ((Q : ℝ) - 1) * b ^ w) =
        C (((m - w : ℕ) : ℝ) * ((Q : ℝ) - 1)) * b * (a ^ (m - w) * b ^ w) := by
      rcases eq_or_ne (m - w) 0 with h0 | hne
      · simp [h0]
      · have hpow : a * a ^ (m - w - 1) = a ^ (m - w) := by
          conv_rhs => rw [show m - w = (m - w - 1) + 1 by omega, pow_succ']
        rw [map_mul]
        calc a * b * (C ((m - w : ℕ) : ℝ) * a ^ (m - w - 1) * C ((Q : ℝ) - 1) * b ^ w)
            = C ((m - w : ℕ) : ℝ) * C ((Q : ℝ) - 1) * b * ((a * a ^ (m - w - 1)) * b ^ w) := by
              ring
          _ = C ((m - w : ℕ) : ℝ) * C ((Q : ℝ) - 1) * b * (a ^ (m - w) * b ^ w) := by rw [hpow]
    have h2 : a * b * (a ^ (m - w) * (C (w : ℝ) * b ^ (w - 1) * -1)) =
        -(C (w : ℝ) * a * (a ^ (m - w) * b ^ w)) := by
      rcases eq_or_ne w 0 with rfl | hne
      · simp
      · have hpow : b * b ^ (w - 1) = b ^ w := by
          conv_rhs => rw [show w = (w - 1) + 1 by omega, pow_succ']
        calc a * b * (a ^ (m - w) * (C (w : ℝ) * b ^ (w - 1) * -1))
            = -(C (w : ℝ) * a * (a ^ (m - w) * (b * b ^ (w - 1)))) := by ring
          _ = -(C (w : ℝ) * a * (a ^ (m - w) * b ^ w)) := by rw [hpow]
    rw [mul_add, h1, h2]
    ring
  have hab : a * b = 1 + C ((Q : ℝ) - 2) * X - C ((Q : ℝ) - 1) * X ^ 2 := by
    dsimp only [a, b]; simp only [map_sub, map_one, map_ofNat]; ring
  have hrhs_poly : C (((m - w : ℕ) : ℝ) * ((Q : ℝ) - 1)) * b - C (w : ℝ) * a =
      C (((Q : ℝ) - 1) * (m : ℝ) - (Q : ℝ) * (w : ℝ)) -
        C (((Q : ℝ) - 1) * (m : ℝ)) * X := by
    dsimp only [a, b]
    have hmw : ((m - w : ℕ) : ℝ) = (m : ℝ) - (w : ℝ) := Nat.cast_sub hwm
    rw [hmw]
    simp only [map_sub, map_mul, map_one]
    ring
  rw [hab, hrhs_poly] at hode
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff k) hode
  have hG : ∀ j, G.coeff j = (TauCeti.krawtchouk Q m j w : ℝ) := krawtchouk_gen_real Q m w
  have hk_eq : k = (k - 1) + 1 := by omega
  have hlhs_c : ((1 + C ((Q : ℝ) - 2) * X - C ((Q : ℝ) - 1) * X ^ 2) * derivative G).coeff k =
      ((k + 1 : ℕ) : ℝ) * G.coeff (k + 1) + ((Q : ℝ) - 2) * (k : ℝ) * G.coeff k -
        ((Q : ℝ) - 1) * ((k - 1 : ℕ) : ℝ) * G.coeff (k - 1) := by
    rw [sub_mul, add_mul, one_mul, coeff_sub, coeff_add, mul_assoc, coeff_C_mul, mul_assoc,
      coeff_C_mul, coeff_derivative]
    have h1 : (X * derivative G).coeff k = (k : ℝ) * G.coeff k := by
      conv_lhs => rw [hk_eq, coeff_X_mul, coeff_derivative]
      have hk1' : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_eq.symm
      rw [← hk_eq, hk1']; ring
    have h2 : (X ^ 2 * derivative G).coeff k = ((k - 1 : ℕ) : ℝ) * G.coeff (k - 1) := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp [coeff_X_pow_mul']
      · have hk2' : k = (k - 2) + 2 := by omega
        conv_lhs => rw [hk2', mul_comm (X ^ 2), coeff_mul_X_pow, coeff_derivative]
        have hsub : k - 2 + 1 = k - 1 := by omega
        have hsub' : ((k - 2 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hsub
        rw [hsub, hsub']; ring
    rw [h1, h2]
    push_cast
    ring
  have hrhs_c :
      ((C (((Q : ℝ) - 1) * (m : ℝ) - (Q : ℝ) * (w : ℝ)) -
        C (((Q : ℝ) - 1) * (m : ℝ)) * X) * G).coeff k =
      (((Q : ℝ) - 1) * (m : ℝ) - (Q : ℝ) * (w : ℝ)) * G.coeff k -
        (((Q : ℝ) - 1) * (m : ℝ)) * G.coeff (k - 1) := by
    rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]
    conv_lhs => rw [hk_eq, coeff_X_mul]
    simp [← hk_eq]
  rw [hlhs_c, hrhs_c, hG, hG, hG] at hc
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hkm1] at hc
  linarith

/-- Degree-1 Krawtchouk evaluation: `P_1^{(Q)}(w; m) = (Q - 1) m - Q w` for `w ≤ m`. -/
theorem krawtchouk_one_eval {Q m w : ℕ} (hwm : w ≤ m) :
    (TauCeti.krawtchouk Q m 1 w : ℝ) = ((Q : ℝ) - 1) * (m : ℝ) - (Q : ℝ) * (w : ℝ) := by
  have hG := krawtchouk_gen_real Q m w 1
  rw [← hG]
  have hder : ((1 + C ((Q : ℝ) - 1) * X) ^ (m - w) * (1 - X) ^ w).coeff 1 =
      (derivative ((1 + C ((Q : ℝ) - 1) * X) ^ (m - w) * (1 - X) ^ w)).coeff 0 := by
    rw [coeff_derivative]; simp
  rw [hder, derivative_mul, derivative_pow, derivative_pow, Polynomial.coeff_zero_eq_eval_zero]
  have h1 : derivative (1 + C ((Q : ℝ) - 1) * X) = C ((Q : ℝ) - 1) := by simp
  have h2 : derivative (1 - X : ℝ[X]) = -1 := by simp
  rw [h1, h2]
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_C, eval_X, eval_neg,
    mul_zero, add_zero, sub_zero, one_pow, mul_one, Nat.cast_sub hwm]
  ring

/-- Linear Riccati coefficient $B = (Q - 1) m - Q w - (Q - 2)(t - 1)$. -/
@[expose] def riccatiB (Q m w t : ℕ) : ℝ :=
  ((Q : ℝ) - 1) * (m : ℝ) - (Q : ℝ) * (w : ℝ) - ((Q : ℝ) - 2) * ((t : ℝ) - 1)

/-- Explicit formula for `riccatiB`. -/
theorem riccatiB_eq (Q m w t : ℕ) :
    riccatiB Q m w t =
      ((Q : ℝ) - 1) * (m : ℝ) - (Q : ℝ) * (w : ℝ) - ((Q : ℝ) - 2) * ((t : ℝ) - 1) :=
  rfl

/-- Quadratic Riccati coefficient $A = (Q - 1)(m - t + 2)(t - 1) / t$. -/
@[expose] noncomputable def riccatiA (Q m t : ℕ) : ℝ :=
  ((Q : ℝ) - 1) * ((m : ℝ) - (t : ℝ) + 2) * ((t : ℝ) - 1) / (t : ℝ)

/-- Explicit formula for `riccatiA`. -/
theorem riccatiA_eq (Q m t : ℕ) :
    riccatiA Q m t =
      ((Q : ℝ) - 1) * ((m : ℝ) - (t : ℝ) + 2) * ((t : ℝ) - 1) / (t : ℝ) :=
  rfl

/-- **Finite-`t` Riccati induction**: for any `u > 0` satisfying the Riccati inequality
`A u^2 - B u + t ≤ 0` (with `2 ≤ Q`, `1 ≤ t`, `w ≤ m`, `2 * t ≤ m + 3`), every `1 ≤ k ≤ t`
satisfies `P_k^{(Q)}(w; m) > 0` and `P_{k - 1}^{(Q)}(w; m) / P_k^{(Q)}(w; m) ≤ (k / t) * u`. -/
theorem krawtchouk_riccati_bound {Q m w t : ℕ} {u : ℝ}
    (hQ : 2 ≤ Q) (ht : 1 ≤ t) (hwm : w ≤ m) (h2t : 2 * t ≤ m + 3) (hu : 0 < u)
    (hquad : riccatiA Q m t * u ^ 2 - riccatiB Q m w t * u + (t : ℝ) ≤ 0) :
    ∀ k, 1 ≤ k → k ≤ t →
      0 < (TauCeti.krawtchouk Q m k w : ℝ) ∧
        (TauCeti.krawtchouk Q m (k - 1) w : ℝ) / (TauCeti.krawtchouk Q m k w : ℝ) ≤
          ((k : ℝ) / (t : ℝ)) * u := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ2 : (0 : ℝ) ≤ (Q : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
  have hBA : (t : ℝ) / u ≤ riccatiB Q m w t - riccatiA Q m t * u := by
    rw [div_le_iff₀ hu]; nlinarith
  intro k hk1 hkt
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · -- Base case k + 1 = 1
      have hP1 := krawtchouk_one_eval (Q := Q) (m := m) (w := w) hwm
      have hP0 : (TauCeti.krawtchouk Q m 0 w : ℝ) = 1 := by simp
      have hB_le : riccatiB Q m w t ≤ ((Q : ℝ) - 1) * (m : ℝ) - (Q : ℝ) * (w : ℝ) := by
        unfold riccatiB
        have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
        nlinarith
      have hA_nn : 0 ≤ riccatiA Q m t := by
        unfold riccatiA
        have h1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
        have h2 : (0 : ℝ) ≤ (m : ℝ) - (t : ℝ) + 2 := by
          have : (t : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (by omega : t ≤ m + 2)
          linarith
        positivity
      have hP1_ge : (t : ℝ) / u ≤ (TauCeti.krawtchouk Q m 1 w : ℝ) := by
        rw [hP1]; nlinarith
      have hP1_pos : 0 < (TauCeti.krawtchouk Q m 1 w : ℝ) :=
        lt_of_lt_of_le (div_pos htpos hu) hP1_ge
      refine ⟨hP1_pos, ?_⟩
      simp only [Nat.add_sub_cancel, hP0]
      rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, div_le_iff₀ hP1_pos]
      have h1 := mul_le_mul_of_nonneg_right hP1_ge hu.le
      rw [div_mul_cancel₀ _ hu.ne'] at h1
      rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ htpos]
      linarith
    · -- Inductive step: k ≥ 1, prove for k + 1 ≤ t
      have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
      obtain ⟨hPk_pos, hratio_k⟩ := ih hk1' (by omega)
      have hrec := krawtchouk_three_term (Q := Q) (m := m) (w := w) (k := k) hwm hk1'
      have hPm_le : (TauCeti.krawtchouk Q m (k - 1) w : ℝ) ≤
          ((k : ℝ) / (t : ℝ)) * u * (TauCeti.krawtchouk Q m k w : ℝ) :=
        (div_le_iff₀ hPk_pos).mp hratio_k
      have hcoeff_nn : 0 ≤ ((Q : ℝ) - 1) * ((m : ℝ) - (k : ℝ) + 1) := by
        have h1 : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ m + 1)
        nlinarith
      have hlower : (((Q : ℝ) - 1) * (m : ℝ) - (Q : ℝ) * (w : ℝ) - ((Q : ℝ) - 2) * (k : ℝ) -
          ((Q : ℝ) - 1) * ((m : ℝ) - (k : ℝ) + 1) * (((k : ℝ) / (t : ℝ)) * u)) *
          (TauCeti.krawtchouk Q m k w : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (TauCeti.krawtchouk Q m (k + 1) w : ℝ) := by
        rw [hrec]
        nlinarith
      -- Show the bracket is ≥ B - A * u ≥ t / u
      have hbrack : riccatiB Q m w t - riccatiA Q m t * u ≤
          ((Q : ℝ) - 1) * (m : ℝ) - (Q : ℝ) * (w : ℝ) - ((Q : ℝ) - 2) * (k : ℝ) -
            ((Q : ℝ) - 1) * ((m : ℝ) - (k : ℝ) + 1) * (((k : ℝ) / (t : ℝ)) * u) := by
        unfold riccatiB riccatiA
        have htk : (0 : ℝ) ≤ ((t : ℝ) - 1) - (k : ℝ) := by
          have : k + 1 ≤ t := hkt
          have : (k : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast this
          linarith
        have hsum : (0 : ℝ) ≤ (m : ℝ) + 2 - (t : ℝ) - (k : ℝ) := by
          have : t + k ≤ m + 2 := by omega
          have : (t : ℝ) + (k : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast this
          linarith
        have hdiff : ((m : ℝ) - (t : ℝ) + 2) * ((t : ℝ) - 1) -
            ((m : ℝ) - (k : ℝ) + 1) * (k : ℝ) =
            (((t : ℝ) - 1) - (k : ℝ)) * ((m : ℝ) + 2 - (t : ℝ) - (k : ℝ)) := by ring
        have hdiff_nn : 0 ≤ ((m : ℝ) - (t : ℝ) + 2) * ((t : ℝ) - 1) -
            ((m : ℝ) - (k : ℝ) + 1) * (k : ℝ) := by rw [hdiff]; exact mul_nonneg htk hsum
        have h2 : ((Q : ℝ) - 1) * ((m : ℝ) - (k : ℝ) + 1) * (((k : ℝ) / (t : ℝ)) * u) ≤
            ((Q : ℝ) - 1) * ((m : ℝ) - (t : ℝ) + 2) * ((t : ℝ) - 1) / (t : ℝ) * u := by
          have hmul := mul_le_mul_of_nonneg_left hdiff_nn
            (div_nonneg (mul_nonneg hQ1.le hu.le) htpos.le)
          have hlhs : ((Q : ℝ) - 1) * ((m : ℝ) - (k : ℝ) + 1) * (((k : ℝ) / (t : ℝ)) * u) =
              ((Q : ℝ) - 1) * u / (t : ℝ) * (((m : ℝ) - (k : ℝ) + 1) * (k : ℝ)) := by ring
          have hrhs : ((Q : ℝ) - 1) * ((m : ℝ) - (t : ℝ) + 2) * ((t : ℝ) - 1) / (t : ℝ) * u =
              ((Q : ℝ) - 1) * u / (t : ℝ) * (((m : ℝ) - (t : ℝ) + 2) * ((t : ℝ) - 1)) := by ring
          rw [hlhs, hrhs]; linarith
        nlinarith
      have hstep : ((t : ℝ) / u) * (TauCeti.krawtchouk Q m k w : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (TauCeti.krawtchouk Q m (k + 1) w : ℝ) := by
        exact (mul_le_mul_of_nonneg_right (hBA.trans hbrack) hPk_pos.le).trans hlower
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hPk1_pos : 0 < (TauCeti.krawtchouk Q m (k + 1) w : ℝ) := by
        have hpos : 0 < ((t : ℝ) / u) * (TauCeti.krawtchouk Q m k w : ℝ) :=
          mul_pos (div_pos htpos hu) hPk_pos
        nlinarith
      refine ⟨hPk1_pos, ?_⟩
      simp only [Nat.add_sub_cancel]
      rw [div_le_iff₀ hPk1_pos]
      have hmul := mul_le_mul_of_nonneg_right hstep (div_nonneg hu.le htpos.le)
      have hlhs : ((t : ℝ) / u) * (TauCeti.krawtchouk Q m k w : ℝ) * (u / (t : ℝ)) =
          (TauCeti.krawtchouk Q m k w : ℝ) := by field_simp [hu.ne', htpos.ne']
      have hrhs : ((k + 1 : ℕ) : ℝ) * (TauCeti.krawtchouk Q m (k + 1) w : ℝ) * (u / (t : ℝ)) =
          (((k + 1 : ℕ) : ℝ) / (t : ℝ)) * u * (TauCeti.krawtchouk Q m (k + 1) w : ℝ) := by ring
      linarith

/-- Exact rational Riccati barrier `u₁ = t (B^2 - 2 A t) / (B (B^2 - 3 A t))`. -/
@[expose] noncomputable def riccatiU1 (Q m w t : ℕ) : ℝ :=
  let B := riccatiB Q m w t
  let A := riccatiA Q m t
  (t : ℝ) * (B ^ 2 - 2 * A * (t : ℝ)) / (B * (B ^ 2 - 3 * A * (t : ℝ)))

/-- Explicit rational formula for `riccatiU1` in terms of `riccatiA` and `riccatiB`. -/
theorem riccatiU1_eq (Q m w t : ℕ) :
    riccatiU1 Q m w t =
      (t : ℝ) * ((riccatiB Q m w t) ^ 2 - 2 * riccatiA Q m t * (t : ℝ)) /
        (riccatiB Q m w t * ((riccatiB Q m w t) ^ 2 - 3 * riccatiA Q m t * (t : ℝ))) :=
  rfl

/-- Whenever `B > 0` and `B^2 ≥ 4 A t`, the rational barrier `u₁ = riccatiU1 Q m w t` is positive
and satisfies the quadratic Riccati inequality `A u₁^2 - B u₁ + t ≤ 0`. -/
theorem riccatiU1_spec {Q m w t : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) (h2t : 2 * t ≤ m + 3)
    (hB : 0 < riccatiB Q m w t)
    (hdisc : 4 * riccatiA Q m t * (t : ℝ) ≤ (riccatiB Q m w t) ^ 2) :
    0 < riccatiU1 Q m w t ∧
      riccatiA Q m t * (riccatiU1 Q m w t) ^ 2 -
        riccatiB Q m w t * riccatiU1 Q m w t + (t : ℝ) ≤ 0 := by
  set B := riccatiB Q m w t
  set A := riccatiA Q m t
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_nn : 0 ≤ A := by
    dsimp [A, riccatiA]
    have h1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    have h2 : (0 : ℝ) ≤ (m : ℝ) - (t : ℝ) + 2 := by
      have : (t : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (by omega : t ≤ m + 2)
      linarith
    have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
    positivity
  have h3_pos : 0 < B ^ 2 - 3 * A * (t : ℝ) := by nlinarith [sq_pos_of_pos hB]
  have h2_pos : 0 < B ^ 2 - 2 * A * (t : ℝ) := by nlinarith [sq_pos_of_pos hB]
  have hden_pos : 0 < B * (B ^ 2 - 3 * A * (t : ℝ)) := mul_pos hB h3_pos
  have hu_pos : 0 < riccatiU1 Q m w t := by
    unfold riccatiU1; exact div_pos (mul_pos htpos h2_pos) hden_pos
  refine ⟨hu_pos, ?_⟩
  have hident : A * (riccatiU1 Q m w t) ^ 2 - B * riccatiU1 Q m w t + (t : ℝ) =
      -(A ^ 2 * (t : ℝ) ^ 3 * (B ^ 2 - 4 * A * (t : ℝ))) /
        (B * (B ^ 2 - 3 * A * (t : ℝ))) ^ 2 := by
    set D : ℝ := B * (B ^ 2 - 3 * A * (t : ℝ))
    have hD : D ≠ 0 := hden_pos.ne'
    have hu_eq : riccatiU1 Q m w t = (t : ℝ) * (B ^ 2 - 2 * A * (t : ℝ)) / D := rfl
    rw [hu_eq, div_pow, eq_div_iff (pow_ne_zero 2 hD)]
    have hclear : (A * (((t : ℝ) * (B ^ 2 - 2 * A * (t : ℝ))) ^ 2 / D ^ 2) -
        B * ((t : ℝ) * (B ^ 2 - 2 * A * (t : ℝ)) / D) + (t : ℝ)) * D ^ 2 =
        A * ((t : ℝ) * (B ^ 2 - 2 * A * (t : ℝ))) ^ 2 -
        B * ((t : ℝ) * (B ^ 2 - 2 * A * (t : ℝ))) * D + (t : ℝ) * D ^ 2 := by
      field_simp [hD]
    rw [hclear]
    dsimp only [D]
    ring
  rw [hident]
  have hnum : 0 ≤ A ^ 2 * (t : ℝ) ^ 3 * (B ^ 2 - 4 * A * (t : ℝ)) := by
    exact mul_nonneg (by positivity) (by linarith)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

/-- Corollary of `krawtchouk_riccati_bound` for the rational barrier `riccatiU1`. -/
theorem krawtchouk_riccati_u1 {Q m w t : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) (hwm : w ≤ m)
    (h2t : 2 * t ≤ m + 3) (hB : 0 < riccatiB Q m w t)
    (hdisc : 4 * riccatiA Q m t * (t : ℝ) ≤ (riccatiB Q m w t) ^ 2) :
    0 < (TauCeti.krawtchouk Q m t w : ℝ) ∧
      (TauCeti.krawtchouk Q m (t - 1) w : ℝ) / (TauCeti.krawtchouk Q m t w : ℝ) ≤
        riccatiU1 Q m w t := by
  obtain ⟨hu_pos, hquad⟩ := riccatiU1_spec hQ ht h2t hB hdisc
  have h := krawtchouk_riccati_bound hQ ht hwm h2t hu_pos hquad t ht le_rfl
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa [div_self ht_ne] using h

/-- Lower bound on `L_t^{(Q, n)}(s + 1) / L_t^{(Q, n)}(s)` from any Riccati barrier `u ∈ (0, 1)`
at `(m = n - 2, w = s - 1)`. -/
theorem lloydSum_succ_s_ratio_of_riccati {Q n t s : ℕ} {u : ℝ}
    (hQ : 2 ≤ Q) (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hsn : s + 1 ≤ n) (h2t : 2 * t ≤ n + 1)
    (hu : 0 < u) (hu1 : u < 1)
    (hquad : riccatiA Q (n - 2) t * u ^ 2 - riccatiB Q (n - 2) (s - 1) t * u + (t : ℝ) ≤ 0) :
    0 < lloydSum Q n t s ∧ 0 < lloydSum Q n t (s + 1) ∧
      (1 - u) / (1 + ((Q : ℝ) - 1) * u) ≤ lloydSum Q n t (s + 1) / lloydSum Q n t s := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hricc := krawtchouk_riccati_bound (Q := Q) (m := n - 2) (w := s - 1) (t := t)
    hQ ht (by omega) (by omega) hu hquad
  have hPt_pos : 0 < (TauCeti.krawtchouk Q (n - 2) t (s - 1) : ℝ) := (hricc t ht le_rfl).1
  have hratio : (TauCeti.krawtchouk Q (n - 2) (t - 1) (s - 1) : ℝ) /
      (TauCeti.krawtchouk Q (n - 2) t (s - 1) : ℝ) ≤ u := by
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [div_self ht_ne] using (hricc t ht le_rfl).2
  have hPm_pos : 0 < (TauCeti.krawtchouk Q (n - 2) (t - 1) (s - 1) : ℝ) := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · simp
    · exact (hricc (t - 1) (by omega) (by omega)).1
  have hLprev_t : lloydSum Q (n - 1) t s = (TauCeti.krawtchouk Q (n - 2) t (s - 1) : ℝ) := by
    rw [lloydSum_eq_krawtchouk hs1 (by omega), show n - 1 - 1 = n - 2 by omega]
  have hLprev_tm : lloydSum Q (n - 1) (t - 1) s =
      (TauCeti.krawtchouk Q (n - 2) (t - 1) (s - 1) : ℝ) := by
    rw [lloydSum_eq_krawtchouk hs1 (by omega), show n - 1 - 1 = n - 2 by omega]
  set r : ℝ := (TauCeti.krawtchouk Q (n - 2) (t - 1) (s - 1) : ℝ) /
    (TauCeti.krawtchouk Q (n - 2) t (s - 1) : ℝ)
  have hr_pos : 0 < r := div_pos hPm_pos hPt_pos
  have hLcurr : lloydSum Q n t s =
      (TauCeti.krawtchouk Q (n - 2) t (s - 1) : ℝ) * (1 + ((Q : ℝ) - 1) * r) := by
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_eq_add_one] at ht'; subst ht'
    have hn1 : n = (n - 1) + 1 := by omega
    have hrec : lloydSum Q n (t' + 1) s =
        lloydSum Q (n - 1) (t' + 1) s + ((Q : ℝ) - 1) * lloydSum Q (n - 1) t' s := by
      conv_lhs => rw [hn1]; exact lloydSum_succ_n hs1 (by omega)
    rw [hrec, hLprev_t]
    have htm : lloydSum Q (n - 1) t' s =
        (TauCeti.krawtchouk Q (n - 2) t' (s - 1) : ℝ) := by
      simpa using hLprev_tm
    rw [htm]
    dsimp only [r]; simp only [Nat.add_sub_cancel]
    field_simp [hPt_pos.ne']
  have hLnext : lloydSum Q n t (s + 1) =
      (TauCeti.krawtchouk Q (n - 2) t (s - 1) : ℝ) * (1 - r) := by
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_eq_add_one] at ht'; subst ht'
    rw [lloydSum_succ_s hs1 hsn, hLprev_t]
    have htm : lloydSum Q (n - 1) t' s =
        (TauCeti.krawtchouk Q (n - 2) t' (s - 1) : ℝ) := by
      simpa using hLprev_tm
    rw [htm]
    dsimp only [r]; simp only [Nat.add_sub_cancel]
    field_simp [hPt_pos.ne']
  have hLcurr_pos : 0 < lloydSum Q n t s := by
    rw [hLcurr]; exact mul_pos hPt_pos (by nlinarith)
  have hLnext_pos : 0 < lloydSum Q n t (s + 1) := by
    rw [hLnext]; exact mul_pos hPt_pos (by linarith)
  refine ⟨hLcurr_pos, hLnext_pos, ?_⟩
  rw [hLnext, hLcurr, mul_div_mul_left _ _ hPt_pos.ne',
    div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith

end RiccatiBounds

end Papers.arxiv_2606_22538
