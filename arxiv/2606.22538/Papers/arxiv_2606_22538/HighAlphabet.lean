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

import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2606_22538.NodeEdgeBounds
import Papers.arxiv_2606_22538.QuantumLP
import Papers.arxiv_2606_22538.TwoCenterJacobi

/-!
# High-Alphabet Half-Gap Theorem (Theorem 2 of `arXiv:2606.22538`)

This module proves **Theorem 2 (`thm:halfgap`)** of Yu-Xuan Zhang and Jing-Ling Chen,
*"The Quantum Hamming Bound in Arbitrary Local Dimension"* (`arXiv:2606.22538`):

For every $t \ge 1$, $Q \ge 16$, $n \ge 4t + 1$, and $1 \le s \le 2t$,
$$L_t^{(Q, n)}(s) > 0 \qquad\text{and}\qquad
  R_{Q; n, t}(s) = \frac{V_t^{(Q)}(n)\, c_t^{(Q)}(n, s)}{L_t^{(Q, n)}(s)^2} \le \frac{1}{2}.$$
Consequently, every exact quantum subspace code $((n, K, d))_q$ with $K > 1$ and $q \ge 4$
satisfies the quantum Hamming bound $K V_t^{(q^2)}(n) \le q^n$ (`quantumHammingBound_of_four_le`).

## Proof overview

1. **Critical endpoints (`eq:high-endpoints`)**: at $n = 4t + 1$, geometric-series ball-volume
   bounds give $R_{Q; 4t+1, t}(1) \le \frac{4Q(Q-1)}{(3Q-4)^2} \le \frac{1}{2}$ and
   $R_{Q; 4t+1, t}(2) \le \frac{16(Q-1)^2(Q^2+6Q-8)}{(3Q-4)^4} \le \frac{1}{2}$ for all $Q \ge 16$.
2. **One-step separation comparison**: for $2 \le s < 2t$ and $Q \ge 16$, the $Q$-independent
   rational barrier $v(t, s) = (14 t - 6 s) / (20 t - 7 s)$ certifies simultaneously the finite-$t$
   Riccati bound on $L_t^{(Q, 4t+1)}(s+1) / L_t^{(Q, 4t+1)}(s) \ge v(t, s)$ and the global
   node–edge upper bound $c_t^{(Q)}(4t+1, s+1) / c_t^{(Q)}(4t+1, s) \le v(t, s)^2$, giving
   $R_{Q; 4t+1, t}(s+1) \le R_{Q; 4t+1, t}(s)$.
3. **Length monotonicity**: `twoCenterRatio_le_of_le_n` lifts the bound from $n = 4t + 1$ to all
   $n \ge 4t + 1$.

## Main results

* `Papers.arxiv_2606_22538.highAlphabet_endpoint_one`
* `Papers.arxiv_2606_22538.highAlphabet_endpoint_two`
* `Papers.arxiv_2606_22538.highAlphabet_halfGap` (Theorem 2, `thm:halfgap`)
* `Papers.arxiv_2606_22538.quantumHammingBound_of_four_le`
-/

public section

namespace Papers.arxiv_2606_22538

/-! ### 1. Critical Endpoint Bounds at `n = 4 * t + 1` (`eq:high-endpoints`) -/

section CriticalEndpoints

private lemma hammingBallVolume_critical_le_lloyd_one {Q t : ℕ} (hQ : 16 ≤ Q) (ht : 1 ≤ t) :
    (TauCeti.hammingBallVolume Q (4 * t + 1) t : ℝ) ≤
      (4 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4)) * lloydSum Q (4 * t + 1) t 1 := by
  have hQr : (16 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
  have h3Q4 : (0 : ℝ) < 3 * (Q : ℝ) - 4 := by linarith
  have hθ_lt : (1 : ℝ) / (3 * ((Q : ℝ) - 1)) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hθ_ge : (t : ℝ) / ((((4 * t + 1) - t + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤
      1 / (3 * ((Q : ℝ) - 1)) := by
    have hden1 : (0 : ℝ) < (((4 * t + 1) - t + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) hQ1
    rw [div_le_div_iff₀ hden1 (by linarith)]
    have hsub : ((4 * t + 1 - t + 1 : ℕ) : ℝ) = 3 * (t : ℝ) + 2 := by
      have : 4 * t + 1 - t + 1 = 3 * t + 2 := by omega
      rw [this]; push_cast; ring
    rw [hsub]; nlinarith
  have hgeom := hammingBallVolume_le_geom (Q := Q) (m := 4 * t + 1) (k := t)
    (by omega) (by omega) hθ_ge
  have h1m : 1 - 1 / (3 * ((Q : ℝ) - 1)) = (3 * (Q : ℝ) - 4) / (3 * ((Q : ℝ) - 1)) := by
    field_simp [hQ1.ne']; ring
  rw [h1m] at hgeom
  -- Relate `C(4t + 1, t)` to `C(4t, t)`: `C(4t + 1, t) * (3t + 1) = C(4t, t) * (4t + 1)`
  have hch_nat : (4 * t + 1).choose t * (3 * t + 1) = (4 * t).choose t * (4 * t + 1) := by
    have h1 := Nat.add_one_mul_choose_eq (4 * t) (3 * t)
    have hsym1 : (4 * t + 1).choose (3 * t + 1) = (4 * t + 1).choose t := by
      rw [← Nat.choose_symm (by omega : t ≤ 4 * t + 1), show 4 * t + 1 - t = 3 * t + 1 by omega]
    have hsym2 : (4 * t).choose (3 * t) = (4 * t).choose t := by
      rw [← Nat.choose_symm (by omega : t ≤ 4 * t), show 4 * t - t = 3 * t by omega]
    rw [hsym1, hsym2] at h1
    linarith
  have hch_le : ((4 * t + 1).choose t : ℝ) ≤ (4 / 3 : ℝ) * ((4 * t).choose t : ℝ) := by
    have hR : ((4 * t + 1).choose t : ℝ) * (3 * (t : ℝ) + 1) =
        ((4 * t).choose t : ℝ) * (4 * (t : ℝ) + 1) := by exact_mod_cast hch_nat
    have htpos : (0 : ℝ) < 3 * (t : ℝ) + 1 := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) ((4 * t).choose t)]
  rw [lloydSum_one (by omega) (by omega), show 4 * t + 1 - 1 = 4 * t by omega]
  rw [TauCeti.hammingSphereVolume_def, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one] at hgeom
  have hpow_nn : (0 : ℝ) ≤ ((Q : ℝ) - 1) ^ t := by positivity
  have hM_le : ((4 * t + 1).choose t : ℝ) * ((Q : ℝ) - 1) ^ t ≤
      (4 / 3 : ℝ) * (((4 * t).choose t : ℝ) * ((Q : ℝ) - 1) ^ t) := by nlinarith
  have hstep : ((3 * (Q : ℝ) - 4) / (3 * ((Q : ℝ) - 1))) *
      (TauCeti.hammingBallVolume Q (4 * t + 1) t : ℝ) ≤
      (4 / 3 : ℝ) * (((4 * t).choose t : ℝ) * ((Q : ℝ) - 1) ^ t) := hgeom.trans hM_le
  have hmul := mul_le_mul_of_nonneg_left hstep
    (div_nonneg (by linarith : (0 : ℝ) ≤ 3 * ((Q : ℝ) - 1)) h3Q4.le)
  have hlhs : (3 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4)) *
      (((3 * (Q : ℝ) - 4) / (3 * ((Q : ℝ) - 1))) *
        (TauCeti.hammingBallVolume Q (4 * t + 1) t : ℝ)) =
      (TauCeti.hammingBallVolume Q (4 * t + 1) t : ℝ) := by
    field_simp [hQ1.ne', h3Q4.ne']
  have hrhs : (3 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4)) *
      ((4 / 3 : ℝ) * (((4 * t).choose t : ℝ) * ((Q : ℝ) - 1) ^ t)) =
      (4 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4)) *
        (((4 * t).choose t : ℝ) * ((Q : ℝ) - 1) ^ t) := by
    field_simp [h3Q4.ne']
  linarith

/-- Critical endpoint at `s = 1` (`eq:high-endpoints`): for `Q ≥ 16` and `t ≥ 1`,
`0 < L_t^{(Q, 4t+1)}(1)` and `R_{Q; 4t+1, t}(1) ≤ 4 Q (Q - 1) / (3 Q - 4)^2 ≤ 1 / 2`. -/
theorem highAlphabet_endpoint_one {Q t : ℕ} (hQ : 16 ≤ Q) (ht : 1 ≤ t) :
    0 < lloydSum Q (4 * t + 1) t 1 ∧
      twoCenterRatio Q (4 * t + 1) t 1 ≤ 4 * (Q : ℝ) * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4) ^ 2 ∧
      twoCenterRatio Q (4 * t + 1) t 1 ≤ 1 / 2 := by
  have hQr : (16 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
  have h3Q4 : (0 : ℝ) < 3 * (Q : ℝ) - 4 := by linarith
  have hLpos : 0 < lloydSum Q (4 * t + 1) t 1 := by
    rw [lloydSum_one (by omega) (by omega), show 4 * t + 1 - 1 = 4 * t by omega]
    have hch : (0 : ℝ) < ((4 * t).choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have hV := hammingBallVolume_critical_le_lloyd_one hQ ht
  -- Bound `c_t(4t+1, 1) = Q * V_{t-1}(4t) ≤ (Q / (3Q - 4)) * L_t(4t+1, 1)`
  have hc : (twoBallInter Q (4 * t + 1) t 1 : ℝ) ≤
      ((Q : ℝ) / (3 * (Q : ℝ) - 4)) * lloydSum Q (4 * t + 1) t 1 := by
    rw [twoBallInter_one (by omega) ht, show 4 * t + 1 - 1 = 4 * t by omega, Nat.cast_mul]
    have hθ_lt : (1 : ℝ) / (3 * ((Q : ℝ) - 1)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hθ_ge : ((t - 1 : ℕ) : ℝ) / (((4 * t - (t - 1) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤
        1 / (3 * ((Q : ℝ) - 1)) := by
      have hden1 : (0 : ℝ) < ((4 * t - (t - 1) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) hQ1
      rw [div_le_div_iff₀ hden1 (by linarith)]
      have h1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
      have h2 : ((4 * t - (t - 1) + 1 : ℕ) : ℝ) = 3 * (t : ℝ) + 2 := by
        have : 4 * t - (t - 1) + 1 = 3 * t + 2 := by omega
        rw [this]; push_cast; ring
      rw [h1, h2]; nlinarith
    have hgeom := hammingBallVolume_le_geom (Q := Q) (m := 4 * t) (k := t - 1)
      (by omega) (by omega) hθ_ge
    have h1m : 1 - 1 / (3 * ((Q : ℝ) - 1)) = (3 * (Q : ℝ) - 4) / (3 * ((Q : ℝ) - 1)) := by
      field_simp [hQ1.ne']; ring
    rw [h1m] at hgeom
    have hM := hammingSphereVolume_prev_eq (Q := Q) (m := 4 * t) (k := t) (by omega) ht (by omega)
    have hsub : 4 * t - t + 1 = 3 * t + 1 := by omega
    rw [hsub] at hM
    have hM_le : (TauCeti.hammingSphereVolume Q (4 * t) (t - 1) : ℝ) ≤
        (1 / (3 * ((Q : ℝ) - 1))) * (TauCeti.hammingSphereVolume Q (4 * t) t : ℝ) := by
      have hden : (0 : ℝ) < 3 * ((Q : ℝ) - 1) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have h1 : 3 * (t : ℝ) ≤ ((3 * t + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : ((t : ℝ)) * (TauCeti.hammingSphereVolume Q (4 * t) t : ℝ) =
          (((3 * t + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) *
            (TauCeti.hammingSphereVolume Q (4 * t) (t - 1) : ℝ) := hM.symm
      have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hV0_nn : (0 : ℝ) ≤ (TauCeti.hammingSphereVolume Q (4 * t) (t - 1) : ℝ) :=
        Nat.cast_nonneg _
      nlinarith
    have hMt_eq : (TauCeti.hammingSphereVolume Q (4 * t) t : ℝ) = lloydSum Q (4 * t + 1) t 1 := by
      rw [lloydSum_one (by omega) (by omega), show 4 * t + 1 - 1 = 4 * t by omega,
        TauCeti.hammingSphereVolume_def, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [hMt_eq] at hM_le
    have hVprev : (TauCeti.hammingBallVolume Q (4 * t) (t - 1) : ℝ) ≤
        (1 / (3 * (Q : ℝ) - 4)) * lloydSum Q (4 * t + 1) t 1 := by
      have hstep := hgeom.trans hM_le
      have hmul := mul_le_mul_of_nonneg_left hstep
        (div_nonneg (by linarith : (0 : ℝ) ≤ 3 * ((Q : ℝ) - 1)) h3Q4.le)
      have hlhs : (3 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4)) *
          (((3 * (Q : ℝ) - 4) / (3 * ((Q : ℝ) - 1))) *
            (TauCeti.hammingBallVolume Q (4 * t) (t - 1) : ℝ)) =
          (TauCeti.hammingBallVolume Q (4 * t) (t - 1) : ℝ) := by
        field_simp [hQ1.ne', h3Q4.ne']
      have hrhs : (3 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4)) *
          ((1 / (3 * ((Q : ℝ) - 1))) * lloydSum Q (4 * t + 1) t 1) =
          (1 / (3 * (Q : ℝ) - 4)) * lloydSum Q (4 * t + 1) t 1 := by
        field_simp [hQ1.ne', h3Q4.ne']
      linarith
    have hmulQ := mul_le_mul_of_nonneg_left hVprev (Nat.cast_nonneg (α := ℝ) Q)
    have hrhs : (Q : ℝ) * ((1 / (3 * (Q : ℝ) - 4)) * lloydSum Q (4 * t + 1) t 1) =
        ((Q : ℝ) / (3 * (Q : ℝ) - 4)) * lloydSum Q (4 * t + 1) t 1 := by ring
    linarith
  have hR1 : twoCenterRatio Q (4 * t + 1) t 1 ≤
      4 * (Q : ℝ) * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4) ^ 2 := by
    rw [twoCenterRatio_eq]
    have hmul := mul_le_mul hV hc (Nat.cast_nonneg _)
      (mul_nonneg (div_nonneg (by linarith) h3Q4.le) hLpos.le)
    rw [div_le_iff₀ (sq_pos_of_pos hLpos)]
    have hrhs : 4 * (Q : ℝ) * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4) ^ 2 *
        lloydSum Q (4 * t + 1) t 1 ^ 2 =
        (4 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4) * lloydSum Q (4 * t + 1) t 1) *
          ((Q : ℝ) / (3 * (Q : ℝ) - 4) * lloydSum Q (4 * t + 1) t 1) := by
      field_simp [h3Q4.ne']
    linarith
  have hhalf : 4 * (Q : ℝ) * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4) ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h3Q4) (by norm_num)]
    nlinarith
  exact ⟨hLpos, hR1, hR1.trans hhalf⟩

/-- Critical endpoint at `s = 2` (`eq:high-endpoints`): for `Q ≥ 16` and `t ≥ 1`,
`0 < L_t^{(Q, 4t+1)}(2)` and `R_{Q; 4t+1, t}(2) ≤ 1 / 2`. -/
theorem highAlphabet_endpoint_two {Q t : ℕ} (hQ : 16 ≤ Q) (ht : 1 ≤ t) :
    0 < lloydSum Q (4 * t + 1) t 2 ∧ twoCenterRatio Q (4 * t + 1) t 2 ≤ 1 / 2 := by
  have hQr : (16 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
  have h3Q4 : (0 : ℝ) < 3 * (Q : ℝ) - 4 := by linarith
  rcases eq_or_lt_of_le ht with rfl | ht2
  · -- `t = 1`, `n = 5`, `s = 2`
    have hL : lloydSum Q 5 1 2 = 3 * (Q : ℝ) - 4 := by
      rw [lloydSum_two (by omega) (by omega) le_rfl]
      norm_num; ring
    have hLpos : 0 < lloydSum Q 5 1 2 := by rw [hL]; linarith
    refine ⟨hLpos, ?_⟩
    rw [twoCenterRatio_eq]
    rw [hL, twoBallInter_one_two]
    have hV : (TauCeti.hammingBallVolume Q 5 1 : ℝ) = 5 * (Q : ℝ) - 4 := by
      rw [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
        TauCeti.hammingSphereVolume_def]
      norm_num [Nat.cast_sub (by omega : 1 ≤ Q)]; ring
    rw [hV]
    rw [div_le_div_iff₀ (sq_pos_of_pos h3Q4) (by norm_num)]
    norm_num; nlinarith
  · -- `t ≥ 2`: prove the exact Eq. (6) bound `≤ 16 (Q - 1)^2 (Q^2 + 6 Q - 8) / (3 Q - 4)^4 ≤ 1 / 2`
    have ht_ge2 : 2 ≤ t := ht2
    have hL1_pos : 0 < lloydSum Q (4 * t + 1) t 1 := (highAlphabet_endpoint_one hQ ht).1
    have hV := hammingBallVolume_critical_le_lloyd_one hQ ht
    -- Exact binomial identities relating `C(4t-1, t)` and `C(4t-1, t-1)` to `C(4t, t)`
    have hch_t : ((4 * t - 1).choose t : ℝ) = (3 / 4 : ℝ) * ((4 * t).choose t : ℝ) := by
      have hnat : (4 * t - 1).choose t * (4 * t) = (4 * t).choose t * (3 * t) := by
        have h1 := Nat.add_one_mul_choose_eq (4 * t - 1) (3 * t - 1)
        have hs1 : (4 * t - 1) + 1 = 4 * t := by omega
        have hs2 : (3 * t - 1) + 1 = 3 * t := by omega
        rw [hs1, hs2] at h1
        have hsym1 : (4 * t).choose (3 * t) = (4 * t).choose t := by
          rw [← Nat.choose_symm (by omega : t ≤ 4 * t), show 4 * t - t = 3 * t by omega]
        have hsym2 : (4 * t - 1).choose (3 * t - 1) = (4 * t - 1).choose t := by
          rw [← Nat.choose_symm (by omega : t ≤ 4 * t - 1),
            show 4 * t - 1 - t = 3 * t - 1 by omega]
        rw [hsym1, hsym2] at h1; linarith
      have hR : ((4 * t - 1).choose t : ℝ) * (4 * (t : ℝ)) =
          ((4 * t).choose t : ℝ) * (3 * (t : ℝ)) := by exact_mod_cast hnat
      have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hch_tm1 : ((4 * t - 1).choose (t - 1) : ℝ) = (1 / 4 : ℝ) * ((4 * t).choose t : ℝ) := by
      have hnat : (4 * t - 1).choose (t - 1) * (4 * t) = (4 * t).choose t * t := by
        have h1 := Nat.add_one_mul_choose_eq (4 * t - 1) (t - 1)
        rw [show (4 * t - 1) + 1 = 4 * t by omega, show (t - 1) + 1 = t by omega] at h1
        linarith
      have hR : ((4 * t - 1).choose (t - 1) : ℝ) * (4 * (t : ℝ)) =
          ((4 * t).choose t : ℝ) * (t : ℝ) := by exact_mod_cast hnat
      have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hL2_eq : lloydSum Q (4 * t + 1) t 2 =
        ((3 * (Q : ℝ) - 4) / (4 * ((Q : ℝ) - 1))) * lloydSum Q (4 * t + 1) t 1 := by
      rw [lloydSum_two (by omega) (by omega) ht, lloydSum_one (by omega) (by omega),
        show 4 * t + 1 - 2 = 4 * t - 1 by omega, show 4 * t + 1 - 1 = 4 * t by omega,
        hch_t, hch_tm1]
      have hpow : ((Q : ℝ) - 1) ^ t = ((Q : ℝ) - 1) * ((Q : ℝ) - 1) ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      rw [hpow]
      field_simp [hQ1.ne']
      ring
    have hL2_pos : 0 < lloydSum Q (4 * t + 1) t 2 := by
      rw [hL2_eq]; exact mul_pos (div_pos h3Q4 (by linarith)) hL1_pos
    refine ⟨hL2_pos, ?_⟩
    -- Bound `V_{t-1}(4t-1)` and `V_{t-2}(4t-1)`
    have hθ_lt : (1 : ℝ) / (3 * ((Q : ℝ) - 1)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have h1m : 1 - 1 / (3 * ((Q : ℝ) - 1)) = (3 * (Q : ℝ) - 4) / (3 * ((Q : ℝ) - 1)) := by
      field_simp [hQ1.ne']; ring
    have hV1 : (TauCeti.hammingBallVolume Q (4 * t - 1) (t - 1) : ℝ) ≤
        (3 / (4 * (3 * (Q : ℝ) - 4))) * lloydSum Q (4 * t + 1) t 1 := by
      have hθ1 : ((t - 1 : ℕ) : ℝ) / ((((4 * t - 1) - (t - 1) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤
          1 / (3 * ((Q : ℝ) - 1)) := by
        have hden1 : (0 : ℝ) < ((4 * t - 1 - (t - 1) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) :=
          mul_pos (Nat.cast_pos.mpr (by omega)) hQ1
        rw [div_le_div_iff₀ hden1 (by linarith)]
        have h1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
        have h2 : ((4 * t - 1 - (t - 1) + 1 : ℕ) : ℝ) = 3 * (t : ℝ) + 1 := by
          have : 4 * t - 1 - (t - 1) + 1 = 3 * t + 1 := by omega
          rw [this]; push_cast; ring
        rw [h1, h2]; nlinarith
      have hgeom := hammingBallVolume_le_geom (Q := Q) (m := 4 * t - 1) (k := t - 1)
        (by omega) (by omega) hθ1
      rw [h1m, TauCeti.hammingSphereVolume_def, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, hch_tm1] at hgeom
      have hM1_eq : (1 / 4 : ℝ) * ((4 * t).choose t : ℝ) * ((Q : ℝ) - 1) ^ (t - 1) =
          (1 / (4 * ((Q : ℝ) - 1))) * lloydSum Q (4 * t + 1) t 1 := by
        rw [lloydSum_one (by omega) (by omega), show 4 * t + 1 - 1 = 4 * t by omega]
        have hpow : ((Q : ℝ) - 1) ^ t = ((Q : ℝ) - 1) * ((Q : ℝ) - 1) ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
        rw [hpow]; field_simp [hQ1.ne']
      rw [hM1_eq] at hgeom
      have hmul := mul_le_mul_of_nonneg_left hgeom
        (div_nonneg (by linarith : (0 : ℝ) ≤ 3 * ((Q : ℝ) - 1)) h3Q4.le)
      have hlhs : (3 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4)) *
          (((3 * (Q : ℝ) - 4) / (3 * ((Q : ℝ) - 1))) *
            (TauCeti.hammingBallVolume Q (4 * t - 1) (t - 1) : ℝ)) =
          (TauCeti.hammingBallVolume Q (4 * t - 1) (t - 1) : ℝ) := by
        field_simp [hQ1.ne', h3Q4.ne']
      have hrhs : (3 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4)) *
          ((1 / (4 * ((Q : ℝ) - 1))) * lloydSum Q (4 * t + 1) t 1) =
          (3 / (4 * (3 * (Q : ℝ) - 4))) * lloydSum Q (4 * t + 1) t 1 := by
        field_simp [hQ1.ne', h3Q4.ne']
      linarith
    have hV2 : (TauCeti.hammingBallVolume Q (4 * t - 1) (t - 2) : ℝ) ≤
        (1 / (4 * ((Q : ℝ) - 1) * (3 * (Q : ℝ) - 4))) * lloydSum Q (4 * t + 1) t 1 := by
      have hθ2 : ((t - 2 : ℕ) : ℝ) / ((((4 * t - 1) - (t - 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤
          1 / (3 * ((Q : ℝ) - 1)) := by
        have hden1 : (0 : ℝ) < ((4 * t - 1 - (t - 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) :=
          mul_pos (Nat.cast_pos.mpr (by omega)) hQ1
        rw [div_le_div_iff₀ hden1 (by linarith)]
        have h1 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub ht_ge2, Nat.cast_ofNat]
        have h2 : ((4 * t - 1 - (t - 2) + 1 : ℕ) : ℝ) = 3 * (t : ℝ) + 2 := by
          have : 4 * t - 1 - (t - 2) + 1 = 3 * t + 2 := by omega
          rw [this]; push_cast; ring
        rw [h1, h2]; nlinarith
      have hgeom := hammingBallVolume_le_geom (Q := Q) (m := 4 * t - 1) (k := t - 2)
        (by omega) (by omega) hθ2
      rw [h1m] at hgeom
      have hMprev := hammingSphereVolume_prev_eq (Q := Q) (m := 4 * t - 1) (k := t - 1)
        (by omega) (by omega) (by omega)
      rw [show t - 1 - 1 = t - 2 by omega,
        show 4 * t - 1 - (t - 1) + 1 = 3 * t + 1 by omega] at hMprev
      have hM2_le : (TauCeti.hammingSphereVolume Q (4 * t - 1) (t - 2) : ℝ) ≤
          (1 / (12 * ((Q : ℝ) - 1) ^ 2)) * lloydSum Q (4 * t + 1) t 1 := by
        have h1 : (TauCeti.hammingSphereVolume Q (4 * t - 1) (t - 2) : ℝ) ≤
            (1 / (3 * ((Q : ℝ) - 1))) *
              (TauCeti.hammingSphereVolume Q (4 * t - 1) (t - 1) : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 3 * ((Q : ℝ) - 1))]
          have h3 : 3 * ((t - 1 : ℕ) : ℝ) ≤ ((3 * t + 1 : ℕ) : ℝ) := by
            have : 3 * (t - 1) ≤ 3 * t + 1 := by omega
            exact_mod_cast this
          have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hnn : (0 : ℝ) ≤ (TauCeti.hammingSphereVolume Q (4 * t - 1) (t - 2) : ℝ) :=
            Nat.cast_nonneg _
          nlinarith
        have hM1_eq : (TauCeti.hammingSphereVolume Q (4 * t - 1) (t - 1) : ℝ) =
            (1 / (4 * ((Q : ℝ) - 1))) * lloydSum Q (4 * t + 1) t 1 := by
          rw [TauCeti.hammingSphereVolume_def, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, hch_tm1, lloydSum_one (by omega)
            (by omega), show 4 * t + 1 - 1 = 4 * t by omega]
          have hpow : ((Q : ℝ) - 1) ^ t = ((Q : ℝ) - 1) * ((Q : ℝ) - 1) ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
          rw [hpow]; field_simp [hQ1.ne']
        rw [hM1_eq] at h1
        have heq : (1 / (3 * ((Q : ℝ) - 1))) *
            ((1 / (4 * ((Q : ℝ) - 1))) * lloydSum Q (4 * t + 1) t 1) =
            (1 / (12 * ((Q : ℝ) - 1) ^ 2)) * lloydSum Q (4 * t + 1) t 1 := by
          field_simp [hQ1.ne']; ring
        linarith
      have hstep := hgeom.trans hM2_le
      have hmul := mul_le_mul_of_nonneg_left hstep
        (div_nonneg (by linarith : (0 : ℝ) ≤ 3 * ((Q : ℝ) - 1)) h3Q4.le)
      have hlhs : (3 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4)) *
          (((3 * (Q : ℝ) - 4) / (3 * ((Q : ℝ) - 1))) *
            (TauCeti.hammingBallVolume Q (4 * t - 1) (t - 2) : ℝ)) =
          (TauCeti.hammingBallVolume Q (4 * t - 1) (t - 2) : ℝ) := by
        field_simp [hQ1.ne', h3Q4.ne']
      have hrhs : (3 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4)) *
          ((1 / (12 * ((Q : ℝ) - 1) ^ 2)) * lloydSum Q (4 * t + 1) t 1) =
          (1 / (4 * ((Q : ℝ) - 1) * (3 * (Q : ℝ) - 4))) * lloydSum Q (4 * t + 1) t 1 := by
        field_simp [hQ1.ne', h3Q4.ne']; ring
      linarith
    have hc2 : (twoBallInter Q (4 * t + 1) t 2 : ℝ) ≤
        (((Q : ℝ) ^ 2 + 6 * (Q : ℝ) - 8) / (4 * ((Q : ℝ) - 1) * (3 * (Q : ℝ) - 4))) *
          lloydSum Q (4 * t + 1) t 1 := by
      rw [twoBallInter_two (by omega) ht_ge2, show 4 * t + 1 - 2 = 4 * t - 1 by omega]
      push_cast [Nat.cast_sub (show 2 ≤ Q ^ 2 by nlinarith)]
      have hQ2_nn : (0 : ℝ) ≤ (Q : ℝ) ^ 2 - 2 := by nlinarith
      have hsum : 2 * (TauCeti.hammingBallVolume Q (4 * t - 1) (t - 1) : ℝ) +
          ((Q : ℝ) ^ 2 - 2) * (TauCeti.hammingBallVolume Q (4 * t - 1) (t - 2) : ℝ) ≤
          2 * ((3 / (4 * (3 * (Q : ℝ) - 4))) * lloydSum Q (4 * t + 1) t 1) +
          ((Q : ℝ) ^ 2 - 2) *
            ((1 / (4 * ((Q : ℝ) - 1) * (3 * (Q : ℝ) - 4))) * lloydSum Q (4 * t + 1) t 1) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hV1 (by norm_num))
          (mul_le_mul_of_nonneg_left hV2 hQ2_nn)
      have hrhs : 2 * ((3 / (4 * (3 * (Q : ℝ) - 4))) * lloydSum Q (4 * t + 1) t 1) +
          ((Q : ℝ) ^ 2 - 2) *
            ((1 / (4 * ((Q : ℝ) - 1) * (3 * (Q : ℝ) - 4))) * lloydSum Q (4 * t + 1) t 1) =
          (((Q : ℝ) ^ 2 + 6 * (Q : ℝ) - 8) / (4 * ((Q : ℝ) - 1) * (3 * (Q : ℝ) - 4))) *
            lloydSum Q (4 * t + 1) t 1 := by
        field_simp [hQ1.ne', h3Q4.ne']; ring
      linarith
    have hR2 : twoCenterRatio Q (4 * t + 1) t 2 ≤
        16 * ((Q : ℝ) - 1) ^ 2 * ((Q : ℝ) ^ 2 + 6 * (Q : ℝ) - 8) / (3 * (Q : ℝ) - 4) ^ 4 := by
      rw [twoCenterRatio_eq]
      rw [div_le_iff₀ (sq_pos_of_pos hL2_pos)]
      have hmul := mul_le_mul hV hc2 (Nat.cast_nonneg _)
        (mul_nonneg (div_nonneg (by linarith) h3Q4.le) hL1_pos.le)
      rw [hL2_eq]
      have hrhs : 16 * ((Q : ℝ) - 1) ^ 2 * ((Q : ℝ) ^ 2 + 6 * (Q : ℝ) - 8) / (3 * (Q : ℝ) - 4) ^ 4 *
          ((3 * (Q : ℝ) - 4) / (4 * ((Q : ℝ) - 1)) * lloydSum Q (4 * t + 1) t 1) ^ 2 =
          (4 * ((Q : ℝ) - 1) / (3 * (Q : ℝ) - 4) * lloydSum Q (4 * t + 1) t 1) *
            (((Q : ℝ) ^ 2 + 6 * (Q : ℝ) - 8) / (4 * ((Q : ℝ) - 1) * (3 * (Q : ℝ) - 4)) *
              lloydSum Q (4 * t + 1) t 1) := by
        field_simp [hQ1.ne', h3Q4.ne']; ring
      linarith
    have hhalf : 16 * ((Q : ℝ) - 1) ^ 2 * ((Q : ℝ) ^ 2 + 6 * (Q : ℝ) - 8) /
        (3 * (Q : ℝ) - 4) ^ 4 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (pow_pos h3Q4 4) (by norm_num)]
      set p : ℝ := (Q : ℝ) - 16
      have hp : 0 ≤ p := by dsimp [p]; linarith
      have hpoly : (3 * (Q : ℝ) - 4) ^ 4 -
          32 * ((Q : ℝ) - 1) ^ 2 * ((Q : ℝ) ^ 2 + 6 * (Q : ℝ) - 8) =
          1271296 + 418368 * p + 49856 * p ^ 2 + 2576 * p ^ 3 + 49 * p ^ 4 := by
        dsimp [p]; ring
      have hnn : 0 ≤ 1271296 + 418368 * p + 49856 * p ^ 2 + 2576 * p ^ 3 + 49 * p ^ 4 := by
        positivity
      linarith
    exact hR2.trans hhalf

end CriticalEndpoints

/-! ### 2. One-Step Separation Comparison for `Q ≥ 16` at `n = 4 * t + 1` -/

section HighAlphabetStep

private lemma highAlphabet_riccati_barrier {Q t s : ℕ} (hQ : 16 ≤ Q) (ht : 1 ≤ t)
    (hs2 : 2 ≤ s) (hst : s < 2 * t) :
    let v : ℝ := (14 * (t : ℝ) - 6 * (s : ℝ)) / (20 * (t : ℝ) - 7 * (s : ℝ))
    let u : ℝ := (1 - v) / (1 + ((Q : ℝ) - 1) * v)
    0 < v ∧ v < 1 ∧ 0 < u ∧ u < 1 ∧
      riccatiA Q (4 * t - 1) t * u ^ 2 -
        riccatiB Q (4 * t - 1) (s - 1) t * u + (t : ℝ) ≤ 0 := by
  intro v u
  have hQr : (16 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
  have hs_le : (s : ℝ) + 1 ≤ 2 * (t : ℝ) := by exact_mod_cast hst
  have hNpos : 0 < 14 * (t : ℝ) - 6 * (s : ℝ) := by linarith
  have hDpos : 0 < 20 * (t : ℝ) - 7 * (s : ℝ) := by linarith
  have hNltD : 14 * (t : ℝ) - 6 * (s : ℝ) < 20 * (t : ℝ) - 7 * (s : ℝ) := by linarith
  have hv_pos : 0 < v := div_pos hNpos hDpos
  have hv_lt1 : v < 1 := (div_lt_one hDpos).mpr hNltD
  have hden_pos : 0 < 1 + ((Q : ℝ) - 1) * v := by nlinarith
  have hu_pos : 0 < u := div_pos (by linarith) hden_pos
  have hu_lt1 : u < 1 := by
    dsimp [u]; rw [div_lt_one hden_pos]; nlinarith
  refine ⟨hv_pos, hv_lt1, hu_pos, hu_lt1, ?_⟩
  -- Clear denominator `t * (D_v + (Q - 1) * N_v)^2` in `(p = Q - 16, a = s - 2, b = 2t - 1 - s)`.
  set p : ℝ := (Q : ℝ) - 16
  set a : ℝ := (s : ℝ) - 2
  set b : ℝ := 2 * (t : ℝ) - 1 - (s : ℝ)
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have ha : 0 ≤ a := by dsimp [a]; exact sub_nonneg.mpr (Nat.cast_le.mpr hs2)
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hUden_pos : 0 < (20 * (t : ℝ) - 7 * (s : ℝ)) +
      ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ)) := by nlinarith
  have hU_eq : u = (6 * (t : ℝ) - (s : ℝ)) /
      ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) := by
    have hden_v : 1 + ((Q : ℝ) - 1) * v =
        ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) /
          (20 * (t : ℝ) - 7 * (s : ℝ)) := by
      rw [eq_div_iff hDpos.ne', add_mul, one_mul, mul_assoc,
        show v * (20 * (t : ℝ) - 7 * (s : ℝ)) = 14 * (t : ℝ) - 6 * (s : ℝ) from
          div_mul_cancel₀ _ hDpos.ne']
    have hnum_v : 1 - v = (6 * (t : ℝ) - (s : ℝ)) / (20 * (t : ℝ) - 7 * (s : ℝ)) := by
      rw [eq_div_iff hDpos.ne', sub_mul, one_mul,
        show v * (20 * (t : ℝ) - 7 * (s : ℝ)) = 14 * (t : ℝ) - 6 * (s : ℝ) from
          div_mul_cancel₀ _ hDpos.ne']
      ring
    dsimp [u]; rw [hnum_v, hden_v, div_div_div_cancel_right₀ hDpos.ne']
  have hcast1 : ((4 * t - 1 : ℕ) : ℝ) = 4 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast2 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one]
  rw [riccatiA_eq, riccatiB_eq]
  rw [hU_eq, hcast1, hcast2]
  have hnum_neg :
      ((Q : ℝ) - 1) * (4 * (t : ℝ) - 1 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
          (6 * (t : ℝ) - (s : ℝ)) ^ 2 -
        (((Q : ℝ) - 1) * (4 * (t : ℝ) - 1) - (Q : ℝ) * ((s : ℝ) - 1) -
            ((Q : ℝ) - 2) * ((t : ℝ) - 1)) * (t : ℝ) * (6 * (t : ℝ) - (s : ℝ)) *
          ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) +
        (t : ℝ) ^ 2 *
          ((20 * (t : ℝ) - 7 * (s : ℝ)) +
            ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) ^ 2 ≤ 0 := by
    have hcert : -4 * (((Q : ℝ) - 1) * (4 * (t : ℝ) - 1 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
          (6 * (t : ℝ) - (s : ℝ)) ^ 2 -
        (((Q : ℝ) - 1) * (4 * (t : ℝ) - 1) - (Q : ℝ) * ((s : ℝ) - 1) -
            ((Q : ℝ) - 2) * ((t : ℝ) - 1)) * (t : ℝ) * (6 * (t : ℝ) - (s : ℝ)) *
          ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) +
        (t : ℝ) ^ 2 *
          ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) ^ 2) =
        116490 + 181694 * b + 97982 * b ^ 2 + 23498 * b ^ 3 + 2240 * b ^ 4 + 87218 * a +
        94324 * a * b + 25730 * a * b ^ 2 + 1824 * a * b ^ 3 + 21440 * a ^ 2 +
        13312 * a ^ 2 * b + 32 * a ^ 2 * b ^ 2 + 1768 * a ^ 3 + 448 * a ^ 3 * b + 16852 * p +
        27176 * p * b + 15240 * p * b ^ 2 + 3776 * p * b ^ 3 + 364 * p * b ^ 4 + 13620 * p * a +
        15810 * p * a * b + 5024 * p * a * b ^ 2 + 482 * p * a * b ^ 3 + 3868 * p * a ^ 2 +
        2854 * p * a ^ 2 * b + 274 * p * a ^ 2 * b ^ 2 + 448 * p * a ^ 3 + 172 * p * a ^ 3 * b +
        16 * p * a ^ 4 + 594 * p ^ 2 + 984 * p ^ 2 * b + 568 * p ^ 2 * b ^ 2 +
        144 * p ^ 2 * b ^ 3 + 14 * p ^ 2 * b ^ 4 + 507 * p ^ 2 * a + 617 * p ^ 2 * a * b +
        213 * p ^ 2 * a * b ^ 2 + 23 * p ^ 2 * a * b ^ 3 + 157 * p ^ 2 * a ^ 2 +
        126 * p ^ 2 * a ^ 2 * b + 17 * p ^ 2 * a ^ 2 * b ^ 2 + 21 * p ^ 2 * a ^ 3 +
        9 * p ^ 2 * a ^ 3 * b + p ^ 2 * a ^ 4 := by
      have hQeq : (Q : ℝ) = p + 16 := by dsimp [p]; ring
      have hseq : (s : ℝ) = a + 2 := by dsimp [a]; ring
      have hteq : (t : ℝ) = (a + b + 3) / 2 := by dsimp [a, b]; ring
      rw [hQeq, hseq, hteq]; ring
    have hnn : 0 ≤ -4 * (((Q : ℝ) - 1) * (4 * (t : ℝ) - 1 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
          (6 * (t : ℝ) - (s : ℝ)) ^ 2 -
        (((Q : ℝ) - 1) * (4 * (t : ℝ) - 1) - (Q : ℝ) * ((s : ℝ) - 1) -
            ((Q : ℝ) - 2) * ((t : ℝ) - 1)) * (t : ℝ) * (6 * (t : ℝ) - (s : ℝ)) *
          ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) +
        (t : ℝ) ^ 2 *
          ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) ^ 2) := by
      rw [hcert]; positivity
    linarith
  have hdiv_eq :
      ((Q : ℝ) - 1) * (4 * (t : ℝ) - 1 - (t : ℝ) + 2) * ((t : ℝ) - 1) / (t : ℝ) *
          ((6 * (t : ℝ) - (s : ℝ)) /
            ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ)))) ^ 2 -
        (((Q : ℝ) - 1) * (4 * (t : ℝ) - 1) - (Q : ℝ) * ((s : ℝ) - 1) -
            ((Q : ℝ) - 2) * ((t : ℝ) - 1)) *
          ((6 * (t : ℝ) - (s : ℝ)) /
            ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ)))) +
        (t : ℝ) =
      (((Q : ℝ) - 1) * (4 * (t : ℝ) - 1 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
            (6 * (t : ℝ) - (s : ℝ)) ^ 2 -
          (((Q : ℝ) - 1) * (4 * (t : ℝ) - 1) - (Q : ℝ) * ((s : ℝ) - 1) -
              ((Q : ℝ) - 2) * ((t : ℝ) - 1)) * (t : ℝ) * (6 * (t : ℝ) - (s : ℝ)) *
            ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) +
          (t : ℝ) ^ 2 *
            ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) ^ 2) /
        ((t : ℝ) *
          ((20 * (t : ℝ) - 7 * (s : ℝ)) + ((Q : ℝ) - 1) * (14 * (t : ℝ) - 6 * (s : ℝ))) ^ 2) := by
    have hgen : ∀ x y z d1 d2 : ℝ, d1 ≠ 0 → d2 ≠ 0 →
        x / d1 * (y / d2) ^ 2 - z * (y / d2) + d1 =
        (x * y ^ 2 - z * d1 * y * d2 + d1 ^ 2 * d2 ^ 2) / (d1 * d2 ^ 2) := fun x y z d1 d2 h1 h2 ↦
      by field_simp [h1, h2]
    exact hgen _ _ _ _ _ htpos.ne' hUden_pos.ne'
  rw [hdiv_eq]
  exact div_nonpos_of_nonpos_of_nonneg hnum_neg (by positivity)

private lemma highAlphabet_optA_main_core {a b v θ16 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1mv2_eq : 1 - v ^ 2 = ((3 * a + 10 * b) ^ 2 - (a + 7 * b) ^ 2) / (3 * a + 10 * b) ^ 2)
    (hθ16_eq : θ16 = b / (15 * (2 * a + 3 * b))) (hM_pos : 0 < 2 * a + 3 * b)
    (hDv_pos : 0 < 3 * a + 10 * b) (hθ16_nn : 0 ≤ θ16) :
    (1 - v ^ 2) * ((1 + θ16 + (12 / 5 : ℝ) * Real.sqrt θ16) * (1 + 15 * θ16)) ≤
      (1 - θ16) ^ 2 := by
  set M : ℝ := 2 * a + 3 * b
  set Dv : ℝ := 3 * a + 10 * b
  set omv : ℝ := Dv ^ 2 - (a + 7 * b) ^ 2
  have hDiff_eq : Dv ^ 2 * (15 * M - b) ^ 2 - omv * (M + b) * 15 * (15 * M + b) =
      52840 * b ^ 4 + 91020 * a * b ^ 3 + 51564 * a ^ 2 * b ^ 2 +
        10920 * a ^ 3 * b + 900 * a ^ 4 := by dsimp [M, Dv, omv]; ring
  have hDiff_nn : 0 ≤ Dv ^ 2 * (15 * M - b) ^ 2 - omv * (M + b) * 15 * (15 * M + b) := by
    rw [hDiff_eq]; positivity
  have hSq_eq : 25 * (Dv ^ 2 * (15 * M - b) ^ 2 - omv * (M + b) * 15 * (15 * M + b)) ^ 2 -
      144 * omv ^ 2 * (M + b) ^ 2 * M * 3375 * b =
      9125512000 * b ^ 8 + 29892984000 * a * b ^ 7 + 36905658000 * a ^ 2 * b ^ 6 +
      21906420000 * a ^ 3 * b ^ 5 + 7496816400 * a ^ 4 * b ^ 4 +
      2623284000 * a ^ 5 * b ^ 3 + 1071396000 * a ^ 6 * b ^ 2 +
      242568000 * a ^ 7 * b + 20250000 * a ^ 8 := by dsimp [M, Dv, omv]; ring
  have hSq_nn : 0 ≤ 25 * (Dv ^ 2 * (15 * M - b) ^ 2 - omv * (M + b) * 15 * (15 * M + b)) ^ 2 -
      144 * omv ^ 2 * (M + b) ^ 2 * M * 3375 * b := by rw [hSq_eq]; positivity
  have hsq_rad' : (12 * omv * (M + b) * 15 * (15 * M) * Real.sqrt θ16) ^ 2 =
      144 * omv ^ 2 * (M + b) ^ 2 * M * 3375 * b := by
    rw [mul_pow, Real.sq_sqrt hθ16_nn, hθ16_eq]
    field_simp [hM_pos.ne']; ring
  have hrad' : 12 * omv * (M + b) * 15 * (15 * M) * Real.sqrt θ16 ≤
      5 * (Dv ^ 2 * (15 * M - b) ^ 2 - omv * (M + b) * 15 * (15 * M + b)) := by
    nlinarith only [hDiff_nn, hSq_nn, hsq_rad',
      sq_nonneg (5 * (Dv ^ 2 * (15 * M - b) ^ 2 - omv * (M + b) * 15 * (15 * M + b)) -
        12 * omv * (M + b) * 15 * (15 * M) * Real.sqrt θ16)]
  have hscale : (1 - v ^ 2) * ((1 + θ16 + (12 / 5 : ℝ) * Real.sqrt θ16) * (1 + 15 * θ16)) -
      (1 - θ16) ^ 2 =
      (12 * omv * (M + b) * 15 * (15 * M) * Real.sqrt θ16 -
        5 * (Dv ^ 2 * (15 * M - b) ^ 2 - omv * (M + b) * 15 * (15 * M + b))) /
        (5 * Dv ^ 2 * (15 * M) ^ 2) := by
    have hgen : ∀ x y r m d : ℝ, m ≠ 0 → d ≠ 0 →
        (x / d ^ 2) * ((1 + y / (15 * m) + (12 / 5 : ℝ) * r) * (1 + 15 * (y / (15 * m)))) -
          (1 - y / (15 * m)) ^ 2 =
        (12 * x * (m + y) * 15 * (15 * m) * r -
          5 * (d ^ 2 * (15 * m - y) ^ 2 - x * (m + y) * 15 * (15 * m + y))) /
          (5 * d ^ 2 * (15 * m) ^ 2) := fun x y r m d hm hd ↦ by
      field_simp [hm, hd]; ring
    simpa only [h1mv2_eq, hθ16_eq] using hgen omv b (Real.sqrt θ16) M Dv hM_pos.ne' hDv_pos.ne'
  have hden_pos : 0 < 5 * Dv ^ 2 * (15 * M) ^ 2 := by positivity
  have hnum_le : 12 * omv * (M + b) * 15 * (15 * M) * Real.sqrt θ16 -
      5 * (Dv ^ 2 * (15 * M - b) ^ 2 - omv * (M + b) * 15 * (15 * M + b)) ≤ 0 := by
    linarith only [hrad']
  have hnp := div_nonpos_of_nonpos_of_nonneg hnum_le hden_pos.le
  linarith only [hscale, hnp]

private lemma highAlphabet_optA_odd_core {a b v θ16 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1mv2_eq : 1 - v ^ 2 = ((3 * a + 10 * b) ^ 2 - (a + 7 * b) ^ 2) / (3 * a + 10 * b) ^ 2)
    (hθ16_eq : θ16 = b / (15 * (2 * a + 3 * b))) (hM_pos : 0 < 2 * a + 3 * b)
    (hDv_pos : 0 < 3 * a + 10 * b) (hθ16_nn : 0 ≤ θ16) :
    (1 - v ^ 2) *
      ((1 + θ16 + 1 / 14 + (5 / 4 : ℝ) * Real.sqrt θ16) * (1 + 15 * θ16)) ≤ (1 - θ16) ^ 2 := by
  set M : ℝ := 2 * a + 3 * b
  set Dv : ℝ := 3 * a + 10 * b
  set omv : ℝ := Dv ^ 2 - (a + 7 * b) ^ 2
  set D0 : ℝ := Dv ^ 2 * (15 * M - b) ^ 2 * 14 -
    omv * (M + b) * 15 * ((15 * M + b) * 14 + 15 * M)
  have hDiff_eq : D0 = 602060 * b ^ 4 + 989430 * a * b ^ 3 + 509496 * a ^ 2 * b ^ 2 +
      86280 * a ^ 3 * b + 5400 * a ^ 4 := by dsimp [D0, M, Dv, omv]; ring
  have hDiff_nn : 0 ≤ D0 := by rw [hDiff_eq]; positivity
  have hSq_eq : 16 * D0 ^ 2 - 25 * omv ^ 2 * (M + b) ^ 2 * 196 * M * 3375 * b =
      3734946097600 * b ^ 8 + 11896646625600 * a * b ^ 7 +
      15051901524720 * a ^ 2 * b ^ 6 + 9572284750560 * a ^ 3 * b ^ 5 +
      3210438805056 * a ^ 4 * b ^ 4 + 569545580160 * a ^ 5 * b ^ 3 +
      63206323200 * a ^ 6 * b ^ 2 + 6441984000 * a ^ 7 * b + 466560000 * a ^ 8 := by
    dsimp [D0, M, Dv, omv]; ring
  have hSq_nn : 0 ≤ 16 * D0 ^ 2 - 25 * omv ^ 2 * (M + b) ^ 2 * 196 * M * 3375 * b := by
    rw [hSq_eq]; positivity
  have hsq_rad' : (5 * omv * (M + b) * 14 * 15 * (15 * M) * Real.sqrt θ16) ^ 2 =
      25 * omv ^ 2 * (M + b) ^ 2 * 196 * M * 3375 * b := by
    rw [mul_pow, Real.sq_sqrt hθ16_nn, hθ16_eq]
    field_simp [hM_pos.ne']; ring
  have hrad' : 5 * omv * (M + b) * 14 * 15 * (15 * M) * Real.sqrt θ16 ≤ 4 * D0 := by
    nlinarith only [hDiff_nn, hSq_nn, hsq_rad',
      sq_nonneg (4 * D0 - 5 * omv * (M + b) * 14 * 15 * (15 * M) * Real.sqrt θ16)]
  have hscale : (1 - v ^ 2) *
      ((1 + θ16 + 1 / 14 + (5 / 4 : ℝ) * Real.sqrt θ16) * (1 + 15 * θ16)) -
      (1 - θ16) ^ 2 =
      (5 * omv * (M + b) * 14 * 15 * (15 * M) * Real.sqrt θ16 - 4 * D0) /
        (56 * Dv ^ 2 * (15 * M) ^ 2) := by
    have hgen : ∀ x y r m d : ℝ, m ≠ 0 → d ≠ 0 →
        (x / d ^ 2) * ((1 + y / (15 * m) + 1 / 14 + (5 / 4 : ℝ) * r) * (1 + 15 * (y / (15 * m)))) -
          (1 - y / (15 * m)) ^ 2 =
        (5 * x * (m + y) * 14 * 15 * (15 * m) * r -
          4 * (d ^ 2 * (15 * m - y) ^ 2 * 14 - x * (m + y) * 15 * ((15 * m + y) * 14 + 15 * m))) /
          (56 * d ^ 2 * (15 * m) ^ 2) := fun x y r m d hm hd ↦ by
      field_simp [hm, hd]; ring
    simpa only [h1mv2_eq, hθ16_eq] using hgen omv b (Real.sqrt θ16) M Dv hM_pos.ne' hDv_pos.ne'
  have hden_pos : 0 < 56 * Dv ^ 2 * (15 * M) ^ 2 := by positivity
  have hnum_le : 5 * omv * (M + b) * 14 * 15 * (15 * M) * Real.sqrt θ16 - 4 * D0 ≤ 0 := by
    linarith only [hrad']
  have hnp := div_nonpos_of_nonpos_of_nonneg hnum_le hden_pos.le
  linarith only [hscale, hnp]

private lemma highAlphabet_optA_le_v_sq {Q t s : ℕ} (hQ : 16 ≤ Q) (ht : 1 ≤ t)
    (hs2 : 2 ≤ s) (hst : s < 2 * t) :
    (twoBallInter Q (4 * t + 1) t (s + 1) : ℝ) / (twoBallInter Q (4 * t + 1) t s : ℝ) ≤
      ((14 * (t : ℝ) - 6 * (s : ℝ)) / (20 * (t : ℝ) - 7 * (s : ℝ))) ^ 2 := by
  have hQr : (16 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
  have hQ2 : (0 : ℝ) < (Q : ℝ) - 2 := by linarith
  set a : ℝ := (s : ℝ)
  set b : ℝ := 2 * (t : ℝ) - (s : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := by
    dsimp [b]; have : (s : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hst.le
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hMpos : 0 < 6 * (t : ℝ) - (s : ℝ) := by linarith
  have hDpos : 0 < 20 * (t : ℝ) - 7 * (s : ℝ) := by linarith
  set kmax : ℕ := t - (s + 1) / 2
  set θmax : ℝ := (kmax : ℝ) / ((((4 * t + 1 - 1) - s - kmax + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))
  set θ16 : ℝ := b / ((6 * (t : ℝ) - (s : ℝ)) * 15)
  have hθ16_nn : 0 ≤ θ16 := by dsimp [θ16]; positivity
  have hθ16_lt : θ16 < 1 := by
    dsimp [θ16, b]; rw [div_lt_one (by linarith)]; linarith
  -- Core ratio bound `kmax / (4t - s - kmax + 1) ≤ b / (6t - s)`
  have hbase_le : (kmax : ℝ) / (((4 * t + 1 - 1 - s - kmax + 1 : ℕ) : ℝ)) ≤
      b / (6 * (t : ℝ) - (s : ℝ)) := by
    have hden1 : (0 : ℝ) < ((4 * t + 1 - 1 - s - kmax + 1 : ℕ) : ℝ) := by
      have : 1 ≤ 4 * t + 1 - 1 - s - kmax + 1 := by dsimp [kmax]; omega
      exact Nat.cast_pos.mpr this
    rw [div_le_div_iff₀ hden1 hMpos]
    have hk_le : 2 * (kmax : ℝ) ≤ b := by
      dsimp [kmax, b]
      have : 2 * (t - (s + 1) / 2) ≤ 2 * t - s := by omega
      have hR : ((2 * (t - (s + 1) / 2) : ℕ) : ℝ) ≤ ((2 * t - s : ℕ) : ℝ) :=
        Nat.cast_le.mpr this
      push_cast [Nat.cast_sub (show s ≤ 2 * t by omega)] at hR
      linarith
    have hm_ge : 6 * (t : ℝ) - (s : ℝ) ≤ 2 * ((4 * t + 1 - 1 - s - kmax + 1 : ℕ) : ℝ) := by
      have : 6 * t - s ≤ 2 * (4 * t + 1 - 1 - s - kmax + 1) := by dsimp [kmax]; omega
      have hR : ((6 * t - s : ℕ) : ℝ) ≤ ((2 * (4 * t + 1 - 1 - s - kmax + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr this
      rw [Nat.cast_sub (show s ≤ 6 * t by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_ofNat] at hR
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) kmax]
  have hθ_le : θmax ≤ θ16 := by
    dsimp [θmax, θ16]
    rw [← div_div, ← div_div]
    exact div_le_div₀ (div_nonneg hb hMpos.le) hbase_le (by norm_num) (by linarith)
  have hθ_lt : θmax < 1 := hθ_le.trans_lt hθ16_lt
  have hQθ_le : (Q : ℝ) * θmax ≤ 16 * θ16 := by
    have hden1 : ((4 * t + 1 - 1 - s - kmax + 1 : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (by dsimp [kmax]; omega)).ne'
    have h1 : (Q : ℝ) * θmax =
        ((Q : ℝ) / ((Q : ℝ) - 1)) * ((kmax : ℝ) / (((4 * t + 1 - 1 - s - kmax + 1 : ℕ) : ℝ))) := by
      dsimp [θmax]; field_simp [hden1, hQ1.ne']
    have h2 : 16 * θ16 = (16 / 15 : ℝ) * (b / (6 * (t : ℝ) - (s : ℝ))) := by
      dsimp [θ16]; field_simp [hMpos.ne']
    rw [h1, h2]
    have hQrat : (Q : ℝ) / ((Q : ℝ) - 1) ≤ 16 / 15 := by
      rw [div_le_div_iff₀ hQ1 (by norm_num)]; linarith
    exact mul_le_mul hQrat hbase_le (by positivity) (by norm_num)
  have hopt := twoBallInter_ratio_optA (Q := Q) (n := 4 * t + 1) (t := t) (s := s) (lam := 6 / 5)
    (by omega) ht (by omega) hst (by omega) (by norm_num) (by norm_num) hθ_lt
  have hstep := hopt.2
  set v : ℝ := (14 * (t : ℝ) - 6 * (s : ℝ)) / (20 * (t : ℝ) - 7 * (s : ℝ))
  have hv_lt1 : v < 1 := by
    dsimp [v]; rw [div_lt_one hDpos]; linarith
  have hv_nn : 0 ≤ v := by
    dsimp [v]; exact div_nonneg (by linarith) hDpos.le
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith
  -- Monotonicity of `1 - 1 / ((1 + γ)(1 + δ)) ≤ v^2` reduces to `(1 - v^2)*(1 + γ)*(1 + δ) ≤ 1`
  refine hstep.trans ?_
  set β : ℝ := if s % 2 = 0 then (6 / 5 : ℝ) * Real.sqrt θmax
    else max ((6 / 5 : ℝ) * Real.sqrt θmax)
      (3 / (4 * (6 / 5 : ℝ)) * Real.sqrt θmax + 2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)))
  set γ : ℝ := 2 * (θmax + β) / (1 - θmax)
  set δ : ℝ := (Q : ℝ) * θmax / (1 - θmax)
  have hβ_nn : 0 ≤ β := by
    dsimp [β]; split_ifs
    · positivity
    · exact le_trans (by positivity) (le_max_left _ _)
  have h1mθ_pos : 0 < 1 - θmax := by linarith
  have h1mθ16_pos : 0 < 1 - θ16 := by linarith
  have hθ_nn : 0 ≤ θmax := by dsimp [θmax]; positivity
  have hγ_nn : 0 ≤ γ := div_nonneg (by linarith) h1mθ_pos.le
  have hδ_nn : 0 ≤ δ := div_nonneg (by positivity) h1mθ_pos.le
  suffices hprod : (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤ 1 by
    have hgd_pos : 0 < (1 + γ) * (1 + δ) := mul_pos (by linarith) (by linarith)
    have h1 : 1 - v ^ 2 ≤ 1 / ((1 + γ) * (1 + δ)) := by
      rw [le_div_iff₀ hgd_pos]; linarith
    linarith
  -- Bound `1 + δ ≤ (1 + 15 * θ16) / (1 - θ16)`
  have h1pδ : 1 + δ ≤ (1 + 15 * θ16) / (1 - θ16) := by
    have hδ_le : δ ≤ 16 * θ16 / (1 - θ16) :=
      div_le_div₀ (by positivity) hQθ_le h1mθ16_pos (by linarith)
    have heq : 1 + 16 * θ16 / (1 - θ16) = (1 + 15 * θ16) / (1 - θ16) := by
      field_simp [h1mθ16_pos.ne']; ring
    linarith
  -- Split on whether `β` uses the main branch `(6/5)*√θmax` or the odd-leaf branch
  have hβ_cases : β ≤ (6 / 5 : ℝ) * Real.sqrt θ16 ∨
      β ≤ (5 / 8 : ℝ) * Real.sqrt θ16 + 1 / 28 := by
    have hsqrt_le : Real.sqrt θmax ≤ Real.sqrt θ16 := Real.sqrt_le_sqrt hθ_le
    dsimp only [β]
    by_cases heven : s % 2 = 0
    · simp only [heven, ↓reduceIte]; exact Or.inl (by linarith)
    · simp only [heven, ↓reduceIte]
      have hs3 : 3 ≤ s := by omega
      have hleaf : 2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)) ≤ 1 / 28 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (4 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ s + 1)
        have h2 : (14 : ℝ) ≤ (Q : ℝ) - 2 := by linarith
        nlinarith
      rcases max_choice ((6 / 5 : ℝ) * Real.sqrt θmax)
        (3 / (4 * (6 / 5 : ℝ)) * Real.sqrt θmax +
          2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2))) with h | h
      · rw [h]; exact Or.inl (by linarith)
      · rw [h]; exact Or.inr (by linarith)
  have h1mθ16_sq : 0 < (1 - θ16) ^ 2 := sq_pos_of_pos h1mθ16_pos
  have h1pδ_nn : 0 ≤ (1 + 15 * θ16) / (1 - θ16) := div_nonneg (by linarith) h1mθ16_pos.le
  have hteq : (t : ℝ) = (a + b) / 2 := by dsimp [a, b]; ring
  have hM_eq : 6 * (t : ℝ) - (s : ℝ) = 2 * a + 3 * b := by rw [hteq]; dsimp [a]; ring
  have hDv_eq : 20 * (t : ℝ) - 7 * (s : ℝ) = 3 * a + 10 * b := by rw [hteq]; dsimp [a]; ring
  have hNv_eq : 14 * (t : ℝ) - 6 * (s : ℝ) = a + 7 * b := by rw [hteq]; dsimp [a]; ring
  have h1mv2_eq : 1 - v ^ 2 =
      ((3 * a + 10 * b) ^ 2 - (a + 7 * b) ^ 2) / (3 * a + 10 * b) ^ 2 := by
    have hDv3 : 0 < 3 * a + 10 * b := by linarith
    have hv_eq' : v = (a + 7 * b) / (3 * a + 10 * b) := by dsimp [v]; rw [hNv_eq, hDv_eq]
    rw [hv_eq', div_pow, eq_div_iff (sq_pos_of_pos hDv3).ne', sub_mul, one_mul,
      div_mul_cancel₀ _ (sq_pos_of_pos hDv3).ne']
  have hθ16_eq : θ16 = b / (15 * (2 * a + 3 * b)) := by dsimp [θ16]; rw [hM_eq]; ring
  have hM3 : 0 < 2 * a + 3 * b := by linarith
  have hDv3 : 0 < 3 * a + 10 * b := by linarith
  rcases hβ_cases with hβ1 | hβ2
  · have h1pγ : 1 + γ ≤ (1 + θ16 + (12 / 5 : ℝ) * Real.sqrt θ16) / (1 - θ16) := by
      have hγ_le : γ ≤ 2 * (θ16 + (6 / 5 : ℝ) * Real.sqrt θ16) / (1 - θ16) :=
        div_le_div₀ (by positivity) (by linarith) h1mθ16_pos (by linarith)
      have heq : 1 + 2 * (θ16 + (6 / 5 : ℝ) * Real.sqrt θ16) / (1 - θ16) =
          (1 + θ16 + (12 / 5 : ℝ) * Real.sqrt θ16) / (1 - θ16) := by
        field_simp [h1mθ16_pos.ne']; ring
      linarith only [hγ_le, heq]
    have hmul : (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤
        (1 - v ^ 2) * (((1 + θ16 + (12 / 5 : ℝ) * Real.sqrt θ16) / (1 - θ16)) *
          ((1 + 15 * θ16) / (1 - θ16))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h1pγ h1pδ (by linarith only [hδ_nn])
          (div_nonneg (by positivity) h1mθ16_pos.le)) h1mv2.le
    have hgoal := highAlphabet_optA_main_core ha hb h1mv2_eq hθ16_eq hM3 hDv3 hθ16_nn
    calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
        ≤ _ := hmul
      _ = (1 - v ^ 2) * ((1 + θ16 + (12 / 5 : ℝ) * Real.sqrt θ16) * (1 + 15 * θ16)) /
            (1 - θ16) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      _ ≤ (1 - θ16) ^ 2 / (1 - θ16) ^ 2 := div_le_div_of_nonneg_right hgoal h1mθ16_sq.le
      _ = 1 := div_self h1mθ16_sq.ne'
  · have h1pγ : 1 + γ ≤ (1 + θ16 + 1 / 14 + (5 / 4 : ℝ) * Real.sqrt θ16) / (1 - θ16) := by
      have hγ_le : γ ≤ 2 * (θ16 + (5 / 8 : ℝ) * Real.sqrt θ16 + 1 / 28) / (1 - θ16) :=
        div_le_div₀ (by positivity) (by linarith) h1mθ16_pos (by linarith)
      have heq : 1 + 2 * (θ16 + (5 / 8 : ℝ) * Real.sqrt θ16 + 1 / 28) / (1 - θ16) =
          (1 + θ16 + 1 / 14 + (5 / 4 : ℝ) * Real.sqrt θ16) / (1 - θ16) := by
        field_simp [h1mθ16_pos.ne']; ring
      linarith only [hγ_le, heq]
    have hmul : (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤
        (1 - v ^ 2) * (((1 + θ16 + 1 / 14 + (5 / 4 : ℝ) * Real.sqrt θ16) / (1 - θ16)) *
          ((1 + 15 * θ16) / (1 - θ16))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h1pγ h1pδ (by linarith only [hδ_nn])
          (div_nonneg (by positivity) h1mθ16_pos.le)) h1mv2.le
    have hgoal := highAlphabet_optA_odd_core ha hb h1mv2_eq hθ16_eq hM3 hDv3 hθ16_nn
    calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
        ≤ _ := hmul
      _ = (1 - v ^ 2) * ((1 + θ16 + 1 / 14 + (5 / 4 : ℝ) * Real.sqrt θ16) * (1 + 15 * θ16)) /
            (1 - θ16) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      _ ≤ (1 - θ16) ^ 2 / (1 - θ16) ^ 2 := div_le_div_of_nonneg_right hgoal h1mθ16_sq.le
      _ = 1 := div_self h1mθ16_sq.ne'

/-- One-step separation comparison at `n = 4 * t + 1` for `Q ≥ 16`: for every `2 ≤ s < 2 * t`,
`0 < L_t^{(Q, 4t+1)}(s)`, `0 < L_t^{(Q, 4t+1)}(s + 1)`, and
`R_{Q; 4t+1, t}(s + 1) ≤ R_{Q; 4t+1, t}(s)`. -/
theorem highAlphabet_step_s {Q t s : ℕ} (hQ : 16 ≤ Q) (ht : 1 ≤ t) (hs2 : 2 ≤ s)
    (hst : s < 2 * t) :
    0 < lloydSum Q (4 * t + 1) t s ∧ 0 < lloydSum Q (4 * t + 1) t (s + 1) ∧
      twoCenterRatio Q (4 * t + 1) t (s + 1) ≤ twoCenterRatio Q (4 * t + 1) t s := by
  obtain ⟨hv_pos, hv_lt1, hu_pos, hu_lt1, hquad⟩ := highAlphabet_riccati_barrier hQ ht hs2 hst
  set v : ℝ := (14 * (t : ℝ) - 6 * (s : ℝ)) / (20 * (t : ℝ) - 7 * (s : ℝ))
  set u : ℝ := (1 - v) / (1 + ((Q : ℝ) - 1) * v)
  have hL := lloydSum_succ_s_ratio_of_riccati (Q := Q) (n := 4 * t + 1) (t := t) (s := s) (u := u)
    (by omega) ht (by omega) (by omega) (by omega) hu_pos hu_lt1
    (by simpa [show 4 * t + 1 - 2 = 4 * t - 1 by omega] using hquad)
  have hv_eq : (1 - u) / (1 + ((Q : ℝ) - 1) * u) = v := by
    have hQr : (16 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ
    have hden : (0 : ℝ) < 1 + ((Q : ℝ) - 1) * v := by nlinarith
    have hu_mul : u * (1 + ((Q : ℝ) - 1) * v) = 1 - v := div_mul_cancel₀ _ hden.ne'
    have h1 : 1 - u = (Q : ℝ) * v / (1 + ((Q : ℝ) - 1) * v) := by
      rw [eq_div_iff hden.ne', sub_mul, one_mul, hu_mul]; ring
    have h2 : 1 + ((Q : ℝ) - 1) * u = (Q : ℝ) / (1 + ((Q : ℝ) - 1) * v) := by
      rw [eq_div_iff hden.ne', add_mul, one_mul, mul_assoc, hu_mul]; ring
    rw [h1, h2, div_div_div_cancel_right₀ hden.ne', mul_div_cancel_left₀ v (by linarith)]
  have hL_ratio : v ≤ lloydSum Q (4 * t + 1) t (s + 1) / lloydSum Q (4 * t + 1) t s := by
    have hLr := hL.2.2; rwa [hv_eq] at hLr
  have hc_ratio := highAlphabet_optA_le_v_sq hQ ht hs2 hst
  refine ⟨hL.1, hL.2.1, ?_⟩
  rw [twoCenterRatio_eq, twoCenterRatio_eq]
  have hL_sq : v ^ 2 * lloydSum Q (4 * t + 1) t s ^ 2 ≤
      lloydSum Q (4 * t + 1) t (s + 1) ^ 2 := by
    have h1 := (le_div_iff₀ hL.1).mp hL_ratio
    have h2 : (v * lloydSum Q (4 * t + 1) t s) ^ 2 ≤ lloydSum Q (4 * t + 1) t (s + 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hv_pos.le hL.1.le) h1 2
    linarith [mul_pow v (lloydSum Q (4 * t + 1) t s) 2]
  have hc_mul : (twoBallInter Q (4 * t + 1) t (s + 1) : ℝ) ≤
      v ^ 2 * (twoBallInter Q (4 * t + 1) t s : ℝ) := by
    by_cases hc0 : (twoBallInter Q (4 * t + 1) t s : ℝ) = 0
    · have hpos : 0 < (twoBallInter Q (4 * t + 1) t s : ℝ) := by
        have hθ_lt : ((t - (s + 1) / 2 : ℕ) : ℝ) /
            ((((4 * t + 1) - 1 - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) < 1 := by
          have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
            have : (16 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
          have hden : (0 : ℝ) < (((4 * t + 1 - 1 - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) *
              ((Q : ℝ) - 1)) := mul_pos (Nat.cast_pos.mpr (by omega)) hQ1
          rw [div_lt_one hden]
          have hle1 : t - (s + 1) / 2 < 4 * t + 1 - 1 - s - (t - (s + 1) / 2) + 1 := by omega
          have hnat : t - (s + 1) / 2 < (4 * t + 1 - 1 - s - (t - (s + 1) / 2) + 1) * (Q - 1) :=
            lt_of_lt_of_le hle1 (Nat.le_mul_of_pos_right _ (by omega))
          have hR : ((t - (s + 1) / 2 : ℕ) : ℝ) <
              (((4 * t + 1 - 1 - s - (t - (s + 1) / 2) + 1) * (Q - 1) : ℕ) : ℝ) :=
            Nat.cast_lt.mpr hnat
          rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ Q by omega), Nat.cast_one] at hR
          exact hR
        exact (twoBallInter_ratio_optA (lam := 6 / 5) (by omega) ht (by omega) hst (by omega)
          (by norm_num) (by norm_num) hθ_lt).1
      exact absurd hc0 hpos.ne'
    · exact (div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc0))).mp hc_ratio
  rw [div_le_div_iff₀ (sq_pos_of_pos hL.2.1) (sq_pos_of_pos hL.1)]
  have hVnn : (0 : ℝ) ≤ (TauCeti.hammingBallVolume Q (4 * t + 1) t : ℝ) := Nat.cast_nonneg _
  have hc_nn : (0 : ℝ) ≤ (twoBallInter Q (4 * t + 1) t s : ℝ) := Nat.cast_nonneg _
  calc (TauCeti.hammingBallVolume Q (4 * t + 1) t : ℝ) *
          (twoBallInter Q (4 * t + 1) t (s + 1) : ℝ) * lloydSum Q (4 * t + 1) t s ^ 2
      ≤ (TauCeti.hammingBallVolume Q (4 * t + 1) t : ℝ) *
          (v ^ 2 * (twoBallInter Q (4 * t + 1) t s : ℝ)) * lloydSum Q (4 * t + 1) t s ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_mul hVnn) (sq_nonneg _)
    _ = (TauCeti.hammingBallVolume Q (4 * t + 1) t : ℝ) *
          (twoBallInter Q (4 * t + 1) t s : ℝ) * (v ^ 2 * lloydSum Q (4 * t + 1) t s ^ 2) := by
        ring
    _ ≤ (TauCeti.hammingBallVolume Q (4 * t + 1) t : ℝ) *
          (twoBallInter Q (4 * t + 1) t s : ℝ) * lloydSum Q (4 * t + 1) t (s + 1) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hL_sq (mul_nonneg hVnn hc_nn)

end HighAlphabetStep

/-! ### 3. Theorem 2 (`thm:halfgap`) and High-Alphabet Quantum Hamming Bound -/

/-- **Theorem 2 (`thm:halfgap`, `main.tex:107-117`) — High-Alphabet Half-Gap**:
for every `t ≥ 1`, `Q ≥ 16`, `n ≥ 4 * t + 1`, and `1 ≤ s ≤ 2 * t`,
the $Q$-ary Lloyd sum is strictly positive (`0 < lloydSum Q n t s`) and the normalized two-center
ratio satisfies `twoCenterRatio Q n t s ≤ 1 / 2`. -/
theorem highAlphabet_halfGap {t Q n s : ℕ} (ht : 1 ≤ t) (hQ : 16 ≤ Q) (hn : 4 * t + 1 ≤ n)
    (hs1 : 1 ≤ s) (hs2t : s ≤ 2 * t) :
    0 < lloydSum Q n t s ∧ twoCenterRatio Q n t s ≤ 1 / 2 := by
  -- First prove for ALL `1 ≤ r ≤ 2 * t` at critical length `n₀ = 4 * t + 1`
  have hcrit : ∀ r, 1 ≤ r → r ≤ 2 * t →
      0 < lloydSum Q (4 * t + 1) t r ∧ twoCenterRatio Q (4 * t + 1) t r ≤ 1 / 2 := by
    intro r hr1 hr2t
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_ne r 0 with rfl | hr0
      · exact ⟨(highAlphabet_endpoint_one hQ ht).1, (highAlphabet_endpoint_one hQ ht).2.2⟩
      · rcases eq_or_ne r 1 with rfl | hr1'
        · exact highAlphabet_endpoint_two hQ ht
        · have hr2 : 2 ≤ r := by omega
          have hih := ih (by omega) (by omega)
          have hstep := highAlphabet_step_s hQ ht hr2 (by omega)
          exact ⟨hstep.2.1, hstep.2.2.trans hih.2⟩
  -- Lift from `n₀ = 4 * t + 1` to any `n ≥ 4 * t + 1` via length monotonicity
  have hlift := twoCenterRatio_le_of_le_n (Q := Q) (n₀ := 4 * t + 1) (n := n) (t := t) (s := s)
    (by omega) ht (by omega) hs1 (by omega) hn (fun r hr1 hrs ↦ (hcrit r hr1 (by omega)).1)
  exact ⟨hlift.1 s hs1 le_rfl, hlift.2.trans (hcrit s hs1 hs2t).2⟩

/-- **High-alphabet consequence of Theorem 2 (`main.tex:116-117`)**:
every exact quantum subspace code `((n, K, d))_q` with `K > 1` and `q ≥ 4` satisfies the quantum
Hamming bound `K * V_t^{(q^2)}(n) ≤ q^n` (`t = (d - 1) / 2`). -/
theorem quantumHammingBound_of_four_le {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 < K) (hq : 4 ≤ Fintype.card A) :
    K * TauCeti.hammingBallVolume (Fintype.card A ^ 2) (Fintype.card ι) ((d - 1) / 2) ≤
      Fintype.card A ^ Fintype.card ι := by
  set t := (d - 1) / 2
  rcases eq_or_ne t 0 with ht0 | htne
  · rw [ht0, TauCeti.hammingBallVolume_zero_right, mul_one]
    exact hC.le_pow
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero htne
    have hn : 4 * t + 1 ≤ Fintype.card ι := four_mul_t_add_one_le_card hC hK (by omega)
    have hQ16 : 16 ≤ Fintype.card A ^ 2 := by nlinarith
    refine quantumHammingBound_of_twoCenterRatio_le_one hC (by omega) (by omega)
      (fun s hs1 hs2t ↦ (highAlphabet_halfGap ht1 hQ16 hn hs1 hs2t).1)
      (fun s hs1 hs2t ↦ (highAlphabet_halfGap ht1 hQ16 hn hs1 hs2t).2.trans (by norm_num))

end Papers.arxiv_2606_22538
