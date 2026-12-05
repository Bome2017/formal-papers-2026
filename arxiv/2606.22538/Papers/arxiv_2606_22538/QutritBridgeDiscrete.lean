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
import Papers.arxiv_2606_22538.TwoCenterJacobi

/-!
# Qutrit Bridge Endpoint Bounds, Bulk Riccati Floor, and Discrete Points (`arXiv:2606.22538`)

This module proves the bridge endpoint bounds (`s = 1, 2`), the uniform AM–GM bulk Riccati floor
(`qutrit_bridge_bulk_lloyd`), and the 50 finite discrete separation points (`r ∈ {2, 4, 6, 8, 9,
11}` plus `(t, n, r) = (4, 17, 4)`) used in `QutritBridgeBulk`.

## Main results

* `Papers.arxiv_2606_22538.qutrit_bridge_V_le_lloyd_one`
* `Papers.arxiv_2606_22538.qutrit_bridge_c1_le_lloyd_one`
* `Papers.arxiv_2606_22538.qutrit_bridge_L2_eq`
* `Papers.arxiv_2606_22538.qutrit_bridge_c2_le_lloyd_one`
* `Papers.arxiv_2606_22538.qutrit_bridge_R1_le`
* `Papers.arxiv_2606_22538.qutrit_bridge_R2_le`
* `Papers.arxiv_2606_22538.qutrit_bridge_bulk_lloyd`
* `Papers.arxiv_2606_22538.qutrit_bridge_step_of_v`
* `Papers.arxiv_2606_22538.qutrit_bridge_step_discrete_r2`
* `Papers.arxiv_2606_22538.qutrit_bridge_step_discrete_r4`
* `Papers.arxiv_2606_22538.qutrit_bridge_step_discrete_r9`
* `Papers.arxiv_2606_22538.qutrit_bridge_step_discrete_r6_r8_r11`
* `Papers.arxiv_2606_22538.qutrit_bridge_point_t4_n17_r4`
-/

public section

namespace Papers.arxiv_2606_22538

/-! ### 1. Exact Bridge Endpoint Bounds (`s = 1, 2`) -/

section BridgeEndpoints

/-- Exact ball-volume-to-Lloyd ratio in the qutrit bridge window (`2 ≤ t`, `72 * t < 17 * n`):
`V_t^{(9)}(n) ≤ (8 * n / (8 * n - 9 * t)) * L_t^{(9, n)}(1)`. -/
theorem qutrit_bridge_V_le_lloyd_one {n t : ℕ} (ht : 2 ≤ t) (hbridge : 72 * t < 17 * n) :
    (TauCeti.hammingBallVolume 9 n t : ℝ) ≤
      (8 * (n : ℝ) / (8 * (n : ℝ) - 9 * (t : ℝ))) * lloydSum 9 n t 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have h8n9t : (0 : ℝ) < 8 * (n : ℝ) - 9 * (t : ℝ) := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  set θ : ℝ := (t : ℝ) / (8 * ((n : ℝ) - (t : ℝ)))
  have hθ_lt : θ < 1 := by dsimp [θ]; rw [div_lt_one (by linarith)]; linarith
  have hθ_ge : (t : ℝ) / (((n - t + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1)) ≤ θ := by
    have hden1 : (0 : ℝ) < ((n - t + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) := by
      have : 1 ≤ n - t + 1 := by omega
      positivity
    dsimp [θ]
    rw [div_le_div_iff₀ hden1 (by linarith)]
    have hsub : ((n - t + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub]; nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hgeom := hammingBallVolume_le_geom (Q := 9) (m := n) (k := t)
    (by omega) (by omega) hθ_ge
  have h1m : 1 - θ = (8 * (n : ℝ) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - (t : ℝ))) := by
    dsimp [θ]; field_simp [hnt_pos.ne']; ring
  rw [h1m] at hgeom
  have hch_nat : n.choose t * (n - t) = (n - 1).choose t * n := by
    have h1 := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - t)
    have hn_eq : (n - 1) + 1 = n := by omega
    have hs1 : n.choose (n - t) = n.choose t := by rw [← Nat.choose_symm (by omega : t ≤ n)]
    have hs2 : (n - 1).choose (n - 1 - t) = (n - 1).choose t := by
      rw [← Nat.choose_symm (by omega : t ≤ n - 1)]
    have hs3 : (n - 1 - t) + 1 = n - t := by omega
    rw [hn_eq, hs3, hs1, hs2] at h1; linarith
  have hch_R : (n.choose t : ℝ) * ((n : ℝ) - (t : ℝ)) = ((n - 1).choose t : ℝ) * (n : ℝ) := by
    have h1 : ((n.choose t * (n - t) : ℕ) : ℝ) = (((n - 1).choose t * n : ℕ) : ℝ) :=
      congrArg Nat.cast hch_nat
    push_cast [Nat.cast_sub (show t ≤ n by omega)] at h1; exact h1
  rw [lloydSum_one (by omega) (by omega)]
  rw [TauCeti.hammingSphereVolume_def] at hgeom
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hgeom ⊢
  have h8eq : ((9 - 1 : ℕ) : ℝ) = (9 : ℝ) - 1 := by norm_num
  rw [h8eq] at hgeom
  have hM : (n.choose t : ℝ) * ((9 : ℝ) - 1) ^ t =
      ((n : ℝ) / ((n : ℝ) - (t : ℝ))) * (((n - 1).choose t : ℝ) * ((9 : ℝ) - 1) ^ t) := by
    rw [div_mul_eq_mul_div, eq_div_iff hnt_pos.ne']
    have h1 := congrArg (· * ((9 : ℝ) - 1) ^ t) hch_R
    linarith
  have hgeom' : ((8 * (n : ℝ) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - (t : ℝ)))) *
      (TauCeti.hammingBallVolume 9 n t : ℝ) ≤
      ((n : ℝ) / ((n : ℝ) - (t : ℝ))) * (((n - 1).choose t : ℝ) * ((9 : ℝ) - 1) ^ t) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hgeom'
    (div_nonneg (by linarith : 0 ≤ 8 * ((n : ℝ) - (t : ℝ))) h8n9t.le)
  have hlhs : (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
      (((8 * (n : ℝ) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - (t : ℝ)))) *
        (TauCeti.hammingBallVolume 9 n t : ℝ)) = (TauCeti.hammingBallVolume 9 n t : ℝ) := by
    rw [← mul_assoc, div_mul_div_cancel₀ h8n9t.ne', div_self (by linarith), one_mul]
  have hrhs : (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
      (((n : ℝ) / ((n : ℝ) - (t : ℝ))) * (((n - 1).choose t : ℝ) * ((9 : ℝ) - 1) ^ t)) =
      (8 * (n : ℝ) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
        (((n - 1).choose t : ℝ) * ((9 : ℝ) - 1) ^ t) := by
    field_simp [hnt_pos.ne', h8n9t.ne']
  linarith

/-- Exact `s = 1` two-center intersection bound in the qutrit bridge window:
`c_t^{(9)}(n, 1) ≤ (9 * t / (8 * n - 9 * t)) * L_t^{(9, n)}(1)`. -/
theorem qutrit_bridge_c1_le_lloyd_one {n t : ℕ} (ht : 2 ≤ t) (hbridge : 72 * t < 17 * n) :
    (twoBallInter 9 n t 1 : ℝ) ≤
      (9 * (t : ℝ) / (8 * (n : ℝ) - 9 * (t : ℝ))) * lloydSum 9 n t 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have h8n9t : (0 : ℝ) < 8 * (n : ℝ) - 9 * (t : ℝ) := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  set θ : ℝ := (t : ℝ) / (8 * ((n : ℝ) - (t : ℝ)))
  have hθ_ge : ((t - 1 : ℕ) : ℝ) / (((n - 1 - (t - 1) + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1)) ≤ θ := by
    dsimp [θ]
    have hden1 : (0 : ℝ) < ((n - 1 - (t - 1) + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
    rw [div_le_div_iff₀ hden1 (by linarith)]
    have hsub1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub2 : ((n - 1 - (t - 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) + 1 := by
      have : n - 1 - (t - 1) + 1 = n - t + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub1, hsub2]; nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hgeom := hammingBallVolume_le_geom (Q := 9) (m := n - 1) (k := t - 1)
    (by omega) (by omega) hθ_ge
  have h1m : 1 - θ = (8 * (n : ℝ) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - (t : ℝ))) := by
    dsimp [θ]; field_simp [hnt_pos.ne']; ring
  rw [h1m] at hgeom
  have heq := hammingSphereVolume_prev_eq (Q := 9) (m := n - 1) (k := t)
    (by omega) (by omega) (by omega)
  have hsub : ((n - 1 - t + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := by
    have : n - 1 - t + 1 = n - t := by omega
    rw [this, Nat.cast_sub (by omega)]
  rw [hsub] at heq
  simp only [Nat.cast_ofNat] at heq
  have hL1 : (TauCeti.hammingSphereVolume 9 (n - 1) t : ℝ) = lloydSum 9 n t 1 := by
    rw [lloydSum_one (by omega) (by omega), TauCeti.hammingSphereVolume_def]; push_cast; norm_num
  rw [hL1] at heq
  have heq' : (TauCeti.hammingSphereVolume 9 (n - 1) (t - 1) : ℝ) =
      ((t : ℝ) / (((n : ℝ) - (t : ℝ)) * ((9 : ℝ) - 1))) * lloydSum 9 n t 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff (by linarith)]; linarith
  rw [twoBallInter_one (by omega) (by omega)]
  push_cast
  have hmul := mul_le_mul_of_nonneg_left (hgeom.trans_eq heq')
    (div_nonneg (by linarith : 0 ≤ 9 * (8 * ((n : ℝ) - (t : ℝ)))) h8n9t.le)
  have hlhs : (9 * (8 * ((n : ℝ) - (t : ℝ))) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
      (((8 * (n : ℝ) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - (t : ℝ)))) *
        (TauCeti.hammingBallVolume 9 (n - 1) (t - 1) : ℝ)) =
      9 * (TauCeti.hammingBallVolume 9 (n - 1) (t - 1) : ℝ) := by
    field_simp [hnt_pos.ne', h8n9t.ne']
  have hrhs : (9 * (8 * ((n : ℝ) - (t : ℝ))) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
      ((t : ℝ) / (((n : ℝ) - (t : ℝ)) * ((9 : ℝ) - 1)) * lloydSum 9 n t 1) =
      (9 * (t : ℝ) / (8 * (n : ℝ) - 9 * (t : ℝ))) * lloydSum 9 n t 1 := by
    field_simp [hnt_pos.ne', h8n9t.ne']; ring
  linarith

/-- Exact `s = 2` Lloyd ratio identity in the qutrit bridge window (`2 ≤ t`, `72 * t < 17 * n`):
`L_t^{(9, n)}(2) = ((8 * (n - 1) - 9 * t) / (8 * (n - 1))) * L_t^{(9, n)}(1)`. -/
theorem qutrit_bridge_L2_eq {n t : ℕ} (ht : 2 ≤ t) (hbridge : 72 * t < 17 * n) :
    lloydSum 9 n t 2 =
      ((8 * ((n : ℝ) - 1) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - 1))) * lloydSum 9 n t 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hch1 : (n - 1).choose t * t = (n - 2).choose (t - 1) * (n - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 2) (t - 1)
    rw [show (n - 2) + 1 = n - 1 by omega, show (t - 1) + 1 = t by omega] at h; linarith
  have hch2 : (n - 1).choose t * (n - 1 - t) = (n - 2).choose t * (n - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 2) (n - 2 - t)
    have hs1 : (n - 1).choose (n - 1 - t) = (n - 1).choose t :=
      Nat.choose_symm (by omega : t ≤ n - 1)
    have hs2 : (n - 2).choose (n - 2 - t) = (n - 2).choose t :=
      Nat.choose_symm (by omega : t ≤ n - 2)
    rw [show (n - 2) + 1 = n - 1 by omega, show (n - 2 - t) + 1 = n - 1 - t by omega,
      hs1, hs2] at h
    linarith
  have hR1 : ((n - 1).choose t : ℝ) * (t : ℝ) =
      ((n - 2).choose (t - 1) : ℝ) * ((n : ℝ) - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) hch1
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h; exact h
  have hR2 : ((n - 1).choose t : ℝ) * (((n : ℝ) - 1) - (t : ℝ)) =
      ((n - 2).choose t : ℝ) * ((n : ℝ) - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) hch2
    push_cast [Nat.cast_sub (show t ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega)] at h
    exact h
  rw [lloydSum_two (by omega) (by omega) (by omega), lloydSum_one (by omega) (by omega)]
  simp only [Nat.cast_ofNat]
  have hpow : ((9 : ℝ) - 1) ^ t = ((9 : ℝ) - 1) * ((9 : ℝ) - 1) ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
  rw [hpow, div_mul_eq_mul_div, eq_div_iff (by linarith)]
  have h1 := congrArg (· * ((9 : ℝ) - 1) ^ (t - 1)) hR1
  have h2 := congrArg (· * ((9 : ℝ) - 1) ^ (t - 1)) hR2
  linarith

/-- Exact `s = 2` two-center intersection bound in the qutrit bridge window (`2 ≤ t`,
`72 * t < 17 * n`):
`c_t^{(9)}(n, 2) ≤ (t * (16 * n + 63 * t) / (8 * (n - 1) * (8 * n - 9 * t))) * L_t^{(9, n)}(1)`. -/
theorem qutrit_bridge_c2_le_lloyd_one {n t : ℕ} (ht : 2 ≤ t) (hbridge : 72 * t < 17 * n) :
    (twoBallInter 9 n t 2 : ℝ) ≤
      ((t : ℝ) * (16 * (n : ℝ) + 63 * (t : ℝ)) /
        (8 * ((n : ℝ) - 1) * (8 * (n : ℝ) - 9 * (t : ℝ)))) * lloydSum 9 n t 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht2_R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h8n9t : (0 : ℝ) < 8 * (n : ℝ) - 9 * (t : ℝ) := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  set θ : ℝ := (t : ℝ) / (8 * ((n : ℝ) - (t : ℝ)))
  have h1m : 1 - θ = (8 * (n : ℝ) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - (t : ℝ))) := by
    dsimp [θ]; field_simp [hnt_pos.ne']; ring
  have hV1 : (TauCeti.hammingBallVolume 9 (n - 2) (t - 1) : ℝ) ≤
      (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
        (TauCeti.hammingSphereVolume 9 (n - 2) (t - 1) : ℝ) := by
    have hθ_ge : ((t - 1 : ℕ) : ℝ) /
        (((n - 2 - (t - 1) + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1)) ≤ θ := by
      have hsub : ((n - 2 - (t - 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := by
        have : n - 2 - (t - 1) + 1 = n - t := by omega
        rw [this, Nat.cast_sub (by omega)]
      dsimp [θ]
      rw [hsub, div_le_div_iff₀ (by linarith) (by linarith), Nat.cast_sub (by omega)]
      push_cast; nlinarith
    have hg := hammingBallVolume_le_geom (Q := 9) (m := n - 2) (k := t - 1)
      (by omega) (by omega) hθ_ge
    rw [h1m] at hg
    have hmul := mul_le_mul_of_nonneg_left hg
      (div_nonneg (by linarith : 0 ≤ 8 * ((n : ℝ) - (t : ℝ))) h8n9t.le)
    have hlhs : (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
        (((8 * (n : ℝ) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - (t : ℝ)))) *
          (TauCeti.hammingBallVolume 9 (n - 2) (t - 1) : ℝ)) =
        (TauCeti.hammingBallVolume 9 (n - 2) (t - 1) : ℝ) := by
      rw [← mul_assoc, div_mul_div_cancel₀ h8n9t.ne', div_self (by linarith), one_mul]
    linarith
  have hV2 : (TauCeti.hammingBallVolume 9 (n - 2) (t - 2) : ℝ) ≤
      (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
        (TauCeti.hammingSphereVolume 9 (n - 2) (t - 2) : ℝ) := by
    have hθ_ge : ((t - 2 : ℕ) : ℝ) /
        (((n - 2 - (t - 2) + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1)) ≤ θ := by
      have hsub : ((n - 2 - (t - 2) + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) + 1 := by
        have : n - 2 - (t - 2) + 1 = n - t + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      dsimp [θ]
      rw [hsub, div_le_div_iff₀ (by linarith) (by linarith), Nat.cast_sub ht]
      push_cast; nlinarith
    have hg := hammingBallVolume_le_geom (Q := 9) (m := n - 2) (k := t - 2)
      (by omega) (by omega) hθ_ge
    rw [h1m] at hg
    have hmul := mul_le_mul_of_nonneg_left hg
      (div_nonneg (by linarith : 0 ≤ 8 * ((n : ℝ) - (t : ℝ))) h8n9t.le)
    have hlhs : (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
        (((8 * (n : ℝ) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - (t : ℝ)))) *
          (TauCeti.hammingBallVolume 9 (n - 2) (t - 2) : ℝ)) =
        (TauCeti.hammingBallVolume 9 (n - 2) (t - 2) : ℝ) := by
      rw [← mul_assoc, div_mul_div_cancel₀ h8n9t.ne', div_self (by linarith), one_mul]
    linarith
  have hM1 : (TauCeti.hammingSphereVolume 9 (n - 2) (t - 1) : ℝ) =
      ((t : ℝ) / (8 * ((n : ℝ) - 1))) * lloydSum 9 n t 1 := by
    have hch1 : (n - 1).choose t * t = (n - 2).choose (t - 1) * (n - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 2) (t - 1)
      rw [show (n - 2) + 1 = n - 1 by omega, show (t - 1) + 1 = t by omega] at h; linarith
    have hR1 : ((n - 1).choose t : ℝ) * (t : ℝ) =
        ((n - 2).choose (t - 1) : ℝ) * ((n : ℝ) - 1) := by
      have h := congrArg (Nat.cast (R := ℝ)) hch1
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h; exact h
    rw [TauCeti.hammingSphereVolume_def, lloydSum_one (by omega) (by omega)]
    rw [show (9 - 1 : ℕ) = 8 by norm_num]; push_cast
    have hpow : ((9 : ℝ) - 1) ^ t = 8 * (8 : ℝ) ^ (t - 1) := by
      conv_lhs => rw [show (9 : ℝ) - 1 = 8 by norm_num, show t = (t - 1) + 1 by omega, pow_succ']
    rw [hpow, div_mul_eq_mul_div, eq_div_iff (by linarith)]
    have h1 := congrArg (· * (8 : ℝ) ^ (t - 1)) hR1
    linarith
  have hM2 : (TauCeti.hammingSphereVolume 9 (n - 2) (t - 2) : ℝ) ≤
      ((t : ℝ) / (8 * ((n : ℝ) - (t : ℝ)))) *
        (TauCeti.hammingSphereVolume 9 (n - 2) (t - 1) : ℝ) := by
    have heq := hammingSphereVolume_prev_eq (Q := 9) (m := n - 2) (k := t - 1)
      (by omega) (by omega) (by omega)
    rw [show t - 1 - 1 = t - 2 by omega] at heq
    have hsub : ((n - 2 - (t - 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := by
      have : n - 2 - (t - 1) + 1 = n - t := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [hsub] at heq
    simp only [Nat.cast_ofNat] at heq
    have hM2_eq : (TauCeti.hammingSphereVolume 9 (n - 2) (t - 2) : ℝ) =
        (((t - 1 : ℕ) : ℝ) / (((n : ℝ) - (t : ℝ)) * ((9 : ℝ) - 1))) *
          (TauCeti.hammingSphereVolume 9 (n - 2) (t - 1) : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff (by linarith)]; linarith
    rw [hM2_eq]
    have hrat : ((t - 1 : ℕ) : ℝ) / (((n : ℝ) - (t : ℝ)) * ((9 : ℝ) - 1)) ≤
        (t : ℝ) / (8 * ((n : ℝ) - (t : ℝ))) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith), Nat.cast_sub (by omega)]
      push_cast; nlinarith
    exact mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg _)
  rw [twoBallInter_two (by omega) ht]
  push_cast
  have hL1_nn : 0 ≤ lloydSum 9 n t 1 := by
    rw [lloydSum_one (by omega) (by omega)]; positivity
  have hcomb : 2 * (TauCeti.hammingBallVolume 9 (n - 2) (t - 1) : ℝ) +
      79 * (TauCeti.hammingBallVolume 9 (n - 2) (t - 2) : ℝ) ≤
      (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
        (2 * ((t : ℝ) / (8 * ((n : ℝ) - 1))) +
          79 * ((t : ℝ) / (8 * ((n : ℝ) - (t : ℝ)))) * ((t : ℝ) / (8 * ((n : ℝ) - 1)))) *
        lloydSum 9 n t 1 := by
    have h2' : (TauCeti.hammingBallVolume 9 (n - 2) (t - 2) : ℝ) ≤
        (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
          (((t : ℝ) / (8 * ((n : ℝ) - (t : ℝ)))) *
            (((t : ℝ) / (8 * ((n : ℝ) - 1))) * lloydSum 9 n t 1)) := by
      have hfac_nn : 0 ≤ 8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ)) := by positivity
      calc (TauCeti.hammingBallVolume 9 (n - 2) (t - 2) : ℝ)
          ≤ (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
              (TauCeti.hammingSphereVolume 9 (n - 2) (t - 2) : ℝ) := hV2
        _ ≤ (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
              (((t : ℝ) / (8 * ((n : ℝ) - (t : ℝ)))) *
                (TauCeti.hammingSphereVolume 9 (n - 2) (t - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hM2 hfac_nn
        _ = _ := by rw [hM1]
    rw [hM1] at hV1
    linarith
  have heq_fac : (8 * ((n : ℝ) - (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ))) *
      (2 * ((t : ℝ) / (8 * ((n : ℝ) - 1))) +
        79 * ((t : ℝ) / (8 * ((n : ℝ) - (t : ℝ)))) * ((t : ℝ) / (8 * ((n : ℝ) - 1)))) =
      (t : ℝ) * (16 * (n : ℝ) + 63 * (t : ℝ)) /
        (8 * ((n : ℝ) - 1) * (8 * (n : ℝ) - 9 * (t : ℝ))) := by
    field_simp [hnt_pos.ne', hnm1_pos.ne', h8n9t.ne']; ring
  rw [heq_fac] at hcomb
  linarith

/-- Constant endpoint bound for `s = 1` in the qutrit bridge window:
`0 < L_t^{(9, n)}(1)` and `R_{9; n, t}(1) ≤ 1088 / 2209`. -/
theorem qutrit_bridge_R1_le {n t : ℕ} (ht : 2 ≤ t) (hbridge : 72 * t < 17 * n) :
    0 < lloydSum 9 n t 1 ∧ twoCenterRatio 9 n t 1 ≤ 1088 / 2209 := by
  have hL1_pos : 0 < lloydSum 9 n t 1 := by
    rw [lloydSum_one (by omega) (by omega)]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  refine ⟨hL1_pos, ?_⟩
  have hbridge_R : 72 * (t : ℝ) < 17 * (n : ℝ) := by exact_mod_cast hbridge
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h8n9t : (0 : ℝ) < 8 * (n : ℝ) - 9 * (t : ℝ) := by linarith
  have hV_fac : 8 * (n : ℝ) / (8 * (n : ℝ) - 9 * (t : ℝ)) ≤ 64 / 47 := by
    rw [div_le_div_iff₀ h8n9t (by norm_num)]; linarith
  have hc1_fac : 9 * (t : ℝ) / (8 * (n : ℝ) - 9 * (t : ℝ)) ≤ 17 / 47 := by
    rw [div_le_div_iff₀ h8n9t (by norm_num)]; linarith
  have hV := (qutrit_bridge_V_le_lloyd_one ht hbridge).trans
    (mul_le_mul_of_nonneg_right hV_fac hL1_pos.le)
  have hc1 := (qutrit_bridge_c1_le_lloyd_one ht hbridge).trans
    (mul_le_mul_of_nonneg_right hc1_fac hL1_pos.le)
  simp only [twoCenterRatio_eq]
  rw [div_le_iff₀ (sq_pos_of_pos hL1_pos)]
  have hmul := mul_le_mul hV hc1 (Nat.cast_nonneg _) (by linarith)
  linarith [sq_nonneg (lloydSum 9 n t 1)]

/-- Constant endpoint bound for `s = 2` in the qutrit bridge window (`2 ≤ t`, `72 * t < 17 * n`,
`84 * (n - 1) < 373 * t`): `0 < L_t^{(9, n)}(2)`, `(23 / 32) * L(1) ≤ L(2) ≤ (557 / 746) * L(1)`,
and `R_{9; n, t}(2) ≤ 505856 / 1168561`. -/
theorem qutrit_bridge_R2_le {n t : ℕ} (ht : 2 ≤ t) (hwin : IsBridgeWindow t n) :
    0 < lloydSum 9 n t 2 ∧
      (23 / 32 : ℝ) * lloydSum 9 n t 1 ≤ lloydSum 9 n t 2 ∧
      lloydSum 9 n t 2 ≤ (557 / 746 : ℝ) * lloydSum 9 n t 1 ∧
      twoCenterRatio 9 n t 2 ≤ 505856 / 1168561 := by
  have hbridge := hwin.2.1
  have hupper := hwin.2.2
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1_pos : 0 < lloydSum 9 n t 1 := (qutrit_bridge_R1_le ht hbridge).1
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have h4t : 4 * (t : ℝ) ≤ (n : ℝ) - 1 := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hup_R : 84 * ((n : ℝ) - 1) < 373 * (t : ℝ) := by
    have hR : ((84 * (n - 1) : ℕ) : ℝ) < ((373 * t : ℕ) : ℝ) := Nat.cast_lt.mpr hupper
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hR; linarith
  have hL2_eq := qutrit_bridge_L2_eq ht hbridge
  have hL2_lo : (23 / 32 : ℝ) * lloydSum 9 n t 1 ≤ lloydSum 9 n t 2 := by
    rw [hL2_eq]
    have hfac : (23 / 32 : ℝ) ≤ (8 * ((n : ℝ) - 1) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_right hfac hL1_pos.le
  have hL2_hi : lloydSum 9 n t 2 ≤ (557 / 746 : ℝ) * lloydSum 9 n t 1 := by
    rw [hL2_eq]
    have hfac : (8 * ((n : ℝ) - 1) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - 1)) ≤ 557 / 746 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact mul_le_mul_of_nonneg_right hfac hL1_pos.le
  have hL2_pos : 0 < lloydSum 9 n t 2 := lt_of_lt_of_le (by linarith) hL2_lo
  refine ⟨hL2_pos, hL2_lo, hL2_hi, ?_⟩
  have hbridge_R : 72 * (t : ℝ) < 17 * (n : ℝ) := by exact_mod_cast hbridge
  have h8n9t : (0 : ℝ) < 8 * (n : ℝ) - 9 * (t : ℝ) := by linarith
  have hV_fac : 8 * (n : ℝ) / (8 * (n : ℝ) - 9 * (t : ℝ)) ≤ 64 / 47 := by
    rw [div_le_div_iff₀ h8n9t (by norm_num)]; linarith
  have hc2_exact : (t : ℝ) * (16 * (n : ℝ) + 63 * (t : ℝ)) /
      (8 * ((n : ℝ) - 1) * (8 * (n : ℝ) - 9 * (t : ℝ))) ≤ 247 / (32 * 47) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hV := (qutrit_bridge_V_le_lloyd_one ht hbridge).trans
    (mul_le_mul_of_nonneg_right hV_fac hL1_pos.le)
  have hc2 := (qutrit_bridge_c2_le_lloyd_one ht hbridge).trans
    (mul_le_mul_of_nonneg_right hc2_exact hL1_pos.le)
  simp only [twoCenterRatio_eq]
  rw [div_le_iff₀ (sq_pos_of_pos hL2_pos)]
  have hmul := mul_le_mul hV hc2 (Nat.cast_nonneg _) (by linarith)
  have hL2_sq : ((23 / 32 : ℝ) * lloydSum 9 n t 1) ^ 2 ≤ lloydSum 9 n t 2 ^ 2 :=
    pow_le_pow_left₀ (by linarith) hL2_lo 2
  have hsq_nn : 0 ≤ lloydSum 9 n t 1 ^ 2 := sq_nonneg _
  nlinarith

end BridgeEndpoints

/-! ### 2. Bulk Riccati Positivity and Uniform Lloyd Floor -/

section BulkRiccatiFloor

/-- **Bulk Riccati floor**: in the linear bulk region `45 * s ≤ 32 * n - 52 * t + 57` (`2 ≤ t`,
`72 * t < 17 * n`, `2 ≤ s ≤ 2 * t`), every separation `1 ≤ r ≤ s - 1` satisfies
`0 < L_t^{(9, n)}(r)`, `0 < L_t^{(9, n)}(r + 1)`, and
`7 / 25 ≤ L_t^{(9, n)}(r + 1) / L_t^{(9, n)}(r)` (and `5 / 17 ≤ ...` whenever `6 ≤ t`). -/
theorem qutrit_bridge_bulk_lloyd {n t s r : ℕ} (ht : 2 ≤ t) (hbridge : 72 * t < 17 * n)
    (hbulk : 45 * s + 52 * t ≤ 32 * n + 57) (hr1 : 1 ≤ r) (hrs : r + 1 ≤ s) (hs2t : s ≤ 2 * t) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      (7 / 25 : ℝ) ≤ lloydSum 9 n t (r + 1) / lloydSum 9 n t r ∧
      (6 ≤ t → (5 / 17 : ℝ) ≤ lloydSum 9 n t (r + 1) / lloydSum 9 n t r) := by
  have hbulk_R : 45 * (s : ℝ) + 52 * (t : ℝ) ≤ 32 * (n : ℝ) + 57 := by exact_mod_cast hbulk
  have hbridge_R : 72 * (t : ℝ) < 17 * (n : ℝ) := by exact_mod_cast hbridge
  have hr_le : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hrs
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_eq : riccatiB 9 (n - 2) (r - 1) t =
      8 * (n : ℝ) - 9 * (r : ℝ) - 7 * (t : ℝ) := by
    simp only [riccatiB_eq]
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast; ring
  have hB_ge : (8 / 5 : ℝ) * ((n : ℝ) - (t : ℝ) + 1) + 5 * ((t : ℝ) - 1) + 1 ≤
      riccatiB 9 (n - 2) (r - 1) t := by rw [hB_eq]; linarith
  have hB_pos : 0 < riccatiB 9 (n - 2) (r - 1) t := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hA_eq : riccatiA 9 (n - 2) t * (t : ℝ) = 8 * ((n : ℝ) - (t : ℝ)) * ((t : ℝ) - 1) := by
    simp only [riccatiA_eq]
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast
    field_simp [ht_pos.ne']; ring
  -- AM-GM: `((8/5) * x + 5 * y)^2 ≥ 4 * 8 * x * y = 32 * x * y`
  have hdisc : 4 * riccatiA 9 (n - 2) t * (t : ℝ) ≤ (riccatiB 9 (n - 2) (r - 1) t) ^ 2 := by
    have h1 : 4 * riccatiA 9 (n - 2) t * (t : ℝ) = 32 * ((n : ℝ) - (t : ℝ)) * ((t : ℝ) - 1) := by
      linarith
    rw [h1]
    set x : ℝ := (n : ℝ) - (t : ℝ) + 1
    set y : ℝ := (t : ℝ) - 1
    have hx : 0 ≤ x := by
      dsimp [x]
      have : 4 * t + 1 ≤ n := by omega
      have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hy : 0 ≤ y := by
      dsimp [y]
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have hamgm : 32 * x * y ≤ ((8 / 5 : ℝ) * x + 5 * y) ^ 2 := by
      nlinarith [sq_nonneg ((8 / 5 : ℝ) * x - 5 * y)]
    have hstep1 : 32 * ((n : ℝ) - (t : ℝ)) * ((t : ℝ) - 1) ≤ 32 * x * y := by
      dsimp [x, y]; nlinarith
    have hstep2 : ((8 / 5 : ℝ) * x + 5 * y) ^ 2 ≤ (riccatiB 9 (n - 2) (r - 1) t) ^ 2 := by
      have hle : (8 / 5 : ℝ) * x + 5 * y ≤ riccatiB 9 (n - 2) (r - 1) t := by
        dsimp [x, y]; linarith
      exact pow_le_pow_left₀ (by positivity) hle 2
    linarith
  obtain ⟨hu_pos, hquad⟩ := riccatiU1_spec (Q := 9) (m := n - 2) (w := r - 1) (t := t)
    (by omega) (by omega) (by omega) hB_pos hdisc
  set u := riccatiU1 9 (n - 2) (r - 1) t
  -- Show `u ≤ 2 * t / B`
  have hu_le_2tB : u ≤ 2 * (t : ℝ) / riccatiB 9 (n - 2) (r - 1) t := by
    dsimp only [u]; rw [riccatiU1_eq]
    set B := riccatiB 9 (n - 2) (r - 1) t
    set A := riccatiA 9 (n - 2) t
    have hA_nn : 0 ≤ A * (t : ℝ) := by
      rw [hA_eq]; have : 4 * t + 1 ≤ n := by omega
      have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      nlinarith
    have h3pos : 0 < B ^ 2 - 3 * A * (t : ℝ) := by nlinarith [sq_pos_of_pos hB_pos]
    rw [div_le_div_iff₀ (mul_pos hB_pos h3pos) hB_pos]
    have hfac : (t : ℝ) * (B ^ 2 - 2 * A * (t : ℝ)) * B -
        2 * (t : ℝ) * (B * (B ^ 2 - 3 * A * (t : ℝ))) =
        (t : ℝ) * B * (4 * A * (t : ℝ) - B ^ 2) := by ring
    have hnp : (t : ℝ) * B * (4 * A * (t : ℝ) - B ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos ht_pos hB_pos).le (by linarith only [hdisc])
    linarith only [hfac, hnp]
  have hB_ge9t : 9 * (t : ℝ) ≤ riccatiB 9 (n - 2) (r - 1) t := by
    have : 4 * t + 1 ≤ n := by omega
    have hR : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hu_le_29 : u ≤ 2 / 9 := by
    refine hu_le_2tB.trans ?_
    rw [div_le_div_iff₀ hB_pos (by norm_num)]; linarith
  have hu_lt1 : u < 1 := by linarith
  have hL := lloydSum_succ_s_ratio_of_riccati (Q := 9) (n := n) (t := t) (s := r) (u := u)
    (by omega) (by omega) hr1 (by omega) (by omega) hu_pos hu_lt1 hquad
  simp only [Nat.cast_ofNat] at hL
  refine ⟨hL.1, hL.2.1, ?_, ?_⟩
  · have h1 : (7 / 25 : ℝ) ≤ (1 - u) / (1 + ((9 : ℝ) - 1) * u) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    exact h1.trans hL.2.2
  · intro ht6
    have ht6_R : (6 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht6
    have hB_ge19 : (19 / 2 : ℝ) * (t : ℝ) ≤ riccatiB 9 (n - 2) (r - 1) t := by linarith
    have hu_le_419 : u ≤ 4 / 19 := by
      refine hu_le_2tB.trans ?_
      rw [div_le_div_iff₀ hB_pos (by norm_num)]; linarith
    have h1 : (5 / 17 : ℝ) ≤ (1 - u) / (1 + ((9 : ℝ) - 1) * u) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    exact h1.trans hL.2.2

end BulkRiccatiFloor


/-- Ratio comparison step: if `L(r + 1) / L(r) ≥ v` and `c(r + 1) / c(r) ≤ v^2` with `v > 0`,
then `twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r`. -/
theorem qutrit_bridge_step_of_v {n t r : ℕ} {v : ℝ}
    (hv_pos : 0 < v) (hL_pos : 0 < lloydSum 9 n t r) (hL1_pos : 0 < lloydSum 9 n t (r + 1))
    (hL_ratio : v ≤ lloydSum 9 n t (r + 1) / lloydSum 9 n t r)
    (hc_pos : 0 < (twoBallInter 9 n t r : ℝ))
    (hc_ratio : (twoBallInter 9 n t (r + 1) : ℝ) / (twoBallInter 9 n t r : ℝ) ≤ v ^ 2) :
    twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  have hL_sq : v ^ 2 * lloydSum 9 n t r ^ 2 ≤ lloydSum 9 n t (r + 1) ^ 2 := by
    have h1 := (le_div_iff₀ hL_pos).mp hL_ratio
    have h2 : (v * lloydSum 9 n t r) ^ 2 ≤ lloydSum 9 n t (r + 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hv_pos.le hL_pos.le) h1 2
    linarith [mul_pow v (lloydSum 9 n t r) 2]
  have hc_mul : (twoBallInter 9 n t (r + 1) : ℝ) ≤ v ^ 2 * (twoBallInter 9 n t r : ℝ) :=
    (div_le_iff₀ hc_pos).mp hc_ratio
  simp only [twoCenterRatio_eq]
  rw [div_le_div_iff₀ (sq_pos_of_pos hL1_pos) (sq_pos_of_pos hL_pos)]
  have hVnn : (0 : ℝ) ≤ (TauCeti.hammingBallVolume 9 n t : ℝ) := Nat.cast_nonneg _
  calc (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t (r + 1) : ℝ) *
          lloydSum 9 n t r ^ 2
      ≤ (TauCeti.hammingBallVolume 9 n t : ℝ) * (v ^ 2 * (twoBallInter 9 n t r : ℝ)) *
          lloydSum 9 n t r ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_mul hVnn) (sq_nonneg _)
    _ = (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t r : ℝ) *
          (v ^ 2 * lloydSum 9 n t r ^ 2) := by ring
    _ ≤ (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t r : ℝ) *
          lloydSum 9 n t (r + 1) ^ 2 := mul_le_mul_of_nonneg_left hL_sq (mul_nonneg hVnn hc_pos.le)


/-! ### 4. Discrete `riccatiU1` Monotonicity Helpers (`r ∈ {2, 4, 6, 8, 9, 11}`) -/

section DiscretePoints

private lemma riccatiU1_mono_n {n₀ n t r : ℕ} (ht : 2 ≤ t) (hr1 : 1 ≤ r) (hrn0 : r + 1 ≤ n₀)
    (h2t : 2 * t ≤ n₀ + 1) (hn : n₀ ≤ n)
    (hB : 0 < riccatiB 9 (n₀ - 2) (r - 1) t)
    (hdisc : 4 * riccatiA 9 (n₀ - 2) t * (t : ℝ) ≤ (riccatiB 9 (n₀ - 2) (r - 1) t) ^ 2)
    (hu_lt1 : riccatiU1 9 (n₀ - 2) (r - 1) t < 1) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      (1 - riccatiU1 9 (n₀ - 2) (r - 1) t) / (1 + 8 * riccatiU1 9 (n₀ - 2) (r - 1) t) ≤
        lloydSum 9 n t (r + 1) / lloydSum 9 n t r := by
  obtain ⟨hu_pos, hquad0⟩ := riccatiU1_spec (Q := 9) (m := n₀ - 2) (w := r - 1) (t := t)
    (by omega) (by omega) (by omega) hB hdisc
  set u := riccatiU1 9 (n₀ - 2) (r - 1) t
  have hquad : riccatiA 9 (n - 2) t * u ^ 2 - riccatiB 9 (n - 2) (r - 1) t * u + (t : ℝ) ≤ 0 := by
    have hdiff_A : riccatiA 9 (n - 2) t - riccatiA 9 (n₀ - 2) t =
        8 * (((t : ℝ) - 1) / (t : ℝ)) * ((n : ℝ) - (n₀ : ℝ)) := by
      simp only [riccatiA_eq]
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 2 ≤ n₀)]
      push_cast; field_simp [(Nat.cast_pos.mpr (show 0 < t by omega)).ne']; ring
    have hdiff_B : riccatiB 9 (n - 2) (r - 1) t - riccatiB 9 (n₀ - 2) (r - 1) t =
        8 * ((n : ℝ) - (n₀ : ℝ)) := by
      simp only [riccatiB_eq]
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 2 ≤ n₀)]
      push_cast; ring
    have hn_ge : (0 : ℝ) ≤ (n : ℝ) - (n₀ : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hn)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoeff : ((t : ℝ) - 1) / (t : ℝ) * u < 1 := by
      have h1 : ((t : ℝ) - 1) / (t : ℝ) < 1 := by rw [div_lt_one ht_pos]; linarith
      nlinarith
    have hstep : (riccatiA 9 (n - 2) t - riccatiA 9 (n₀ - 2) t) * u ^ 2 -
        (riccatiB 9 (n - 2) (r - 1) t - riccatiB 9 (n₀ - 2) (r - 1) t) * u ≤ 0 := by
      rw [hdiff_A, hdiff_B]
      have hfac : 8 * (((t : ℝ) - 1) / (t : ℝ)) * ((n : ℝ) - (n₀ : ℝ)) * u ^ 2 -
          8 * ((n : ℝ) - (n₀ : ℝ)) * u =
          8 * ((n : ℝ) - (n₀ : ℝ)) * u * (((t : ℝ) - 1) / (t : ℝ) * u - 1) := by ring
      rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  have hL := lloydSum_succ_s_ratio_of_riccati (Q := 9) (n := n) (t := t) (s := r) (u := u)
    (by omega) (by omega) hr1 (by omega) (by omega) hu_pos hu_lt1 hquad
  simpa [show (9 : ℝ) - 1 = 8 by norm_num] using hL

private lemma theta_mono_n {n₀ n r k : ℕ} (hpos : 0 < n₀ - 1 - r - k + 1)
    (hle : n₀ - 1 - r - k + 1 ≤ n - 1 - r - k + 1) :
    (k : ℝ) / (((n - 1 - r - k + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1)) ≤
      (k : ℝ) / (((n₀ - 1 - r - k + 1 : ℕ) : ℝ) * 8) := by
  simp only [Nat.cast_ofNat]
  rw [show (9 : ℝ) - 1 = 8 by norm_num]
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (mul_pos (Nat.cast_pos.mpr hpos) (by norm_num)) ?_
  have hR : ((n₀ - 1 - r - k + 1 : ℕ) : ℝ) ≤ ((n - 1 - r - k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
  linarith

private lemma bridge_point_of_ratio {n₀ n t r : ℕ} (ht : 2 ≤ t) (hr1 : 1 ≤ r) (hrt : r < 2 * t)
    (hn0 : 4 * t + 1 ≤ n₀) (hn : n₀ ≤ n)
    (hB : 0 < riccatiB 9 (n₀ - 2) (r - 1) t)
    (hdisc : 4 * riccatiA 9 (n₀ - 2) t * (t : ℝ) ≤ (riccatiB 9 (n₀ - 2) (r - 1) t) ^ 2)
    (hu_lt1 : riccatiU1 9 (n₀ - 2) (r - 1) t < 1)
    (hc : let u := riccatiU1 9 (n₀ - 2) (r - 1) t
      let v := (1 - u) / (1 + 8 * u)
      let k := t - (r + 1) / 2
      let th := (k : ℝ) / (((n₀ - 1 - r - k + 1 : ℕ) : ℝ) * 8)
      let θmax := (k : ℝ) / (((n - 1 - r - k + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1))
      0 < v → v < 1 → 0 < 1 - v ^ 2 → θmax ≤ th →
      0 < (twoBallInter 9 n t r : ℝ) ∧
        (twoBallInter 9 n t (r + 1) : ℝ) / (twoBallInter 9 n t r : ℝ) ≤ v ^ 2) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  have hL := riccatiU1_mono_n ht hr1 (by omega) (by omega) hn hB hdisc hu_lt1
  set u := riccatiU1 9 (n₀ - 2) (r - 1) t
  set v := (1 - u) / (1 + 8 * u)
  set k := t - (r + 1) / 2
  set th := (k : ℝ) / (((n₀ - 1 - r - k + 1 : ℕ) : ℝ) * 8)
  set θmax : ℝ := (k : ℝ) / (((n - 1 - r - k + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1))
  have hu_pos : 0 < u := (riccatiU1_spec (Q := 9) (by omega) (by omega) (by omega) hB hdisc).1
  have hv_pos : 0 < v := div_pos (by linarith) (by linarith)
  have hv_lt1 : v < 1 := by dsimp [v]; rw [div_lt_one (by linarith)]; linarith
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith
  have hθ_le : θmax ≤ th := theta_mono_n (by dsimp [k]; omega) (by dsimp [k]; omega)
  have hcr := hc hv_pos hv_lt1 h1mv2 hθ_le
  exact ⟨hL.1, hL.2.1, qutrit_bridge_step_of_v hv_pos hL.1 hL.2.1 hL.2.2 hcr.1 hcr.2⟩

private lemma bridge_point_optA {n₀ n t r : ℕ} (ht : 2 ≤ t) (hr2 : 2 ≤ r) (hrt : r < 2 * t)
    (heven : r % 2 = 0) (hn0 : 4 * t + 1 ≤ n₀) (hn : n₀ ≤ n)
    (hB : 0 < riccatiB 9 (n₀ - 2) (r - 1) t)
    (hdisc : 4 * riccatiA 9 (n₀ - 2) t * (t : ℝ) ≤ (riccatiB 9 (n₀ - 2) (r - 1) t) ^ 2)
    (hu_lt1 : riccatiU1 9 (n₀ - 2) (r - 1) t < 1)
    (hcert :
      let u := riccatiU1 9 (n₀ - 2) (r - 1) t
      let v := (1 - u) / (1 + 8 * u)
      let k := t - (r + 1) / 2
      let th := (k : ℝ) / (((n₀ - 1 - r - k + 1 : ℕ) : ℝ) * 8)
      let D0 := (1 - th) ^ 2 - (1 - v ^ 2) * (1 + th) * (1 + 8 * th)
      th < 1 ∧ 0 ≤ D0 ∧ ((1 - v ^ 2) * (1 + 8 * th) * (58 / 25 : ℝ)) ^ 2 * th ≤ D0 ^ 2) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  refine bridge_point_of_ratio ht (by omega) hrt hn0 hn hB hdisc hu_lt1 ?_
  intro u v k th θmax _ _ h1mv2 hθ_le
  have hopt := twoBallInter_ratio_optA (Q := 9) (n := n) (t := t) (s := r) (lam := 29 / 25)
    (by omega) (by omega) (by omega) hrt (by omega) (by norm_num) (by norm_num)
    (hθ_le.trans_lt hcert.1)
  refine ⟨hopt.1, hopt.2.trans ?_⟩
  have h1mθ : 0 < 1 - θmax := by linarith [hθ_le.trans_lt hcert.1]
  have h1mth : 0 < 1 - th := by linarith [hcert.1]
  have hθ_nn : 0 ≤ θmax := by dsimp [θmax]; norm_num; positivity
  have hth_nn : 0 ≤ th := by dsimp [th]; positivity
  set γ : ℝ := 2 * (θmax + (29 / 25 : ℝ) * Real.sqrt θmax) / (1 - θmax)
  set δ : ℝ := ((9 : ℕ) : ℝ) * θmax / (1 - θmax)
  simp only [heven, ↓reduceIte]
  suffices hprod : (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤ 1 by
    have hγ_nn : 0 ≤ γ := div_nonneg (by positivity) h1mθ.le
    have hδ_nn : 0 ≤ δ := div_nonneg (by positivity) h1mθ.le
    have hgd : 0 < (1 + γ) * (1 + δ) := mul_pos (by linarith) (by linarith)
    have h1 : 1 - v ^ 2 ≤ 1 / ((1 + γ) * (1 + δ)) := by rw [le_div_iff₀ hgd]; linarith
    change 1 - 1 / ((1 + γ) * (1 + δ)) ≤ v ^ 2
    linarith
  have h1pδ : 1 + δ ≤ (1 + 8 * th) / (1 - th) := by
    have h1 : δ ≤ 9 * th / (1 - th) := by
      dsimp [δ]
      exact div_le_div₀ (by linarith) (by linarith) h1mth (by linarith)
    have heq : 1 + 9 * th / (1 - th) = (1 + 8 * th) / (1 - th) := by field_simp [h1mth.ne']; ring
    linarith
  have h1pγ : 1 + γ ≤ (1 + th + (58 / 25 : ℝ) * Real.sqrt th) / (1 - th) := by
    have hsq := Real.sqrt_le_sqrt hθ_le
    have h1 : γ ≤ 2 * (th + (29 / 25 : ℝ) * Real.sqrt th) / (1 - th) :=
      div_le_div₀ (by positivity) (by linarith) h1mth (by linarith)
    have heq : 1 + 2 * (th + (29 / 25 : ℝ) * Real.sqrt th) / (1 - th) =
        (1 + th + (58 / 25 : ℝ) * Real.sqrt th) / (1 - th) := by field_simp [h1mth.ne']; ring
    linarith
  set D0 := (1 - th) ^ 2 - (1 - v ^ 2) * (1 + th) * (1 + 8 * th)
  have hrad : (1 - v ^ 2) * (1 + 8 * th) * (58 / 25 : ℝ) * Real.sqrt th ≤ D0 := by
    have hsq' : ((1 - v ^ 2) * (1 + 8 * th) * (58 / 25 : ℝ) * Real.sqrt th) ^ 2 ≤ D0 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hth_nn]; exact hcert.2.2
    have hD0 := hcert.2.1
    nlinarith [sq_nonneg (D0 - (1 - v ^ 2) * (1 + 8 * th) * (58 / 25 : ℝ) * Real.sqrt th)]
  have hcore : (1 - v ^ 2) * ((1 + th + (58 / 25 : ℝ) * Real.sqrt th) * (1 + 8 * th)) ≤
      (1 - th) ^ 2 := by dsimp [D0] at hrad; linarith
  have h1mth_sq : 0 < (1 - th) ^ 2 := sq_pos_of_pos h1mth
  have hδ_nn : 0 ≤ 1 + δ := by
    have : 0 ≤ δ := div_nonneg (by positivity) h1mθ.le; linarith
  have hmul := mul_le_mul h1pγ h1pδ hδ_nn (by positivity)
  calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
      ≤ (1 - v ^ 2) * (((1 + th + (58 / 25 : ℝ) * Real.sqrt th) / (1 - th)) *
          ((1 + 8 * th) / (1 - th))) := mul_le_mul_of_nonneg_left hmul h1mv2.le
    _ = (1 - v ^ 2) * ((1 + th + (58 / 25 : ℝ) * Real.sqrt th) * (1 + 8 * th)) / (1 - th) ^ 2 := by
        field_simp [h1mth.ne']
    _ ≤ (1 - th) ^ 2 / (1 - th) ^ 2 := div_le_div_of_nonneg_right hcore h1mth_sq.le
    _ = 1 := div_self h1mth_sq.ne'

private lemma bridge_point_tail {n₀ n t r : ℕ} (ht : 2 ≤ t) (htr : t ≤ r) (hrt : r < 2 * t)
    (hn0 : 4 * t + 1 ≤ n₀) (hn : n₀ ≤ n)
    (hB : 0 < riccatiB 9 (n₀ - 2) (r - 1) t)
    (hdisc : 4 * riccatiA 9 (n₀ - 2) t * (t : ℝ) ≤ (riccatiB 9 (n₀ - 2) (r - 1) t) ^ 2)
    (hu_lt1 : riccatiU1 9 (n₀ - 2) (r - 1) t < 1)
    (hcert :
      let u := riccatiU1 9 (n₀ - 2) (r - 1) t
      let v := (1 - u) / (1 + 8 * u)
      let k := t - (r + 1) / 2
      let th := (k : ℝ) / (((n₀ - 1 - r - k + 1 : ℕ) : ℝ) * 8)
      let d := 2 * t - r
      let a1 := r - t + 1
      let η := (d : ℝ) / ((a1 : ℝ) * 7)
      let φ := (d : ℝ) * ((d - 1 : ℕ) : ℝ) / (((a1 : ℝ) ^ 2) * 49)
      th < 1 ∧ (1 - v ^ 2) * ((1 + 2 * (φ + η) / (1 - th)) * (1 + 9 * φ / (1 - th))) ≤ 1) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  refine bridge_point_of_ratio ht (by omega) hrt hn0 hn hB hdisc hu_lt1 ?_
  intro u v k th θmax _ _ h1mv2 hθ_le
  have htail := twoBallInter_ratio_tail (Q := 9) (n := n) (t := t) (s := r)
    (by omega) (by omega) htr hrt (by omega) (hθ_le.trans_lt hcert.1)
  refine ⟨htail.1, htail.2.trans ?_⟩
  have h1mθ : 0 < 1 - θmax := by linarith [hθ_le.trans_lt hcert.1]
  have h1mth : 0 < 1 - th := by linarith [hcert.1]
  set d := 2 * t - r
  set a1 := r - t + 1
  set η := (d : ℝ) / ((a1 : ℝ) * (((9 : ℕ) : ℝ) - 2))
  set φ := (d : ℝ) * ((d - 1 : ℕ) : ℝ) / (((a1 : ℝ) ^ 2) * (((9 : ℕ) : ℝ) - 2) ^ 2)
  have hη_eq : η = (d : ℝ) / ((a1 : ℝ) * 7) := by dsimp [η]; norm_num
  have hφ_eq : φ = (d : ℝ) * ((d - 1 : ℕ) : ℝ) / (((a1 : ℝ) ^ 2) * 49) := by dsimp [φ]; norm_num
  have hη_nn : 0 ≤ η := by rw [hη_eq]; positivity
  have hφ_nn : 0 ≤ φ := by rw [hφ_eq]; positivity
  have hγ_le : 2 * (φ + η) / (1 - θmax) ≤ 2 * (φ + η) / (1 - th) :=
    div_le_div_of_nonneg_left (by positivity) h1mth (by linarith)
  have hδ_le : ((9 : ℕ) : ℝ) * φ / (1 - θmax) ≤ 9 * φ / (1 - th) := by
    norm_num; exact div_le_div_of_nonneg_left (by positivity) h1mth (by linarith)
  have hgd_pos : 0 < (1 + 2 * (φ + η) / (1 - θmax)) * (1 + ((9 : ℕ) : ℝ) * φ / (1 - θmax)) :=
    mul_pos (by linarith [div_nonneg (by positivity : 0 ≤ 2 * (φ + η)) h1mθ.le])
      (by linarith [div_nonneg (by positivity : 0 ≤ ((9 : ℕ) : ℝ) * φ) h1mθ.le])
  have hprod : (1 - v ^ 2) *
      ((1 + 2 * (φ + η) / (1 - θmax)) * (1 + ((9 : ℕ) : ℝ) * φ / (1 - θmax))) ≤ 1 := by
    have hmul := mul_le_mul
      (by linarith : 1 + 2 * (φ + η) / (1 - θmax) ≤ 1 + 2 * (φ + η) / (1 - th))
      (by linarith : 1 + ((9 : ℕ) : ℝ) * φ / (1 - θmax) ≤ 1 + 9 * φ / (1 - th))
      (by linarith [div_nonneg (by positivity : 0 ≤ ((9 : ℕ) : ℝ) * φ) h1mθ.le])
      (by linarith [div_nonneg (by positivity : 0 ≤ 2 * (φ + η)) h1mth.le])
    have hc2 : (1 - v ^ 2) * ((1 + 2 * (φ + η) / (1 - th)) * (1 + 9 * φ / (1 - th))) ≤ 1 := by
      rw [hη_eq, hφ_eq]; exact hcert.2
    exact (mul_le_mul_of_nonneg_left hmul h1mv2.le).trans hc2
  have h1 : 1 - v ^ 2 ≤
      1 / ((1 + 2 * (φ + η) / (1 - θmax)) * (1 + ((9 : ℕ) : ℝ) * φ / (1 - θmax))) := by
    rw [le_div_iff₀ hgd_pos]; linarith
  change 1 - 1 / ((1 + 2 * (φ + η) / (1 - θmax)) * (1 + ((9 : ℕ) : ℝ) * φ / (1 - θmax))) ≤ v ^ 2
  linarith

private lemma le_of_sq_le_sq_real {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (y - x)]

private lemma bridge_point_split_core {v th th0 fe η φ ew β γ δ : ℝ}
    (h1mv2 : 0 < 1 - v ^ 2) (h1mth : 0 < 1 - th) (hfe_nn : 0 ≤ fe) (hth0_nn : 0 ≤ th0)
    (hη_nn : 0 ≤ η) (hφ_nn : 0 ≤ φ) (hδ_nn : 0 ≤ 1 + δ)
    (hβ_eq : β = max ew (ew / 2 + η)) (hew_le : ew ≤ Real.sqrt (fe * th0))
    (h1pδ : 1 + δ ≤ ((1 - th) + 9 * (th0 + φ)) / (1 - th))
    (hγ_of : ∀ B : ℝ, β ≤ B → 0 ≤ B → γ ≤ 2 * (th0 + φ + B) / (1 - th))
    (hD1 : 0 ≤ (1 - th) ^ 2 - (1 - v ^ 2) * ((1 - th) + 2 * (th0 + φ)) *
      ((1 - th) + 9 * (th0 + φ)))
    (hS1 : ((1 - v ^ 2) * ((1 - th) + 9 * (th0 + φ)) * 2) ^ 2 * (fe * th0) ≤
      ((1 - th) ^ 2 - (1 - v ^ 2) * ((1 - th) + 2 * (th0 + φ)) *
        ((1 - th) + 9 * (th0 + φ))) ^ 2)
    (hD2 : 0 ≤ (1 - th) ^ 2 - (1 - v ^ 2) * ((1 - th) + 2 * (th0 + φ + η)) *
      ((1 - th) + 9 * (th0 + φ)))
    (hS2 : ((1 - v ^ 2) * ((1 - th) + 9 * (th0 + φ))) ^ 2 * (fe * th0) ≤
      ((1 - th) ^ 2 - (1 - v ^ 2) * ((1 - th) + 2 * (th0 + φ + η)) *
        ((1 - th) + 9 * (th0 + φ))) ^ 2) :
    (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤ 1 := by
  have h1mth_sq : 0 < (1 - th) ^ 2 := sq_pos_of_pos h1mth
  set A1 := (1 - th) + 9 * (th0 + φ)
  rcases le_total (ew / 2 + η) ew with hbr | hbr
  · have hβ_le : β ≤ Real.sqrt (fe * th0) := by rw [hβ_eq, max_eq_left hbr]; exact hew_le
    have hγ_le := hγ_of (Real.sqrt (fe * th0)) hβ_le (Real.sqrt_nonneg _)
    have h1pγ : 1 + γ ≤ ((1 - th) + 2 * (th0 + φ) + 2 * Real.sqrt (fe * th0)) / (1 - th) := by
      have heq : 1 + 2 * (th0 + φ + Real.sqrt (fe * th0)) / (1 - th) =
          ((1 - th) + 2 * (th0 + φ) + 2 * Real.sqrt (fe * th0)) / (1 - th) := by
        field_simp [h1mth.ne']; ring
      linarith only [hγ_le, heq]
    set D1 := (1 - th) ^ 2 - (1 - v ^ 2) * ((1 - th) + 2 * (th0 + φ)) * A1
    have hrad : (1 - v ^ 2) * A1 * 2 * Real.sqrt (fe * th0) ≤ D1 := by
      have hsq' : ((1 - v ^ 2) * A1 * 2 * Real.sqrt (fe * th0)) ^ 2 ≤ D1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hfe_nn hth0_nn)]; exact hS1
      exact le_of_sq_le_sq_real hD1 hsq'
    have hcore : (1 - v ^ 2) * (((1 - th) + 2 * (th0 + φ) + 2 * Real.sqrt (fe * th0)) * A1) ≤
        (1 - th) ^ 2 := by dsimp [D1] at hrad; linarith only [hrad]
    have hmul := mul_le_mul h1pγ h1pδ hδ_nn
      (div_nonneg (by linarith only [h1mth, hth0_nn, hφ_nn, Real.sqrt_nonneg (fe * th0)]) h1mth.le)
    calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
        ≤ (1 - v ^ 2) * ((((1 - th) + 2 * (th0 + φ) + 2 * Real.sqrt (fe * th0)) / (1 - th)) *
            (A1 / (1 - th))) := mul_le_mul_of_nonneg_left hmul h1mv2.le
      _ = (1 - v ^ 2) * (((1 - th) + 2 * (th0 + φ) + 2 * Real.sqrt (fe * th0)) * A1) /
            (1 - th) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      _ ≤ (1 - th) ^ 2 / (1 - th) ^ 2 := div_le_div_of_nonneg_right hcore h1mth_sq.le
      _ = 1 := div_self h1mth_sq.ne'
  · have hβ_le : β ≤ Real.sqrt (fe * th0) / 2 + η := by
      rw [hβ_eq, max_eq_right hbr]; linarith only [hew_le]
    have hγ_le := hγ_of (Real.sqrt (fe * th0) / 2 + η) hβ_le (by positivity)
    have h1pγ : 1 + γ ≤ ((1 - th) + 2 * (th0 + φ + η) + Real.sqrt (fe * th0)) / (1 - th) := by
      have heq : 1 + 2 * (th0 + φ + (Real.sqrt (fe * th0) / 2 + η)) / (1 - th) =
          ((1 - th) + 2 * (th0 + φ + η) + Real.sqrt (fe * th0)) / (1 - th) := by
        field_simp [h1mth.ne']; ring
      linarith only [hγ_le, heq]
    set D2 := (1 - th) ^ 2 - (1 - v ^ 2) * ((1 - th) + 2 * (th0 + φ + η)) * A1
    have hrad : (1 - v ^ 2) * A1 * Real.sqrt (fe * th0) ≤ D2 := by
      have hsq' : ((1 - v ^ 2) * A1 * Real.sqrt (fe * th0)) ^ 2 ≤ D2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hfe_nn hth0_nn)]; exact hS2
      exact le_of_sq_le_sq_real hD2 hsq'
    have hcore : (1 - v ^ 2) * (((1 - th) + 2 * (th0 + φ + η) + Real.sqrt (fe * th0)) * A1) ≤
        (1 - th) ^ 2 := by dsimp [D2] at hrad; linarith only [hrad]
    have hmul := mul_le_mul h1pγ h1pδ hδ_nn
      (div_nonneg (by linarith only [h1mth, hth0_nn, hφ_nn, hη_nn, Real.sqrt_nonneg (fe * th0)])
        h1mth.le)
    calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
        ≤ (1 - v ^ 2) * ((((1 - th) + 2 * (th0 + φ + η) + Real.sqrt (fe * th0)) / (1 - th)) *
            (A1 / (1 - th))) := mul_le_mul_of_nonneg_left hmul h1mv2.le
      _ = (1 - v ^ 2) * (((1 - th) + 2 * (th0 + φ + η) + Real.sqrt (fe * th0)) * A1) /
            (1 - th) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      _ ≤ (1 - th) ^ 2 / (1 - th) ^ 2 := div_le_div_of_nonneg_right hcore h1mth_sq.le
      _ = 1 := div_self h1mth_sq.ne'

private lemma bridge_point_split {n₀ n t r a₀ : ℕ} (ht : 2 ≤ t) (hr2 : 2 ≤ r) (hrt : r < 2 * t)
    (ha0_lo : r - t < a₀) (ha0_hi : 2 * a₀ ≤ r) (hn0 : 4 * t + 1 ≤ n₀) (hn : n₀ ≤ n)
    (hB : 0 < riccatiB 9 (n₀ - 2) (r - 1) t)
    (hdisc : 4 * riccatiA 9 (n₀ - 2) t * (t : ℝ) ≤ (riccatiB 9 (n₀ - 2) (r - 1) t) ^ 2)
    (hu_lt1 : riccatiU1 9 (n₀ - 2) (r - 1) t < 1)
    (hcert :
      let u := riccatiU1 9 (n₀ - 2) (r - 1) t
      let v := (1 - u) / (1 + 8 * u)
      let k := t - (r + 1) / 2
      let th := (k : ℝ) / (((n₀ - 1 - r - k + 1 : ℕ) : ℝ) * 8)
      let k0 := t + a₀ - r
      let th0 := (k0 : ℝ) / (((n₀ - 1 - r - k0 + 1 : ℕ) : ℝ) * 8)
      let fe := ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ)
      let η := ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7)
      let φ := ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
        ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49)
      let A1 := (1 - th) + 9 * (th0 + φ)
      let B1 := (1 - th) + 2 * (th0 + φ)
      let D1 := (1 - th) ^ 2 - (1 - v ^ 2) * B1 * A1
      let B2 := (1 - th) + 2 * (th0 + φ + η)
      let D2 := (1 - th) ^ 2 - (1 - v ^ 2) * B2 * A1
      th < 1 ∧ 0 ≤ D1 ∧ ((1 - v ^ 2) * A1 * 2) ^ 2 * (fe * th0) ≤ D1 ^ 2 ∧
        0 ≤ D2 ∧ ((1 - v ^ 2) * A1) ^ 2 * (fe * th0) ≤ D2 ^ 2) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  refine bridge_point_of_ratio ht (by omega) hrt hn0 hn hB hdisc hu_lt1 ?_
  intro u v k th θmax _ _ h1mv2 hθ_le
  set k0 := t + a₀ - r
  set th0 := (k0 : ℝ) / (((n₀ - 1 - r - k0 + 1 : ℕ) : ℝ) * 8)
  set θ₀ : ℝ := (k0 : ℝ) / (((n - 1 - r - k0 + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1))
  have hθ0_le : θ₀ ≤ th0 := theta_mono_n (by dsimp [k0]; omega) (by dsimp [k0]; omega)
  have hsplit := twoBallInter_ratio_split (Q := 9) (n := n) (t := t) (s := r) (a₀ := a₀)
    (by omega) (by omega) hrt (by omega) ha0_hi (hθ_le.trans_lt hcert.1)
  refine ⟨hsplit.1, hsplit.2.trans ?_⟩
  have hrlt : r < t + a₀ := by omega
  simp only [hrlt, ↓reduceIte]
  set fe := ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ)
  set η := ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 2))
  set φ := ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
    ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * (((9 : ℕ) : ℝ) - 2) ^ 2)
  set ew := Real.sqrt fe * Real.sqrt θ₀
  set β := max ew (ew / 2 + η)
  set ψ := θ₀ + φ
  set γ := 2 * (ψ + β) / (1 - θmax)
  set δ := ((9 : ℕ) : ℝ) * ψ / (1 - θmax)
  have hη_eq : η = ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) := by dsimp [η]; norm_num
  have hφ_eq : φ = ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
      ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) := by dsimp [φ]; norm_num
  have hθ0_nn : 0 ≤ θ₀ := by dsimp [θ₀]; norm_num; positivity
  have hη_nn : 0 ≤ η := by rw [hη_eq]; positivity
  have hφ_nn : 0 ≤ φ := by rw [hφ_eq]; positivity
  have hψ_nn : 0 ≤ ψ := add_nonneg hθ0_nn hφ_nn
  have hβ_nn : 0 ≤ β := le_trans (by dsimp [ew]; positivity) (le_max_left _ _)
  have h1mθ : 0 < 1 - θmax := by linarith [hθ_le.trans_lt hcert.1]
  have h1mth : 0 < 1 - th := by linarith [hcert.1]
  have h1mth_sq : 0 < (1 - th) ^ 2 := sq_pos_of_pos h1mth
  have hew_le : ew ≤ Real.sqrt (fe * th0) := by
    dsimp [ew]; rw [← Real.sqrt_mul (by dsimp [fe]; positivity)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hθ0_le (by dsimp [fe]; positivity))
  suffices hprod : (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤ 1 by
    have hγ_nn : 0 ≤ γ := div_nonneg (by linarith) h1mθ.le
    have hδ_nn : 0 ≤ δ := div_nonneg (by positivity) h1mθ.le
    have hgd : 0 < (1 + γ) * (1 + δ) := mul_pos (by linarith) (by linarith)
    have h1 : 1 - v ^ 2 ≤ 1 / ((1 + γ) * (1 + δ)) := by rw [le_div_iff₀ hgd]; linarith
    change 1 - 1 / ((1 + γ) * (1 + δ)) ≤ v ^ 2
    linarith
  have h1pδ : 1 + δ ≤ ((1 - th) + 9 * (th0 + φ)) / (1 - th) := by
    have h1 : δ ≤ 9 * (th0 + φ) / (1 - th) := by
      dsimp [δ, ψ]
      exact div_le_div₀ (by dsimp [th0]; positivity) (by linarith) h1mth (by linarith)
    have heq : 1 + 9 * (th0 + φ) / (1 - th) = ((1 - th) + 9 * (th0 + φ)) / (1 - th) := by
      field_simp [h1mth.ne']
    linarith
  have hδ_nn : 0 ≤ 1 + δ := by
    have : 0 ≤ δ := div_nonneg (by positivity) h1mθ.le; linarith
  have hγ_of : ∀ B : ℝ, β ≤ B → 0 ≤ B → γ ≤ 2 * (th0 + φ + B) / (1 - th) := fun B hB hBnn ↦
    div_le_div₀ (by dsimp [th0]; positivity)
      (by dsimp [ψ]; linarith only [hθ0_le, hB]) h1mth (by linarith only [hθ_le])
  exact bridge_point_split_core h1mv2 h1mth (by dsimp [fe]; positivity) (by dsimp [th0]; positivity)
    hη_nn hφ_nn hδ_nn rfl hew_le h1pδ hγ_of
    (by rw [hφ_eq]; exact hcert.2.1) (by rw [hφ_eq]; exact hcert.2.2.1)
    (by rw [hφ_eq, hη_eq]; exact hcert.2.2.2.1) (by rw [hφ_eq, hη_eq]; exact hcert.2.2.2.2)

/-- Discrete separation step for `r = 2` and `2 ≤ t ≤ 6` in the qutrit bridge window. -/
theorem qutrit_bridge_step_discrete_r2 {n t : ℕ} (ht2 : 2 ≤ t) (ht6 : t ≤ 6)
    (hbridge : 72 * t < 17 * n) :
    0 < lloydSum 9 n t 2 ∧ 0 < lloydSum 9 n t 3 ∧
      twoCenterRatio 9 n t 3 ≤ twoCenterRatio 9 n t 2 := by
  interval_cases t
  · exact bridge_point_optA (n₀ := 9) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 13) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 17) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 22) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 26) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)

/-- Discrete separation step for `r = 4` and `3 ≤ t ≤ 13` (excluding `(t, n) = (4, 17)`). -/
theorem qutrit_bridge_step_discrete_r4 {n t : ℕ} (ht3 : 3 ≤ t) (ht13 : t ≤ 13)
    (hne : ¬ (t = 4 ∧ n = 17)) (hbridge : 72 * t < 17 * n) :
    0 < lloydSum 9 n t 4 ∧ 0 < lloydSum 9 n t 5 ∧
      twoCenterRatio 9 n t 5 ≤ twoCenterRatio 9 n t 4 := by
  interval_cases t
  · exact bridge_point_optA (n₀ := 13) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 18) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 22) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 26) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 30) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 34) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 39) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 43) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 47) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 51) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_optA (n₀ := 56) (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)

/-- Discrete separation step for `r = 9` and `5 ≤ t ≤ 29` in the qutrit bridge window. -/
theorem qutrit_bridge_step_discrete_r9 {n t : ℕ} (ht5 : 5 ≤ t) (ht29 : t ≤ 29)
    (hbridge : 72 * t < 17 * n) :
    0 < lloydSum 9 n t 9 ∧ 0 < lloydSum 9 n t 10 ∧
      twoCenterRatio 9 n t 10 ≤ twoCenterRatio 9 n t 9 := by
  by_cases ht5' : t = 5
  · subst ht5'
    exact bridge_point_tail (n₀ := 22) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [riccatiB_eq]; norm_num) (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · refine bridge_point_split (n₀ := (72 * t) / 17 + 1) (a₀ := 4) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
    all_goals interval_cases t <;>
      simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq] <;> norm_num

/-- Discrete separation step for the isolated `(r, t)` points with `r ∈ {6, 8, 11}`. -/
theorem qutrit_bridge_step_discrete_r6_r8_r11 {n t r : ℕ} (hbridge : 72 * t < 17 * n)
    (hcase : (r = 6 ∧ (t = 4 ∨ t = 19)) ∨ (r = 8 ∧ t = 5) ∨
      (r = 11 ∧ (t = 7 ∨ t = 33 ∨ t = 34 ∨ t = 35 ∨ t = 36))) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  rcases hcase with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩
  · exact bridge_point_tail (n₀ := 17) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [riccatiB_eq]; norm_num) (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_split (n₀ := 81) (a₀ := 2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_tail (n₀ := 22) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [riccatiB_eq]; norm_num) (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_tail (n₀ := 30) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [riccatiB_eq]; norm_num) (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_split (n₀ := 140) (a₀ := 4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_split (n₀ := 145) (a₀ := 4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_split (n₀ := 149) (a₀ := 4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
  · exact bridge_point_split (n₀ := 153) (a₀ := 4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp only [riccatiB_eq]; norm_num)
      (by simp only [riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)
      (by simp only [riccatiU1_eq, riccatiA_eq, riccatiB_eq]; norm_num)

/-- Special exact check at the single point `(t, n, r) = (4, 17, 4)`:
`twoCenterRatio 9 17 4 5 ≤ twoCenterRatio 9 17 4 4` and `c(5) ≤ (557/746)^2 * c(4)` by exact
integer evaluation of `twoBallInter` and `lloydSum`. -/
theorem qutrit_bridge_point_t4_n17_r4 :
    0 < lloydSum 9 17 4 4 ∧ 0 < lloydSum 9 17 4 5 ∧
      twoCenterRatio 9 17 4 5 ≤ twoCenterRatio 9 17 4 4 ∧
      (twoBallInter 9 17 4 5 : ℝ) ≤ (557 / 746 : ℝ) ^ 2 * (twoBallInter 9 17 4 4 : ℝ) := by
  -- Use `Option A` at `(4, 17, 4)` for `c(5)/c(4) ≤ 0.42 < (557/746)^2` AND `R(5) ≤ R(3)`?
  -- Direct `decide` on integer `lloydSumInt` and `twoBallInter` at `n = 17, t = 4`.
  have hL4 : lloydSum 9 17 4 4 = 2504216 := by
    rw [lloydSum_eq_krawtchouk (by omega) (by omega), show 17 - 1 = 16 by rfl,
      show 4 - 1 = 3 by rfl]
    have hK : TauCeti.krawtchouk 9 16 4 3 = 2504216 := by rw [TauCeti.krawtchouk_def]; decide
    rw [hK]; norm_num
  have hL5 : lloydSum 9 17 4 5 = 1601921 := by
    rw [lloydSum_eq_krawtchouk (by omega) (by omega), show 17 - 1 = 16 by rfl,
      show 5 - 1 = 4 by rfl]
    have hK : TauCeti.krawtchouk 9 16 4 4 = 1601921 := by rw [TauCeti.krawtchouk_def]; decide
    rw [hK]; norm_num
  have hc4 : twoBallInter 9 17 4 4 = 116593 := by
    rw [twoBallInter_eq_asym, twoBallInterAsym_eq_sum]
    simp only [TauCeti.hammingBallVolume_def]
    decide
  have hc5 : twoBallInter 9 17 4 5 = 32400 := by
    rw [twoBallInter_eq_asym, twoBallInterAsym_eq_sum]
    simp only [TauCeti.hammingBallVolume_def]
    decide
  refine ⟨by rw [hL4]; norm_num, by rw [hL5]; norm_num, ?_, ?_⟩
  · simp only [twoCenterRatio_eq]
    rw [hL4, hL5, hc4, hc5]
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hVnn : (0 : ℝ) ≤ (TauCeti.hammingBallVolume 9 17 4 : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  · rw [hc4, hc5]; norm_num

end DiscretePoints


end Papers.arxiv_2606_22538
