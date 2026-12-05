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
# Exterior Qutrit Regimes (`arXiv:2606.22538`)

This module proves the three exterior qutrit (`q = 3`, `Q = 9`) regimes of Yu-Xuan Zhang and
Jing-Ling Chen, *"The Quantum Hamming Bound in Arbitrary Local Dimension"* (`arXiv:2606.22538`):

1. **Qutrit short range (`17 * n ≤ 72 * t`)**: the general quantum Singleton bound
   `K * 3^(4t) ≤ 3^n` combined with the Chernoff bound at `x = 1 / 26` yields
   `V_t^{(9)}(n) ≤ 81^t = 3^(4t)`, hence `K * V_t^{(9)}(n) ≤ 3^n`.
2. **Qutrit endpoint `(t, n) = (1, 5)`**: direct verification of the raw Lloyd-square bound
   `R_{9; 5, 1}(s) ≤ 1` for `s ∈ {1, 2}` closes the unique `t = 1` point of the bridge window.
3. **Qutrit long range (`84 * (n - 1) ≥ 373 * t`, `t ≥ 1`)**: the half-gap inequality
   `0 < L_t^{(9, n)}(s)` and `R_{9; n, t}(s) ≤ 1 / 2` for all `1 ≤ s ≤ 2 * t`, proved directly via
   constant endpoint bounds at `s = 1, 2` and the `n`-independent separation barrier
   `v(t, s) = (16 * t - 7 * s) / (22 * t - 8 * s)` combining finite-`t` Riccati induction with
   the global node–edge bound (`twoBallInter_ratio_optA`, `λ = 6 / 5`).

## Main results

* `Papers.arxiv_2606_22538.qutrit_shortRange_hamming`
* `Papers.arxiv_2606_22538.qutrit_endpoint_one_five`
* `Papers.arxiv_2606_22538.qutrit_longRange_endpoint_one`
* `Papers.arxiv_2606_22538.qutrit_longRange_endpoint_two`
* `Papers.arxiv_2606_22538.qutrit_longRange_step_s`
* `Papers.arxiv_2606_22538.qutrit_longRange_halfGap`
* `Papers.arxiv_2606_22538.qutrit_longRange_hamming`
-/

public section

namespace Papers.arxiv_2606_22538

/-! ### 1. Qutrit Short Range (`17 * n ≤ 72 * t`) -/

section QutritShortRange

private lemma hammingBallVolume_nine_le_pow {n t : ℕ} (hshort : 17 * n ≤ 72 * t) :
    TauCeti.hammingBallVolume 9 n t ≤ 81 ^ t := by
  have hchern : (TauCeti.hammingBallVolume 9 n t : ℝ) * (1 / 26 : ℝ) ^ t ≤
      (17 / 13 : ℝ) ^ n := by
    rw [TauCeti.hammingBallVolume_def, Nat.cast_sum, Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range (t + 1),
        ((n.choose j * (9 - 1) ^ j : ℕ) : ℝ) * (1 / 26 : ℝ) ^ t ≤
          (n.choose j : ℝ) * (4 / 13 : ℝ) ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      push_cast
      have hpow : (1 / 26 : ℝ) ^ t ≤ (1 / 26 : ℝ) ^ j :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.lt_succ_iff.mp hj)
      have hmul : ((n.choose j : ℝ) * (8 : ℝ) ^ j) * (1 / 26 : ℝ) ^ t ≤
          ((n.choose j : ℝ) * (8 : ℝ) ^ j) * (1 / 26 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have heq : (n.choose j : ℝ) * (8 : ℝ) ^ j * (1 / 26 : ℝ) ^ j =
          (n.choose j : ℝ) * (4 / 13 : ℝ) ^ j := by
        rw [mul_assoc, ← mul_pow]; norm_num
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    have hbinom : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (4 / 13 : ℝ) ^ j =
        (17 / 13 : ℝ) ^ n := by
      have hb := add_pow (4 / 13 : ℝ) (1 : ℝ) n
      simp only [one_pow, mul_one] at hb
      rw [show (4 / 13 : ℝ) + 1 = 17 / 13 by norm_num] at hb
      rw [hb]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    by_cases htn : t ≤ n
    · have hsub : Finset.range (t + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (Nat.succ_le_succ htn)
      have hsum2 : ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) * (4 / 13 : ℝ) ^ j ≤
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (4 / 13 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      exact (hsum1.trans hsum2).trans_eq hbinom
    · have hsum_eq : ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) * (4 / 13 : ℝ) ^ j =
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (4 / 13 : ℝ) ^ j := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
        intro j _ hnot
        rw [Finset.mem_range] at hnot
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      exact (hsum1.trans_eq hsum_eq).trans_eq hbinom
  have hmul26 : (TauCeti.hammingBallVolume 9 n t : ℝ) ≤ (26 : ℝ) ^ t * (17 / 13 : ℝ) ^ n := by
    have hpos : (0 : ℝ) < (26 : ℝ) ^ t := by positivity
    have h1 := mul_le_mul_of_nonneg_left hchern hpos.le
    have hlhs : (26 : ℝ) ^ t * ((TauCeti.hammingBallVolume 9 n t : ℝ) * (1 / 26 : ℝ) ^ t) =
        (TauCeti.hammingBallVolume 9 n t : ℝ) := by
      rw [mul_left_comm, ← mul_pow]; norm_num
    linarith
  have hpow17 : (TauCeti.hammingBallVolume 9 n t : ℝ) ^ 17 ≤ ((81 : ℝ) ^ t) ^ 17 := by
    calc (TauCeti.hammingBallVolume 9 n t : ℝ) ^ 17
        ≤ ((26 : ℝ) ^ t * (17 / 13 : ℝ) ^ n) ^ 17 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hmul26 17
      _ = ((26 : ℝ) ^ 17) ^ t * (17 / 13 : ℝ) ^ (17 * n) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t 17, pow_mul, mul_comm n 17]
      _ ≤ ((26 : ℝ) ^ 17) ^ t * (17 / 13 : ℝ) ^ (72 * t) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) hshort
      _ = ((26 : ℝ) ^ 17 * (17 / 13 : ℝ) ^ 72) ^ t := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 72 t]
      _ ≤ ((81 : ℝ) ^ 17) ^ t := by
          refine pow_le_pow_left₀ (by positivity) ?_ t
          norm_num
      _ = ((81 : ℝ) ^ t) ^ 17 := by rw [← pow_mul, ← pow_mul, mul_comm 17 t]
  have hle_R : (TauCeti.hammingBallVolume 9 n t : ℝ) ≤ (81 : ℝ) ^ t := by
    by_contra hlt
    push Not at hlt
    have hstrict : ((81 : ℝ) ^ t) ^ 17 < (TauCeti.hammingBallVolume 9 n t : ℝ) ^ 17 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith
  exact_mod_cast hle_R

/-- **Qutrit short-range quantum Hamming bound** (`main.tex:128-132`): every exact qutrit quantum
subspace code `((n, K, d))_3` with `K > 1` and `17 * n ≤ 72 * ((d - 1) / 2)` satisfies
`K * V_t^{(9)}(n) ≤ 3^n`. -/
theorem qutrit_shortRange_hamming {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 < K) (hq : Fintype.card A = 3)
    (hshort : 17 * Fintype.card ι ≤ 72 * ((d - 1) / 2)) :
    K * TauCeti.hammingBallVolume (Fintype.card A ^ 2) (Fintype.card ι) ((d - 1) / 2) ≤
      Fintype.card A ^ Fintype.card ι := by
  set n := Fintype.card ι
  set t := (d - 1) / 2
  have hsing := (quantum_singleton_bound hC hK (by omega)).2
  rw [hq] at hsing ⊢
  have hV : TauCeti.hammingBallVolume (3 ^ 2) n t ≤ 3 ^ (2 * (d - 1)) := by
    have h1 : TauCeti.hammingBallVolume 9 n t ≤ 81 ^ t := hammingBallVolume_nine_le_pow hshort
    have h81 : (81 : ℕ) ^ t = 3 ^ (4 * t) := by
      rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul]
    have hle : 3 ^ (4 * t) ≤ 3 ^ (2 * (d - 1)) :=
      Nat.pow_le_pow_right (by omega) (by dsimp [t]; omega)
    simpa [show 3 ^ 2 = 9 by norm_num, h81] using h1.trans (h81 ▸ hle)
  exact (Nat.mul_le_mul_left K hV).trans hsing

end QutritShortRange

/-! ### 2. Qutrit Endpoint `(t, n) = (1, 5)` -/

section QutritEndpointOneFive

/-- **Qutrit endpoint `(t, n) = (1, 5)`** (`main.tex:137-139`): direct verification of the raw
Lloyd-square bound for `q = 3`, `n = 5`, `t = 1`. -/
theorem qutrit_endpoint_one_five {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 ≤ K) (hq : Fintype.card A = 3)
    (hn : Fintype.card ι = 5) (ht : (d - 1) / 2 = 1) :
    K * TauCeti.hammingBallVolume (Fintype.card A ^ 2) (Fintype.card ι) ((d - 1) / 2) ≤
      Fintype.card A ^ Fintype.card ι := by
  have hV : TauCeti.hammingBallVolume 9 5 1 = 41 := by
    rw [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
      TauCeti.hammingSphereVolume_def]
    norm_num
  have hL1 : lloydSum 9 5 1 1 = 32 := by
    rw [lloydSum_one (by omega) (by omega)]; norm_num
  have hL2 : lloydSum 9 5 1 2 = 23 := by
    rw [lloydSum_two (by omega) (by omega) le_rfl]; norm_num
  have hc1 : twoBallInter 9 5 1 1 = 9 := by
    rw [twoBallInter_one (by omega) le_rfl, TauCeti.hammingBallVolume_zero_right]
  have hc2 : twoBallInter 9 5 1 2 = 2 := twoBallInter_one_two 9 5
  refine quantumHammingBound_of_twoCenterRatio_le_one hC hK (by omega) ?_ ?_
  · intro s hs1 hs2
    rw [ht] at hs2
    rw [hq, hn, ht]
    norm_num at hs2 ⊢
    interval_cases s
    · rw [hL1]; norm_num
    · rw [hL2]; norm_num
  · intro s hs1 hs2
    rw [ht] at hs2
    rw [hq, hn, ht]
    norm_num at hs2 ⊢
    interval_cases s
    · rw [twoCenterRatio_eq, hV, hc1, hL1]; norm_num
    · rw [twoCenterRatio_eq, hV, hc2, hL2]; norm_num

end QutritEndpointOneFive

/-! ### 3. Qutrit Long Range (`84 * (n - 1) ≥ 373 * t`, `t ≥ 1`) -/

section QutritLongRangeEndpoints

private lemma qutrit_longRange_V_le_lloyd_one {n t : ℕ} (ht : 1 ≤ t)
    (hlong : 373 * t ≤ 84 * (n - 1)) :
    (TauCeti.hammingBallVolume 9 n t : ℝ) ≤ (746 / 557 : ℝ) * lloydSum 9 n t 1 := by
  have hnt : 289 * t + 84 ≤ 84 * (n - t) := by omega
  have hθ_ge : (t : ℝ) / (((n - t + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1)) ≤ 21 / 578 := by
    have hden : (0 : ℝ) < ((n - t + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) := by
      have : 1 ≤ n - t + 1 := by omega
      positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    have hsub : ((n - t + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    have hnt_R : 289 * (t : ℝ) + 84 ≤ 84 * ((n : ℝ) - (t : ℝ)) := by
      have hR : ((289 * t + 84 : ℕ) : ℝ) ≤ ((84 * (n - t) : ℕ) : ℝ) := Nat.cast_le.mpr hnt
      push_cast [Nat.cast_sub (show t ≤ n by omega)] at hR; linarith
    rw [hsub]; linarith
  have hgeom := hammingBallVolume_le_geom (Q := 9) (m := n) (k := t)
    (by omega) (by omega) hθ_ge
  have hch_nat : n.choose t * (n - t) = (n - 1).choose t * n := by
    have h1 := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - t)
    have hn_eq : (n - 1) + 1 = n := by omega
    have hs1 : n.choose (n - t) = n.choose t := by
      rw [← Nat.choose_symm (by omega : t ≤ n)]
    have hs2 : (n - 1).choose (n - 1 - t) = (n - 1).choose t := by
      rw [← Nat.choose_symm (by omega : t ≤ n - 1)]
    have hs3 : (n - 1 - t) + 1 = n - t := by omega
    rw [hn_eq, hs3, hs1, hs2] at h1
    linarith
  have hch_le : (n.choose t : ℝ) ≤ (373 / 289 : ℝ) * ((n - 1).choose t : ℝ) := by
    have hR : (n.choose t : ℝ) * ((n : ℝ) - (t : ℝ)) = ((n - 1).choose t : ℝ) * (n : ℝ) := by
      have h1 : ((n.choose t * (n - t) : ℕ) : ℝ) = (((n - 1).choose t * n : ℕ) : ℝ) :=
        congrArg Nat.cast hch_nat
      push_cast [Nat.cast_sub (show t ≤ n by omega)] at h1; exact h1
    have hnt_R : 289 * (t : ℝ) + 84 ≤ 84 * ((n : ℝ) - (t : ℝ)) := by
      have h1 : ((289 * t + 84 : ℕ) : ℝ) ≤ ((84 * (n - t) : ℕ) : ℝ) := Nat.cast_le.mpr hnt
      push_cast [Nat.cast_sub (show t ≤ n by omega)] at h1; linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by linarith
    have h373 : 289 * (n : ℝ) ≤ 373 * ((n : ℝ) - (t : ℝ)) := by linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) ((n - 1).choose t)]
  rw [lloydSum_one (by omega) (by omega)]
  rw [TauCeti.hammingSphereVolume_def] at hgeom
  push_cast at hgeom ⊢
  rw [show (9 : ℝ) - 1 = 8 by norm_num]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) t]

private lemma qutrit_longRange_c1_le_lloyd_one {n t : ℕ} (ht : 1 ≤ t)
    (hlong : 373 * t ≤ 84 * (n - 1)) :
    (twoBallInter 9 n t 1 : ℝ) ≤ (189 / 557 : ℝ) * lloydSum 9 n t 1 := by
  have hnt : 289 * t + 84 ≤ 84 * (n - t) := by omega
  have hnt_R : 289 * (t : ℝ) + 84 ≤ 84 * ((n : ℝ) - (t : ℝ)) := by
    have h1 : ((289 * t + 84 : ℕ) : ℝ) ≤ ((84 * (n - t) : ℕ) : ℝ) := Nat.cast_le.mpr hnt
    push_cast [Nat.cast_sub (show t ≤ n by omega)] at h1; linarith
  have hVprev : (TauCeti.hammingBallVolume 9 (n - 1) (t - 1) : ℝ) ≤
      (578 / 557 : ℝ) * (TauCeti.hammingSphereVolume 9 (n - 1) (t - 1) : ℝ) := by
    have hθ_ge : ((t - 1 : ℕ) : ℝ) / (((n - 1 - (t - 1) + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1)) ≤
        21 / 578 := by
      have hden : (0 : ℝ) < ((n - 1 - (t - 1) + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) := by
        have : (0 : ℝ) < ((n - 1 - (t - 1) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      rw [div_le_div_iff₀ hden (by norm_num)]
      have hsub1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
      have hsub2 : ((n - 1 - (t - 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) + 1 := by
        have : n - 1 - (t - 1) + 1 = n - t + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub1, hsub2]; linarith
    have hgeom := hammingBallVolume_le_geom (Q := 9) (m := n - 1) (k := t - 1)
      (by omega) (by omega) hθ_ge
    linarith
  have hMprev : (TauCeti.hammingSphereVolume 9 (n - 1) (t - 1) : ℝ) ≤
      (21 / 578 : ℝ) * lloydSum 9 n t 1 := by
    have heq := hammingSphereVolume_prev_eq (Q := 9) (m := n - 1) (k := t) (by omega) ht (by omega)
    have hL1_eq : lloydSum 9 n t 1 = (TauCeti.hammingSphereVolume 9 (n - 1) t : ℝ) := by
      rw [lloydSum_one (by omega) (by omega), TauCeti.hammingSphereVolume_def]; push_cast; norm_num
    rw [hL1_eq]
    have hsub : ((n - 1 - t + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := by
      have : n - 1 - t + 1 = n - t := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [hsub] at heq
    simp only [Nat.cast_ofNat] at heq
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by linarith
    have hratio : (t : ℝ) / (((n : ℝ) - (t : ℝ)) * ((9 : ℝ) - 1)) ≤ 21 / 578 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hMnn : (0 : ℝ) ≤ (TauCeti.hammingSphereVolume 9 (n - 1) t : ℝ) := Nat.cast_nonneg _
    have hden_pos : (0 : ℝ) < ((n : ℝ) - (t : ℝ)) * ((9 : ℝ) - 1) := by linarith
    have hprev_eq : (TauCeti.hammingSphereVolume 9 (n - 1) (t - 1) : ℝ) =
        ((t : ℝ) / (((n : ℝ) - (t : ℝ)) * ((9 : ℝ) - 1))) *
          (TauCeti.hammingSphereVolume 9 (n - 1) t : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']; linarith
    rw [hprev_eq]; exact mul_le_mul_of_nonneg_right hratio hMnn
  rw [twoBallInter_one (by omega) ht]
  push_cast
  linarith

/-- Qutrit long-range endpoint at `s = 1`: for `t ≥ 1` and `373 * t ≤ 84 * (n - 1)`,
`0 < L_t^{(9, n)}(1)` and `R_{9; n, t}(1) ≤ 1 / 2`. -/
theorem qutrit_longRange_endpoint_one {n t : ℕ} (ht : 1 ≤ t)
    (hlong : 373 * t ≤ 84 * (n - 1)) :
    0 < lloydSum 9 n t 1 ∧ twoCenterRatio 9 n t 1 ≤ 1 / 2 := by
  have hL1_pos : 0 < lloydSum 9 n t 1 := by
    rw [lloydSum_one (by omega) (by omega)]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  refine ⟨hL1_pos, ?_⟩
  have hV := qutrit_longRange_V_le_lloyd_one ht hlong
  have hc1 := qutrit_longRange_c1_le_lloyd_one ht hlong
  rw [twoCenterRatio_eq]
  rw [div_le_iff₀ (sq_pos_of_pos hL1_pos)]
  have hmul := mul_le_mul hV hc1 (Nat.cast_nonneg _) (by linarith)
  have hsq_nn : 0 ≤ lloydSum 9 n t 1 ^ 2 := sq_nonneg _
  nlinarith

/-- Qutrit long-range endpoint at `s = 2`: for `t ≥ 1` and `373 * t ≤ 84 * (n - 1)`,
`0 < L_t^{(9, n)}(2)` and `R_{9; n, t}(2) ≤ 1 / 2`. -/
theorem qutrit_longRange_endpoint_two {n t : ℕ} (ht : 1 ≤ t)
    (hlong : 373 * t ≤ 84 * (n - 1)) :
    0 < lloydSum 9 n t 2 ∧ twoCenterRatio 9 n t 2 ≤ 1 / 2 := by
  have hL1_pos : 0 < lloydSum 9 n t 1 := by
    rw [lloydSum_one (by omega) (by omega)]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  have hL2_ge : (557 / 746 : ℝ) * lloydSum 9 n t 1 ≤ lloydSum 9 n t 2 := by
    -- Exact identity: `L_t(2) * (n - 1) = (n - 1 - 9/8 * t) * L_t(1)`
    have hch1 : (n - 1).choose t * t = (n - 2).choose (t - 1) * (n - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 2) (t - 1)
      rw [show (n - 2) + 1 = n - 1 by omega, show (t - 1) + 1 = t by omega] at h
      linarith
    have hch2 : (n - 1).choose t * (n - 1 - t) = (n - 2).choose t * (n - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 2) (n - 2 - t)
      have hs1 : (n - 1).choose (n - 1 - t) = (n - 1).choose t :=
        Nat.choose_symm (by omega : t ≤ n - 1)
      have hs2 : (n - 2).choose (n - 2 - t) = (n - 2).choose t :=
        Nat.choose_symm (by omega : t ≤ n - 2)
      rw [show (n - 2) + 1 = n - 1 by omega, show (n - 2 - t) + 1 = n - 1 - t by omega,
        hs1, hs2] at h
      linarith
    have hL2_exact : lloydSum 9 n t 2 * ((n - 1 : ℕ) : ℝ) =
        (((n - 1 : ℕ) : ℝ) - (9 / 8 : ℝ) * (t : ℝ)) * lloydSum 9 n t 1 := by
      rw [lloydSum_two (by omega) (by omega) ht, lloydSum_one (by omega) (by omega)]
      have hR1 : ((n - 1).choose t : ℝ) * (t : ℝ) =
          ((n - 2).choose (t - 1) : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hch1
      have hR2 : ((n - 1).choose t : ℝ) * (((n - 1 : ℕ) : ℝ) - (t : ℝ)) =
          ((n - 2).choose t : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) hch2
        push_cast [Nat.cast_sub (show t ≤ n - 1 by omega)] at h
        exact h
      have hpow : (((9 : ℕ) : ℝ) - 1) ^ t =
          (((9 : ℕ) : ℝ) - 1) * (((9 : ℕ) : ℝ) - 1) ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      rw [hpow]
      norm_num
      have h1 := congrArg (· * (8 : ℝ) ^ (t - 1)) hR1
      have h2 := congrArg (· * (8 : ℝ) ^ (t - 1)) hR2
      linarith
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlong_R : 373 * (t : ℝ) ≤ 84 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlong
    nlinarith
  have hL2_pos : 0 < lloydSum 9 n t 2 := lt_of_lt_of_le (by linarith) hL2_ge
  refine ⟨hL2_pos, ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht2
  · -- `t = 1`: `373 ≤ 84 * (n - 1)` implies `n ≥ 6`
    have hn6 : 6 ≤ n := by omega
    have hV1 : (TauCeti.hammingBallVolume 9 n 1 : ℝ) = 1 + 8 * (n : ℝ) := by
      rw [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
        TauCeti.hammingSphereVolume_def, Nat.choose_one_right]
      push_cast; ring
    have hL2_1 : lloydSum 9 n 1 2 = 8 * (n : ℝ) - 17 := by
      rw [lloydSum_two (by omega) (by omega) le_rfl]
      simp only [Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, pow_one, pow_zero]
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
    rw [twoCenterRatio_eq]
    have hnR : (6 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn6
    rw [twoBallInter_one_two, hV1, hL2_1, div_le_iff₀ (by nlinarith)]
    push_cast
    nlinarith
  · -- `t ≥ 2`: use `twoBallInter_two` and geometric-series ball-volume bounds
    have ht_ge2 : 2 ≤ t := ht2
    have hnt_R : 289 * (t : ℝ) + 84 ≤ 84 * ((n : ℝ) - (t : ℝ)) := by
      have h1 : ((289 * t + 84 : ℕ) : ℝ) ≤ ((84 * (n - t) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      push_cast [Nat.cast_sub (show t ≤ n by omega)] at h1; linarith
    have hlong_R : 373 * (t : ℝ) ≤ 84 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlong
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by linarith
    -- `M_{t-1}(n - 2) / M_t(n - 1) = t / (8 * (n - 1)) ≤ 21 / 746`
    have hM1_le : (TauCeti.hammingSphereVolume 9 (n - 2) (t - 1) : ℝ) ≤
        (21 / 746 : ℝ) * lloydSum 9 n t 1 := by
      have hch1 : (n - 1).choose t * t = (n - 2).choose (t - 1) * (n - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 2) (t - 1)
        rw [show (n - 2) + 1 = n - 1 by omega, show (t - 1) + 1 = t by omega] at h
        linarith
      have hR1 : ((n - 1).choose t : ℝ) * (t : ℝ) =
          ((n - 2).choose (t - 1) : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hch1
      rw [TauCeti.hammingSphereVolume_def, lloydSum_one (by omega) (by omega)]
      push_cast
      have hpow : ((9 : ℝ) - 1) ^ t = 8 * (8 : ℝ) ^ (t - 1) := by
        conv_lhs => rw [show (9 : ℝ) - 1 = 8 by norm_num, show t = (t - 1) + 1 by omega, pow_succ']
      rw [hpow]
      have h1 := congrArg (· * (8 : ℝ) ^ (t - 1)) hR1
      have hpow_nn : (0 : ℝ) ≤ (8 : ℝ) ^ (t - 1) := by positivity
      have hch_nn : (0 : ℝ) ≤ ((n - 1).choose t : ℝ) := Nat.cast_nonneg _
      have hmul_le : ((n - 1).choose t : ℝ) * (8 : ℝ) ^ (t - 1) * (373 * (t : ℝ)) ≤
          ((n - 1).choose t : ℝ) * (8 : ℝ) ^ (t - 1) * (84 * ((n - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlong_R (mul_nonneg hch_nn hpow_nn)
      have hgoal_mul : ((n - 2).choose (t - 1) : ℝ) * (8 : ℝ) ^ (t - 1) * ((n - 1 : ℕ) : ℝ) ≤
          (21 / 746 : ℝ) * (((n - 1).choose t : ℝ) * (8 * (8 : ℝ) ^ (t - 1))) *
            ((n - 1 : ℕ) : ℝ) := by linarith
      exact le_of_mul_le_mul_right hgoal_mul hnm1_pos
    -- `M_{t-2}(n - 2) / M_{t-1}(n - 2) = (t - 1) / (8 * (n - t)) ≤ 21 / 578`
    have hM2_le : (TauCeti.hammingSphereVolume 9 (n - 2) (t - 2) : ℝ) ≤
        (21 / 578 : ℝ) * (TauCeti.hammingSphereVolume 9 (n - 2) (t - 1) : ℝ) := by
      have heq := hammingSphereVolume_prev_eq (Q := 9) (m := n - 2) (k := t - 1)
        (by omega) (by omega) (by omega)
      rw [show t - 1 - 1 = t - 2 by omega] at heq
      have hsub : ((n - 2 - (t - 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := by
        have : n - 2 - (t - 1) + 1 = n - t := by omega
        rw [this, Nat.cast_sub (by omega)]
      rw [hsub] at heq
      simp only [Nat.cast_ofNat] at heq
      have hden_pos : (0 : ℝ) < ((n : ℝ) - (t : ℝ)) * ((9 : ℝ) - 1) := by linarith
      have hprev_eq : (TauCeti.hammingSphereVolume 9 (n - 2) (t - 2) : ℝ) =
          (((t - 1 : ℕ) : ℝ) / (((n : ℝ) - (t : ℝ)) * ((9 : ℝ) - 1))) *
            (TauCeti.hammingSphereVolume 9 (n - 2) (t - 1) : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']; linarith
      rw [hprev_eq]
      have hrat : ((t - 1 : ℕ) : ℝ) / (((n : ℝ) - (t : ℝ)) * ((9 : ℝ) - 1)) ≤ 21 / 578 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num), Nat.cast_sub ht]
        push_cast; linarith
      exact mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg _)
    -- Geometric-series volume bounds for `V_{t-1}(n - 2)` and `V_{t-2}(n - 2)`
    have hV1 : (TauCeti.hammingBallVolume 9 (n - 2) (t - 1) : ℝ) ≤
        (578 / 557 : ℝ) * (TauCeti.hammingSphereVolume 9 (n - 2) (t - 1) : ℝ) := by
      have hθ : ((t - 1 : ℕ) : ℝ) / (((n - 2 - (t - 1) + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1)) ≤
          21 / 578 := by
        have hsub : ((n - 2 - (t - 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := by
          have : n - 2 - (t - 1) + 1 = n - t := by omega
          rw [this, Nat.cast_sub (by omega)]
        rw [hsub, div_le_div_iff₀ (by linarith) (by norm_num), Nat.cast_sub ht]
        push_cast; linarith
      have hg := hammingBallVolume_le_geom (Q := 9) (m := n - 2) (k := t - 1)
        (by omega) (by omega) hθ
      linarith
    have hV2 : (TauCeti.hammingBallVolume 9 (n - 2) (t - 2) : ℝ) ≤
        (578 / 557 : ℝ) * (TauCeti.hammingSphereVolume 9 (n - 2) (t - 2) : ℝ) := by
      have hθ : ((t - 2 : ℕ) : ℝ) / (((n - 2 - (t - 2) + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1)) ≤
          21 / 578 := by
        have hsub : ((n - 2 - (t - 2) + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) + 1 := by
          have : n - 2 - (t - 2) + 1 = n - t + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsub, div_le_div_iff₀ (by linarith) (by norm_num), Nat.cast_sub ht_ge2]
        push_cast; linarith
      have hg := hammingBallVolume_le_geom (Q := 9) (m := n - 2) (k := t - 2)
        (by omega) (by omega) hθ
      linarith
    have hc2 : (twoBallInter 9 n t 2 : ℝ) ≤
        (59115 / (557 * 746) : ℝ) * lloydSum 9 n t 1 := by
      rw [twoBallInter_two (by omega) ht_ge2]
      push_cast
      linarith
    have hV := qutrit_longRange_V_le_lloyd_one ht hlong
    rw [twoCenterRatio_eq]
    rw [div_le_iff₀ (sq_pos_of_pos hL2_pos)]
    have hmul := mul_le_mul hV hc2 (Nat.cast_nonneg _) (by linarith)
    have hL2_sq : ((557 / 746 : ℝ) * lloydSum 9 n t 1) ^ 2 ≤ lloydSum 9 n t 2 ^ 2 :=
      pow_le_pow_left₀ (by linarith) hL2_ge 2
    have hsq_nn : 0 ≤ lloydSum 9 n t 1 ^ 2 := sq_nonneg _
    nlinarith

end QutritLongRangeEndpoints

/-! ### 4. Qutrit Long-Range Separation Step (`2 ≤ s < 2 * t`) -/

section QutritLongRangeStep

private lemma qutrit_longRange_riccati_barrier {n t s : ℕ} (ht : 1 ≤ t)
    (hlong : 373 * t ≤ 84 * (n - 1)) (hs2 : 2 ≤ s) (hst : s < 2 * t) :
    let v : ℝ := (16 * (t : ℝ) - 7 * (s : ℝ)) / (22 * (t : ℝ) - 8 * (s : ℝ))
    let u : ℝ := (1 - v) / (1 + 8 * v)
    0 < v ∧ v < 1 ∧ 0 < u ∧ u < 1 ∧
      riccatiA 9 (n - 2) t * u ^ 2 - riccatiB 9 (n - 2) (s - 1) t * u + (t : ℝ) ≤ 0 := by
  intro v u
  have hs_le : (s : ℝ) + 1 ≤ 2 * (t : ℝ) := by exact_mod_cast hst
  have hNpos : 0 < 16 * (t : ℝ) - 7 * (s : ℝ) := by linarith
  have hDpos : 0 < 22 * (t : ℝ) - 8 * (s : ℝ) := by linarith
  have hv_pos : 0 < v := div_pos hNpos hDpos
  have hv_lt1 : v < 1 := (div_lt_one hDpos).mpr (by linarith)
  have hden_pos : 0 < 1 + 8 * v := by linarith
  have hu_pos : 0 < u := div_pos (by linarith) hden_pos
  have hu_lt1 : u < 1 := by dsimp [u]; rw [div_lt_one hden_pos]; linarith
  refine ⟨hv_pos, hv_lt1, hu_pos, hu_lt1, ?_⟩
  set e : ℝ := 84 * ((n - 1 : ℕ) : ℝ) - 373 * (t : ℝ)
  set a : ℝ := (s : ℝ) - 2
  set b : ℝ := 2 * (t : ℝ) - 1 - (s : ℝ)
  have he : 0 ≤ e := by
    dsimp [e]
    have hlong_R : 373 * (t : ℝ) ≤ 84 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlong
    linarith
  have ha : 0 ≤ a := by dsimp [a]; exact sub_nonneg.mpr (Nat.cast_le.mpr hs2)
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDu_pos : 0 < 150 * (t : ℝ) - 64 * (s : ℝ) := by linarith
  have hU_eq : u = (6 * (t : ℝ) - (s : ℝ)) / (150 * (t : ℝ) - 64 * (s : ℝ)) := by
    have hv_mul : v * (22 * (t : ℝ) - 8 * (s : ℝ)) = 16 * (t : ℝ) - 7 * (s : ℝ) :=
      div_mul_cancel₀ _ hDpos.ne'
    have h1 : 1 - v = (6 * (t : ℝ) - (s : ℝ)) / (22 * (t : ℝ) - 8 * (s : ℝ)) := by
      rw [eq_div_iff hDpos.ne', sub_mul, one_mul, hv_mul]; ring
    have h2 : 1 + 8 * v = (150 * (t : ℝ) - 64 * (s : ℝ)) / (22 * (t : ℝ) - 8 * (s : ℝ)) := by
      rw [eq_div_iff hDpos.ne', add_mul, one_mul, mul_assoc, hv_mul]; ring
    dsimp [u]; rw [h1, h2, div_div_div_cancel_right₀ hDpos.ne']
  have hcast1 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hcast2 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast3 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [riccatiA_eq, riccatiB_eq]
  simp only [Nat.cast_ofNat]
  rw [hU_eq, hcast1, hcast2]
  have hnum_neg :
      8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) * (6 * (t : ℝ) - (s : ℝ)) ^ 2 -
        (8 * ((n : ℝ) - 2) - 9 * ((s : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) *
          (6 * (t : ℝ) - (s : ℝ)) * (150 * (t : ℝ) - 64 * (s : ℝ)) +
        (t : ℝ) ^ 2 * (150 * (t : ℝ) - 64 * (s : ℝ)) ^ 2 ≤ 0 := by
    have hcert : -84 * (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
          (6 * (t : ℝ) - (s : ℝ)) ^ 2 -
        (8 * ((n : ℝ) - 2) - 9 * ((s : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) *
          (6 * (t : ℝ) - (s : ℝ)) * (150 * (t : ℝ) - 64 * (s : ℝ)) +
        (t : ℝ) ^ 2 * (150 * (t : ℝ) - 64 * (s : ℝ)) ^ 2) =
        925218 + 1373866 * b + 673998 * b ^ 2 + 140526 * b ^ 3 + 11448 * b ^ 4 + 728089 * a +
        761491 * a * b + 178383 * a * b ^ 2 + 5877 * a * b ^ 3 + 193693 * a ^ 2 +
        128368 * a ^ 2 * b + 1611 * a ^ 2 * b ^ 2 + 17935 * a ^ 3 + 7191 * a ^ 3 * b +
        9 * a ^ 4 + 7952 * e + 12144 * e * b + 5760 * e * b ^ 2 + 864 * e * b ^ 3 +
        5660 * e * a + 6216 * e * a * b + 1548 * e * a * b ^ 2 + 1220 * e * a ^ 2 +
        756 * e * a ^ 2 * b + 72 * e * a ^ 3 := by
      have hseq : (s : ℝ) = a + 2 := by dsimp [a]; ring
      have hteq : (t : ℝ) = (a + b + 3) / 2 := by dsimp [a, b]; ring
      have hneq : (n : ℝ) = 1 + (373 * ((a + b + 3) / 2) + e) / 84 := by
        dsimp [e]; rw [hcast3, ← hteq]; ring
      rw [hneq, hseq, hteq]; ring
    have hnn : 0 ≤ -84 * (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
          (6 * (t : ℝ) - (s : ℝ)) ^ 2 -
        (8 * ((n : ℝ) - 2) - 9 * ((s : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) *
          (6 * (t : ℝ) - (s : ℝ)) * (150 * (t : ℝ) - 64 * (s : ℝ)) +
        (t : ℝ) ^ 2 * (150 * (t : ℝ) - 64 * (s : ℝ)) ^ 2) := by
      rw [hcert]; positivity
    linarith
  have hdiv_eq :
      ((9 : ℝ) - 1) * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) / (t : ℝ) *
          ((6 * (t : ℝ) - (s : ℝ)) / (150 * (t : ℝ) - 64 * (s : ℝ))) ^ 2 -
        (((9 : ℝ) - 1) * ((n : ℝ) - 2) - 9 * ((s : ℝ) - 1) - ((9 : ℝ) - 2) * ((t : ℝ) - 1)) *
          ((6 * (t : ℝ) - (s : ℝ)) / (150 * (t : ℝ) - 64 * (s : ℝ))) + (t : ℝ) =
      (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) * (6 * (t : ℝ) - (s : ℝ)) ^ 2 -
        (8 * ((n : ℝ) - 2) - 9 * ((s : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) *
          (6 * (t : ℝ) - (s : ℝ)) * (150 * (t : ℝ) - 64 * (s : ℝ)) +
        (t : ℝ) ^ 2 * (150 * (t : ℝ) - 64 * (s : ℝ)) ^ 2) /
        ((t : ℝ) * (150 * (t : ℝ) - 64 * (s : ℝ)) ^ 2) := by
    have hgen : ∀ x y z d1 d2 : ℝ, d1 ≠ 0 → d2 ≠ 0 →
        x / d1 * (y / d2) ^ 2 - z * (y / d2) + d1 =
        (x * y ^ 2 - z * d1 * y * d2 + d1 ^ 2 * d2 ^ 2) / (d1 * d2 ^ 2) := fun x y z d1 d2 h1 h2 ↦
      by field_simp [h1, h2]
    simpa only [show (9 : ℝ) - 1 = 8 by norm_num, show (9 : ℝ) - 2 = 7 by norm_num] using
      hgen (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1)) (6 * (t : ℝ) - (s : ℝ))
        (8 * ((n : ℝ) - 2) - 9 * ((s : ℝ) - 1) - 7 * ((t : ℝ) - 1)) (t : ℝ)
        (150 * (t : ℝ) - 64 * (s : ℝ)) htpos.ne' hDu_pos.ne'
  rw [hdiv_eq]
  exact div_nonpos_of_nonpos_of_nonneg hnum_neg (by positivity)

private lemma qutrit_longRange_optA_main_core {a b v θ9 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hDv_p : 0 < 3 * a + 11 * b) (hDth_p : 0 < 2 * (205 * a + 289 * b))
    (h1mv2_eq : 1 - v ^ 2 = ((3 * a + 11 * b) ^ 2 - (a + 8 * b) ^ 2) / (3 * a + 11 * b) ^ 2)
    (hθ9_eq : θ9 = 21 * b / (2 * (205 * a + 289 * b))) :
    (1 - v ^ 2) * ((1 + θ9 + (12 / 5 : ℝ) * Real.sqrt θ9) * (1 + 8 * θ9)) ≤
      (1 - θ9) ^ 2 := by
  set Dv : ℝ := 3 * a + 11 * b
  set Nv : ℝ := a + 8 * b
  set Nth : ℝ := 21 * b
  set Dth : ℝ := 2 * (205 * a + 289 * b)
  set D0 : ℝ := (Dth - Nth) ^ 2 * Dv ^ 2 - (Dv ^ 2 - Nv ^ 2) * (Dth + Nth) * (Dth + 8 * Nth)
  have hD0_nn : 0 ≤ D0 := by
    have hcert : D0 = 12069451 * b ^ 4 + 21966624 * a * b ^ 3 + 12548149 * a ^ 2 * b ^ 2 +
        2388660 * a ^ 3 * b + 168100 * a ^ 4 := by dsimp [D0, Dth, Nth, Dv, Nv]; ring
    rw [hcert]; positivity
  have hsq : (12 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth)) ^ 2 * (Nth * Dth) ≤ (5 * D0) ^ 2 := by
    have hcert : (5 * D0) ^ 2 - (12 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth)) ^ 2 * (Nth * Dth) =
        481428019424977 * b ^ 8 + 1996120079542080 * a * b ^ 7 +
        2870659353212126 * a ^ 2 * b ^ 6 + 1767967363134840 * a ^ 3 * b ^ 5 +
        413509351709097 * a ^ 4 * b ^ 4 + 17782889323080 * a ^ 5 * b ^ 3 +
        14031782723000 * a ^ 6 * b ^ 2 + 6737992644000 * a ^ 7 * b +
        706440250000 * a ^ 8 := by dsimp [D0, Dth, Nth, Dv, Nv]; ring
    have hnn : 0 ≤ (5 * D0) ^ 2 - (12 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth)) ^ 2 * (Nth * Dth) := by
      rw [hcert]; positivity
    linarith only [hnn]
  have hNth_nn : 0 ≤ Nth := by dsimp [Nth]; positivity
  have hrad : 12 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth) ≤ 5 * D0 := by
    have hsq' : (12 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth)) ^ 2 ≤
        (5 * D0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hNth_nn hDth_p.le)]; exact hsq
    nlinarith only [hD0_nn, hsq',
      sq_nonneg (5 * D0 - 12 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth))]
  have hsqrt_eq : Real.sqrt θ9 = Real.sqrt (Nth * Dth) / Dth := by
    rw [eq_div_iff hDth_p.ne', hθ9_eq, Real.sqrt_div hNth_nn, Real.sqrt_mul hNth_nn,
      div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hDth_p).ne', mul_assoc,
      Real.mul_self_sqrt hDth_p.le]
  have hdiff : (1 - v ^ 2) * ((1 + θ9 + (12 / 5 : ℝ) * Real.sqrt θ9) * (1 + 8 * θ9)) -
      (1 - θ9) ^ 2 =
      (12 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth) - 5 * D0) /
        (5 * Dv ^ 2 * Dth ^ 2) := by
    rw [h1mv2_eq, hsqrt_eq, hθ9_eq]
    have hgen : ∀ om d n1 d1 r : ℝ, d ≠ 0 → d1 ≠ 0 →
        (om / d ^ 2) * ((1 + n1 / d1 + (12 / 5 : ℝ) * (r / d1)) * (1 + 8 * (n1 / d1))) -
          (1 - n1 / d1) ^ 2 =
        (12 * om * (d1 + 8 * n1) * r -
          5 * ((d1 - n1) ^ 2 * d ^ 2 - om * (d1 + n1) * (d1 + 8 * n1))) /
          (5 * d ^ 2 * d1 ^ 2) := fun om d n1 d1 r hd hd1 ↦ by field_simp [hd, hd1]; ring
    exact hgen (Dv ^ 2 - Nv ^ 2) Dv Nth Dth (Real.sqrt (Nth * Dth)) hDv_p.ne' hDth_p.ne'
  have hden_p : 0 < 5 * Dv ^ 2 * Dth ^ 2 := by positivity
  have hnum_le : 12 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth) - 5 * D0 ≤ 0 :=
    by linarith only [hrad]
  have hnp := div_nonpos_of_nonpos_of_nonneg hnum_le hden_p.le
  linarith only [hdiff, hnp]

private lemma qutrit_longRange_optA_odd_core {a b v θodd : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1mv2_eq : 1 - v ^ 2 = ((3 * (a + 3) + 11 * (b + 1)) ^ 2 -
      ((a + 3) + 8 * (b + 1)) ^ 2) / (3 * (a + 3) + 11 * (b + 1)) ^ 2)
    (hθodd_eq : θodd = 21 * b / (2 * (205 * (a + 3) + 289 * (b + 1)))) :
    (1 - v ^ 2) * ((1 + θodd + 4 / (7 * ((a + 3) + 1)) + (5 / 4 : ℝ) * Real.sqrt θodd) *
      (1 + 8 * θodd)) ≤ (1 - θodd) ^ 2 := by
  set s3 : ℝ := a + 3
  set b3h : ℝ := b + 1
  set Nv : ℝ := s3 + 8 * b3h
  set Dv : ℝ := 3 * s3 + 11 * b3h
  set Nth : ℝ := 21 * b
  set Dth : ℝ := 2 * (205 * s3 + 289 * b3h)
  set S1 : ℝ := 7 * (s3 + 1)
  have hDv_p : 0 < Dv := by dsimp [Dv, s3, b3h]; positivity
  have hDth_p : 0 < Dth := by dsimp [Dth, s3, b3h]; positivity
  have hS1_p : 0 < S1 := by dsimp [S1, s3]; positivity
  have hNth_nn : 0 ≤ Nth := by dsimp [Nth]; positivity
  set D0 : ℝ := S1 * (Dth - Nth) ^ 2 * Dv ^ 2 -
    (Dv ^ 2 - Nv ^ 2) * (S1 * (Dth + Nth) + 4 * Dth) * (Dth + 8 * Nth)
  have hD0_nn : 0 ≤ D0 := by
    have hcert : D0 = 7426859008 + 13546714816 * b + 8925708408 * b ^ 2 +
        2460726304 * b ^ 3 + 239633764 * b ^ 4 + 6869329664 * a + 10826728936 * a * b +
        5952318234 * a * b ^ 2 + 1270521704 * a * b ^ 3 + 84486157 * a * b ^ 4 +
        2460074560 * a ^ 2 + 3131656598 * a ^ 2 * b + 1275992896 * a ^ 2 * b ^ 2 +
        153766368 * a ^ 2 * b ^ 3 + 425301148 * a ^ 3 + 385114916 * a ^ 3 * b +
        87837043 * a ^ 3 * b ^ 2 + 35592920 * a ^ 4 + 16720620 * a ^ 4 * b +
        1176700 * a ^ 5 := by dsimp [D0, S1, Dth, Nth, Dv, Nv, s3, b3h]; ring
    rw [hcert]; positivity
  have hsq : (5 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth)) ^ 2 * (Nth * Dth) ≤
      (4 * D0) ^ 2 := by
    set g1 : ℝ := 110316469449421488128 + 378768664920553971712 * b +
      560293504137767379968 * b ^ 2 + 464334670501257485440 * b ^ 3 +
      234574633896757981232 * b ^ 4 + 73539395045073562624 * b ^ 5 +
      13882719476191477280 * b ^ 6 + 1431784072270858624 * b ^ 7 +
      61078613932374992 * b ^ 8 + 204070171576000053248 * a +
      649296381974217704448 * a * b + 886782609922216810240 * a * b ^ 2
    set g2 : ℝ := 675272412904435361680 * a * b ^ 3 + 311518958996030848728 * a * b ^ 4 +
      88531250818967099936 * a * b ^ 5 + 15047975166461598992 * a * b ^ 6 +
      1394395973832797136 * a * b ^ 7 + 54097909348599592 * a * b ^ 8 +
      167457887690571251712 * a ^ 2 + 486740502819215038592 * a ^ 2 * b +
      603343419946670858960 * a ^ 2 * b ^ 2 + 413005869305430549936 * a ^ 2 * b ^ 3 +
      168757001104834285507 * a ^ 2 * b ^ 4 + 41493878985201879952 * a ^ 2 * b ^ 5
    set g3 : ℝ := 5873437551923756898 * a ^ 2 * b ^ 6 + 423035327898636320 * a ^ 2 * b ^ 7 +
      10915192213929773 * a ^ 2 * b ^ 8 + 80230859251185156096 * a ^ 3 +
      209179590808168076912 * a ^ 3 * b + 230104643940610956184 * a ^ 3 * b ^ 2 +
      137479969840202058677 * a ^ 3 * b ^ 3 + 47680110518842440116 * a ^ 3 * b ^ 4 +
      9464548629343075762 * a ^ 3 * b ^ 5 + 979998053551874084 * a ^ 3 * b ^ 6 +
      39990850682175729 * a ^ 3 * b ^ 7 + 24847443243969097728 * a ^ 4
    set g4 : ℝ := 56727835466486470848 * a ^ 4 * b + 53702270732282713633 * a ^ 4 * b ^ 2 +
      26842934899889718748 * a ^ 4 * b ^ 3 + 7398991514623459326 * a ^ 4 * b ^ 4 +
      1050535415968958668 * a ^ 4 * b ^ 5 + 59144757354246277 * a ^ 4 * b ^ 6 +
      5198044882850749440 * a ^ 5 + 10057068999232657231 * a ^ 5 * b +
      7836830073855626124 * a ^ 5 * b ^ 2 + 3065778796575511146 * a ^ 5 * b ^ 3 +
      596621164783074844 * a ^ 5 * b ^ 4 + 45367977245405031 * a ^ 5 * b ^ 5
    set g5 : ℝ := 744339641875211808 * a ^ 6 + 1164756314305725412 * a ^ 6 * b +
      696771533486026088 * a ^ 6 * b ^ 2 + 188976266246154772 * a ^ 6 * b ^ 3 +
      19468836743579538 * a ^ 6 * b ^ 4 + 72129917885696640 * a ^ 7 +
      84964067321843820 * a ^ 7 * b + 34437844602321720 * a ^ 7 * b ^ 2 +
      4827457038720540 * a ^ 7 * b ^ 3 + 4535519351659200 * a ^ 8 +
      3544580366650400 * a ^ 8 * b + 723678779261200 * a ^ 8 * b ^ 2 +
      167528755856000 * a ^ 9 + 64516672416000 * a ^ 9 * b + 2769245780000 * a ^ 10
    have hg1 : 0 ≤ g1 := by dsimp [g1]; positivity
    have hg2 : 0 ≤ g2 := by dsimp [g2]; positivity
    have hg3 : 0 ≤ g3 := by dsimp [g3]; positivity
    have hg4 : 0 ≤ g4 := by dsimp [g4]; positivity
    have hg5 : 0 ≤ g5 := by dsimp [g5]; positivity
    have hcert : (4 * D0) ^ 2 - (5 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth)) ^ 2 *
        (Nth * Dth) = 8 * (g1 + g2 + g3 + g4 + g5) := by
      dsimp only [D0, S1, Dth, Nth, Dv, Nv, s3, b3h, g1, g2, g3, g4, g5]; ring
    linarith only [hcert, hg1, hg2, hg3, hg4, hg5]
  have hrad : 5 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth) ≤
      4 * D0 := by
    have hsq' : (5 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth)) ^ 2 ≤
        (4 * D0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hNth_nn hDth_p.le)]; exact hsq
    nlinarith only [hD0_nn, hsq',
      sq_nonneg (4 * D0 - 5 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth))]
  have hsqrt_eq : Real.sqrt θodd = Real.sqrt (Nth * Dth) / Dth := by
    rw [eq_div_iff hDth_p.ne', hθodd_eq, Real.sqrt_div hNth_nn, Real.sqrt_mul hNth_nn,
      div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hDth_p).ne', mul_assoc,
      Real.mul_self_sqrt hDth_p.le]
  have hdiff : (1 - v ^ 2) * ((1 + θodd + 4 / S1 + (5 / 4 : ℝ) * Real.sqrt θodd) *
        (1 + 8 * θodd)) - (1 - θodd) ^ 2 =
      (5 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth) - 4 * D0) /
        (4 * S1 * Dv ^ 2 * Dth ^ 2) := by
    rw [h1mv2_eq, hsqrt_eq, hθodd_eq]
    have hgen : ∀ s1 om d n1 d1 r : ℝ, s1 ≠ 0 → d ≠ 0 → d1 ≠ 0 →
        (om / d ^ 2) * ((1 + n1 / d1 + 4 / s1 + (5 / 4 : ℝ) * (r / d1)) * (1 + 8 * (n1 / d1))) -
          (1 - n1 / d1) ^ 2 =
        (5 * s1 * om * (d1 + 8 * n1) * r -
          4 * (s1 * (d1 - n1) ^ 2 * d ^ 2 - om * (s1 * (d1 + n1) + 4 * d1) * (d1 + 8 * n1))) /
          (4 * s1 * d ^ 2 * d1 ^ 2) := fun s1 om d n1 d1 r hs1 hd hd1 ↦ by
      field_simp [hs1, hd, hd1]; ring
    exact hgen S1 (Dv ^ 2 - Nv ^ 2) Dv Nth Dth (Real.sqrt (Nth * Dth))
      hS1_p.ne' hDv_p.ne' hDth_p.ne'
  have hden_p : 0 < 4 * S1 * Dv ^ 2 * Dth ^ 2 := by positivity
  have hnum_le : 5 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth) - 4 * D0 ≤
      0 := by linarith only [hrad]
  have hnp := div_nonpos_of_nonpos_of_nonneg hnum_le hden_p.le
  linarith only [hdiff, hnp]

private lemma qutrit_longRange_optA_le_v_sq {n t s : ℕ} (ht : 1 ≤ t)
    (hlong : 373 * t ≤ 84 * (n - 1)) (hs2 : 2 ≤ s) (hst : s < 2 * t) :
    (twoBallInter 9 n t (s + 1) : ℝ) / (twoBallInter 9 n t s : ℝ) ≤
      ((16 * (t : ℝ) - 7 * (s : ℝ)) / (22 * (t : ℝ) - 8 * (s : ℝ))) ^ 2 := by
  set kmax : ℕ := t - (s + 1) / 2
  set θmax : ℝ := (kmax : ℝ) / (((n - 1 - s - kmax + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1))
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlong_R : 373 * (t : ℝ) ≤ 84 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlong
  have hs_le : (s : ℝ) + 1 ≤ 2 * (t : ℝ) := by exact_mod_cast hst
  have hDth_pos : 0 < 2 * (205 * (s : ℝ) + 289 * (2 * (t : ℝ) - (s : ℝ))) := by linarith
  have hden_nat : 1 ≤ n - 1 - s - kmax + 1 := by dsimp [kmax]; omega
  have hden_pos : (0 : ℝ) < ((n - 1 - s - kmax + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hden_nat
  -- Denominator lower bound: `168 * (n - 1 - s - kmax + 1) ≥ 205 * s + 289 * (2 * t - s)`
  have hden_ge : 205 * (s : ℝ) + 289 * (2 * (t : ℝ) - (s : ℝ)) ≤
      168 * ((n - 1 - s - kmax + 1 : ℕ) : ℝ) := by
    have hk_le : 2 * (kmax : ℝ) ≤ 2 * (t : ℝ) - (s : ℝ) := by
      have : 2 * kmax ≤ 2 * t - s := by dsimp [kmax]; omega
      have hR : ((2 * kmax : ℕ) : ℝ) ≤ ((2 * t - s : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast [Nat.cast_sub (show s ≤ 2 * t by omega)] at hR; linarith
    have hsub : ((n - 1 - s - kmax + 1 : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) - (s : ℝ) - (kmax : ℝ) + 1 := by
      have h1 : s + kmax ≤ n - 1 := by dsimp [kmax]; omega
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hsub]; linarith
  set θ9 : ℝ := (21 * (2 * (t : ℝ) - (s : ℝ))) /
    (2 * (205 * (s : ℝ) + 289 * (2 * (t : ℝ) - (s : ℝ))))
  have hθ_le : θmax ≤ θ9 := by
    dsimp only [θmax, θ9]; simp only [Nat.cast_ofNat]
    have hden9 : (0 : ℝ) < ((n - 1 - s - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) := by linarith
    rw [div_le_div_iff₀ hden9 hDth_pos]
    have hk_le : 2 * (kmax : ℝ) ≤ 2 * (t : ℝ) - (s : ℝ) := by
      have : 2 * kmax ≤ 2 * t - s := by dsimp [kmax]; omega
      have hR : ((2 * kmax : ℕ) : ℝ) ≤ ((2 * t - s : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast [Nat.cast_sub (show s ≤ 2 * t by omega)] at hR; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) kmax]
  have hθ9_lt : θ9 < 1 := by
    dsimp [θ9]; rw [div_lt_one hDth_pos]; linarith
  have hθ_lt : θmax < 1 := hθ_le.trans_lt hθ9_lt
  have hopt := twoBallInter_ratio_optA (Q := 9) (n := n) (t := t) (s := s) (lam := 6 / 5)
    (by omega) ht (by omega) hst (by omega) (by norm_num) (by norm_num) hθ_lt
  refine hopt.2.trans ?_
  set v : ℝ := (16 * (t : ℝ) - 7 * (s : ℝ)) / (22 * (t : ℝ) - 8 * (s : ℝ))
  have hDv_pos : 0 < 22 * (t : ℝ) - 8 * (s : ℝ) := by linarith
  have hv_lt1 : v < 1 := by dsimp [v]; rw [div_lt_one hDv_pos]; linarith
  have hv_nn : 0 ≤ v := by dsimp [v]; exact div_nonneg (by linarith) hDv_pos.le
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith
  set β : ℝ := if s % 2 = 0 then (6 / 5 : ℝ) * Real.sqrt θmax
    else max ((6 / 5 : ℝ) * Real.sqrt θmax)
      (3 / (4 * (6 / 5 : ℝ)) * Real.sqrt θmax + 2 / (((s + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 2)))
  set γ : ℝ := 2 * (θmax + β) / (1 - θmax)
  set δ : ℝ := ((9 : ℕ) : ℝ) * θmax / (1 - θmax)
  have hθ_nn : 0 ≤ θmax := by dsimp [θmax]; norm_num; positivity
  have hβ_nn : 0 ≤ β := by
    dsimp [β]; split_ifs
    · positivity
    · exact le_trans (by positivity) (le_max_left _ _)
  have h1mθ_pos : 0 < 1 - θmax := by linarith
  suffices hprod : (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤ 1 by
    have hgd_pos : 0 < (1 + γ) * (1 + δ) := by
      have hγ_nn : 0 ≤ γ := div_nonneg (by linarith) h1mθ_pos.le
      have hδ_nn : 0 ≤ δ := div_nonneg (by norm_num; linarith) h1mθ_pos.le
      exact mul_pos (by linarith) (by linarith)
    have h1 : 1 - v ^ 2 ≤ 1 / ((1 + γ) * (1 + δ)) := by rw [le_div_iff₀ hgd_pos]; linarith
    change 1 - 1 / ((1 + γ) * (1 + δ)) ≤ v ^ 2
    linarith
  -- Split into main branch (`β ≤ (6/5) * √θmax`) vs odd-leaf branch (`s % 2 = 1`)
  by_cases hbranch : β ≤ (6 / 5 : ℝ) * Real.sqrt θmax
  · -- Main branch: homogeneous polynomial certificate in `a = s`, `b = 2 * t - s`
    set a : ℝ := (s : ℝ)
    set b : ℝ := 2 * (t : ℝ) - (s : ℝ)
    have ha : 0 ≤ a := Nat.cast_nonneg _
    have hb : 0 ≤ b := by dsimp [b]; linarith
    set Dv : ℝ := 3 * a + 11 * b
    set Nv : ℝ := a + 8 * b
    set Nth : ℝ := 21 * b
    set Dth : ℝ := 2 * (205 * a + 289 * b)
    have hDv_eq : 22 * (t : ℝ) - 8 * (s : ℝ) = Dv := by dsimp [Dv, a, b]; ring
    have hNv_eq : 16 * (t : ℝ) - 7 * (s : ℝ) = Nv := by dsimp [Nv, a, b]; ring
    have hDv_p : 0 < Dv := by rw [← hDv_eq]; exact hDv_pos
    have hDth_p : 0 < Dth := by dsimp [Dth, a, b]; linarith
    have hθ9_eq : θ9 = Nth / Dth := rfl
    have h1mθ9 : 0 < 1 - θ9 := by linarith
    have h1pδ : 1 + δ ≤ (1 + 8 * θ9) / (1 - θ9) := by
      have hδ_le : δ ≤ 9 * θ9 / (1 - θ9) := by
        dsimp [δ]
        exact div_le_div₀ (by linarith) (by linarith) h1mθ9 (by linarith)
      have heq : 1 + 9 * θ9 / (1 - θ9) = (1 + 8 * θ9) / (1 - θ9) := by
        field_simp [h1mθ9.ne']; ring
      linarith
    have h1pγ : 1 + γ ≤ (1 + θ9 + (12 / 5 : ℝ) * Real.sqrt θ9) / (1 - θ9) := by
      have hsqrt : Real.sqrt θmax ≤ Real.sqrt θ9 := Real.sqrt_le_sqrt hθ_le
      have hγ_le : γ ≤ 2 * (θ9 + (6 / 5 : ℝ) * Real.sqrt θ9) / (1 - θ9) :=
        div_le_div₀ (by positivity) (by linarith) h1mθ9 (by linarith)
      have heq : 1 + 2 * (θ9 + (6 / 5 : ℝ) * Real.sqrt θ9) / (1 - θ9) =
          (1 + θ9 + (12 / 5 : ℝ) * Real.sqrt θ9) / (1 - θ9) := by
        field_simp [h1mθ9.ne']; ring
      linarith
    have h1mv2_eq : 1 - v ^ 2 = (Dv ^ 2 - Nv ^ 2) / Dv ^ 2 := by
      have hv_e : v = Nv / Dv := by dsimp [v]; rw [hNv_eq, hDv_eq]
      rw [hv_e, div_pow, eq_div_iff (sq_pos_of_pos hDv_p).ne', sub_mul, one_mul,
        div_mul_cancel₀ _ (sq_pos_of_pos hDv_p).ne']
    have hcore := qutrit_longRange_optA_main_core ha hb hDv_p hDth_p h1mv2_eq hθ9_eq
    have h1mθ9_sq : 0 < (1 - θ9) ^ 2 := sq_pos_of_pos h1mθ9
    have hδ_nn : 0 ≤ 1 + δ := by
      have h9 : 0 ≤ ((9 : ℕ) : ℝ) * θmax := by positivity
      have hd : 0 ≤ δ := div_nonneg h9 h1mθ_pos.le
      linarith only [hd]
    have hmul := mul_le_mul h1pγ h1pδ hδ_nn (by positivity)
    calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
        ≤ (1 - v ^ 2) * (((1 + θ9 + (12 / 5 : ℝ) * Real.sqrt θ9) / (1 - θ9)) *
            ((1 + 8 * θ9) / (1 - θ9))) := mul_le_mul_of_nonneg_left hmul h1mv2.le
      _ = (1 - v ^ 2) * ((1 + θ9 + (12 / 5 : ℝ) * Real.sqrt θ9) * (1 + 8 * θ9)) /
            (1 - θ9) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      _ ≤ (1 - θ9) ^ 2 / (1 - θ9) ^ 2 := div_le_div_of_nonneg_right hcore h1mθ9_sq.le
      _ = 1 := div_self h1mθ9_sq.ne'
  · -- Odd-leaf branch: `s` is odd (`3 ≤ s ≤ 2 * t - 1`), so `2 * kmax = 2 * t - 1 - s = b`
    have hsodd : s % 2 = 1 := by
      by_contra hne
      have hev : s % 2 = 0 := by omega
      apply hbranch; simp [β, hev]
    have hs3 : 3 ≤ s := by omega
    set a : ℝ := (s : ℝ) - 3
    set b : ℝ := 2 * (t : ℝ) - 1 - (s : ℝ)
    have ha : 0 ≤ a := by dsimp [a]; exact sub_nonneg.mpr (Nat.cast_le.mpr hs3)
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hk_exact : 2 * (kmax : ℝ) = b := by
      have : 2 * kmax = 2 * t - 1 - s := by dsimp [kmax]; omega
      have hR : ((2 * kmax : ℕ) : ℝ) = ((2 * t - 1 - s : ℕ) : ℝ) := congrArg Nat.cast this
      push_cast [Nat.cast_sub (show s ≤ 2 * t - 1 by omega),
        Nat.cast_sub (show 1 ≤ 2 * t by omega)] at hR
      dsimp [b]; linarith
    set s3 : ℝ := a + 3
    set b3h : ℝ := b + 1
    set Nv : ℝ := s3 + 8 * b3h
    set Dv : ℝ := 3 * s3 + 11 * b3h
    set Nth : ℝ := 21 * b
    set Dth : ℝ := 2 * (205 * s3 + 289 * b3h)
    set S1 : ℝ := 7 * (s3 + 1)
    set θodd : ℝ := Nth / Dth
    have hs3_eq : (s : ℝ) = s3 := by dsimp [s3, a]; ring
    have hb3h_eq : 2 * (t : ℝ) - (s : ℝ) = b3h := by dsimp [b3h, b]; ring
    have hDv_eq : 22 * (t : ℝ) - 8 * (s : ℝ) = Dv := by dsimp [Dv, s3, b3h, a, b]; ring
    have hNv_eq : 16 * (t : ℝ) - 7 * (s : ℝ) = Nv := by dsimp [Nv, s3, b3h, a, b]; ring
    have hDv_p : 0 < Dv := by rw [← hDv_eq]; exact hDv_pos
    have hDth_p : 0 < Dth := by dsimp [Dth, s3, b3h]; positivity
    have hS1_p : 0 < S1 := by dsimp [S1, s3]; positivity
    have hθ_le_odd : θmax ≤ θodd := by
      dsimp only [θmax, θodd, Nth]; simp only [Nat.cast_ofNat]
      have hden9 : (0 : ℝ) < ((n - 1 - s - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) := by linarith
      rw [div_le_div_iff₀ hden9 hDth_p]
      dsimp only [Dth]
      rw [← hs3_eq, ← hb3h_eq]
      nlinarith [hden_ge, hk_exact]
    have hθodd_lt : θodd < 1 := by
      dsimp [θodd, Nth, Dth, s3, b3h]; rw [div_lt_one hDth_p]; nlinarith
    have h1mθodd : 0 < 1 - θodd := by linarith
    have hβ_eq : β ≤ (5 / 8 : ℝ) * Real.sqrt θodd + 2 / S1 := by
      have hβ1 : β = (3 / (4 * (6 / 5 : ℝ)) * Real.sqrt θmax +
          2 / (((s + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 2))) := by
        dsimp [β] at hbranch ⊢
        simp only [show s % 2 ≠ 0 by omega, ↓reduceIte] at hbranch ⊢
        exact max_eq_right (le_of_not_ge (fun h ↦ hbranch (max_le le_rfl h)))
      rw [hβ1]
      have hsqrt : Real.sqrt θmax ≤ Real.sqrt θodd := Real.sqrt_le_sqrt hθ_le_odd
      have hS1_eq : ((s + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 2) = S1 := by
        dsimp [S1, s3, a]; push_cast; ring
      rw [hS1_eq]; linarith
    have h1pδ : 1 + δ ≤ (1 + 8 * θodd) / (1 - θodd) := by
      have hδ_le : δ ≤ 9 * θodd / (1 - θodd) := by
        dsimp [δ]
        exact div_le_div₀ (by linarith) (by linarith) h1mθodd (by linarith)
      have heq : 1 + 9 * θodd / (1 - θodd) = (1 + 8 * θodd) / (1 - θodd) := by
        field_simp [h1mθodd.ne']; ring
      linarith
    have h1pγ : 1 + γ ≤ (1 + θodd + 4 / S1 + (5 / 4 : ℝ) * Real.sqrt θodd) / (1 - θodd) := by
      have hγ_le : γ ≤ 2 * (θodd + (5 / 8 : ℝ) * Real.sqrt θodd + 2 / S1) / (1 - θodd) :=
        div_le_div₀ (by positivity) (by linarith) h1mθodd (by linarith)
      have heq : 1 + 2 * (θodd + (5 / 8 : ℝ) * Real.sqrt θodd + 2 / S1) / (1 - θodd) =
          (1 + θodd + 4 / S1 + (5 / 4 : ℝ) * Real.sqrt θodd) / (1 - θodd) := by
        field_simp [h1mθodd.ne', hS1_p.ne']; ring
      linarith
    have h1mv2_eq : 1 - v ^ 2 = (Dv ^ 2 - Nv ^ 2) / Dv ^ 2 := by
      have hv_e : v = Nv / Dv := by dsimp [v]; rw [hNv_eq, hDv_eq]
      rw [hv_e, div_pow, eq_div_iff (sq_pos_of_pos hDv_p).ne', sub_mul, one_mul,
        div_mul_cancel₀ _ (sq_pos_of_pos hDv_p).ne']
    have hcore := qutrit_longRange_optA_odd_core ha hb h1mv2_eq rfl
    have h1mθodd_sq : 0 < (1 - θodd) ^ 2 := sq_pos_of_pos h1mθodd
    have hδ_nn : 0 ≤ 1 + δ := by
      have h9 : 0 ≤ ((9 : ℕ) : ℝ) * θmax := by positivity
      have hd : 0 ≤ δ := div_nonneg h9 h1mθ_pos.le
      linarith only [hd]
    have hmul := mul_le_mul h1pγ h1pδ hδ_nn (by positivity)
    calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
        ≤ (1 - v ^ 2) * (((1 + θodd + 4 / S1 + (5 / 4 : ℝ) * Real.sqrt θodd) / (1 - θodd)) *
            ((1 + 8 * θodd) / (1 - θodd))) := mul_le_mul_of_nonneg_left hmul h1mv2.le
      _ = (1 - v ^ 2) * ((1 + θodd + 4 / S1 + (5 / 4 : ℝ) * Real.sqrt θodd) * (1 + 8 * θodd)) /
            (1 - θodd) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      _ ≤ (1 - θodd) ^ 2 / (1 - θodd) ^ 2 := div_le_div_of_nonneg_right hcore h1mθodd_sq.le
      _ = 1 := div_self h1mθodd_sq.ne'

/-- One-step separation comparison in the qutrit long range (`373 * t ≤ 84 * (n - 1)`,
`2 ≤ s < 2 * t`): `0 < L_t^{(9, n)}(s)`, `0 < L_t^{(9, n)}(s + 1)`, and
`R_{9; n, t}(s + 1) ≤ R_{9; n, t}(s)`. -/
theorem qutrit_longRange_step_s {n t s : ℕ} (ht : 1 ≤ t) (hlong : 373 * t ≤ 84 * (n - 1))
    (hs2 : 2 ≤ s) (hst : s < 2 * t) :
    0 < lloydSum 9 n t s ∧ 0 < lloydSum 9 n t (s + 1) ∧
      twoCenterRatio 9 n t (s + 1) ≤ twoCenterRatio 9 n t s := by
  obtain ⟨hv_pos, hv_lt1, hu_pos, hu_lt1, hquad⟩ :=
    qutrit_longRange_riccati_barrier ht hlong hs2 hst
  set v : ℝ := (16 * (t : ℝ) - 7 * (s : ℝ)) / (22 * (t : ℝ) - 8 * (s : ℝ))
  set u : ℝ := (1 - v) / (1 + 8 * v)
  have hL := lloydSum_succ_s_ratio_of_riccati (Q := 9) (n := n) (t := t) (s := s) (u := u)
    (by omega) ht (by omega) (by omega) (by omega) hu_pos hu_lt1 hquad
  have hv_eq : (1 - u) / (1 + (((9 : ℕ) : ℝ) - 1) * u) = v := by
    have hden : 0 < 1 + 8 * v := by linarith
    have h1 : 1 - u = 9 * v / (1 + 8 * v) := by dsimp [u]; field_simp [hden.ne']; ring
    have h2 : 1 + (((9 : ℕ) : ℝ) - 1) * u = 9 / (1 + 8 * v) := by
      dsimp [u]; norm_num; field_simp [hden.ne']; ring
    rw [h1, h2, div_div_div_cancel_right₀ hden.ne']; ring
  have hL_ratio : v ≤ lloydSum 9 n t (s + 1) / lloydSum 9 n t s := by
    have hLr := hL.2.2; rwa [hv_eq] at hLr
  have hc_ratio := qutrit_longRange_optA_le_v_sq ht hlong hs2 hst
  refine ⟨hL.1, hL.2.1, ?_⟩
  have hL_sq : v ^ 2 * lloydSum 9 n t s ^ 2 ≤ lloydSum 9 n t (s + 1) ^ 2 := by
    have h1 := (le_div_iff₀ hL.1).mp hL_ratio
    have h2 : (v * lloydSum 9 n t s) ^ 2 ≤ lloydSum 9 n t (s + 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hv_pos.le hL.1.le) h1 2
    linarith [mul_pow v (lloydSum 9 n t s) 2]
  have hc_pos : 0 < (twoBallInter 9 n t s : ℝ) := by
    have hθ_lt : ((t - (s + 1) / 2 : ℕ) : ℝ) /
        (((n - 1 - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1)) < 1 := by
      have hden : (0 : ℝ) < ((n - 1 - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) *
          (((9 : ℕ) : ℝ) - 1) := by
        have : (0 : ℝ) < ((n - 1 - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (by omega)
        norm_num; linarith
      rw [div_lt_one hden]
      have hnat : t - (s + 1) / 2 < (n - 1 - s - (t - (s + 1) / 2) + 1) * 8 := by omega
      have hR : ((t - (s + 1) / 2 : ℕ) : ℝ) <
          (((n - 1 - s - (t - (s + 1) / 2) + 1) * 8 : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
      rw [Nat.cast_mul, Nat.cast_ofNat] at hR
      simp only [Nat.cast_ofNat]
      linarith
    exact (twoBallInter_ratio_optA (Q := 9) (lam := 6 / 5) (by norm_num) ht (by omega) hst
      (by omega) (by norm_num) (by norm_num) hθ_lt).1
  have hc_mul : (twoBallInter 9 n t (s + 1) : ℝ) ≤ v ^ 2 * (twoBallInter 9 n t s : ℝ) :=
    (div_le_iff₀ hc_pos).mp hc_ratio
  rw [twoCenterRatio_eq, twoCenterRatio_eq]
  rw [div_le_div_iff₀ (sq_pos_of_pos hL.2.1) (sq_pos_of_pos hL.1)]
  have hVnn : (0 : ℝ) ≤ (TauCeti.hammingBallVolume 9 n t : ℝ) := Nat.cast_nonneg _
  have hc_nn : (0 : ℝ) ≤ (twoBallInter 9 n t s : ℝ) := hc_pos.le
  calc (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t (s + 1) : ℝ) *
          lloydSum 9 n t s ^ 2
      ≤ (TauCeti.hammingBallVolume 9 n t : ℝ) * (v ^ 2 * (twoBallInter 9 n t s : ℝ)) *
          lloydSum 9 n t s ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_mul hVnn) (sq_nonneg _)
    _ = (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t s : ℝ) *
          (v ^ 2 * lloydSum 9 n t s ^ 2) := by ring
    _ ≤ (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t s : ℝ) *
          lloydSum 9 n t (s + 1) ^ 2 := mul_le_mul_of_nonneg_left hL_sq (mul_nonneg hVnn hc_nn)

/-- **Qutrit long-range half-gap theorem** (`main.tex:133-136`): for every `t ≥ 1`,
`84 * (n - 1) ≥ 373 * t`, and `1 ≤ s ≤ 2 * t`, `0 < L_t^{(9, n)}(s)` and
`R_{9; n, t}(s) ≤ 1 / 2`. -/
theorem qutrit_longRange_halfGap {n t s : ℕ} (ht : 1 ≤ t) (hlong : 373 * t ≤ 84 * (n - 1))
    (hs1 : 1 ≤ s) (hs2t : s ≤ 2 * t) :
    0 < lloydSum 9 n t s ∧ twoCenterRatio 9 n t s ≤ 1 / 2 := by
  induction s with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · exact qutrit_longRange_endpoint_one ht hlong
    · rcases eq_or_ne r 1 with rfl | hr1
      · exact qutrit_longRange_endpoint_two ht hlong
      · have hr2 : 2 ≤ r := by omega
        have hih := ih (by omega) (by omega)
        have hstep := qutrit_longRange_step_s ht hlong hr2 (by omega)
        exact ⟨hstep.2.1, hstep.2.2.trans hih.2⟩

/-- **Qutrit long-range quantum Hamming bound** (`main.tex:133-136`): every exact qutrit quantum
subspace code `((n, K, d))_3` with `K ≥ 1`, `t = (d - 1) / 2 ≥ 1`, and `373 * t ≤ 84 * (n - 1)`
satisfies `K * V_t^{(9)}(n) ≤ 3^n`. -/
theorem qutrit_longRange_hamming {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 ≤ K) (hq : Fintype.card A = 3)
    (ht : 1 ≤ (d - 1) / 2) (hlong : 373 * ((d - 1) / 2) ≤ 84 * (Fintype.card ι - 1)) :
    K * TauCeti.hammingBallVolume (Fintype.card A ^ 2) (Fintype.card ι) ((d - 1) / 2) ≤
      Fintype.card A ^ Fintype.card ι := by
  refine quantumHammingBound_of_twoCenterRatio_le_one hC hK (by omega) ?_ ?_
  · intro s hs1 hs2t
    rw [hq]; norm_num
    exact (qutrit_longRange_halfGap ht hlong hs1 hs2t).1
  · intro s hs1 hs2t
    rw [hq]; norm_num
    exact (qutrit_longRange_halfGap ht hlong hs1 hs2t).2.trans (by norm_num)

end QutritLongRangeStep

end Papers.arxiv_2606_22538
