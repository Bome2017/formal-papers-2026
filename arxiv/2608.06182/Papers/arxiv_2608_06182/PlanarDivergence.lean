module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_06182.PlanarCounterexample
public import Papers.arxiv_2608_06182.Setup

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Almost-Sure Unbounded Divergence Counterexamples and I-SEG vs. S-SEG Separation on `ℝ²`

Formalizes the unbounded-domain almost-sure divergence theorems (`γ_k = γ̂_k = 1 / √(k + r)`,
`r > 0`) and `I-SEG` convergence on the `S-SEG` divergence example despite strictly increasing
second moments (`same_sample_unbounded_divergence_nonzero_mean{_shift}`,
`iseg_converges_on_sseg_divergence_example{_shift}`, and
`independent_sample_unbounded_divergence_generalized_variance{_shift}`).

## Source correspondence & errata
Anchored to `arxiv.tex` (`arXiv:2608.06182v1`), lines 1456–1484
and 1533–1789. Source discrepancies: none.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_06182

section AnalyticHelpers

private lemma sum_Ico_eq_range_sub (f : ℕ → ℝ) {K N : ℕ} (hKN : K ≤ N) :
    ∑ k ∈ Finset.Ico K N, f k = ∑ k ∈ Finset.range N, f k - ∑ k ∈ Finset.range K, f k := by
  rw [← Finset.sum_range_add_sum_Ico f hKN]; ring

private lemma summable_inv_shift_mul_log_sq {r : ℝ} (hr : 0 < r) :
    Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + r) * (Real.log (k + 2)) ^ 2)) := by
  have hsum3 : Summable (fun k : ℕ ↦ 1 / ((k + 3 : ℝ) * (Real.log (k + 3)) ^ 2)) := by
    refine summable_of_sum_range_le (c := 1 / Real.log 2) (fun _ ↦ by positivity) fun N ↦ ?_
    refine (Finset.sum_le_sum (g := fun k : ℕ ↦
        1 / Real.log ((k : ℝ) + 2) - 1 / Real.log ((k : ℝ) + 3)) fun k _ ↦ ?_).trans ?_
    · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hl2 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
      have hl3 : 0 < Real.log ((k : ℝ) + 3) := Real.log_pos (by linarith)
      have h1 := Real.one_sub_inv_le_log_of_pos
        (x := ((k : ℝ) + 3) / ((k : ℝ) + 2)) (by positivity)
      rw [inv_div, Real.log_div (by positivity) (by positivity)] at h1
      have hsub : 1 - ((k : ℝ) + 2) / ((k : ℝ) + 3) = 1 / ((k : ℝ) + 3) := by field_simp; ring
      have hle := (mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity)
        (by linarith : (k : ℝ) + 2 ≤ k + 3)) hl3.le).trans_eq (sq _).symm
      calc 1 / (((k : ℝ) + 3) * Real.log ((k : ℝ) + 3) ^ 2)
          = (1 / ((k : ℝ) + 3)) / Real.log ((k : ℝ) + 3) ^ 2 := (div_div _ _ _).symm
        _ ≤ (Real.log ((k : ℝ) + 3) - Real.log ((k : ℝ) + 2)) /
            (Real.log ((k : ℝ) + 2) * Real.log ((k : ℝ) + 3)) :=
            div_le_div₀ (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)))
              (by linarith) (mul_pos hl2 hl3) hle
        _ = 1 / Real.log ((k : ℝ) + 2) - 1 / Real.log ((k : ℝ) + 3) := by
            field_simp [hl2.ne', hl3.ne']
    · have htel := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / Real.log ((k : ℝ) + 2)) N
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_assoc,
        show (1 : ℝ) + 2 = 3 by norm_num] at htel
      exact htel ▸ sub_le_self _ (div_nonneg zero_le_one
        (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).le)
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (((summable_nat_add_iff 1).mpr hsum3).mul_left 2)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl4 : 0 < Real.log ((k : ℝ) + 4) := Real.log_pos (by linarith)
  push_cast; rw [show (k : ℝ) + 2 + 2 = k + 4 by ring, show (k : ℝ) + 1 + 3 = k + 4 by ring,
    mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (Real.log ((k : ℝ) + 4))]

private lemma summable_inv_shift_rpow {r p : ℝ} (hr : 0 < r) (hp : 1 < p) :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + r) ^ p) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (by
    simpa [one_div] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp))
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (Real.rpow_le_rpow (by positivity)
    (by push_cast; linarith) (hp.le.trans' zero_le_one))).trans_eq (one_div _)

private lemma summable_inv_sqrt_cube {r : ℝ} (hr : 0 < r) :
    Summable (fun k : ℕ ↦ (1 / Real.sqrt ((k : ℝ) + r)) ^ 3) :=
  (summable_inv_shift_rpow hr (by norm_num : (1 : ℝ) < 3 / 2)).congr fun k ↦ by
    rw [one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num

private lemma summable_inv_shift_sq {r : ℝ} (hr : 0 < r) :
    Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + r)) ^ 2) :=
  (summable_inv_shift_rpow hr (by norm_num : (1 : ℝ) < 2)).congr fun k ↦ by
    rw [one_div_pow, Real.rpow_two]

private lemma harmonic_shift_bounds {r : ℝ} (hr : 0 < r) (K : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → K ≤ N →
      Real.log (N : ℝ) - C ≤ ∑ k ∈ Finset.Ico K N, 1 / ((k : ℝ) + r) := by
  let R : ℕ := Nat.ceil r
  refine ⟨(∑ k ∈ Finset.range K, 1 / ((k : ℝ) + r)) + (harmonic R : ℝ), fun N hN1 hKN ↦ ?_⟩
  have hsplit := sum_Ico_eq_range_sub (fun k ↦ 1 / ((k : ℝ) + r)) hKN
  have hlow : ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + (R + 1 : ℕ)) ≤
      ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + r) := Finset.sum_le_sum fun k _ ↦
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith [Nat.le_ceil r])
  have hhar : ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + (R + 1 : ℕ)) =
      (harmonic (N + R) : ℝ) - (harmonic R : ℝ) := by
    have hs : ∑ k ∈ Finset.range (N + R), ((k + 1 : ℕ) : ℝ)⁻¹ = ∑ k ∈ Finset.range R,
        ((k + 1 : ℕ) : ℝ)⁻¹ + ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + (R + 1 : ℕ)) := by
      rw [add_comm N R, Finset.sum_range_add]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by push_cast; rw [one_div]; ring)
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]; linarith
  have hlog1 : Real.log (N : ℝ) ≤ Real.log ((N + R : ℕ) + 1 : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hN1) (by push_cast; linarith)
  have hlog := hlog1.trans (by simpa [Nat.cast_add] using log_add_one_le_harmonic (N + R))
  linarith

private lemma rpow_quarter_le_half {N : ℕ} (hN : 16 ≤ N) : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
  have h16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have h16_n3 : (16 : ℝ) ≤ (N : ℝ) ^ 3 := by
    calc (16 : ℝ) ≤ N := h16
      _ ≤ (N : ℝ) * N * N := by nlinarith
      _ = (N : ℝ) ^ 3 := by ring
  nlinarith [mul_le_mul_of_nonneg_right h16_n3 hN_pos.le]

private lemma tendsto_sum_block_inv_sqrt_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦
      ∑ j ∈ Finset.Ico (N - ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊) N, 1 / Real.sqrt ((j : ℝ) + r))
      atTop (𝓝 0) := by
  have hlead : Tendsto (fun N : ℕ ↦ Real.sqrt 2 * ((N : ℝ) ^ (-1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_div, mul_zero] using
      ((_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.sqrt 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlead
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 16] with N hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm_le_r := Nat.floor_le (Real.rpow_nonneg hN_pos.le (1 / 4 : ℝ))
  have hm_le_half := hm_le_r.trans (rpow_quarter_le_half hN)
  have hm_le_N : ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ N := by
    have : 2 * ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ N := by exact_mod_cast (by linarith :
      (2 : ℝ) * ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ N)
    omega
  have hrew : 1 / Real.sqrt ((N : ℝ) / 2) = Real.sqrt 2 * (N : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_div hN_pos.le, one_div_div, Real.sqrt_eq_rpow (N : ℝ), div_eq_mul_inv,
      ← Real.rpow_neg hN_pos.le, neg_div]
  calc ∑ j ∈ Finset.Ico (N - ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊) N, 1 / Real.sqrt ((j : ℝ) + r)
      ≤ ∑ _j ∈ Finset.Ico (N - ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊) N,
          Real.sqrt 2 * (N : ℝ) ^ (-1 / 2 : ℝ) := Finset.sum_le_sum fun j hj ↦ by
        rw [← hrew]
        have hj1 : (N : ℝ) - ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ j := by
          rw [← Nat.cast_sub hm_le_N]; exact_mod_cast (Finset.mem_Ico.mp hj).1
        exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by linarith))
    _ = (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) * (Real.sqrt 2 * (N : ℝ) ^ (-1 / 2 : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.sub_sub_self hm_le_N, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt 2 * (N : ℝ) ^ (-1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hm_le_r (by positivity)
    _ = Real.sqrt 2 * (N : ℝ) ^ (-1 / 4 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hN_pos]; norm_num

private lemma inv_sqrt_shift_le {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 256 ≤ k) :
    1 / Real.sqrt ((k : ℝ) + r) ≤ 1 / 16 := by
  have hkR : (256 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num; linarith))

private lemma limsup_ofReal_eq_top_of_frequently_lt {u : ℕ → ℝ}
    (hu : ∀ M : ℝ, ∃ᶠ k in atTop, M < u k) :
    Filter.limsup (fun k ↦ ENNReal.ofReal (u k)) atTop = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun a ha ↦ lt_of_lt_of_le ?_
    (le_limsup_of_frequently_le ((hu (a.toReal + 1)).mono fun _ hk ↦
      ENNReal.ofReal_le_ofReal hk.le)))
  conv_lhs => rw [← ENNReal.ofReal_toReal ha.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := a)])).mpr
    (lt_add_one _)

end AnalyticHelpers

section ComplexBlockDivergence

private lemma step_prod_Ico {z b : ℕ → ℂ} (hz : ∀ k, z (k + 1) = b k * z k) {k N : ℕ}
    (h : k ≤ N) : z N = (∏ j ∈ Finset.Ico k N, b j) * z k := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [hz n, ih, Finset.prod_Ico_succ_top hn]; ring

private lemma log_norm_telescope {z b : ℕ → ℂ} (hz_step : ∀ k, z (k + 1) = b k * z k)
    (hz_ne : ∀ k, z k ≠ 0) (hb_ne : ∀ k, b k ≠ 0) {K N : ℕ} (hKN : K ≤ N) :
    Real.log ‖z N‖ = Real.log ‖z K‖ + ∑ k ∈ Finset.Ico K N, Real.log ‖b k‖ := by
  rw [step_prod_Ico hz_step hKN, norm_mul, norm_prod,
    Real.log_mul (Finset.prod_ne_zero_iff.mpr fun j _ ↦ norm_ne_zero_iff.mpr (hb_ne j))
      (norm_ne_zero_iff.mpr (hz_ne K)),
    Real.log_prod fun j _ ↦ norm_ne_zero_iff.mpr (hb_ne j), add_comm]

private lemma abs_arg_prod_le {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (hw : ∀ j ∈ s, w j ≠ 0) (hsum : ∑ j ∈ s, |(w j).arg| ≤ Real.pi / 2) :
    ∏ j ∈ s, w j ≠ 0 ∧ |(∏ j ∈ s, w j).arg| ≤ ∑ j ∈ s, |(w j).arg| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    have hw_a : w a ≠ 0 := hw a (Finset.mem_insert_self a s')
    have hsum_ins := Finset.sum_insert ha (f := fun j ↦ |(w j).arg|)
    obtain ⟨hprod_ne, hprod_arg⟩ := ih (fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))
      (by linarith [abs_nonneg (w a).arg])
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hlt := lt_of_le_of_lt ((abs_add_le _ _).trans (by linarith :
      |(w a).arg| + |(∏ j ∈ s', w j).arg| ≤ Real.pi / 2)) (half_lt_self Real.pi_pos)
    rw [Complex.arg_mul hw_a hprod_ne ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩]
    exact ⟨mul_ne_zero hw_a hprod_ne, (abs_add_le _ _).trans (by gcongr)⟩

private lemma ergodicAvg_block_divergence {z zHat b e : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hz_step : ∀ k, z (k + 1) = b k * z k) (hzHat : ∀ k, zHat k = e k * z k)
    (hbounds : ∃ K : ℕ, ∃ C > 0, ∀ k ≥ K, b k ≠ 0 ∧
      |Real.log ‖b k‖| ≤ C * (1 / Real.sqrt ((k : ℝ) + r)) ∧
      |(b k).arg| ≤ C * (1 / Real.sqrt ((k : ℝ) + r)) ∧ 1 / 2 ≤ ‖e k‖ ∧ |(e k).arg| ≤ Real.pi / 6)
    (hgrowth : ∀ᶠ (N : ℕ) in atTop, (N : ℝ) ^ (4 / 3 : ℝ) ≤ ‖z N‖) :
    ∀ M : ℝ, ∃ᶠ k in atTop, M < ‖ergodicAvg zHat k‖ := by
  obtain ⟨K, C, hC, hK⟩ := hbounds
  let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + r)
  let m : ℕ → ℕ := fun N ↦ ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hsum_ev :
      ∀ᶠ N in atTop, C * ∑ j ∈ Finset.Ico (N - m N) N, γ j ≤ min (Real.log 2) (Real.pi / 6) :=
    ((tendsto_sum_block_inv_sqrt_zero hr).const_mul C).eventually
      (Iic_mem_nhds (by rw [mul_zero]; exact lt_min (Real.log_pos one_lt_two) (by positivity)))
  have hm_ev : ∀ᶠ N in atTop,
      16 ≤ N ∧ K ≤ N - m N ∧ m N ≤ N / 2 ∧ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ m N := by
    filter_upwards [eventually_ge_atTop (max 16 (2 * K))] with N hN
    have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
    have h4 := rpow_quarter_le_half hN16
    have h2 : 2 * m N ≤ N := by exact_mod_cast (by
      linarith [Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 4 : ℝ))] :
        (2 : ℝ) * m N ≤ N)
    have h16 := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN16 : (16 : ℝ) ≤ N)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)] at h16; norm_num at h16
    exact ⟨hN16, by omega, by omega, by linarith [Nat.sub_one_lt_floor ((N : ℝ) ^ (1 / 4 : ℝ))]⟩
  have hrhs_top : Tendsto (fun N : ℕ ↦ (1 / 64 : ℝ) * (N : ℝ) ^ (7 / 12 : ℝ)) atTop atTop :=
    ((_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 12)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 64)
  have hmax_ev : ∀ᶠ (N : ℕ) in atTop, (1 / 64 : ℝ) * (N : ℝ) ^ (7 / 12 : ℝ) ≤
      max ‖ergodicAvg zHat N‖ ‖ergodicAvg zHat (N - m N - 1)‖ := by
    filter_upwards [hm_ev, hsum_ev, hgrowth] with N ⟨hN16, hNmK, hm_le, hm_ge⟩ hsum_le hzN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hzN_ne : z N ≠ 0 :=
      norm_ne_zero_iff.mp (lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hzN).ne'
    have hterm_re : ∀ k ∈ Finset.Icc (N - m N) N, (1 / 8 : ℝ) ≤ (zHat k / z N).re := fun k hk ↦ by
      have hk_ge := (Finset.mem_Icc.mp hk).1; have hkK : K ≤ k := hNmK.trans hk_ge
      let P : ℂ := ∏ j ∈ Finset.Ico k N, b j
      have hP_eq : z N = P * z k := step_prod_Ico hz_step (Finset.mem_Icc.mp hk).2
      have hb_ne : ∀ j ∈ Finset.Ico k N, b j ≠ 0 :=
        fun j hj ↦ (hK j (hkK.trans (Finset.mem_Ico.mp hj).1)).1
      have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hb_ne
      have hzk_ne : z k ≠ 0 := fun h ↦ hzN_ne (by rw [hP_eq, h, mul_zero])
      have hratio : zHat k / z N = e k * P⁻¹ := by
        rw [hzHat, hP_eq, div_eq_mul_inv, mul_inv, mul_comm P⁻¹ (z k)⁻¹, mul_assoc,
          ← mul_assoc (z k), mul_inv_cancel₀ hzk_ne, one_mul]
      have hico_le : ∀ {f : ℕ → ℝ}, (∀ j ∈ Finset.Ico k N, f j ≤ C * γ j) →
          ∑ j ∈ Finset.Ico k N, f j ≤ C * ∑ j ∈ Finset.Ico (N - m N) N, γ j := fun hf ↦ by
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum hf).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_left hk_ge) fun _ _ _ ↦ by positivity)
      have hlogP : Real.log ‖P‖ ≤ Real.log 2 := by
        rw [show ‖P‖ = ∏ j ∈ Finset.Ico k N, ‖b j‖ by simp [P],
          Real.log_prod fun j hj ↦ norm_ne_zero_iff.mpr (hb_ne j hj)]
        exact (Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans ((hico_le fun j hj ↦
          (hK j (hkK.trans (Finset.mem_Ico.mp hj).1)).2.1).trans (hsum_le.trans (min_le_left _ _)))
      have hinvP : 1 / 2 ≤ ‖P⁻¹‖ := by
        rw [norm_inv, one_div]; exact inv_anti₀ (norm_pos_iff.mpr hP_ne)
          ((Real.log_le_log_iff (norm_pos_iff.mpr hP_ne) zero_lt_two).mp hlogP)
      have harg_inv : ∑ j ∈ Finset.Ico k N, |((b j)⁻¹).arg| ≤ Real.pi / 6 :=
        (Finset.sum_congr rfl fun j _ ↦ by rw [Complex.arg_inv]; split_ifs <;> simp [*]).trans_le
          ((hico_le fun j hj ↦ (hK j (hkK.trans (Finset.mem_Ico.mp hj).1)).2.2.1).trans
            (hsum_le.trans (min_le_right _ _)))
      obtain ⟨hPinv_ne, hPinv_arg⟩ := by
        simpa only [P, Finset.prod_inv_distrib] using abs_arg_prod_le (Finset.Ico k N)
          (fun j ↦ (b j)⁻¹) (fun j hj ↦ inv_ne_zero (hb_ne j hj))
          (harg_inv.trans (by linarith [Real.pi_pos]))
      have hPinv_arg' : |(P⁻¹).arg| ≤ ∑ j ∈ Finset.Ico k N, |((b j)⁻¹).arg| := by
        simpa only [P, Finset.prod_inv_distrib] using hPinv_arg
      have he_ne : e k ≠ 0 := norm_ne_zero_iff.mp (by linarith [(hK k hkK).2.2.2.1])
      have harg_le : |(e k).arg + (P⁻¹).arg| ≤ Real.pi / 3 :=
        (abs_add_le _ _).trans (by
          linarith [(hK k hkK).2.2.2.2, hPinv_arg'.trans harg_inv] :
          |(e k).arg| + |(P⁻¹).arg| ≤ Real.pi / 3)
      have hlt : |(e k).arg + (P⁻¹).arg| < Real.pi :=
        harg_le.trans_lt (by linarith [Real.pi_pos] : Real.pi / 3 < Real.pi)
      have harg_ratio : |(zHat k / z N).arg| ≤ Real.pi / 3 := by
        rw [hratio, Complex.arg_mul he_ne hPinv_ne ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩]
        exact harg_le
      have hcos : (1 / 2 : ℝ) ≤ Real.cos ((zHat k / z N).arg) := by
        rw [← Real.cos_abs, ← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, harg_ratio.trans (by linarith [Real.pi_pos])⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ harg_ratio
      calc (1 / 8 : ℝ) = (1 / 4) * (1 / 2) := by norm_num
        _ ≤ ‖zHat k / z N‖ * Real.cos ((zHat k / z N).arg) := mul_le_mul
            (by rw [hratio, norm_mul]; nlinarith [(hK k hkK).2.2.2.1, hinvP])
            hcos (by norm_num) (norm_nonneg _)
        _ = (zHat k / z N).re := by rw [← Complex.norm_mul_cos_arg]
    let S : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range (n + 1), zHat k
    have hsplit : S N - S (N - m N - 1) = ∑ k ∈ Finset.Icc (N - m N) N, zHat k := by
      simp only [S, show N - m N - 1 + 1 = N - m N by omega]
      rw [← Finset.sum_range_add_sum_Ico zHat (by omega : N - m N ≤ N + 1), add_sub_cancel_left,
        show N + 1 = Order.succ N from rfl, Finset.Ico_succ_right_eq_Icc]
    have hre : (m N : ℝ) / 8 ≤ (∑ k ∈ Finset.Icc (N - m N) N, zHat k / z N).re := by
      rw [Complex.re_sum]
      calc (m N : ℝ) / 8 ≤ ∑ _k ∈ Finset.Icc (N - m N) N, (1 / 8 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, show N + 1 - (N - m N) = m N + 1 by omega,
              nsmul_eq_mul]; push_cast; linarith
        _ ≤ _ := Finset.sum_le_sum hterm_re
    have hdiff_ge : (m N : ℝ) * ‖z N‖ / 8 ≤ ‖S N - S (N - m N - 1)‖ := by
      rw [hsplit]
      calc (m N : ℝ) * ‖z N‖ / 8 = ((m N : ℝ) / 8) * ‖z N‖ := by ring
        _ ≤ ‖∑ k ∈ Finset.Icc (N - m N) N, zHat k / z N‖ * ‖z N‖ :=
            mul_le_mul_of_nonneg_right (hre.trans (Complex.re_le_norm _)) (norm_nonneg _)
        _ = ‖∑ k ∈ Finset.Icc (N - m N) N, zHat k‖ := by
            rw [← Finset.sum_div, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzN_ne)]
    have hw_norm : ∀ n, ‖S n‖ = (n + 1 : ℝ) * ‖ergodicAvg zHat n‖ := fun n ↦ by
      rw [ergodicAvg_def, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    have hmax_num : (m N : ℝ) * ‖z N‖ / 8 ≤
        2 * (N + 1 : ℝ) * max ‖ergodicAvg zHat N‖ ‖ergodicAvg zHat (N - m N - 1)‖ := by
      have h1 : ((N - m N - 1 : ℕ) + 1 : ℝ) ≤ N + 1 := by
        exact_mod_cast (by omega : N - m N - 1 + 1 ≤ N + 1)
      have h2 := hdiff_ge.trans (norm_sub_le _ _)
      rw [hw_norm N, hw_norm (N - m N - 1)] at h2
      nlinarith [le_max_left ‖ergodicAvg zHat N‖ ‖ergodicAvg zHat (N - m N - 1)‖,
        le_max_right ‖ergodicAvg zHat N‖ ‖ergodicAvg zHat (N - m N - 1)‖,
        norm_nonneg (ergodicAvg zHat (N - m N - 1))]
    have hN16R : (16 : ℝ) ≤ N := by exact_mod_cast hN16
    have hN1 : (N : ℝ) + 1 ≤ 2 * N := by linarith
    have hpow : (N : ℝ) ^ (7 / 12 : ℝ) * N = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (4 / 3 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
    have hprod : (1 / 64 : ℝ) * (N : ℝ) ^ (7 / 12 : ℝ) * (16 * (N + 1 : ℝ)) ≤ (m N : ℝ) * ‖z N‖ :=
      ((by rw [← hpow]; nlinarith [Real.rpow_nonneg hN_pos.le (7 / 12 : ℝ)] :
        (1 / 64 : ℝ) * (N : ℝ) ^ (7 / 12 : ℝ) * (16 * (N + 1 : ℝ)) ≤
          (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (4 / 3 : ℝ)))).trans
        (by rw [← mul_assoc]; exact mul_le_mul hm_ge hzN (by positivity) (by positivity))
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (N + 1))).mpr hprod |>.trans
      ((div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (N + 1))).mpr (by linarith))
  intro M; rw [Filter.frequently_atTop]; intro K0
  obtain ⟨N, _, hN_hm, hN_max, hN_M⟩ := ((eventually_ge_atTop (2 * K0 + 2)).and
    (hm_ev.and (hmax_ev.and (hrhs_top.eventually (eventually_gt_atTop M))))).exists
  rcases lt_max_iff.mp (hN_M.trans_le hN_max) with h1 | h2
  · exact ⟨N, by omega, h1⟩
  · have hm_le := hN_hm.2.2.1; exact ⟨N - m N - 1, by omega, h2⟩

end ComplexBlockDivergence

section StochasticHelpers

private lemma integrable_bdd {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : Ω → E} (hf : StronglyMeasurable f)
    {C : ℝ} (hbdd : ∀ ω, ‖f ω‖ ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbdd ω)

private lemma measurable_planarSampleOp (ρ ν : ℝ) (i : Fin 2) : Measurable (planarSampleOp ρ ν i) :=
  (lipschitzWith_planarSampleOp ρ ν i).continuous.measurable

private lemma segExtrap_univ_eq {Ω ι : Type*}
    (F : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (γHat γ : ℕ → ℝ)
    (iSeq iHatSeq : ℕ → Ω → ι) (x0 : Ω → EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : Ω) :
    segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F γHat γ iSeq iHatSeq x0 k ω =
      segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F γHat γ iSeq iHatSeq x0 k ω -
        γHat k • F (iSeq k ω) (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F
          γHat γ iSeq iHatSeq x0 k ω) := by
  rw [segExtrap_def]
  exact GameTheory.hilbertProjection_eq_self Set.univ_nonempty isComplete_univ convex_univ
    (Set.mem_univ _)

private lemma segIter_univ_succ {Ω ι : Type*}
    (F : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (γHat γ : ℕ → ℝ)
    (iSeq iHatSeq : ℕ → Ω → ι) (x0 : Ω → EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : Ω) :
    segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F γHat γ iSeq iHatSeq x0 (k + 1)
      ω = segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F γHat γ iSeq iHatSeq x0
      k ω - γ k • F (iHatSeq k ω) (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ
      F γHat γ iSeq iHatSeq x0 k ω) := by
  rw [segIter_succ]
  exact GameTheory.hilbertProjection_eq_self Set.univ_nonempty isComplete_univ convex_univ
    (Set.mem_univ _)

private lemma norm_planarSampleOp_le_mul (ρ ν : ℝ) (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSampleOp ρ ν i y‖ ≤ Real.sqrt (ρ ^ 2 + (1 + |ν|) ^ 2) * ‖y‖ := by
  have h := lipschitz_planarSampleOp ρ ν i y 0
  rwa [planarSampleOp_zero_vec, sub_zero, sub_zero] at h

private lemma norm_planarSampleStep_le (ρ ν : ℝ) (i : Fin 2) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖y - η • planarSampleOp ρ ν i y‖ ≤ (1 + |η| * Real.sqrt (ρ ^ 2 + (1 + |ν|) ^ 2)) * ‖y‖ :=
  (norm_sub_le y _).trans (by
    rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_planarSampleOp_le_mul ρ ν i y, abs_nonneg η])

private lemma segIter_univ_bound (Ω : Type*) (ρ ν : ℝ) (γHat γ : ℕ → ℝ)
    (iSeq iHatSeq : ℕ → Ω → Fin 2) (x0 : EuclideanSpace ℝ (Fin 2)) :
    ∀ k : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ ω : Ω, ‖segIter Set.univ Set.univ_nonempty isComplete_univ
      convex_univ (planarSampleOp ρ ν) γHat γ iSeq iHatSeq (fun _ ↦ x0) k ω‖ ≤ R := by
  let L : ℝ := Real.sqrt (ρ ^ 2 + (1 + |ν|) ^ 2)
  intro k; induction k with
  | zero => exact ⟨‖x0‖, norm_nonneg _, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨R, hR, hRk⟩ := ih
    refine ⟨(1 + |γ k| * L) * (1 + |γHat k| * L) * R, by positivity, fun ω ↦ ?_⟩
    have hxhat : ‖segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ
        (planarSampleOp ρ ν) γHat γ iSeq iHatSeq (fun _ ↦ x0) k ω‖ ≤ (1 + |γHat k| * L) * R := by
      rw [segExtrap_univ_eq]
      exact (norm_planarSampleStep_le ρ ν _ _ _).trans
        (mul_le_mul_of_nonneg_left (hRk ω) (by positivity))
    rw [segIter_univ_succ]; refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
    have hstep := (norm_planarSampleOp_le_mul ρ ν (iHatSeq k ω) _).trans
      (mul_le_mul_of_nonneg_left hxhat (by positivity))
    nlinarith [hRk ω, abs_nonneg (γ k), show 0 ≤ |γ k| * L * R by positivity,
      show 0 ≤ |γHat k| * L by positivity]

private lemma segExtrap_univ_bound (Ω : Type*) (ρ ν : ℝ) (γHat γ : ℕ → ℝ)
    (iSeq iHatSeq : ℕ → Ω → Fin 2) (x0 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ω : Ω, ‖segExtrap Set.univ Set.univ_nonempty isComplete_univ
      convex_univ (planarSampleOp ρ ν) γHat γ iSeq iHatSeq (fun _ ↦ x0) k ω‖ ≤ R := by
  obtain ⟨R, _, hRk⟩ := segIter_univ_bound Ω ρ ν γHat γ iSeq iHatSeq x0 k
  refine ⟨(1 + |γHat k| * Real.sqrt (ρ ^ 2 + (1 + |ν|) ^ 2)) * R, by positivity, fun ω ↦ ?_⟩
  rw [segExtrap_univ_eq]
  exact (norm_planarSampleStep_le ρ ν _ _ _).trans
    (mul_le_mul_of_nonneg_left (hRk ω) (by positivity))

private lemma stronglyAdapted_segIter_pair (ρ ν : ℝ) (γHat γ : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin 2)) :
    StronglyAdapted iidBitPairFiltration (segIter Set.univ Set.univ_nonempty isComplete_univ
      convex_univ (planarSampleOp ρ ν) γHat γ (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2)
      (fun _ ↦ x0)) :=
  stronglyAdapted_segIter iidBitPairFiltration_le_half iidBitPairHalfFiltration_le_succ
    Set.univ_nonempty isComplete_univ convex_univ (measurable_planarSampleOp ρ ν) γHat γ
    measurable_fst_iidBitPairHalfFiltration
    (fun k ↦ measurable_snd_iidBitPairFiltration_of_lt (Nat.lt_succ_self k))
    stronglyMeasurable_const

private lemma stronglyAdapted_segExtrap_pair (ρ ν : ℝ) (γHat γ : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin 2)) :
    StronglyAdapted iidBitPairHalfFiltration (segExtrap Set.univ Set.univ_nonempty isComplete_univ
      convex_univ (planarSampleOp ρ ν) γHat γ (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2)
      (fun _ ↦ x0)) :=
  stronglyAdapted_segExtrap iidBitPairFiltration_le_half iidBitPairHalfFiltration_le_succ
    Set.univ_nonempty isComplete_univ convex_univ (measurable_planarSampleOp ρ ν) γHat γ
    measurable_fst_iidBitPairHalfFiltration
    (fun k ↦ measurable_snd_iidBitPairFiltration_of_lt (Nat.lt_succ_self k))
    stronglyMeasurable_const

private lemma isUnbiasedOracle_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} (ρ ν : ℝ)
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hy : StronglyAdapted ℱ y)
    (hbdd : ∀ k, ∃ R : ℝ, 0 ≤ R ∧ ∀ ω, ‖y k ω‖ ≤ R) {idx : ℕ → Ω → Fin 2}
    (hidx : ∀ k, Measurable (idx k))
    (hce : ∀ k, Measurable[ℱ k] (y k) → Integrable (y k) μ →
      μ[fun ω ↦ planarSampleOp ρ ν (idx k ω) (y k ω) | ℱ k] =ᵐ[μ] fun ω ↦ rotJ (y k ω)) :
    IsUnbiasedOracle μ ℱ rotJ (planarSampleOp ρ ν) y idx := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;> obtain ⟨R, _, hR⟩ := hbdd k
  · have hm : Measurable (fun ω ↦ planarSampleOp ρ ν (idx k ω) (y k ω)) := fun s hs ↦ by
      rw [show (fun ω ↦ planarSampleOp ρ ν (idx k ω) (y k ω)) ⁻¹' s =
          ⋃ i : Fin 2, (idx k ⁻¹' {i} ∩ y k ⁻¹' (planarSampleOp ρ ν i ⁻¹' s)) from by ext ω; simp]
      exact MeasurableSet.iUnion fun i ↦ (hidx k (measurableSet_singleton i)).inter
        (((hy k).mono (ℱ.le k)).measurable (measurable_planarSampleOp ρ ν i hs))
    exact integrable_bdd hm.stronglyMeasurable fun ω ↦ (norm_planarSampleOp_le_mul ρ ν _ _).trans
      (mul_le_mul_of_nonneg_left (hR ω) (Real.sqrt_nonneg _))
  · exact integrable_bdd (GameTheory.lipschitzWith_one_planarSkew.continuous.comp_stronglyMeasurable
      ((hy k).mono (ℱ.le k))) fun ω ↦ by rw [norm_rotJ]; exact hR ω
  · exact hce k (hy k).measurable (integrable_bdd ((hy k).mono (ℱ.le k)) hR)

private lemma isUnbiasedOracle_planarSampleOp_iidBitMeasure (ρ ν : ℝ) (γHat γ : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin 2)) :
    IsUnbiasedOracle iidBitMeasure iidBitFiltration rotJ (planarSampleOp ρ ν)
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ (planarSampleOp ρ ν) γHat γ
        (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0))
      (fun k ω ↦ ω k) :=
  isUnbiasedOracle_of_bdd ρ ν
    (stronglyAdapted_segIter_of_adapted_succ Set.univ_nonempty isComplete_univ convex_univ
      (measurable_planarSampleOp ρ ν) γHat γ
      (fun k ↦ measurable_iidBitFiltration_of_lt (Nat.lt_succ_self k))
      (fun k ↦ measurable_iidBitFiltration_of_lt (Nat.lt_succ_self k)) stronglyMeasurable_const)
    (segIter_univ_bound (ℕ → Fin 2) ρ ν γHat γ _ _ x0) (fun k ↦ measurable_pi_apply k)
    (fun _ ↦ condExp_planarSampleOp_iidBitFiltration)

private lemma isUnbiasedOracle_planarSampleOp_iidBitPairMeasure (ρ ν : ℝ) (γHat γ : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin 2)) :
    IsUnbiasedOracle iidBitPairMeasure iidBitPairFiltration rotJ (planarSampleOp ρ ν)
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ (planarSampleOp ρ ν) γHat γ
        (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0))
      (fun k ω ↦ (ω k).1) ∧
    IsUnbiasedOracle iidBitPairMeasure iidBitPairHalfFiltration rotJ (planarSampleOp ρ ν)
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ (planarSampleOp ρ ν) γHat γ
        (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0))
      (fun k ω ↦ (ω k).2) :=
  ⟨isUnbiasedOracle_of_bdd ρ ν (stronglyAdapted_segIter_pair ρ ν γHat γ x0)
      (segIter_univ_bound (ℕ → Fin 2 × Fin 2) ρ ν γHat γ _ _ x0)
      (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
      (fun _ ↦ condExp_planarSampleOp_fst_iidBitPairFiltration),
    isUnbiasedOracle_of_bdd ρ ν (stronglyAdapted_segExtrap_pair ρ ν γHat γ x0)
      (segExtrap_univ_bound (ℕ → Fin 2 × Fin 2) ρ ν γHat γ _ _ x0)
      (fun k ↦ measurable_snd.comp (measurable_pi_apply k))
      (fun _ ↦ condExp_planarSampleOp_snd_iidBitPairHalfFiltration)⟩

private lemma hasGeneralizedVarianceBound_zero_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hy : StronglyAdapted ℱ y)
    (hbdd : ∀ k, ∃ R : ℝ, 0 ≤ R ∧ ∀ ω, ‖y k ω‖ ≤ R) (idx : ℕ → Ω → Fin 2) :
    HasGeneralizedVarianceBound μ ℱ rotJ (planarSampleOp 0 2) y idx 0 4 0 := by
  have hpt : ∀ k, (fun ω ↦ ‖rotJ (y k ω) - planarSampleOp 0 2 (idx k ω) (y k ω)‖ ^ 2) =
      fun ω ↦ 4 * ‖y k ω - 0‖ ^ 2 + 0 ^ 2 := fun k ↦ by
    ext ω; rw [norm_sub_rev, norm_planarSampleOp_sub_rotJ_sq 0 2, sub_zero]; norm_num
  have hmeas : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ 4 * ‖y k ω - 0‖ ^ 2 + 0 ^ 2) := fun k ↦
    (((hy k).sub stronglyMeasurable_const).norm.pow 2).const_mul 4 |>.add stronglyMeasurable_const
  have hint : ∀ k, Integrable (fun ω ↦ 4 * ‖y k ω - 0‖ ^ 2 + 0 ^ 2) μ := fun k ↦ by
    obtain ⟨R, _, hR⟩ := hbdd k
    exact integrable_bdd ((hmeas k).mono (ℱ.le k)) fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sub_zero, zero_pow two_ne_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR ω) 2) (by norm_num)
  exact ⟨by norm_num, le_rfl, fun k ↦ hpt k ▸ hint k, fun k ↦ by
    rw [hpt k]; exact Filter.Eventually.of_forall fun ω ↦
      (congrFun (condExp_of_stronglyMeasurable (ℱ.le k) (hmeas k) (hint k)) ω).le⟩

private lemma martingale_weighted_sq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (w : ℕ → ℝ) (s : ℕ → Ω → ℝ) (hs_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (s k))
    (hs_sq : ∀ k ω, s k ω ^ 2 = 1) (hs_ce : ∀ k, μ[s k | ℱ k] =ᵐ[μ] 0) :
    IsMartingaleDifference (fun k ω ↦ w k * s k ω) ℱ μ ∧
      (∀ k, MemLp (fun ω ↦ w k * s k ω) 2 μ) ∧
      ∀ k, μ[fun ω ↦ ‖w k * s k ω‖ ^ 2 | ℱ k] = fun _ ↦ w k ^ 2 := by
  have hbdd : ∀ k ω, ‖w k * s k ω‖ ≤ |w k| := fun k ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, ← Real.sqrt_sq_eq_abs (s k ω), hs_sq, Real.sqrt_one, mul_one]
  have hd : IsMartingaleDifference (fun k ω ↦ w k * s k ω) ℱ μ := isMartingaleDifference_iff.mpr
    ⟨fun k ↦ (hs_meas k).const_mul _,
      fun k ↦ integrable_bdd ((hs_meas k).mono (ℱ.le (k + 1)) |>.const_mul _) (hbdd k),
      fun k ↦ by
        rw [show (fun ω ↦ w k * s k ω) = w k • s k by ext; simp]
        filter_upwards [condExp_smul (w k) (s k) (ℱ k), hs_ce k] with ω h1 h2
        simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, smul_zero]⟩
  refine ⟨hd, fun k ↦ MemLp.of_bound ((hd.stronglyMeasurable_succ k).mono
    (ℱ.le (k + 1))).aestronglyMeasurable |w k| (ae_of_all _ (hbdd k)), fun k ↦ ?_⟩
  have hc : (fun ω : Ω ↦ ‖w k * s k ω‖ ^ 2) = fun _ ↦ w k ^ 2 := by
    ext ω; rw [Real.norm_eq_abs, sq_abs, mul_pow, hs_sq, mul_one]
  rw [hc, condExp_const (ℱ.le k)]

private lemma ae_eventually_Ico_martingale_le_mul_log {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (s : ℕ → Ω → ℝ) (hs_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (s k))
    (hs_sq : ∀ k ω, s k ω ^ 2 = 1) (hs_ce : ∀ k, μ[s k | ℱ k] =ᵐ[μ] 0)
    {r : ℝ} (hr : 0 < r) (K : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ᶠ N in atTop,
      c * ∑ k ∈ Finset.Ico K N, (1 / Real.sqrt ((k : ℝ) + r)) * s k ω ≤
        ε * Real.log (N : ℝ) + B := by
  let w : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + r)
  obtain ⟨hd, hd_L2, hvar⟩ := martingale_weighted_sq_one w s hs_meas hs_sq hs_ce
  let b : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) + 2)
  filter_upwards [hd.ae_tendsto_inv_smul_martingaleSum_zero_on_event hd_L2 (b := b)
    (fun n ↦ Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (fun m n hmn ↦ Real.log_le_log (by positivity) (by gcongr))
    (Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))] with ω hω
  have hsum : Summable (fun k ↦ (1 / b k ^ 2) * μ[fun ω' ↦ ‖w k * s k ω'‖ ^ 2 | ℱ k] ω) := by
    simp_rw [fun k ↦ congrFun (hvar k) ω]
    exact (summable_inv_shift_mul_log_sq hr).congr fun k ↦ by
      dsimp only [b, w]
      rw [one_div_pow, Real.sq_sqrt (by positivity), one_div_mul_one_div, mul_comm]
  have hlim : Tendsto (fun N : ℕ ↦ |(Real.log (N + 2))⁻¹ * ∑ k ∈ Finset.range N, w k * s k ω|)
      atTop (𝓝 0) := by simpa [b, martingaleSum_def, smul_eq_mul] using (hω hsum).abs
  refine ⟨-c * ∑ k ∈ Finset.range K, w k * s k ω, ?_⟩
  filter_upwards [hlim.eventually (Iio_mem_nhds (by positivity : 0 < (ε / (|c| + 1)) / 2)),
    eventually_ge_atTop (max K 2)] with N hlt hN
  have hKN : K ≤ N := (le_max_left _ _).trans hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_right K 2).trans hN
  have hlog2 : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
  rw [abs_mul, abs_inv, abs_of_pos hlog2, inv_mul_eq_div] at hlt
  have h2 : Real.log ((N : ℝ) + 2) ≤ 2 * Real.log (N : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) (by nlinarith : (N : ℝ) + 2 ≤ N ^ 2)
  have hbdN : |∑ k ∈ Finset.range N, w k * s k ω| ≤ (ε / (|c| + 1)) * Real.log (N : ℝ) :=
    ((div_lt_iff₀ hlog2).mp hlt).le.trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have hc1 : c * ∑ k ∈ Finset.range N, w k * s k ω ≤ |c| * |∑ k ∈ Finset.range N, w k * s k ω| := by
    rw [← abs_mul]; exact le_abs_self _
  have hc2 : |c| * ((ε / (|c| + 1)) * Real.log (N : ℝ)) ≤ ε * Real.log (N : ℝ) := by
    calc |c| * ((ε / (|c| + 1)) * Real.log (N : ℝ))
        = (|c| / (|c| + 1)) * (ε * Real.log (N : ℝ)) := by ring
      _ ≤ 1 * (ε * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
            (mul_nonneg hε.le (Real.log_nonneg (by linarith)))
      _ = ε * Real.log (N : ℝ) := one_mul _
  rw [sum_Ico_eq_range_sub (fun k ↦ w k * s k ω) hKN, mul_sub]
  linarith [mul_le_mul_of_nonneg_left hbdN (abs_nonneg c)]

private lemma ae_eventually_Ico_sum_pair_le {r : ℝ} (hr : 0 < r) (K : ℕ) (c : ℝ)
    (g : Fin 2 × Fin 2 → ℝ) (hg_sq : ∀ p, g p ^ 2 = 1)
    (hg_zero : g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1) = 0) :
    ∀ᵐ ω ∂iidBitPairMeasure, ∃ B : ℝ, ∀ᶠ N in atTop,
      c * ∑ k ∈ Finset.Ico K N, (1 / ((k : ℝ) + r)) * g (ω k) ≤ B := by
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + r)
  have hm_succ : ∀ k, StronglyMeasurable[iidBitPairFiltration (k + 1)]
      (fun ω : ℕ → Fin 2 × Fin 2 ↦ g (ω k)) := fun k ↦
    ((measurable_of_finite g).comp
      (measurable_iidBitPairFiltration_of_lt (Nat.lt_succ_self k))).stronglyMeasurable
  have hce : ∀ k, iidBitPairMeasure[fun ω : ℕ → Fin 2 × Fin 2 ↦ g (ω k) |
      iidBitPairFiltration k] =ᵐ[iidBitPairMeasure] 0 := fun k ↦ by
    have hint : Integrable (fun ω : ℕ → Fin 2 × Fin 2 ↦ g (ω k)) iidBitPairMeasure :=
      integrable_bdd (C := 1) ((hm_succ k).mono (iidBitPairFiltration.le (k + 1))) fun ω ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hg_sq, Real.sqrt_one]
    filter_upwards [condExp_comp_iidBitPairFiltration (k := k) (X := fun _ ↦ ())
      (f := fun _ p ↦ g p) measurable_const
      ((measurable_of_finite (Function.uncurry fun (_ : Unit) p ↦ g p)).stronglyMeasurable)
      hint] with ω hω
    rw [hω, hg_zero, smul_zero]; rfl
  obtain ⟨hd, hd_L2, hvar⟩ := martingale_weighted_sq_one (fun _ ↦ 1)
    (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ g (ω k)) hm_succ (fun k ω ↦ hg_sq (ω k)) hce
  simp only [one_mul, one_pow] at hd hd_L2 hvar
  filter_upwards [hd.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hd_L2 a]
    with ω hω
  have hsum : Summable (fun k ↦ a k ^ 2 *
      iidBitPairMeasure[fun ω' ↦ ‖g (ω' k)‖ ^ 2 | iidBitPairFiltration k] ω) := by
    simp_rw [fun k ↦ congrFun (hvar k) ω, mul_one]; exact summable_inv_shift_sq hr
  obtain ⟨s, hs⟩ := hω hsum
  have hs' : Tendsto (fun N : ℕ ↦ c * ∑ k ∈ Finset.range N, a k * g (ω k)) atTop (𝓝 (c * s)) :=
    (hs.congr fun n ↦ by simp [weightedNoiseSum_def, a, smul_eq_mul]).const_mul c
  refine ⟨c * s + 1 - c * ∑ k ∈ Finset.range K, a k * g (ω k), ?_⟩
  filter_upwards [hs'.eventually (Iio_mem_nhds (lt_add_one _)), eventually_ge_atTop K] with N hN hKN
  rw [sum_Ico_eq_range_sub (fun k ↦ a k * g (ω k)) hKN, mul_sub]; linarith

end StochasticHelpers

section MainTheorems

private lemma isMintyVIPSol_univ_rotJ (y : EuclideanSpace ℝ (Fin 2)) :
    IsMintyVIPSol Set.univ rotJ y ↔ y = 0 := by
  simpa only [isMintyVIPSol_iff, Set.mem_univ, true_and, forall_true_left] using
    rotJ_unique_minty_sol y

private lemma ballGap_univ_rotJ {D : ℝ} (hD : 0 ≤ D) (y : EuclideanSpace ℝ (Fin 2)) :
    ballGap Set.univ rotJ 0 D y = D * ‖y‖ := by
  rw [ballGap_def, restrictedGap_def, Set.univ_inter]; exact rotJ_restrictedGap_closedBall D hD y

private lemma meanOperator_planarSampleOp (ρ ν : ℝ) : meanOperator (planarSampleOp ρ ν) = rotJ :=
  funext fun y ↦ by
    rw [meanOperator_apply, Fin.sum_univ_two, ← one_div]; exact mean_planarSampleOp ρ ν y

private lemma isUniformLipschitzOn_planarSampleOp (ρ ν : ℝ) :
    IsUniformLipschitzOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (Real.sqrt (ρ ^ 2 + (1 + |ν|) ^ 2)) (planarSampleOp ρ ν) :=
  ⟨Real.sqrt_pos.mpr (by positivity), fun i x _ y _ ↦ lipschitz_planarSampleOp ρ ν i x y⟩

private lemma isLipschitzOn_rotJ :
    IsLipschitzOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 1 rotJ :=
  ⟨by norm_num, fun x _ y _ ↦ by
    have hlin : rotJ x - rotJ y = rotJ (x - y) := by ext i; fin_cases i <;> simp; ring
    rw [hlin, norm_rotJ, one_mul]⟩

private lemma isegFactor_two_zero_ne_zero_all {u s : ℝ} (hu : u ^ 2 = 1) (hs : s ^ 2 = 1)
    (γ : ℝ) : isegFactor 2 0 u s γ γ ≠ 0 := by
  intro h
  have hre : (isegFactor 2 0 u s γ γ).re = 0 := by rw [h, Complex.zero_re]
  have him : (isegFactor 2 0 u s γ γ).im = 0 := by rw [h, Complex.zero_im]
  rw [isegFactor_re] at hre; rw [isegFactor_im] at him
  rcases sq_eq_one_iff.mp hu with rfl | rfl <;> rcases sq_eq_one_iff.mp hs with rfl | rfl
  · nlinarith [sq_nonneg (γ - 1 / 3)]
  · have : γ = 0 := by linarith
    simp_all
  · have : γ = 0 := by linarith
    simp_all
  · nlinarith [sq_nonneg (γ + 1 / 3)]

private lemma complex_seq_ne_zero {z b : ℕ → ℂ} (hz0 : z 0 ≠ 0)
    (hz_step : ∀ k, z (k + 1) = b k * z k) (hb_ne : ∀ k, b k ≠ 0) (k : ℕ) : z k ≠ 0 := by
  induction k with | zero => exact hz0 | succ k ih => rw [hz_step]; exact mul_ne_zero (hb_ne k) ih

private lemma eventually_rpow_four_thirds_of_log_step_lb {z b : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hz_step : ∀ k, z (k + 1) = b k * z k) (hz0 : z 0 ≠ 0) (hb_ne : ∀ k, b k ≠ 0) (K : ℕ)
    (E0 : ℝ) (hstep_lb : ∀ᶠ (N : ℕ) in atTop,
      (3 / 2 : ℝ) * ∑ k ∈ Finset.Ico K N, 1 / ((k : ℝ) + r) -
        (1 / 12 : ℝ) * Real.log (N : ℝ) - E0 ≤ ∑ k ∈ Finset.Ico K N, Real.log ‖b k‖) :
    ∀ᶠ (N : ℕ) in atTop, (N : ℝ) ^ (4 / 3 : ℝ) ≤ ‖z N‖ := by
  have hz_ne := complex_seq_ne_zero hz0 hz_step hb_ne
  obtain ⟨CH, hCH⟩ := harmonic_shift_bounds hr K
  have hdiff_top : Tendsto (fun N : ℕ ↦
      (1 / 12 : ℝ) * Real.log (N : ℝ) + (Real.log ‖z K‖ - (3 / 2) * CH - E0)) atTop atTop :=
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      (by norm_num)).atTop_add tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (max K 2), hstep_lb,
    hdiff_top.eventually (eventually_ge_atTop (0 : ℝ))] with N hN hlb hdiff
  have hKN : K ≤ N := (le_max_left K 2).trans hN
  have hN2 : 2 ≤ N := (le_max_right K 2).trans hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hre : (3 / 2 : ℝ) * (Real.log (N : ℝ) - CH) ≤
      (3 / 2) * ∑ k ∈ Finset.Ico K N, 1 / ((k : ℝ) + r) := by gcongr; exact hCH N (by omega) hKN
  have hlogN : (4 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log ‖z N‖ := by
    rw [log_norm_telescope hz_step hz_ne hb_ne hKN]; linarith
  rw [Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ))]
  exact (Real.exp_le_exp.mpr hlogN).trans_eq (Real.exp_log (norm_pos_iff.mpr (hz_ne N)))

private lemma divergence_conclusions_of_complex_growth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {r : ℝ} (hr : 0 < r)
    (x xHat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (b e : ℕ → Ω → ℂ)
    (hstep : ∀ ω k, planarToComplex (x (k + 1) ω) = b k ω * planarToComplex (x k ω))
    (hextrap : ∀ ω k, planarToComplex (xHat k ω) = e k ω * planarToComplex (x k ω))
    (hbounds : ∀ ω, ∃ K : ℕ, ∃ C > 0, ∀ k ≥ K, b k ω ≠ 0 ∧
      |Real.log ‖b k ω‖| ≤ C * (1 / Real.sqrt ((k : ℝ) + r)) ∧
      |(b k ω).arg| ≤ C * (1 / Real.sqrt ((k : ℝ) + r)) ∧
      1 / 2 ≤ ‖e k ω‖ ∧ |(e k ω).arg| ≤ Real.pi / 6)
    (hz_path : ∀ᵐ ω ∂μ, ∀ᶠ (N : ℕ) in atTop,
      (N : ℝ) ^ (4 / 3 : ℝ) ≤ ‖planarToComplex (x N ω)‖) :
    (∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖x k ω‖) atTop atTop) ∧
      (∀ᵐ ω ∂μ, ∀ M : ℝ, ∃ᶠ k in atTop, M < ‖ergodicAvg (fun j ↦ xHat j ω) k‖) ∧
      (∀ᵐ ω ∂μ, Filter.limsup
        (fun k ↦ ENNReal.ofReal ‖ergodicAvg (fun j ↦ xHat j ω) k‖) atTop = ⊤) ∧
      (∀ D > 0, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (x k ω)) atTop atTop) ∧
      (∀ D > 0, ∀ᵐ ω ∂μ,
        ∀ M : ℝ, ∃ᶠ k in atTop, M < ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k)) ∧
      (∀ D > 0, ∀ᵐ ω ∂μ, Filter.limsup
        (fun k ↦ ENNReal.ofReal (ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k)))
        atTop = ⊤) := by
  have hx_div : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖x k ω‖) atTop atTop :=
    hz_path.mono fun ω hω ↦ (tendsto_atTop_mono' atTop hω
      ((_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 3)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))).congr fun N ↦ norm_planarToComplex (x N ω)
  have hxHat_freq : ∀ᵐ ω ∂μ,
      ∀ M : ℝ, ∃ᶠ k in atTop, M < ‖ergodicAvg (fun j ↦ xHat j ω) k‖ := by
    filter_upwards [hz_path] with ω hω M
    have hmap : ∀ k, ‖ergodicAvg (fun j ↦ planarToComplex (xHat j ω)) k‖ =
        ‖ergodicAvg (fun j ↦ xHat j ω) k‖ := fun k ↦ by
      rw [← norm_planarToComplex]; simp only [ergodicAvg_def, map_smul, map_sum]
    exact (ergodicAvg_block_divergence hr (hstep ω) (hextrap ω) (hbounds ω) hω M).mono
      fun k hk ↦ (hmap k).symm ▸ hk
  refine ⟨hx_div, hxHat_freq, hxHat_freq.mono fun _ h ↦ limsup_ofReal_eq_top_of_frequently_lt h,
    fun D hD ↦ hx_div.mono fun _ hω ↦ by
      simp_rw [ballGap_univ_rotJ hD.le]; exact hω.const_mul_atTop hD,
    fun D hD ↦ hxHat_freq.mono fun _ hω M ↦ ((hω (M / D)).mono fun _ hk ↦ by
      rw [ballGap_univ_rotJ hD.le]; exact (div_lt_iff₀' hD).mp hk),
    fun D hD ↦ hxHat_freq.mono fun _ hω ↦ limsup_ofReal_eq_top_of_frequently_lt fun M ↦
      (hω (M / D)).mono fun _ hk ↦ by rw [ballGap_univ_rotJ hD.le]; exact (div_lt_iff₀' hD).mp hk⟩

private lemma sseg_two_zero_hz_path {r : ℝ} (hr : 0 < r) {x0 : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x0 ≠ 0) :
    let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + r)
    let x := segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ (planarSampleOp 2 0)
      γ γ (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    ∀ᵐ ω ∂iidBitMeasure, ∀ᶠ (N : ℕ) in atTop,
      (N : ℝ) ^ (4 / 3 : ℝ) ≤ ‖planarToComplex (x N ω)‖ := by
  intro γ x; obtain ⟨C1, hC1_pos, hC1⟩ := abs_log_norm_ssegFactor_two_zero_le
  have hae := ae_eventually_Ico_martingale_le_mul_log (fun k (ω : ℕ → Fin 2) ↦ signOfIdx (ω k))
    (fun k ↦ ((measurable_of_finite signOfIdx).comp
      (measurable_iidBitFiltration_of_lt (Nat.lt_succ_self k))).stronglyMeasurable)
    (fun k ω ↦ signOfIdx_sq (ω k)) condExp_signOfIdx_iidBitFiltration hr 256 2
    (by norm_num : (0 : ℝ) < 1 / 12)
  filter_upwards [hae] with ω ⟨B, hB⟩
  refine eventually_rpow_four_thirds_of_log_step_lb hr (z := fun k ↦ planarToComplex (x k ω))
    (b := fun k ↦ ssegFactor 2 0 (signOfIdx (ω k)) (γ k) (γ k))
    (fun k ↦ by dsimp only [x]; rw [segIter_univ_succ, segExtrap_univ_eq]
                exact planarToComplex_ssegStep 2 0 (ω k) (γ k) (γ k) (x k ω))
    (by simpa [x] using (LinearEquiv.map_ne_zero_iff planarToComplex.toLinearEquiv).mpr hx0)
    (fun k ↦ ssegFactor_two_zero_ne_zero (signOfIdx_sq (ω k)) (γ k)) 256
    (B + C1 * ∑' k, (γ k) ^ 3) ?_
  filter_upwards [hB] with N hNB
  have hsum_step := Finset.sum_le_sum fun k (hk : k ∈ Finset.Ico 256 N) ↦ by
    have hbd := (hC1 (signOfIdx (ω k)) (signOfIdx_sq (ω k)) (γ k) (by positivity)
      (inv_sqrt_shift_le hr (Finset.mem_Ico.mp hk).1)).1
    have hsq : (γ k) ^ 2 = 1 / ((k : ℝ) + r) := by
      simp [γ, Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + r)]
    change -2 * (γ k * signOfIdx (ω k)) + (3 / 2) * (1 / ((k : ℝ) + r)) - C1 * (γ k) ^ 3 ≤
      Real.log ‖ssegFactor 2 0 (signOfIdx (ω k)) (γ k) (γ k)‖
    linarith [(abs_le.mp hbd).1, hsq]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
  have hcube := mul_le_mul_of_nonneg_left ((summable_inv_sqrt_cube hr).sum_le_tsum
    (Finset.Ico 256 N) fun _ _ ↦ by positivity) hC1_pos.le
  linarith

/-- Almost-sure unbounded divergence of `S-SEG` on `ℝ²` for `planarSampleOp 2 0` with
shifted non-square-summable step sizes `γ k = γ̂ k = 1 / √(k + r)` (`r > 0`) and `x0 ≠ 0`. -/
theorem same_sample_unbounded_divergence_nonzero_mean_shift
    {r : ℝ} (hr : 0 < r) {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let F_samp := planarSampleOp 2 0
    let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + r)
    let x := segIter X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    let xHat := segExtrap X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    meanOperator F_samp = rotJ ∧ GameTheory.IsMonotoneOperatorOn X rotJ ∧
      (∀ y, IsMintyVIPSol X rotJ y ↔ y = 0) ∧ IsUniformLipschitzOn X (Real.sqrt 5) F_samp ∧
      IsUnbiasedOracle iidBitMeasure iidBitFiltration rotJ F_samp x (fun k ω ↦ ω k) ∧
      (∀ᵐ ω ∂iidBitMeasure, Tendsto (fun k ↦ ‖x k ω‖) atTop atTop) ∧
      (∀ᵐ ω ∂iidBitMeasure, ∀ M : ℝ, ∃ᶠ k in atTop, M < ‖ergodicAvg (fun j ↦ xHat j ω) k‖) ∧
      (∀ᵐ ω ∂iidBitMeasure, Filter.limsup
        (fun k ↦ ENNReal.ofReal ‖ergodicAvg (fun j ↦ xHat j ω) k‖) atTop = ⊤) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitMeasure, Tendsto (fun k ↦ ballGap X rotJ 0 D (x k ω)) atTop atTop) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitMeasure,
        ∀ M : ℝ, ∃ᶠ k in atTop, M < ballGap X rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k)) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitMeasure, Filter.limsup
        (fun k ↦ ENNReal.ofReal (ballGap X rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k)))
        atTop = ⊤) := by
  intro X F_samp γ x xHat
  have hlip : IsUniformLipschitzOn X (Real.sqrt 5) F_samp := by
    have h := isUniformLipschitzOn_planarSampleOp 2 0
    rwa [show (2 : ℝ) ^ 2 + (1 + |(0 : ℝ)|) ^ 2 = 5 by norm_num] at h
  obtain ⟨C1, hC1_pos, hC1⟩ := abs_log_norm_ssegFactor_two_zero_le
  obtain ⟨C2, _, hC2⟩ := abs_arg_ssegFactor_two_zero_le
  exact ⟨meanOperator_planarSampleOp 2 0, isMonotoneOperatorOn_rotJ, isMintyVIPSol_univ_rotJ, hlip,
    isUnbiasedOracle_planarSampleOp_iidBitMeasure 2 0 γ γ x0,
    divergence_conclusions_of_complex_growth hr x xHat
      (fun k ω ↦ ssegFactor 2 0 (signOfIdx (ω k)) (γ k) (γ k))
      (fun k ω ↦ 1 - ↑(γ k) * (↑(2 * signOfIdx (ω k)) + Complex.I))
      (fun ω k ↦ by dsimp only [x]; rw [segIter_univ_succ, segExtrap_univ_eq]
                    exact planarToComplex_ssegStep 2 0 (ω k) (γ k) (γ k) (x k ω))
      (fun ω k ↦ by dsimp only [xHat]; rw [segExtrap_univ_eq, planarToComplex_extrapStep]
                    congr 2; push_cast; ring)
      (fun ω ↦ ⟨256, max C1 C2, lt_of_lt_of_le hC1_pos (le_max_left _ _), fun k hk ↦
        ⟨ssegFactor_two_zero_ne_zero (signOfIdx_sq (ω k)) (γ k),
          (hC1 _ (signOfIdx_sq _) (γ k) (by positivity) (inv_sqrt_shift_le hr hk)).2.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
          (hC2 _ (signOfIdx_sq _) (γ k) (by positivity) (inv_sqrt_shift_le hr hk)).2.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
          norm_and_abs_arg_extrapFactor_two_zero (signOfIdx_sq _) (by positivity)
            (inv_sqrt_shift_le hr hk)⟩⟩)
      (sseg_two_zero_hz_path hr hx0)⟩

/-- Almost-sure unbounded divergence of `S-SEG` on `ℝ²` with `planarSampleOp 2 0` (mean `rotJ`)
and step sizes `γ k = γ̂ k = 1 / √(k + 1)` for every `x0 ≠ 0`. -/
theorem same_sample_unbounded_divergence_nonzero_mean
    {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let F_samp := planarSampleOp 2 0
    let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)
    let x := segIter X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    let xHat := segExtrap X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    meanOperator F_samp = rotJ ∧ GameTheory.IsMonotoneOperatorOn X rotJ ∧
      (∀ y, IsMintyVIPSol X rotJ y ↔ y = 0) ∧ IsUniformLipschitzOn X (Real.sqrt 5) F_samp ∧
      IsUnbiasedOracle iidBitMeasure iidBitFiltration rotJ F_samp x (fun k ω ↦ ω k) ∧
      (∀ᵐ ω ∂iidBitMeasure, Tendsto (fun k ↦ ‖x k ω‖) atTop atTop) ∧
      (∀ᵐ ω ∂iidBitMeasure, ∀ M : ℝ, ∃ᶠ k in atTop, M < ‖ergodicAvg (fun j ↦ xHat j ω) k‖) ∧
      (∀ᵐ ω ∂iidBitMeasure, Filter.limsup
        (fun k ↦ ENNReal.ofReal ‖ergodicAvg (fun j ↦ xHat j ω) k‖) atTop = ⊤) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitMeasure, Tendsto (fun k ↦ ballGap X rotJ 0 D (x k ω)) atTop atTop) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitMeasure,
        ∀ M : ℝ, ∃ᶠ k in atTop, M < ballGap X rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k)) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitMeasure, Filter.limsup
        (fun k ↦ ENNReal.ofReal (ballGap X rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k)))
        atTop = ⊤) :=
  same_sample_unbounded_divergence_nonzero_mean_shift zero_lt_one hx0

private lemma iseg_two_zero_conv {r : ℝ} (hr : 0 < r) (x0 : EuclideanSpace ℝ (Fin 2)) :
    let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + r)
    let x := segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ (planarSampleOp 2 0)
      γ γ (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    ∀ᵐ ω ∂iidBitPairMeasure, Tendsto (fun k ↦ x k ω) atTop (𝓝 0) := by
  intro γ x; by_cases hx0 : x0 = 0
  · refine ae_of_all _ fun ω ↦ tendsto_const_nhds.congr fun k ↦ by
      induction k with
      | zero => simp [x, hx0]
      | succ k ih =>
        dsimp only [x] at ih ⊢
        rw [segIter_univ_succ, segExtrap_univ_eq, ← ih]; simp [planarSampleOp_zero_vec]
  · obtain ⟨C1, hC1_pos, hC1⟩ := abs_log_norm_isegFactor_two_zero_le
    obtain ⟨CH, hCH⟩ := harmonic_shift_bounds hr 256
    have hae_mart := ae_eventually_Ico_martingale_le_mul_log
      (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ signOfIdx (ω k).2)
      (fun k ↦ ((measurable_of_finite signOfIdx).comp
        (measurable_snd_iidBitPairFiltration_of_lt (Nat.lt_succ_self k))).stronglyMeasurable)
      (fun k ω ↦ signOfIdx_sq (ω k).2)
      (fun k ↦ (condExp_condExp_of_le (iidBitPairFiltration_le_half k)
          (iidBitPairHalfFiltration.le k)).symm.trans
        ((condExp_congr_ae (condExp_signOfIdx_snd_iidBitPairHalfFiltration k)).trans
          (by simp [condExp_zero]))) hr 256 (-2) (by norm_num : (0 : ℝ) < 1 / 2)
    have hae_mul := ae_eventually_Ico_sum_pair_le hr 256 4
      (fun p ↦ signOfIdx p.1 * signOfIdx p.2)
      (fun p ↦ by rw [mul_pow, signOfIdx_sq, signOfIdx_sq, one_mul]) (by norm_num)
    filter_upwards [hae_mart, hae_mul] with ω ⟨B1, hB1⟩ ⟨B2, hB2⟩
    let z : ℕ → ℂ := fun k ↦ planarToComplex (x k ω)
    let b : ℕ → ℂ := fun k ↦ isegFactor 2 0 (signOfIdx (ω k).1) (signOfIdx (ω k).2) (γ k) (γ k)
    have hz_step : ∀ k, z (k + 1) = b k * z k := fun k ↦ by
      dsimp only [z, x, b]; rw [segIter_univ_succ, segExtrap_univ_eq]
      exact planarToComplex_isegStep 2 0 (ω k).1 (ω k).2 (γ k) (γ k) (x k ω)
    have hb_ne : ∀ k, b k ≠ 0 :=
      fun k ↦ isegFactor_two_zero_ne_zero_all (signOfIdx_sq _) (signOfIdx_sq _) _
    have hz_ne := complex_seq_ne_zero
      (by simpa [z, x] using (LinearEquiv.map_ne_zero_iff planarToComplex.toLinearEquiv).mpr hx0)
      hz_step hb_ne
    let D0 : ℝ := Real.log ‖z 256‖ + B1 + (5 / 2) * CH + B2 + C1 * ∑' k, (γ k) ^ 3
    have hlog_z_bot : Tendsto (fun N : ℕ ↦ Real.log ‖z N‖) atTop atBot := by
      refine tendsto_atBot_mono' atTop ?_ (((Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop_of_neg
        (by norm_num : -(2 : ℝ) < 0)).atBot_add (tendsto_const_nhds (x := D0)))
      filter_upwards [eventually_ge_atTop 256, hB1, hB2] with N hN h1 h2
      have hsum_step := Finset.sum_le_sum fun k (hk : k ∈ Finset.Ico 256 N) ↦ by
        have hbd := (hC1 (signOfIdx (ω k).1) (signOfIdx (ω k).2) (signOfIdx_sq _) (signOfIdx_sq _)
          (γ k) (by positivity) (inv_sqrt_shift_le hr (Finset.mem_Ico.mp hk).1)).1
        have hsq : (γ k) ^ 2 = 1 / ((k : ℝ) + r) := by
          simp [γ, Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + r)]
        have heq : (-(5 / 2 : ℝ) + 4 * signOfIdx (ω k).1 * signOfIdx (ω k).2) * (γ k) ^ 2 =
            -(5 / 2) * (1 / ((k : ℝ) + r)) +
              4 * ((1 / ((k : ℝ) + r)) * (signOfIdx (ω k).1 * signOfIdx (ω k).2)) := by
          rw [hsq]; ring
        change Real.log ‖b k‖ ≤ -2 * ((1 / Real.sqrt ((k : ℝ) + r)) * signOfIdx (ω k).2) -
          (5 / 2) * (1 / ((k : ℝ) + r)) +
          4 * ((1 / ((k : ℝ) + r)) * (signOfIdx (ω k).1 * signOfIdx (ω k).2)) +
          C1 * (1 / Real.sqrt ((k : ℝ) + r)) ^ 3
        dsimp only [γ] at hbd hsq heq
        linarith [(abs_le.mp hbd).2, heq]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
      have hcube := mul_le_mul_of_nonneg_left ((summable_inv_sqrt_cube hr).sum_le_tsum
        (Finset.Ico 256 N) fun _ _ ↦ by positivity) hC1_pos.le
      have hre : (5 / 2 : ℝ) * (Real.log (N : ℝ) - CH) ≤
          (5 / 2) * ∑ k ∈ Finset.Ico 256 N, 1 / ((k : ℝ) + r) := by
        gcongr; exact hCH N (by omega) hN
      change Real.log ‖z N‖ ≤ -(2 : ℝ) * Real.log (N : ℝ) + D0
      rw [log_norm_telescope hz_step hz_ne hb_ne hN]; dsimp only [D0, γ] at *; linarith
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (((Real.tendsto_exp_atBot.comp hlog_z_bot).congr fun N ↦
        Real.exp_log (norm_pos_iff.mpr (hz_ne N))).congr fun N ↦ norm_planarToComplex (x N ω))

private lemma condExp_normSq_step_iidBitPairFiltration (f : Fin 2 × Fin 2 → ℝ) (c : ℝ)
    (hc : ∫ p : Fin 2 × Fin 2, f p ∂(fairBitMeasure.prod fairBitMeasure) = c)
    (k : ℕ) {xk xnext : (ℕ → Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hxk_meas : StronglyMeasurable[iidBitPairFiltration k] xk) (R : ℝ)
    (hxk_bdd : ∀ ω, ‖xk ω‖ ≤ R) (hstep : ∀ ω, ‖xnext ω‖ ^ 2 = f (ω k) * ‖xk ω‖ ^ 2) :
    iidBitPairMeasure[fun ω ↦ ‖xnext ω‖ ^ 2 | iidBitPairFiltration k]
      =ᵐ[iidBitPairMeasure] fun ω ↦ c * ‖xk ω‖ ^ 2 := by
  have hfn : (fun ω ↦ ‖xnext ω‖ ^ 2) = (fun ω ↦ f (ω k)) * (fun ω ↦ ‖xk ω‖ ^ 2) := funext hstep
  have hxk_sq : StronglyMeasurable[iidBitPairFiltration k] (fun ω ↦ ‖xk ω‖ ^ 2) :=
    hxk_meas.norm.pow 2
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |f p|)
  have hf_meas : StronglyMeasurable (fun ω : ℕ → Fin 2 × Fin 2 ↦ f (ω k)) :=
    ((measurable_of_finite f).comp (measurable_pi_apply k)).stronglyMeasurable
  have hf_bdd : ∀ (ω : ℕ → Fin 2 × Fin 2), ‖f (ω k)‖ ≤ M := fun ω ↦ by
    rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun p ↦ |f p|) (Finset.mem_univ (ω k))
  have hf_int : Integrable (fun ω ↦ f (ω k)) iidBitPairMeasure := integrable_bdd hf_meas hf_bdd
  have hprod_int : Integrable (fun ω ↦ f (ω k) * ‖xk ω‖ ^ 2) iidBitPairMeasure :=
    integrable_bdd (hf_meas.mul (hxk_sq.mono (iidBitPairFiltration.le k))) fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖xk ω‖)]
      exact mul_le_mul (hf_bdd ω) (pow_le_pow_left₀ (norm_nonneg _) (hxk_bdd ω) 2)
        (sq_nonneg _) (le_trans (norm_nonneg _) (hf_bdd ω))
  have hpull := condExp_mul_of_stronglyMeasurable_right hxk_sq hprod_int hf_int
  have hce := condExp_comp_iidBitPairFiltration (k := k) (X := fun _ ↦ ()) (f := fun _ p ↦ f p)
    measurable_const
    ((measurable_of_finite (Function.uncurry fun (_ : Unit) p ↦ f p)).stronglyMeasurable) hf_int
  rw [hfn]; filter_upwards [hpull, hce] with ω h1 h2
  rw [h1, Pi.mul_apply, h2, ← integral_prod_fairBitMeasure f, hc]

/-- Shifted-step-size version (`γ k = 1 / √(k + r)` for `r > 0`) of the I-SEG convergence vs.
increasing second moments comparison on the `(2, 0)` counterexample. -/
theorem iseg_converges_on_sseg_divergence_example_shift
    {r : ℝ} (hr : 0 < r) (x0 : EuclideanSpace ℝ (Fin 2)) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let F_samp := planarSampleOp 2 0
    let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + r)
    let x := segIter X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    let xHat := segExtrap X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    (∀ᵐ ω ∂iidBitPairMeasure, Tendsto (fun k ↦ x k ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂iidBitPairMeasure,
        Tendsto (fun k ↦ ergodicAvg (fun j ↦ xHat j ω) k) atTop (𝓝 0)) ∧
      (∀ k, iidBitPairMeasure[fun ω ↦ ‖x (k + 1) ω‖ ^ 2 | iidBitPairFiltration k]
        =ᵐ[iidBitPairMeasure] fun ω ↦ (1 + 3 * (γ k) ^ 2 + 25 * (γ k) ^ 4) * ‖x k ω‖ ^ 2) ∧
      (∀ k, ∫ ω, ‖x (k + 1) ω‖ ^ 2 ∂iidBitPairMeasure =
        (1 + 3 * (γ k) ^ 2 + 25 * (γ k) ^ 4) * ∫ ω, ‖x k ω‖ ^ 2 ∂iidBitPairMeasure) ∧
      (x0 ≠ 0 → ∀ k, ∫ ω, ‖x k ω‖ ^ 2 ∂iidBitPairMeasure <
        ∫ ω, ‖x (k + 1) ω‖ ^ 2 ∂iidBitPairMeasure) := by
  intro X F_samp γ x xHat
  have hx_conv := iseg_two_zero_conv hr x0
  have hxHat_conv :
      ∀ᵐ ω ∂iidBitPairMeasure, Tendsto (fun k ↦ ergodicAvg (fun j ↦ xHat j ω) k) atTop (𝓝 0) := by
    filter_upwards [hx_conv] with ω hω
    have hseq : Tendsto (fun k ↦ xHat k ω) atTop (𝓝 0) := by
      have hle : ∀ k, ‖xHat k ω‖ ≤ (1 + (1 / Real.sqrt r) * Real.sqrt 5) * ‖x k ω‖ := fun k ↦ by
        dsimp only [xHat]; rw [segExtrap_univ_eq]
        have hγ_le : |γ k| ≤ 1 / Real.sqrt r := by
          rw [abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hr)
            (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        have hstep := norm_planarSampleStep_le 2 0 (ω k).1 (γ k) (x k ω)
        rw [show (2 : ℝ) ^ 2 + (1 + |(0 : ℝ)|) ^ 2 = 5 by norm_num] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))
      have hmul : Tendsto (fun k ↦ (1 + (1 / Real.sqrt r) * Real.sqrt 5) * ‖x k ω‖)
          atTop (𝓝 0) := by dsimp only [x, X, F_samp, γ]; simpa using hω.norm.const_mul _
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hmul (fun _ ↦ norm_nonneg _) hle)
    simpa only [Function.comp_def, Filter.toeplitzTransform_cesaroKernel, Nat.cast_add,
      Nat.cast_one, ergodicAvg_def] using
      (Filter.isRegularMatrix_cesaroKernel.tendsto_toeplitzTransform hseq).comp
        (tendsto_add_atTop_nat 1)
  have hx_adp := stronglyAdapted_segIter_pair 2 0 γ γ x0
  have hcond : ∀ k, iidBitPairMeasure[fun ω ↦ ‖x (k + 1) ω‖ ^ 2 | iidBitPairFiltration k]
      =ᵐ[iidBitPairMeasure] fun ω ↦ (1 + 3 * (γ k) ^ 2 + 25 * (γ k) ^ 4) * ‖x k ω‖ ^ 2 :=
    fun k ↦ by
      obtain ⟨R, _, hR⟩ := segIter_univ_bound (ℕ → Fin 2 × Fin 2) 2 0 γ γ _ _ x0 k
      exact condExp_normSq_step_iidBitPairFiltration
        (fun p ↦ Complex.normSq (isegFactor 2 0 (signOfIdx p.1) (signOfIdx p.2) (γ k) (γ k)))
        (1 + 3 * (γ k) ^ 2 + 25 * (γ k) ^ 4) (mean_normSq_isegFactor_two_zero (γ k)) k
        (hx_adp k) R hR fun ω ↦ by
          dsimp only [x]; rw [← norm_planarToComplex, segIter_univ_succ, segExtrap_univ_eq,
            planarToComplex_isegStep, norm_mul, mul_pow, norm_planarToComplex,
            ← Complex.normSq_eq_norm_sq]
  have hint_eq : ∀ k, ∫ ω, ‖x (k + 1) ω‖ ^ 2 ∂iidBitPairMeasure =
      (1 + 3 * (γ k) ^ 2 + 25 * (γ k) ^ 4) * ∫ ω, ‖x k ω‖ ^ 2 ∂iidBitPairMeasure := fun k ↦ by
    rw [← integral_condExp (iidBitPairFiltration.le k), integral_congr_ae (hcond k),
      integral_const_mul]
  refine ⟨hx_conv, hxHat_conv, hcond, hint_eq, fun hx0 k ↦ ?_⟩
  have hint_pos : ∀ j, 0 < ∫ ω, ‖x j ω‖ ^ 2 ∂iidBitPairMeasure := fun j ↦ by
    induction j with
    | zero =>
      simp only [x, segIter_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact sq_pos_of_pos (norm_pos_iff.mpr hx0)
    | succ j ih => rw [hint_eq j]; exact mul_pos (by positivity) ih
  have hγ_pos : 0 < γ k := by positivity
  rw [hint_eq k]
  exact lt_mul_of_one_lt_left (hint_pos k) (by nlinarith [sq_pos_of_pos hγ_pos, pow_pos hγ_pos 4])

/-- I-SEG on the `(2, 0)` counterexample with `γ k = γ̂ k = 1 / √(k + 1)` converges almost surely
to `0` (both last iterate and ergodic average), despite strictly increasing second moments. -/
theorem iseg_converges_on_sseg_divergence_example (x0 : EuclideanSpace ℝ (Fin 2)) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let F_samp := planarSampleOp 2 0
    let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)
    let x := segIter X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    let xHat := segExtrap X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    (∀ᵐ ω ∂iidBitPairMeasure, Tendsto (fun k ↦ x k ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂iidBitPairMeasure,
        Tendsto (fun k ↦ ergodicAvg (fun j ↦ xHat j ω) k) atTop (𝓝 0)) ∧
      (∀ k, iidBitPairMeasure[fun ω ↦ ‖x (k + 1) ω‖ ^ 2 | iidBitPairFiltration k]
        =ᵐ[iidBitPairMeasure] fun ω ↦ (1 + 3 * (γ k) ^ 2 + 25 * (γ k) ^ 4) * ‖x k ω‖ ^ 2) ∧
      (∀ k, ∫ ω, ‖x (k + 1) ω‖ ^ 2 ∂iidBitPairMeasure =
        (1 + 3 * (γ k) ^ 2 + 25 * (γ k) ^ 4) * ∫ ω, ‖x k ω‖ ^ 2 ∂iidBitPairMeasure) ∧
      (x0 ≠ 0 → ∀ k, ∫ ω, ‖x k ω‖ ^ 2 ∂iidBitPairMeasure <
        ∫ ω, ‖x (k + 1) ω‖ ^ 2 ∂iidBitPairMeasure) :=
  iseg_converges_on_sseg_divergence_example_shift zero_lt_one x0

private lemma iseg_zero_two_hz_path {r : ℝ} (hr : 0 < r) {x0 : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x0 ≠ 0) :
    let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + r)
    let x := segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ (planarSampleOp 0 2)
      γ γ (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    ∀ᵐ ω ∂iidBitPairMeasure, ∀ᶠ (N : ℕ) in atTop,
      (N : ℝ) ^ (4 / 3 : ℝ) ≤ ‖planarToComplex (x N ω)‖ := by
  intro γ x; obtain ⟨C1, hC1_pos, hC1⟩ := abs_log_norm_isegFactor_zero_two_le
  have htail_sum : Summable (fun k : ℕ ↦ (γ k) ^ 4) :=
    (summable_inv_shift_sq hr).congr fun k ↦ by
      simp only [γ, one_div_pow]
      rw [show (Real.sqrt ((k : ℝ) + r)) ^ 4 = ((Real.sqrt ((k : ℝ) + r)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
  have hae_fst := ae_eventually_Ico_sum_pair_le hr 256 2 (fun p ↦ signOfIdx p.1)
    (fun p ↦ signOfIdx_sq p.1) (by norm_num)
  have hae_mul := ae_eventually_Ico_sum_pair_le hr 256 4 (fun p ↦ signOfIdx p.1 * signOfIdx p.2)
    (fun p ↦ by rw [mul_pow, signOfIdx_sq, signOfIdx_sq, one_mul]) (by norm_num)
  filter_upwards [hae_fst, hae_mul] with ω ⟨B1, hB1⟩ ⟨B2, hB2⟩
  refine eventually_rpow_four_thirds_of_log_step_lb hr (z := fun k ↦ planarToComplex (x k ω))
    (b := fun k ↦ isegFactor 0 2 (signOfIdx (ω k).1) (signOfIdx (ω k).2) (γ k) (γ k))
    (fun k ↦ by dsimp only [x]; rw [segIter_univ_succ, segExtrap_univ_eq]
                exact planarToComplex_isegStep 0 2 (ω k).1 (ω k).2 (γ k) (γ k) (x k ω))
    (by simpa [x] using (LinearEquiv.map_ne_zero_iff planarToComplex.toLinearEquiv).mpr hx0)
    (fun k ↦ isegFactor_zero_two_ne_zero (signOfIdx_sq (ω k).2)) 256
    (B1 + B2 + C1 * ∑' k, (γ k) ^ 4) ?_
  filter_upwards [eventually_ge_atTop 1, hB1, hB2] with N hN1 h1 h2
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hsum_step := Finset.sum_le_sum fun k (hk : k ∈ Finset.Ico 256 N) ↦ by
    have hbd := hC1 (signOfIdx (ω k).1) (signOfIdx (ω k).2) (signOfIdx_sq _) (signOfIdx_sq _)
      (γ k) (by positivity) (inv_sqrt_shift_le hr (Finset.mem_Ico.mp hk).1)
    have hsq : (γ k) ^ 2 = 1 / ((k : ℝ) + r) := by
      simp [γ, Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + r)]
    have heq : (3 / 2 - 2 * signOfIdx (ω k).1 -
        4 * signOfIdx (ω k).2 * signOfIdx (ω k).1) * (γ k) ^ 2 =
        (3 / 2) * (1 / ((k : ℝ) + r)) - 2 * ((1 / ((k : ℝ) + r)) * signOfIdx (ω k).1) -
          4 * ((1 / ((k : ℝ) + r)) * (signOfIdx (ω k).1 * signOfIdx (ω k).2)) := by
      rw [hsq]; ring
    change (3 / 2) * (1 / ((k : ℝ) + r)) - 2 * ((1 / ((k : ℝ) + r)) * signOfIdx (ω k).1) -
        4 * ((1 / ((k : ℝ) + r)) * (signOfIdx (ω k).1 * signOfIdx (ω k).2)) - C1 * (γ k) ^ 4 ≤
      Real.log ‖isegFactor 0 2 (signOfIdx (ω k).1) (signOfIdx (ω k).2) (γ k) (γ k)‖
    linarith [(abs_le.mp hbd).1, heq]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
  have hpow4 := mul_le_mul_of_nonneg_left (htail_sum.sum_le_tsum (Finset.Ico 256 N)
    fun _ _ ↦ by positivity) hC1_pos.le
  linarith

/-- Shifted-step-size (`γ k = 1 / √(k + r)` for any `r > 0`) `I-SEG` almost-sure unbounded
divergence on `ℝ²` with `planarSampleOp 0 2` (mean `rotJ`, generalized variance bound
`A = 4, σ = 0`). -/
theorem independent_sample_unbounded_divergence_generalized_variance_shift
    {r : ℝ} (hr : 0 < r) {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let F_samp := planarSampleOp 0 2
    let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + r)
    let x := segIter X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    let xHat := segExtrap X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    meanOperator F_samp = rotJ ∧ GameTheory.IsMonotoneOperatorOn X rotJ ∧
      (∀ y, IsMintyVIPSol X rotJ y ↔ y = 0) ∧ IsLipschitzOn X 1 rotJ ∧
      IsUnbiasedOracle iidBitPairMeasure iidBitPairFiltration rotJ F_samp x (fun k ω ↦ (ω k).1) ∧
      IsUnbiasedOracle iidBitPairMeasure iidBitPairHalfFiltration rotJ F_samp xHat
        (fun k ω ↦ (ω k).2) ∧
      HasGeneralizedVarianceBound iidBitPairMeasure iidBitPairFiltration rotJ F_samp x
        (fun k ω ↦ (ω k).1) 0 4 0 ∧
      HasGeneralizedVarianceBound iidBitPairMeasure iidBitPairHalfFiltration rotJ F_samp xHat
        (fun k ω ↦ (ω k).2) 0 4 0 ∧
      (∀ᵐ ω ∂iidBitPairMeasure, Tendsto (fun k ↦ ‖x k ω‖) atTop atTop) ∧
      (∀ᵐ ω ∂iidBitPairMeasure, ∀ M : ℝ, ∃ᶠ k in atTop, M < ‖ergodicAvg (fun j ↦ xHat j ω) k‖) ∧
      (∀ᵐ ω ∂iidBitPairMeasure, Filter.limsup
        (fun k ↦ ENNReal.ofReal ‖ergodicAvg (fun j ↦ xHat j ω) k‖) atTop = ⊤) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitPairMeasure, Tendsto (fun k ↦ ballGap X rotJ 0 D (x k ω)) atTop atTop) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitPairMeasure,
        ∀ M : ℝ, ∃ᶠ k in atTop, M < ballGap X rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k)) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitPairMeasure, Filter.limsup
        (fun k ↦ ENNReal.ofReal (ballGap X rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k)))
        atTop = ⊤) := by
  intro X F_samp γ x xHat
  obtain ⟨hunb1, hunb2⟩ := isUnbiasedOracle_planarSampleOp_iidBitPairMeasure 0 2 γ γ x0
  obtain ⟨C2, hC2_pos, hC2⟩ := abs_log_norm_isegFactor_zero_two_sq_le
  obtain ⟨C3, _, hC3⟩ := abs_arg_isegFactor_zero_two_le
  exact ⟨meanOperator_planarSampleOp 0 2, isMonotoneOperatorOn_rotJ, isMintyVIPSol_univ_rotJ,
    isLipschitzOn_rotJ, hunb1, hunb2,
    hasGeneralizedVarianceBound_zero_two (stronglyAdapted_segIter_pair 0 2 γ γ x0)
      (segIter_univ_bound (ℕ → Fin 2 × Fin 2) 0 2 γ γ _ _ x0) (fun k ω ↦ (ω k).1),
    hasGeneralizedVarianceBound_zero_two (stronglyAdapted_segExtrap_pair 0 2 γ γ x0)
      (segExtrap_univ_bound (ℕ → Fin 2 × Fin 2) 0 2 γ γ _ _ x0) (fun k ω ↦ (ω k).2),
    divergence_conclusions_of_complex_growth hr x xHat
      (fun k ω ↦ isegFactor 0 2 (signOfIdx (ω k).1) (signOfIdx (ω k).2) (γ k) (γ k))
      (fun k ω ↦ 1 - ↑(γ k) * (Complex.I * ↑(1 + 2 * signOfIdx (ω k).1)))
      (fun ω k ↦ by dsimp only [x]; rw [segIter_univ_succ, segExtrap_univ_eq]
                    exact planarToComplex_isegStep 0 2 (ω k).1 (ω k).2 (γ k) (γ k) (x k ω))
      (fun ω k ↦ by dsimp only [xHat]; rw [segExtrap_univ_eq, planarToComplex_extrapStep]
                    congr 2; push_cast; ring)
      (fun ω ↦ ⟨256, max C2 C3, lt_of_lt_of_le hC2_pos (le_max_left _ _), fun k hk ↦
        ⟨isegFactor_zero_two_ne_zero (signOfIdx_sq (ω k).2),
          (hC2 _ _ (signOfIdx_sq _) (signOfIdx_sq _) (γ k) (by positivity)
            (inv_sqrt_shift_le hr hk)).trans (mul_le_mul (le_max_left _ _) (by
              have h1 : γ k ≤ 1 := (inv_sqrt_shift_le hr hk).trans (by norm_num)
              nlinarith [show (0 : ℝ) ≤ γ k by positivity]) (by positivity) (by positivity)),
          (hC3 _ _ (signOfIdx_sq _) (signOfIdx_sq _) (γ k) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
          norm_and_abs_arg_extrapFactor_zero_two (signOfIdx_sq _) (by positivity)
            (inv_sqrt_shift_le hr hk)⟩⟩)
      (iseg_zero_two_hz_path hr hx0)⟩

/-- Almost-sure unbounded divergence of `I-SEG` on `ℝ²` with `planarSampleOp 0 2` (mean `rotJ`,
generalized variance bound `A = 4, σ = 0`) and step sizes `γ k = γ̂ k = 1 / √(k + 1)` for every
`x0 ≠ 0`. -/
theorem independent_sample_unbounded_divergence_generalized_variance
    {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let F_samp := planarSampleOp 0 2
    let γ : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)
    let x := segIter X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    let xHat := segExtrap X Set.univ_nonempty isComplete_univ convex_univ F_samp γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    meanOperator F_samp = rotJ ∧ GameTheory.IsMonotoneOperatorOn X rotJ ∧
      (∀ y, IsMintyVIPSol X rotJ y ↔ y = 0) ∧ IsLipschitzOn X 1 rotJ ∧
      IsUnbiasedOracle iidBitPairMeasure iidBitPairFiltration rotJ F_samp x (fun k ω ↦ (ω k).1) ∧
      IsUnbiasedOracle iidBitPairMeasure iidBitPairHalfFiltration rotJ F_samp xHat
        (fun k ω ↦ (ω k).2) ∧
      HasGeneralizedVarianceBound iidBitPairMeasure iidBitPairFiltration rotJ F_samp x
        (fun k ω ↦ (ω k).1) 0 4 0 ∧
      HasGeneralizedVarianceBound iidBitPairMeasure iidBitPairHalfFiltration rotJ F_samp xHat
        (fun k ω ↦ (ω k).2) 0 4 0 ∧
      (∀ᵐ ω ∂iidBitPairMeasure, Tendsto (fun k ↦ ‖x k ω‖) atTop atTop) ∧
      (∀ᵐ ω ∂iidBitPairMeasure, ∀ M : ℝ, ∃ᶠ k in atTop, M < ‖ergodicAvg (fun j ↦ xHat j ω) k‖) ∧
      (∀ᵐ ω ∂iidBitPairMeasure, Filter.limsup
        (fun k ↦ ENNReal.ofReal ‖ergodicAvg (fun j ↦ xHat j ω) k‖) atTop = ⊤) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitPairMeasure, Tendsto (fun k ↦ ballGap X rotJ 0 D (x k ω)) atTop atTop) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitPairMeasure,
        ∀ M : ℝ, ∃ᶠ k in atTop, M < ballGap X rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k)) ∧
      (∀ D > 0, ∀ᵐ ω ∂iidBitPairMeasure, Filter.limsup
        (fun k ↦ ENNReal.ofReal (ballGap X rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k)))
        atTop = ⊤) :=
  independent_sample_unbounded_divergence_generalized_variance_shift zero_lt_one hx0

end MainTheorems

end Papers.arxiv_2608_06182

end
