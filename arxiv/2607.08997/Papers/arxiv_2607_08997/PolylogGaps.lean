module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenghan Zang, "Improved lower bounds of
   the time complexity of shellsort", arXiv:2607.08997, https://arxiv.org/abs/2607.08997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2607_08997.DiophantineBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Polylogarithmic Shellsort Complexity, Theorem 6 Repair, and Truncated Pratt Counterexample

Formalizes Theorem 6 of Zhenghan Zang, *Improved lower bounds of the time complexity of
shellsort* (`arXiv:2607.08997`, Section 2, `main.tex:246-252`), including:

- `theorem_six_repaired`: the lower bound `l_{N, s_N} = Ω(N / (log N)^μ)` (with implied
  constant independent of `ε`) established by the proof on `main.tex:250-252`.
- `hSort_preserves_isStepSorted`: Knuth's fundamental Shellsort invariant (`h`-sorting
  preserves `m`-sortedness).
- `truncatedPrattSeq`, `truncatedPrattSeq_worstCase_bigO`, and
  `theorem_six_literal_counterexample`: an explicit truncated 3-smooth (Pratt) gap sequence
  achieving `O(N (log N)^2)` worst-case Shellsort swaps while having maximum gap
  `≤ N / log N = o(N / (log log N)^2)`, refuting the literal `(log log N)^μ` denominator
  printed in Theorem 6 (`main.tex:247`) and the abstract (`main.tex:19`).
- `main_theorems_nonvacuous`: concrete intended-domain joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2607_08997

open Filter

/-! ### Asymptotic Helpers for Theorem 6 -/

private theorem eventually_log_rpow_le_linear (μ c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ μ ≤ c * (N : ℝ) := by
  have hlo : (fun x : ℝ ↦ Real.log x ^ μ) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop μ zero_lt_one
  have hev := tendsto_natCast_atTop_atTop.eventually (hlo.bound hc)
  filter_upwards [hev, Filter.eventually_ge_atTop 3] with N hN hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 : ‖Real.log (N : ℝ) ^ μ‖ = Real.log (N : ℝ) ^ μ :=
    Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _)
  have h2 : ‖(N : ℝ) ^ (1 : ℝ)‖ = (N : ℝ) := by
    rw [Real.rpow_one, Real.norm_of_nonneg hNpos.le]
  simpa [h1, h2] using hN

private theorem tendsto_log_natCast : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_log_natCast :
    Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast

private theorem eventually_log_log_rpow_le_log (p c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, Real.log (Real.log (N : ℝ)) ^ p ≤ c * Real.log (N : ℝ) := by
  have hlo : (fun x : ℝ ↦ Real.log x ^ p) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop p zero_lt_one
  have hev := tendsto_log_natCast.eventually (hlo.bound hc)
  filter_upwards [hev, tendsto_log_natCast.eventually_gt_atTop 1,
    tendsto_log_log_natCast.eventually_gt_atTop 0] with N hN hlog1 hll0
  have h1 : ‖Real.log (Real.log (N : ℝ)) ^ p‖ = Real.log (Real.log (N : ℝ)) ^ p :=
    Real.norm_of_nonneg (Real.rpow_nonneg hll0.le _)
  have h2 : ‖Real.log (N : ℝ) ^ (1 : ℝ)‖ = Real.log (N : ℝ) := by
    rw [Real.rpow_one, Real.norm_of_nonneg (by linarith only [hlog1])]
  rw [h1, h2] at hN
  exact hN

/-! ### Theorem 6 (Repaired, Matching Proof on `main.tex:250-252`) -/

private theorem filter_lt_of_pairwise_le {L : List ℕ} {N : ℕ}
    (hpair : L.Pairwise (· > ·)) (hle : ∀ s ∈ L, s ≤ N) :
    L.filter (· < N) = L ∨ ∃ t : List ℕ, L = N :: t ∧ L.filter (· < N) = t := by
  cases L with
  | nil => left; rfl
  | cons h t =>
    rcases List.pairwise_cons.mp hpair with ⟨hgt, _⟩
    have ht_lt : ∀ s ∈ t, s < N := fun s hs ↦
      lt_of_lt_of_le (hgt s hs) (hle h (List.mem_cons_self ..))
    have ht_filt : t.filter (· < N) = t :=
      List.filter_eq_self.mpr (fun s hs ↦ decide_eq_true (ht_lt s hs))
    rcases lt_or_eq_of_le (hle h (List.mem_cons_self ..)) with hh_lt | rfl
    · left
      simp [hh_lt, ht_filt]
    · right
      refine ⟨t, rfl, ?_⟩
      simp [ht_filt]

private theorem rpow_sub_inv_le_div_log_rpow {N : ℕ} {t μ ε : ℝ}
    (hN1 : (1 : ℝ) < Real.log (N : ℝ)) (hll : 0 < Real.log (Real.log (N : ℝ)))
    (hμ : 0 < μ) (hε : 0 < ε) (ht_pos : 0 < t)
    (ht_le : t ≤ Real.log (N : ℝ) / ((2 * μ + ε) * Real.log (Real.log (N : ℝ)))) :
    (N : ℝ) ^ (1 - 1 / (2 * t)) ≤ (N : ℝ) / Real.log (N : ℝ) ^ (μ + ε / 2) := by
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    by_contra hle
    push Not at hle
    have : Real.log (N : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg N) hle
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdenom_pos : 0 < (2 * μ + ε) * Real.log (Real.log (N : ℝ)) := by positivity
  have hexp_ge : (μ + ε / 2) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ 1 / (2 * t) := by
    have hmul : t * ((2 * μ + ε) * Real.log (Real.log (N : ℝ))) ≤ Real.log (N : ℝ) :=
      (le_div_iff₀ hdenom_pos).mp ht_le
    rw [div_le_div_iff₀ hlog_pos (by positivity)]
    linarith
  have hexp_le : 1 - 1 / (2 * t) ≤
      1 - (μ + ε / 2) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by linarith
  have hstep1 : (N : ℝ) ^ (1 - 1 / (2 * t)) ≤
      (N : ℝ) ^ (1 - (μ + ε / 2) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN_gt1.le hexp_le
  have hrhs_eq : (N : ℝ) ^ (1 - (μ + ε / 2) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) =
      (N : ℝ) / Real.log (N : ℝ) ^ (μ + ε / 2) := by
    rw [Real.rpow_sub hN_pos, Real.rpow_one, Real.rpow_def_of_pos hN_pos,
      Real.rpow_def_of_pos hlog_pos]
    congr 2
    rw [mul_div_cancel₀ _ hlog_pos.ne', mul_comm]
  rwa [hrhs_eq] at hstep1

/-- **Theorem 6 (repaired, matching the proof on `main.tex:250-252`)**: let `(L_i)` be a sequence
of strictly decreasing gap sequences (ending in `1`) where every term of `L_i` is at most `i`.
If `max_σ T(N, σ, L_N) = O(N (log N)^μ)` for a fixed `μ > 0` (generalizing `μ ≥ 1`), then there
exists `C > 0` (independent of `ε`) such that for every `ε > 0`, eventually
`s_N = ⌊log N / ((2μ + ε) log log N)⌋` satisfies `1 ≤ s_N ≤ (L N).length` and the `s_N`-th term
`l_{N, s_N}` obeys `l_{N, s_N} ≥ C * N / (log N)^μ`. -/
public theorem theorem_six_repaired
    (L : ℕ → List ℕ)
    (hL : ∀ i, 1 ≤ i → IsGapSeq (L i) ∧ ∀ s ∈ L i, s ≤ i)
    {μ : ℝ} (hμ : 0 < μ)
    (hbigO : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (worstCaseSwaps N (L N) : ℝ) ≤ K * (N : ℝ) * (Real.log (N : ℝ)) ^ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      let sN := Nat.floor (Real.log (N : ℝ) / ((2 * μ + ε) * Real.log (Real.log (N : ℝ))))
      ∃ (hs1 : 1 ≤ sN) (hslen : sN ≤ (L N).length),
        C * ((N : ℝ) / (Real.log (N : ℝ)) ^ μ) ≤ ((L N)[sN - 1]'(by omega) : ℝ) := by
  obtain ⟨C₁, hC₁, hthm5⟩ := theorem_five
  obtain ⟨K, hK, hK_ev⟩ := hbigO
  refine ⟨C₁ / (2 * K), by positivity, fun ε hε ↦ ?_⟩
  have hev_quad := eventually_log_rpow_le_linear μ (1 / (4 * K)) (by positivity)
  have hev_lin := eventually_log_rpow_le_linear μ (C₁ / (4 * K)) (by positivity)
  have hev_ll := eventually_log_log_rpow_le_log 1 (1 / (4 * (2 * μ + ε))) (by positivity)
  have hev_eps : ∀ᶠ N : ℕ in atTop, 4 * K / C₁ ≤ Real.log (N : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp
      tendsto_log_natCast).eventually_ge_atTop _
  filter_upwards [hK_ev, hev_quad, hev_lin, hev_ll, hev_eps, Filter.eventually_ge_atTop 5,
    tendsto_log_natCast.eventually_gt_atTop 1,
    tendsto_log_log_natCast.eventually_gt_atTop 0] with
      N hKN hquad hlin hll heps hN5 hlog1 hll0
  have hN4 : 4 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogμ_pos : 0 < Real.log (N : ℝ) ^ μ := Real.rpow_pos_of_pos hlog_pos _
  set sN : ℕ := Nat.floor (Real.log (N : ℝ) / ((2 * μ + ε) * Real.log (Real.log (N : ℝ))))
  have hsN_ge3 : 3 ≤ sN := by
    have h1 : Real.log (Real.log (N : ℝ)) ≤ 1 / (4 * (2 * μ + ε)) * Real.log (N : ℝ) := by
      simpa [Real.rpow_one] using hll
    have hdenom_pos : 0 < (2 * μ + ε) * Real.log (Real.log (N : ℝ)) := by positivity
    have h4 : (4 : ℝ) ≤ Real.log (N : ℝ) / ((2 * μ + ε) * Real.log (Real.log (N : ℝ))) := by
      rw [le_div_iff₀ hdenom_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (2 * μ + ε))
      have hcancel : 4 * (2 * μ + ε) * (1 / (4 * (2 * μ + ε)) * Real.log (N : ℝ)) =
          Real.log (N : ℝ) := by
        have hne : (2 * μ + ε) ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have : 3 ≤ Nat.floor (Real.log (N : ℝ) / ((2 * μ + ε) * Real.log (Real.log (N : ℝ)))) :=
      Nat.le_floor (by norm_num; linarith)
    exact this
  have hsN_le_ratio : (sN : ℝ) ≤
      Real.log (N : ℝ) / ((2 * μ + ε) * Real.log (Real.log (N : ℝ))) :=
    Nat.floor_le (by positivity)
  have htail_small :
      1 + (N : ℝ) / Real.log (N : ℝ) ^ (μ + ε / 2) ≤
        C₁ / (2 * K) * ((N : ℝ) / Real.log (N : ℝ) ^ μ) := by
    have h1 : 1 ≤ C₁ / (4 * K) * ((N : ℝ) / Real.log (N : ℝ) ^ μ) := by
      rw [show C₁ / (4 * K) * ((N : ℝ) / Real.log (N : ℝ) ^ μ) =
          (C₁ / (4 * K) * (N : ℝ)) / Real.log (N : ℝ) ^ μ by ring,
        le_div_iff₀ hlogμ_pos, one_mul]
      exact hlin
    have h2 : (N : ℝ) / Real.log (N : ℝ) ^ (μ + ε / 2) ≤
        C₁ / (4 * K) * ((N : ℝ) / Real.log (N : ℝ) ^ μ) := by
      rw [Real.rpow_add hlog_pos, ← div_div]
      have hinv : 1 / Real.log (N : ℝ) ^ (ε / 2) ≤ C₁ / (4 * K) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _) (by positivity), one_mul]
        have := mul_le_mul_of_nonneg_left heps hC₁.le
        rwa [mul_div_cancel₀ _ hC₁.ne'] at this
      have hmul := mul_le_mul_of_nonneg_left hinv
        (div_nonneg hN_pos.le hlogμ_pos.le)
      linarith [show (N : ℝ) / Real.log (N : ℝ) ^ μ / Real.log (N : ℝ) ^ (ε / 2) =
        (N : ℝ) / Real.log (N : ℝ) ^ μ * (1 / Real.log (N : ℝ) ^ (ε / 2)) by ring]
    have hsum_eq : C₁ / (4 * K) * ((N : ℝ) / Real.log (N : ℝ) ^ μ) +
        C₁ / (4 * K) * ((N : ℝ) / Real.log (N : ℝ) ^ μ) =
        C₁ / (2 * K) * ((N : ℝ) / Real.log (N : ℝ) ^ μ) := by ring
    linarith
  -- Filter out any leading gap equal to `N`
  obtain ⟨hLN_gap, hLN_le⟩ := hL N (by omega)
  set L' : List ℕ := (L N).filter (· < N)
  have hL'_gap : IsGapSeq L' := hLN_gap.filter_lt (by omega)
  have hL'_worst : ∀ σ : Equiv.Perm (Fin N),
      (shellsortSwaps N σ L' : ℝ) ≤ K * (N : ℝ) * Real.log (N : ℝ) ^ μ := by
    intro σ
    rw [shellsortSwaps_filter_lt]
    exact le_trans (Nat.cast_le.mpr (shellsortSwaps_le_worstCaseSwaps N σ (L N))) hKN
  have hL'_ge2 : 2 ≤ L'.length := by
    by_contra hlt2
    have hlen1 : L'.length = 1 := by
      have hpos : 0 < L'.length := List.length_pos_iff.mpr hL'_gap.ne_nil
      omega
    have hL'_eq : L' = [1] := by
      cases hcases : L' with
      | nil => exact absurd hcases hL'_gap.ne_nil
      | cons a t =>
        cases t with
        | nil =>
          have h1 := hL'_gap.getLast_eq_one
          simp [hcases] at h1
          simp [h1]
        | cons _ _ => simp [hcases] at hlen1
    have hrev := hL'_worst Fin.revPerm
    rw [hL'_eq, shellsortSwaps_singleton_one_revPerm] at hrev
    have htri : (N : ℝ) * (N : ℝ) / 4 < ((N * (N - 1) / 2 : ℕ) : ℝ) := by
      have hnat : N * N < 4 * (N * (N - 1) / 2) := by
        have hmul : 2 * (N * (N - 1) / 2) = N * (N - 1) := by
          have heven : 2 ∣ N * (N - 1) := by
            rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact ⟨k * (N - 1), by rw [hk]; ring⟩
            · have hsub1 : N - 1 = 2 * k := by omega
              exact ⟨N * k, by rw [hsub1]; ring⟩
          exact Nat.mul_div_cancel' heven
        have hsub : N * (N - 1) + N = N * N := by
          calc N * (N - 1) + N = N * (N - 1 + 1) := by ring
            _ = N * N := by rw [Nat.sub_add_cancel (by omega)]
        have h2N : 2 * N < N * N := by nlinarith
        have h4eq : 4 * (N * (N - 1) / 2) = 2 * (N * (N - 1)) := by omega
        omega
      have hcast : ((N * N : ℕ) : ℝ) < ((4 * (N * (N - 1) / 2) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
      push_cast at hcast
      linarith
    have hup : K * (N : ℝ) * Real.log (N : ℝ) ^ μ ≤ (N : ℝ) * (N : ℝ) / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ K * (N : ℝ))
      have h2 : K * (N : ℝ) * (1 / (4 * K) * (N : ℝ)) = (N : ℝ) * (N : ℝ) / 4 := by
        field_simp [hK.ne']
      linarith
    linarith
  obtain ⟨σ, hσ⟩ := hthm5 N hN4 L' hL'_gap hL'_ge2
  have hden_pos : 0 < minGapDenom N L' hL'_ge2 := minGapDenom_pos hL'_gap hL'_ge2
  have hden_gt : C₁ / K * ((N : ℝ) / Real.log (N : ℝ) ^ μ) < minGapDenom N L' hL'_ge2 := by
    have hlt := lt_of_lt_of_le hσ (hL'_worst σ)
    rw [div_lt_iff₀ hden_pos, mul_comm (K * (N : ℝ) * Real.log (N : ℝ) ^ μ)] at hlt
    have hmul : C₁ * (N : ℝ) ^ 2 =
        (C₁ / K * ((N : ℝ) / Real.log (N : ℝ) ^ μ)) * (K * (N : ℝ) * Real.log (N : ℝ) ^ μ) := by
      field_simp [hK.ne', hlogμ_pos.ne']
    rw [hmul] at hlt
    exact lt_of_mul_lt_mul_right hlt (by positivity)
  have hdouble : C₁ / K * ((N : ℝ) / Real.log (N : ℝ) ^ μ) =
      2 * (C₁ / (2 * K) * ((N : ℝ) / Real.log (N : ℝ) ^ μ)) := by ring
  -- Show `sN ≤ (L N).length`
  have hslen : sN ≤ (L N).length := by
    by_contra hlt_len
    push Not at hlt_len
    have hL'_le : L'.length ≤ (L N).length := List.length_filter_le _ _
    set s_last : Fin (L'.length - 1) := ⟨L'.length - 2, by omega⟩
    have hle_den := minGapDenom_le N L' hL'_ge2 s_last
    have hlast_val : L'[s_last.1 + 1]'(by omega) = 1 := by
      have h1 := hL'_gap.getLast_eq_one
      rw [List.getLast_eq_getElem] at h1
      simpa [s_last, show L'.length - 2 + 1 = L'.length - 1 by omega] using h1
    rw [hlast_val, Nat.cast_one] at hle_den
    have ht_le : ((s_last.1 + 1 : ℕ) : ℝ) ≤
        Real.log (N : ℝ) / ((2 * μ + ε) * Real.log (Real.log (N : ℝ))) := by
      have hnat : s_last.1 + 1 ≤ sN := by simp [s_last]; omega
      exact le_trans (Nat.cast_le.mpr hnat) hsN_le_ratio
    have hpow := rpow_sub_inv_le_div_log_rpow hlog1 hll0 hμ hε
      (Nat.cast_pos.mpr (by omega : 0 < s_last.1 + 1)) ht_le
    have hpos_C : 0 < C₁ / (2 * K) * ((N : ℝ) / Real.log (N : ℝ) ^ μ) := by positivity
    linarith
  refine ⟨by omega, hslen, ?_⟩
  -- Pick the matching index in `L'` whose `(s + 1)`-th entry equals `(L N)[sN - 1]`
  have hex_bound : ∃ t : ℕ, 1 ≤ t ∧ t ≤ sN ∧
      minGapDenom N L' hL'_ge2 ≤
        ((L N)[sN - 1]'(by omega) : ℝ) + (N : ℝ) ^ (1 - 1 / (2 * (t : ℝ))) := by
    rcases filter_lt_of_pairwise_le hLN_gap.pairwise_gt hLN_le with heq | ⟨tail, hLN_eq, hL'_eq⟩
    · refine ⟨sN - 1, by omega, by omega, ?_⟩
      have hlt' : sN - 2 < L'.length - 1 := by simp [L', heq]; omega
      have hle_den := minGapDenom_le N L' hL'_ge2 ⟨sN - 2, hlt'⟩
      have hidx : sN - 2 + 1 = sN - 1 := by omega
      simpa only [L', heq, hidx] using hle_den
    · refine ⟨sN - 2, by omega, by omega, ?_⟩
      have hlen_tail : L'.length = (L N).length - 1 := by
        simp [L', hL'_eq, hLN_eq]
      have hlt' : sN - 3 < L'.length - 1 := by omega
      have hle_den := minGapDenom_le N L' hL'_ge2 ⟨sN - 3, hlt'⟩
      have hidx : sN - 3 + 1 = sN - 2 := by omega
      have hget : L'[sN - 3 + 1]'(by omega) = (L N)[sN - 1]'(by omega) := by
        have h1 : L'[sN - 2]'(by omega) =
            tail[sN - 2]'(by simp [L', hL'_eq] at hlen_tail; omega) := by
          simp [L', hL'_eq]
        have h2 : (L N)[sN - 1]'(by omega) =
            tail[sN - 2]'(by simp [L', hL'_eq] at hlen_tail; omega) := by
          simp [hLN_eq, show sN - 1 = (sN - 2) + 1 by omega]
        simpa [hidx] using h1.trans h2.symm
      rw [hget] at hle_den
      simpa only [hidx] using hle_den
  obtain ⟨t, ht1, ht_le_sN, hmin_le⟩ := hex_bound
  have hpow := rpow_sub_inv_le_div_log_rpow hlog1 hll0 hμ hε
    (Nat.cast_pos.mpr ht1) (le_trans (Nat.cast_le.mpr ht_le_sN) hsN_le_ratio)
  linarith

/-! ### Knuth's Fundamental Shellsort Invariant (`h`-Sorting Preserves `m`-Sortedness) -/

private theorem applySwaps_card_le_mod_eq {N h : ℕ} (σ : Equiv.Perm (Fin N))
    (sw : List (Swap N)) (hsw : ∀ s ∈ sw, s.dist = h) (r : ℕ) (v : Fin N) :
    (Finset.univ.filter (fun i : Fin N ↦ i.1 % h = r ∧ applySwaps σ sw i ≤ v)).card =
      (Finset.univ.filter (fun i : Fin N ↦ i.1 % h = r ∧ σ i ≤ v)).card := by
  induction sw generalizing σ with
  | nil => simp
  | cons s sw ih =>
    rw [applySwaps_cons, ih (s.apply σ) (fun t ht ↦ hsw t (List.mem_cons_of_mem _ ht))]
    have hs : s.j.1 - s.i.1 = h := s.dist_eq_sub.symm.trans (hsw s (List.mem_cons_self ..))
    have hs_add : s.i.1 + h = s.j.1 := by
      have : s.i.1 < s.j.1 := s.lt
      omega
    set e : Equiv.Perm (Fin N) := Equiv.swap s.i s.j
    have hmod_e : ∀ x : Fin N, (e x).1 % h = x.1 % h := by
      intro x
      by_cases hxi : x = s.i
      · subst hxi; simp only [e, Equiv.swap_apply_left]; rw [← hs_add]; simp
      · by_cases hxj : x = s.j
        · subst hxj; simp only [e, Equiv.swap_apply_right]; rw [← hs_add]; simp
        · simp [e, Equiv.swap_apply_of_ne_of_ne hxi hxj]
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨by rw [hmod_e]; exact hx.1, ?_⟩
      simpa [Swap.apply_eq_mul, e] using hx.2
    · intro x₁ _ x₂ _ heq; exact e.injective heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e y, ?_, Equiv.swap_apply_self ..⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [hmod_e]; exact hy.1, ?_⟩
      simpa [Swap.apply_eq_mul, e, Equiv.swap_apply_self] using hy.2

private theorem isStepSorted_le_iff_div_lt_card {N h : ℕ} (hh : 0 < h)
    {τ : Equiv.Perm (Fin N)} (hsort : IsStepSorted h τ) (i v : Fin N) :
    τ i ≤ v ↔ i.1 / h <
      (Finset.univ.filter (fun x : Fin N ↦ x.1 % h = i.1 % h ∧ τ x ≤ v)).card := by
  set S := Finset.univ.filter (fun x : Fin N ↦ x.1 % h = i.1 % h ∧ τ x ≤ v)
  constructor
  · intro hle
    have hsub : (Finset.range (i.1 / h + 1)).image (fun q ↦
        if hq : q * h + i.1 % h < N then ⟨q * h + i.1 % h, hq⟩ else i) ⊆ S := by
      intro x hx
      obtain ⟨q, hq_mem, rfl⟩ := Finset.mem_image.mp hx
      have hq_le : q ≤ i.1 / h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_mem)
      have hdiv := Nat.div_add_mod i.1 h
      have hle_i : q * h + i.1 % h ≤ i.1 := by nlinarith
      have hlt_N : q * h + i.1 % h < N := lt_of_le_of_lt hle_i i.2
      simp only [hlt_N, ↓reduceDIte, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [Nat.mul_add_mod_self_right, Nat.mod_mod], ?_⟩
      rcases lt_or_eq_of_le hle_i with hlt_i | heq_i
      · have hdiff : i.1 - (q * h + i.1 % h) = (i.1 / h - q) * h := by
          have h1 : q * h ≤ (i.1 / h) * h := Nat.mul_le_mul_right h hq_le
          have h2 : h * (i.1 / h) = (i.1 / h) * h := Nat.mul_comm _ _
          rw [Nat.sub_mul]
          omega
        exact le_trans (hsort.le (Fin.lt_def.mpr hlt_i) (by rw [hdiff, Nat.mul_mod_left])) hle
      · have : (⟨q * h + i.1 % h, hlt_N⟩ : Fin N) = i := Fin.ext heq_i
        rwa [this]
    have hinj : Set.InjOn (fun q ↦
        if hq : q * h + i.1 % h < N then ⟨q * h + i.1 % h, hq⟩ else i)
        (Finset.range (i.1 / h + 1) : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hdiv := Nat.div_add_mod i.1 h
      have h1 : q₁ * h + i.1 % h < N :=
        lt_of_le_of_lt (by nlinarith [Nat.lt_succ_iff.mp (Finset.mem_range.mp hq₁)]) i.2
      have h2 : q₂ * h + i.1 % h < N :=
        lt_of_le_of_lt (by nlinarith [Nat.lt_succ_iff.mp (Finset.mem_range.mp hq₂)]) i.2
      simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      nlinarith
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    omega
  · intro hlt_card
    by_contra hnot
    have hgt : v < τ i := not_le.mp hnot
    have hsub : S.image (fun x : Fin N ↦ x.1 / h) ⊆ Finset.range (i.1 / h) := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_range]
      have hlt_x : x < i := by
        by_contra hge
        have hle_x : i ≤ x := not_lt.mp hge
        rcases lt_or_eq_of_le hle_x with hlt_ix | rfl
        · have hdiv_i := Nat.div_add_mod i.1 h
          have hdiv_x := Nat.div_add_mod x.1 h
          have hdiff : x.1 - i.1 = h * (x.1 / h - i.1 / h) := by
            have : i.1 / h ≤ x.1 / h := by nlinarith [Nat.lt_iff_add_one_le.mp hlt_ix]
            rw [Nat.mul_sub_left_distrib]; omega
          have := hsort.le hlt_ix (by rw [hdiff, Nat.mul_mod_right])
          exact not_lt_of_ge (le_trans this hx.2) hgt
        · exact not_lt_of_ge hx.2 hgt
      have hdiv_i := Nat.div_add_mod i.1 h
      have hdiv_x := Nat.div_add_mod x.1 h
      have : x.1 < i.1 := hlt_x
      nlinarith
    have hinj : Set.InjOn (fun x : Fin N ↦ x.1 / h) (S : Set (Fin N)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have h1 := Nat.div_add_mod x₁.1 h
      have h2 := Nat.div_add_mod x₂.1 h
      exact Fin.ext (by nlinarith)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    omega

/-- **Knuth's Shellsort invariant**: `h`-sorting an `m`-sorted permutation preserves `m`-sortedness
(`0 < h`). -/
public theorem hSort_preserves_isStepSorted {N h m : ℕ} (hh : 0 < h)
    {σ : Equiv.Perm (Fin N)} (hm : IsStepSorted m σ) :
    IsStepSorted m (hSort N h σ).1 := by
  set σ' := (hSort N h σ).1
  have hsort' : IsStepSorted h σ' := hSort_isStepSorted N h hh σ
  have hcard_eq : ∀ (r : ℕ) (v : Fin N),
      (Finset.univ.filter (fun x : Fin N ↦ x.1 % h = r ∧ σ' x ≤ v)).card =
        (Finset.univ.filter (fun x : Fin N ↦ x.1 % h = r ∧ σ x ≤ v)).card := by
    intro r v
    have h1 := applySwaps_card_le_mod_eq σ (hSort N h σ).2 (hSort_swaps_dist N h σ) r v
    rwa [hSort_applySwaps] at h1
  refine IsStepSorted.mk (fun i₁ i₂ hlt hmod_m ↦ ?_)
  set v : Fin N := σ' i₂
  set d : ℕ := i₂.1 - i₁.1
  have hd_add : i₁.1 + d = i₂.1 := Nat.add_sub_of_le (le_of_lt hlt)
  have hk_le : i₁.1 / h ≤ i₂.1 / h := Nat.div_le_div_right (le_of_lt hlt)
  have hk2_lt : i₂.1 / h <
      (Finset.univ.filter (fun x : Fin N ↦ x.1 % h = i₂.1 % h ∧ σ x ≤ v)).card := by
    rw [← hcard_eq]
    exact (isStepSorted_le_iff_div_lt_card hh hsort' i₂ v).mp le_rfl
  rw [isStepSorted_le_iff_div_lt_card hh hsort' i₁ v, hcard_eq]
  set S₂ := Finset.univ.filter (fun x : Fin N ↦ x.1 % h = i₂.1 % h ∧ σ x ≤ v)
  set S₁ := Finset.univ.filter (fun x : Fin N ↦ x.1 % h = i₁.1 % h ∧ σ x ≤ v)
  set A := S₂.filter (fun x : Fin N ↦ x.1 / h < i₂.1 / h - i₁.1 / h)
  set B := S₂.filter (fun x : Fin N ↦ ¬ (x.1 / h < i₂.1 / h - i₁.1 / h))
  have hAB : A.card + B.card = S₂.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hA_le : A.card ≤ i₂.1 / h - i₁.1 / h := by
    have hsub : A.image (fun x : Fin N ↦ x.1 / h) ⊆ Finset.range (i₂.1 / h - i₁.1 / h) := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    have hinj : Set.InjOn (fun x : Fin N ↦ x.1 / h) (A : Set (Fin N)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2.1
      have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2.1
      have h1 := Nat.div_add_mod x₁.1 h
      have h2 := Nat.div_add_mod x₂.1 h
      exact Fin.ext (by nlinarith)
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  have hB_le : B.card ≤ S₁.card := by
    refine Finset.card_le_card_of_injOn
      (fun x : Fin N ↦ ⟨x.1 - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.2⟩) ?_ ?_
    · intro x hx
      simp only [B, S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      obtain ⟨⟨hx_mod, hx_le⟩, hx_div⟩ := hx
      have hdiv1 := Nat.div_add_mod i₁.1 h
      have hdiv2 := Nat.div_add_mod i₂.1 h
      have hdivx := Nat.div_add_mod x.1 h
      have hx_ge_d : d ≤ x.1 := by
        have hsub_mul : h * (i₂.1 / h - i₁.1 / h) = h * (i₂.1 / h) - h * (i₁.1 / h) :=
          Nat.mul_sub_left_distrib h _ _
        have : h * (i₂.1 / h - i₁.1 / h) ≤ h * (x.1 / h) := Nat.mul_le_mul_left h hx_div
        omega
      have hy_mod : (x.1 - d) % h = i₁.1 % h := by
        have hrel : x.1 - d = h * (x.1 / h - (i₂.1 / h - i₁.1 / h)) + i₁.1 % h := by
          have hsub1 : h * (i₂.1 / h - i₁.1 / h) = h * (i₂.1 / h) - h * (i₁.1 / h) :=
            Nat.mul_sub_left_distrib h _ _
          have hsub2 : h * (x.1 / h - (i₂.1 / h - i₁.1 / h)) =
              h * (x.1 / h) - h * (i₂.1 / h - i₁.1 / h) :=
            Nat.mul_sub_left_distrib h _ _
          have hle1 : h * (i₁.1 / h) ≤ h * (i₂.1 / h) := Nat.mul_le_mul_left h hk_le
          have hle2 : h * (i₂.1 / h - i₁.1 / h) ≤ h * (x.1 / h) := Nat.mul_le_mul_left h hx_div
          omega
        rw [hrel, Nat.mul_add_mod, Nat.mod_mod]
      have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
      have hy_lt : (⟨x.1 - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.2⟩ : Fin N) < x :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hy_diff : x.1 - (x.1 - d) = d := by omega
      have hy_val : σ ⟨x.1 - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.2⟩ ≤ v :=
        le_trans (hm.le hy_lt (by dsimp; rw [hy_diff]; exact hmod_m)) hx_le
      simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy_mod, hy_val⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [B, S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, not_lt] at hx₁ hx₂
      have hdiv1 := Nat.div_add_mod i₁.1 h
      have hdiv2 := Nat.div_add_mod i₂.1 h
      have hdivx1 := Nat.div_add_mod x₁.1 h
      have hdivx2 := Nat.div_add_mod x₂.1 h
      have hsub_mul : h * (i₂.1 / h - i₁.1 / h) = h * (i₂.1 / h) - h * (i₁.1 / h) :=
        Nat.mul_sub_left_distrib h _ _
      have h1 : d ≤ x₁.1 := by
        have := Nat.mul_le_mul_left h hx₁.2; omega
      have h2 : d ≤ x₂.1 := by
        have := Nat.mul_le_mul_left h hx₂.2; omega
      have hval : x₁.1 - d = x₂.1 - d := Fin.mk.inj heq
      exact Fin.ext (by omega)
  omega

/-! ### Truncated Pratt (`3`-Smooth) Gap Sequence and Counterexample to Literal Theorem 6 -/

/-- Truncation bound `B_N = max 1 (N / max 2 ⌈log N⌉)` for the truncated Pratt sequence. -/
public noncomputable def prattBound (N : ℕ) : ℕ :=
  max 1 (N / max 2 (Nat.ceil (Real.log (N : ℝ))))

/-- The finite set of `3`-smooth numbers `2^p * 3^q ≤ B`. -/
public def smooth3Set (B : ℕ) : Finset ℕ :=
  ((Finset.range (Nat.log 2 B + 1) ×ˢ Finset.range (Nat.log 3 B + 1)).image
    (fun pq : ℕ × ℕ ↦ 2 ^ pq.1 * 3 ^ pq.2)).filter (· ≤ B)

/-- The truncated Pratt gap sequence for array size `N`: all `3`-smooth numbers `≤ prattBound N`
sorted in strictly decreasing order. -/
public noncomputable def truncatedPrattSeq (N : ℕ) : List ℕ :=
  (smooth3Set (prattBound N)).sort (· ≥ ·)

private theorem mem_smooth3Set_of_pow {B p q : ℕ} (hle : 2 ^ p * 3 ^ q ≤ B) :
    2 ^ p * 3 ^ q ∈ smooth3Set B := by
  have hp : p ≤ Nat.log 2 B :=
    Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hle)
  have hq : q ≤ Nat.log 3 B :=
    Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hle)
  simp only [smooth3Set, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨(p, q), ⟨Nat.lt_succ_of_le hp, Nat.lt_succ_of_le hq⟩, rfl⟩, hle⟩

private theorem smooth3Set_one_mem {B : ℕ} (hB : 1 ≤ B) : 1 ∈ smooth3Set B := by
  simpa using mem_smooth3Set_of_pow (B := B) (p := 0) (q := 0) (by simpa using hB)

private theorem smooth3Set_pos_le {B h : ℕ} (hh : h ∈ smooth3Set B) : 1 ≤ h ∧ h ≤ B := by
  simp only [smooth3Set, Finset.mem_filter, Finset.mem_image] at hh
  obtain ⟨⟨⟨p, q⟩, _, rfl⟩, hle⟩ := hh
  exact ⟨Nat.succ_le_of_lt (by positivity), hle⟩

private theorem smooth3Set_mul_two {B h : ℕ} (hh : h ∈ smooth3Set B) (hle : 2 * h ≤ B) :
    2 * h ∈ smooth3Set B := by
  simp only [smooth3Set, Finset.mem_filter, Finset.mem_image] at hh
  obtain ⟨⟨⟨p, q⟩, _, rfl⟩, _⟩ := hh
  have heq : 2 * (2 ^ p * 3 ^ q) = 2 ^ (p + 1) * 3 ^ q := by ring
  rw [heq] at hle ⊢
  exact mem_smooth3Set_of_pow hle

private theorem smooth3Set_mul_three {B h : ℕ} (hh : h ∈ smooth3Set B) (hle : 3 * h ≤ B) :
    3 * h ∈ smooth3Set B := by
  simp only [smooth3Set, Finset.mem_filter, Finset.mem_image] at hh
  obtain ⟨⟨⟨p, q⟩, _, rfl⟩, _⟩ := hh
  have heq : 3 * (2 ^ p * 3 ^ q) = 2 ^ p * 3 ^ (q + 1) := by ring
  rw [heq] at hle ⊢
  exact mem_smooth3Set_of_pow hle

private theorem smooth3Set_card_le (B : ℕ) :
    (smooth3Set B).card ≤ (Nat.log 2 B + 1) * (Nat.log 3 B + 1) := by
  unfold smooth3Set
  calc (((Finset.range (Nat.log 2 B + 1) ×ˢ Finset.range (Nat.log 3 B + 1)).image _).filter _).card
      ≤ ((Finset.range (Nat.log 2 B + 1) ×ˢ Finset.range (Nat.log 3 B + 1)).image _).card :=
        Finset.card_filter_le _ _
    _ ≤ (Finset.range (Nat.log 2 B + 1) ×ˢ Finset.range (Nat.log 3 B + 1)).card :=
        Finset.card_image_le
    _ = (Nat.log 2 B + 1) * (Nat.log 3 B + 1) := by simp

private theorem smooth3Set_top_card_le (B : ℕ) :
    ((smooth3Set B).filter (fun h ↦ B < 3 * h)).card ≤ Nat.log 2 B + 1 := by
  set T := (smooth3Set B).filter (fun h ↦ B < 3 * h)
  have hsub : T.image (fun h ↦ h.factorization 2) ⊆ Finset.range (Nat.log 2 B + 1) := by
    intro p hp
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hp
    have hhS := (Finset.mem_filter.mp hh).1
    obtain ⟨hpos, hleB⟩ := smooth3Set_pos_le hhS
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_log_of_pow_le (by norm_num)
      (le_trans (Nat.le_of_dvd hpos (Nat.ordProj_dvd h 2)) hleB)
  have hinj : Set.InjOn (fun h ↦ h.factorization 2) (T : Set ℕ) := by
    intro h₁ hh₁ h₂ hh₂ hfac
    have h₁S := (Finset.mem_filter.mp hh₁).1
    have h₁T := (Finset.mem_filter.mp hh₁).2
    have h₂S := (Finset.mem_filter.mp hh₂).1
    have h₂T := (Finset.mem_filter.mp hh₂).2
    simp only [smooth3Set, Finset.mem_filter, Finset.mem_image] at h₁S h₂S
    obtain ⟨⟨⟨p₁, q₁⟩, _, rfl⟩, h₁le⟩ := h₁S
    obtain ⟨⟨⟨p₂, q₂⟩, _, rfl⟩, h₂le⟩ := h₂S
    have hval : ∀ p q : ℕ, (2 ^ p * 3 ^ q).factorization 2 = p := by
      intro p q
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
      omega
    have hp_eq : p₁ = p₂ := by
      rw [← hval p₁ q₁, ← hval p₂ q₂]
      exact hfac
    subst hp_eq
    have h₁T' : B < 3 * (2 ^ p₁ * 3 ^ q₁) := by simpa using h₁T
    have h₂T' : B < 3 * (2 ^ p₁ * 3 ^ q₂) := by simpa using h₂T
    have h₁le' : 2 ^ p₁ * 3 ^ q₁ ≤ B := by simpa using h₁le
    have h₂le' : 2 ^ p₁ * 3 ^ q₂ ≤ B := by simpa using h₂le
    have hq_eq : q₁ = q₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h3 : 3 * (2 ^ p₁ * 3 ^ q₁) ≤ 2 ^ p₁ * 3 ^ q₂ := by
          have : 3 ^ (q₁ + 1) ≤ 3 ^ q₂ := Nat.pow_le_pow_right (by norm_num) hlt
          calc 3 * (2 ^ p₁ * 3 ^ q₁) = 2 ^ p₁ * 3 ^ (q₁ + 1) := by ring
            _ ≤ 2 ^ p₁ * 3 ^ q₂ := Nat.mul_le_mul_left _ this
        omega
      · have h3 : 3 * (2 ^ p₁ * 3 ^ q₂) ≤ 2 ^ p₁ * 3 ^ q₁ := by
          have : 3 ^ (q₂ + 1) ≤ 3 ^ q₁ := Nat.pow_le_pow_right (by norm_num) hgt
          calc 3 * (2 ^ p₁ * 3 ^ q₂) = 2 ^ p₁ * 3 ^ (q₂ + 1) := by ring
            _ ≤ 2 ^ p₁ * 3 ^ q₁ := Nat.mul_le_mul_left _ this
        omega
    subst hq_eq
    rfl
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard

private theorem smooth3Set_card_ge_log2 {B : ℕ} (hB : 1 ≤ B) :
    Nat.log 2 B + 1 ≤ (smooth3Set B).card := by
  have hsub : (Finset.range (Nat.log 2 B + 1)).image (fun p ↦ 2 ^ p) ⊆ smooth3Set B := by
    intro h hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    have hp_le : p ≤ Nat.log 2 B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hle : 2 ^ p ≤ B := Nat.pow_le_of_le_log (by omega) hp_le
    simpa using mem_smooth3Set_of_pow (B := B) (p := p) (q := 0) (by simpa using hle)
  have hinj : Set.InjOn (fun p ↦ 2 ^ p) (Finset.range (Nat.log 2 B + 1) : Set ℕ) :=
    fun _ _ _ _ h ↦ Nat.pow_right_injective (by norm_num) h
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard

/-- For every `N ≥ 1`, `truncatedPrattSeq N` is a strictly decreasing gap sequence with all
terms `≤ N` (and `< N` whenever `N ≥ 2`). -/
public theorem truncatedPrattSeq_isGapSeq {N : ℕ} (hN : 1 ≤ N) :
    IsGapSeq (truncatedPrattSeq N) ∧ ∀ s ∈ truncatedPrattSeq N, s ≤ N := by
  have hB1 : 1 ≤ prattBound N := le_max_left _ _
  have hB_le_N : prattBound N ≤ N := by
    unfold prattBound
    exact max_le hN (Nat.div_le_self N _)
  have hnodup : (truncatedPrattSeq N).Nodup := Finset.sort_nodup _ _
  have hpair_ge : (truncatedPrattSeq N).Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
  have hpair_gt : (truncatedPrattSeq N).Pairwise (· > ·) := by
    have h := List.Pairwise.and hpair_ge (List.nodup_iff_pairwise_ne.mp hnodup)
    exact h.imp (fun ⟨hge, hne⟩ ↦ lt_of_le_of_ne hge (Ne.symm hne))
  have h1_mem : 1 ∈ truncatedPrattSeq N :=
    (Finset.mem_sort (· ≥ ·)).mpr (smooth3Set_one_mem hB1)
  have hne : truncatedPrattSeq N ≠ [] := List.ne_nil_of_mem h1_mem
  have hlast : (truncatedPrattSeq N).getLast? = some 1 := by
    rw [List.getLast?_eq_some_getLast hne]
    congr 1
    have hmem_last : (truncatedPrattSeq N).getLast hne ∈ smooth3Set (prattBound N) :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getLast_mem hne)
    have hge1 : 1 ≤ (truncatedPrattSeq N).getLast hne := (smooth3Set_pos_le hmem_last).1
    by_contra hne1
    obtain ⟨k, hk, hk1⟩ := List.getElem_of_mem h1_mem
    have hlt_idx : k < (truncatedPrattSeq N).length - 1 := by
      by_contra hge
      have hkeq : k = (truncatedPrattSeq N).length - 1 := by omega
      have : (truncatedPrattSeq N).getLast hne = 1 := by
        rw [List.getLast_eq_getElem]; simpa [hkeq] using hk1
      exact hne1 this
    have hgt := List.pairwise_iff_getElem.mp hpair_gt k ((truncatedPrattSeq N).length - 1) hk
      (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) hlt_idx
    rw [hk1, ← List.getLast_eq_getElem hne] at hgt
    omega
  refine ⟨IsGapSeq.mk hpair_gt hlast, fun s hs ↦ ?_⟩
  exact le_trans (smooth3Set_pos_le ((Finset.mem_sort (· ≥ ·)).mp hs)).2 hB_le_N

private theorem shellsortSwaps_pratt_aux {N B : ℕ} (hB_le : B ≤ N) :
    ∀ (pre rest : List ℕ) (σ : Equiv.Perm (Fin N)),
      (∀ s ∈ rest, s ∈ smooth3Set B) →
      (∀ g ∈ pre, IsStepSorted g σ) →
      (∀ g ∈ smooth3Set B, g ∈ pre ∨ g ∈ rest) →
      rest.Pairwise (· > ·) →
      (shellsortSwaps N σ rest : ℝ) ≤
        (rest.length : ℝ) * (N : ℝ) +
          ((rest.filter (fun h ↦ decide (B < 3 * h))).length : ℝ) *
            (3 * (N : ℝ) ^ 2 / (B : ℝ)) := by
  intro pre rest
  induction rest generalizing pre with
  | nil =>
    intro σ _ _ _ _
    simp [shellsortSwaps_nil]
  | cons h rest ih =>
    intro σ hrest_mem hsorted hcover hpair
    rcases List.pairwise_cons.mp hpair with ⟨hhead_gt, hpair_rest⟩
    have hh_mem : h ∈ smooth3Set B := hrest_mem h (List.mem_cons_self ..)
    obtain ⟨hh_pos, hh_le_B⟩ := smooth3Set_pos_le hh_mem
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrec := ih (h :: pre) (hSort N h σ).1
      (fun s hs ↦ hrest_mem s (List.mem_cons_of_mem _ hs))
      (fun g hg ↦ by
        rcases List.mem_cons.mp hg with hgh | hg'
        · rw [hgh]; exact hSort_isStepSorted N h hh_pos σ
        · exact hSort_preserves_isStepSorted hh_pos (hsorted g hg'))
      (fun g hg ↦ by
        rcases hcover g hg with hgp | hgr
        · exact Or.inl (List.mem_cons_of_mem _ hgp)
        · rcases List.mem_cons.mp hgr with rfl | hgr'
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr hgr')
      hpair_rest
    have hgt_in_pre : ∀ g ∈ smooth3Set B, h < g → g ∈ pre := by
      intro g hg hlt
      rcases hcover g hg with hgp | hgr
      · exact hgp
      · exfalso
        rcases List.mem_cons.mp hgr with rfl | hgr'
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hhead_gt g hgr')
    rw [shellsortSwaps_cons, Nat.cast_add, hSort_swaps_length_eq_hInversions N h hh_pos σ]
    by_cases htop : B < 3 * h
    · have hinv : (hInversions N h σ : ℝ) ≤ 3 * (N : ℝ) ^ 2 / (B : ℝ) := by
        have h1 := hInversions_le_div_bound hh_pos (le_trans hh_le_B hB_le) σ
        have h2 : (N : ℝ) ^ 2 / (h : ℝ) ≤ 3 * (N : ℝ) ^ 2 / (B : ℝ) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hh_pos) hB_pos]
          have h3 : (B : ℝ) < 3 * (h : ℝ) := by exact_mod_cast htop
          nlinarith [sq_nonneg (N : ℝ)]
        exact le_trans h1 h2
      have hfilt : ((h :: rest).filter (fun x ↦ decide (B < 3 * x))).length =
          (rest.filter (fun x ↦ decide (B < 3 * x))).length + 1 := by
        simp [htop]
      rw [hfilt, List.length_cons]
      push_cast
      linarith
    · have h3le : 3 * h ≤ B := not_lt.mp htop
      have h2le : 2 * h ≤ B := by omega
      have h2pre : 2 * h ∈ pre := hgt_in_pre (2 * h) (smooth3Set_mul_two hh_mem h2le) (by omega)
      have h3pre : 3 * h ∈ pre := hgt_in_pre (3 * h) (smooth3Set_mul_three hh_mem h3le) (by omega)
      have hinv : (hInversions N h σ : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (hInversions_le_of_two_three_sorted hh_pos (hsorted _ h2pre)
          (hsorted _ h3pre))
      have hfilt : ((h :: rest).filter (fun x ↦ decide (B < 3 * x))).length =
          (rest.filter (fun x ↦ decide (B < 3 * x))).length := by
        simp [htop]
      rw [hfilt, List.length_cons]
      push_cast
      linarith

/-- Worst-case Shellsort time complexity for `truncatedPrattSeq N` is `O(N (log N)^2)`. -/
public theorem truncatedPrattSeq_worstCase_bigO :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (worstCaseSwaps N (truncatedPrattSeq N) : ℝ) ≤
        K * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) := by
  refine ⟨100, by norm_num, ?_⟩
  have hev_lin := eventually_log_rpow_le_linear 1 (1 / 4) (by norm_num)
  filter_upwards [hev_lin, Filter.eventually_ge_atTop 16,
    tendsto_log_natCast.eventually_ge_atTop 2] with N hlin hN16 hlog2
  obtain ⟨σ, hσ_eq⟩ := exists_shellsortSwaps_eq_worstCaseSwaps N (truncatedPrattSeq N)
  rw [← hσ_eq]
  set B : ℕ := prattBound N
  have hB_le_N : B ≤ N := max_le (by omega) (Nat.div_le_self N _)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlin1 : Real.log (N : ℝ) ≤ 1 / 4 * (N : ℝ) := by simpa [Real.rpow_one] using hlin
  set d : ℕ := max 2 (Nat.ceil (Real.log (N : ℝ)))
  have hd_pos : 0 < d := by positivity
  have hd_le : (d : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hceil_le : (Nat.ceil (Real.log (N : ℝ)) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      linarith [Nat.ceil_lt_add_one hlog_pos.le]
    simp only [d, Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith) hceil_le
  have hB_lower : (N : ℝ) / (4 * Real.log (N : ℝ)) ≤ (B : ℝ) := by
    have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hd_le_half : (d : ℝ) ≤ (N : ℝ) / 2 := by linarith only [hd_le, hlin1]
    have hdiv_ge : (N : ℝ) / (2 * (d : ℝ)) ≤ ((N / d : ℕ) : ℝ) := by
      have hrem : N < (N / d + 1) * d := by
        simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N hd_pos
      have hcast : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
        have := Nat.cast_lt (α := ℝ).mpr hrem
        push_cast at this; exact this
      have hnd_ge1 : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by
        have hdN : (d : ℝ) ≤ (N : ℝ) := by linarith only [hd_le_half, hN_pos]
        have : d ≤ N := by exact_mod_cast hdN
        exact Nat.one_le_cast.mpr ((Nat.le_div_iff_mul_le hd_pos).mpr (by simpa using this))
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hcast, hnd_ge1, hd_rpos]
    have h1 : (N : ℝ) / (4 * Real.log (N : ℝ)) ≤ (N : ℝ) / (2 * (d : ℝ)) :=
      div_le_div_of_nonneg_left hN_pos.le (by positivity) (by linarith only [hd_le])
    have h2 : ((N / d : ℕ) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (le_max_right 1 (N / d))
    exact le_trans h1 (le_trans hdiv_ge h2)
  have hlog2_le : ((Nat.log 2 B : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 B) ≤ (N : ℝ) := by
      have h1 : 2 ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast le_trans h1 hB_le_N
    have hlog_le := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog_le
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 B)]
  have hlog3_le : ((Nat.log 3 B : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hle : Nat.log 3 B ≤ Nat.log 2 B := Nat.log_anti_left (by norm_num) (by norm_num)
    exact le_trans (Nat.cast_le.mpr hle) hlog2_le
  have hgap := (truncatedPrattSeq_isGapSeq (by omega : 1 ≤ N)).1
  have hmain := shellsortSwaps_pratt_aux (N := N) (B := B) hB_le_N [] (truncatedPrattSeq N) σ
    (fun s hs ↦ (Finset.mem_sort (· ≥ ·)).mp hs)
    (fun _ h ↦ by simp at h)
    (fun g hg ↦ Or.inr ((Finset.mem_sort (· ≥ ·)).mpr hg))
    hgap.pairwise_gt
  have hlen_eq : (truncatedPrattSeq N).length = (smooth3Set B).card := Finset.length_sort _
  have hfilt_eq : ((truncatedPrattSeq N).filter (fun h ↦ decide (B < 3 * h))).length =
      ((smooth3Set B).filter (fun h ↦ B < 3 * h)).card := by
    have hnodup : ((truncatedPrattSeq N).filter (fun h ↦ decide (B < 3 * h))).Nodup :=
      (Finset.sort_nodup _ _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext x
    simp [truncatedPrattSeq, B]
  have hlen_le : ((truncatedPrattSeq N).length : ℝ) ≤ 9 * Real.log (N : ℝ) ^ 2 := by
    rw [hlen_eq]
    have hcard : ((smooth3Set B).card : ℝ) ≤
        ((Nat.log 2 B : ℝ) + 1) * ((Nat.log 3 B : ℝ) + 1) := by
      have := Nat.cast_le (α := ℝ).mpr (smooth3Set_card_le B)
      push_cast at this; exact this
    have h1 : (Nat.log 2 B : ℝ) + 1 ≤ 3 * Real.log (N : ℝ) := by linarith
    have h2 : (Nat.log 3 B : ℝ) + 1 ≤ 3 * Real.log (N : ℝ) := by linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 B), Nat.cast_nonneg (α := ℝ) (Nat.log 3 B)]
  have htop_le : (((truncatedPrattSeq N).filter (fun h ↦ decide (B < 3 * h))).length : ℝ) ≤
      3 * Real.log (N : ℝ) := by
    rw [hfilt_eq]
    have hcard : (((smooth3Set B).filter (fun h ↦ B < 3 * h)).card : ℝ) ≤
        (Nat.log 2 B : ℝ) + 1 := by
      have := Nat.cast_le (α := ℝ).mpr (smooth3Set_top_card_le B)
      push_cast at this; exact this
    linarith
  have hdivB_le : 3 * (N : ℝ) ^ 2 / (B : ℝ) ≤ 12 * (N : ℝ) * Real.log (N : ℝ) := by
    have hB_rpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_ge1
    rw [div_le_iff₀ hB_rpos]
    have h1 := mul_le_mul_of_nonneg_left hB_lower
      (by positivity : 0 ≤ 12 * (N : ℝ) * Real.log (N : ℝ))
    have h2 : 12 * (N : ℝ) * Real.log (N : ℝ) * ((N : ℝ) / (4 * Real.log (N : ℝ))) =
        3 * (N : ℝ) ^ 2 := by
      field_simp [hlog_pos.ne']
      ring
    linarith
  have hrpow2 : Real.log (N : ℝ) ^ (2 : ℝ) = Real.log (N : ℝ) ^ (2 : ℕ) :=
    Real.rpow_natCast _ 2
  rw [hrpow2]
  have hterm1 : ((truncatedPrattSeq N).length : ℝ) * (N : ℝ) ≤
      9 * (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
    nlinarith [hlen_le, hN_pos]
  have hterm2 : (((truncatedPrattSeq N).filter (fun h ↦ decide (B < 3 * h))).length : ℝ) *
      (3 * (N : ℝ) ^ 2 / (B : ℝ)) ≤ 36 * (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
    have hnn1 : 0 ≤ (((truncatedPrattSeq N).filter (fun h ↦ decide (B < 3 * h))).length : ℝ) :=
      Nat.cast_nonneg _
    have hnn2 : 0 ≤ 3 * (N : ℝ) ^ 2 / (B : ℝ) := by positivity
    calc (((truncatedPrattSeq N).filter (fun h ↦ decide (B < 3 * h))).length : ℝ) *
          (3 * (N : ℝ) ^ 2 / (B : ℝ))
        ≤ (3 * Real.log (N : ℝ)) * (12 * (N : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul htop_le hdivB_le hnn2 (by positivity)
      _ = 36 * (N : ℝ) * Real.log (N : ℝ) ^ 2 := by ring
  nlinarith [sq_nonneg (Real.log (N : ℝ))]

/-- **Counterexample to the literal `(log log N)^μ` conclusion of Theorem 6** (`main.tex:246-248`):
for `μ = 2 ≥ 1` and `ε = 1 > 0`, `truncatedPrattSeq` satisfies all hypotheses of Theorem 6
(strictly decreasing gap sequences with terms `< N` for `N ≥ 2` and `≤ N` for `N ≥ 1`, and
worst-case Shellsort time `O(N (log N)^2)`), yet for every constant `C > 0` and every `N₀`,
there exists `N ≥ N₀` with `1 ≤ s_N ≤ (truncatedPrattSeq N).length` such that
`l_{N, s_N} < C * N / (log log N)^2`. -/
public theorem theorem_six_literal_counterexample :
    ∃ (L : ℕ → List ℕ) (μ : ℝ),
      1 ≤ μ ∧
      (∀ i, 1 ≤ i → IsGapSeq (L i) ∧ ∀ s ∈ L i, s ≤ i) ∧
      (∀ i, 2 ≤ i → ∀ s ∈ L i, s < i) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
        (worstCaseSwaps N (L N) : ℝ) ≤ K * (N : ℝ) * (Real.log (N : ℝ)) ^ μ) ∧
      ∀ (C : ℝ), 0 < C → ∀ (N₀ : ℕ), ∃ N : ℕ, N₀ ≤ N ∧
        let sN := Nat.floor (Real.log (N : ℝ) / ((2 * μ + 1) * Real.log (Real.log (N : ℝ))))
        ∃ (hs1 : 1 ≤ sN) (hslen : sN ≤ (L N).length),
          ((L N)[sN - 1]'(by omega) : ℝ) <
            C * ((N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ μ) := by
  refine ⟨truncatedPrattSeq, 2, by norm_num,
    fun i hi ↦ truncatedPrattSeq_isGapSeq hi, ?_, truncatedPrattSeq_worstCase_bigO, ?_⟩
  · intro i hi s hs
    have hleB := (smooth3Set_pos_le ((Finset.mem_sort (· ≥ ·)).mp hs)).2
    have hB_lt : prattBound i < i := by
      unfold prattBound
      have hdiv : i / max 2 (Nat.ceil (Real.log (i : ℝ))) < i :=
        Nat.div_lt_self (by omega) (lt_of_lt_of_le (by norm_num) (le_max_left 2 _))
      exact max_lt (by omega) hdiv
    exact lt_of_le_of_lt hleB hB_lt
  · intro C hC N₀
    have hev_ll2 := eventually_log_log_rpow_le_log 2 (C / 2) (by positivity)
    have hev_ll1 := eventually_log_log_rpow_le_log 1 (1 / 10) (by norm_num)
    have hev_lin := eventually_log_rpow_le_linear 1 (1 / 4) (by norm_num)
    have hev_sqrt := eventually_log_rpow_le_linear 2 (1 / 16) (by norm_num)
    have hev : ∀ᶠ N : ℕ in atTop,
        N₀ ≤ N ∧ 16 ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧ 1 ≤ Real.log (Real.log (N : ℝ)) ∧
        Real.log (Real.log (N : ℝ)) ^ (2 : ℝ) ≤ (C / 2) * Real.log (N : ℝ) ∧
        Real.log (Real.log (N : ℝ)) ^ (1 : ℝ) ≤ (1 / 10) * Real.log (N : ℝ) ∧
        Real.log (N : ℝ) ^ (1 : ℝ) ≤ (1 / 4) * (N : ℝ) ∧
        Real.log (N : ℝ) ^ (2 : ℝ) ≤ (1 / 16) * (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop 16,
        tendsto_log_natCast.eventually_ge_atTop 2,
        tendsto_log_log_natCast.eventually_ge_atTop 1,
        hev_ll2, hev_ll1, hev_lin, hev_sqrt] with
          N h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    obtain ⟨N, hN₀, hN16, hlog2, hll1, hll2, hll10, hlin, hsq_lin⟩ := hev.exists
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog2]
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith only [hll1]
    set sN : ℕ := Nat.floor (Real.log (N : ℝ) / ((2 * (2 : ℝ) + 1) * Real.log (Real.log (N : ℝ))))
    have hs1 : 1 ≤ sN := by
      have h1 : Real.log (Real.log (N : ℝ)) ≤ (1 / 10) * Real.log (N : ℝ) := by
        simpa [Real.rpow_one] using hll10
      have hratio : (2 : ℝ) ≤
          Real.log (N : ℝ) / ((2 * (2 : ℝ) + 1) * Real.log (Real.log (N : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [h1]
      exact Nat.le_floor (by norm_num; linarith only [hratio])
    set B : ℕ := prattBound N
    have hB_ge1 : 1 ≤ B := le_max_left _ _
    have hlin1 : Real.log (N : ℝ) ≤ (1 / 4) * (N : ℝ) := by simpa [Real.rpow_one] using hlin
    have hB_le : (B : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
      have hdiv_le : ((N / max 2 (Nat.ceil (Real.log (N : ℝ))) : ℕ) : ℝ) ≤
          (N : ℝ) / Real.log (N : ℝ) := by
        set d : ℕ := max 2 (Nat.ceil (Real.log (N : ℝ)))
        have hd_ge_log : Real.log (N : ℝ) ≤ (d : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
        have hmul : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr (Nat.div_mul_le_self N d)
          push_cast at this; exact this
        rw [le_div_iff₀ hlog_pos]
        have hnn : 0 ≤ ((N / d : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith only [hd_ge_log, hmul, hnn]
      have h1_le : (1 : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
        rw [le_div_iff₀ hlog_pos]
        linarith only [hlin1, hlog2]
      simp only [B, prattBound, Nat.cast_max, Nat.cast_one]
      exact max_le h1_le hdiv_le
    -- Show `sN ≤ (truncatedPrattSeq N).length` via powers of 2 in `smooth3Set B`
    have hslen : sN ≤ (truncatedPrattSeq N).length := by
      have hlen_ge : Nat.log 2 B + 1 ≤ (truncatedPrattSeq N).length := by
        rw [truncatedPrattSeq, Finset.length_sort]
        exact smooth3Set_card_ge_log2 hB_ge1
      have hB_ge_sqrt : Real.sqrt (N : ℝ) ≤ (B : ℝ) := by
        set d : ℕ := max 2 (Nat.ceil (Real.log (N : ℝ)))
        have hd_pos : 0 < d := by positivity
        have hceil_le : (Nat.ceil (Real.log (N : ℝ)) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
          linarith only [Nat.ceil_lt_add_one hlog_pos.le, hlog2]
        have hd_le : (d : ℝ) ≤ 2 * Real.log (N : ℝ) := by
          simp only [d, Nat.cast_max, Nat.cast_ofNat]
          exact max_le (by linarith only [hlog2]) hceil_le
        have hdiv_ge : (N : ℝ) / (4 * Real.log (N : ℝ)) ≤ (B : ℝ) := by
          have hrem : N < (N / d + 1) * d := by
            simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N hd_pos
          have hcast : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
            have := Nat.cast_lt (α := ℝ).mpr hrem; push_cast at this; exact this
          have hd_le_half : (d : ℝ) ≤ (N : ℝ) / 2 := by linarith only [hd_le, hlin1]
          have hnd_ge1 : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by
            have hdN : (d : ℝ) ≤ (N : ℝ) := by linarith only [hd_le_half, hN_pos]
            have : d ≤ N := by exact_mod_cast hdN
            exact Nat.one_le_cast.mpr ((Nat.le_div_iff_mul_le hd_pos).mpr (by simpa using this))
          have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          have h1 : (N : ℝ) / (2 * (d : ℝ)) ≤ ((N / d : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith only [hcast, hnd_ge1, hd_rpos]
          have h2 : (N : ℝ) / (4 * Real.log (N : ℝ)) ≤ (N : ℝ) / (2 * (d : ℝ)) :=
            div_le_div_of_nonneg_left hN_pos.le (by positivity) (by linarith only [hd_le])
          exact le_trans h2 (le_trans h1 (Nat.cast_le.mpr (le_max_right 1 (N / d))))
        have hsq : Real.log (N : ℝ) ^ (2 : ℕ) ≤ (1 / 16) * (N : ℝ) := by
          simpa [Real.rpow_natCast] using hsq_lin
        have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) / (4 * Real.log (N : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hsq' : (Real.sqrt (N : ℝ) * (4 * Real.log (N : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hN_pos.le]
            nlinarith only [hsq, hN_pos]
          have hprod_nn : 0 ≤ Real.sqrt (N : ℝ) * (4 * Real.log (N : ℝ)) := by positivity
          nlinarith only [hsq', hprod_nn, hN_pos]
        exact le_trans hsqrt_le hdiv_ge
      have hlog2B_ge : Real.log (N : ℝ) / 2 ≤ ((Nat.log 2 B + 1 : ℕ) : ℝ) := by
        have hlt_pow : (B : ℝ) < (2 : ℝ) ^ (Nat.log 2 B + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) B
        have hlog_lt := Real.log_lt_log (by positivity) (lt_of_le_of_lt hB_ge_sqrt hlt_pow)
        rw [Real.log_sqrt hN_pos.le, Real.log_pow] at hlog_lt
        have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hnn : (0 : ℝ) ≤ ((Nat.log 2 B + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith only [hlog_lt, hlog2_lt1, hnn]
      have hsN_le : (sN : ℝ) ≤ Real.log (N : ℝ) / 5 := by
        have hfl := Nat.floor_le (by positivity :
          0 ≤ Real.log (N : ℝ) / ((2 * (2 : ℝ) + 1) * Real.log (Real.log (N : ℝ))))
        have hden : 5 ≤ (2 * (2 : ℝ) + 1) * Real.log (Real.log (N : ℝ)) := by
          linarith only [hll1]
        have hdiv := div_le_div_of_nonneg_left hlog_pos.le (by norm_num) hden
        exact le_trans hfl hdiv
      have hnat_le : sN ≤ Nat.log 2 B + 1 := by
        exact_mod_cast (by linarith only [hlog2B_ge, hsN_le, hlog_pos] :
          (sN : ℝ) ≤ ((Nat.log 2 B + 1 : ℕ) : ℝ))
      exact le_trans hnat_le hlen_ge
    refine ⟨N, hN₀, hs1, hslen, ?_⟩
    have hterm_le_B : ((truncatedPrattSeq N)[sN - 1]'(by omega) : ℝ) ≤ (B : ℝ) := by
      have hmem : (truncatedPrattSeq N)[sN - 1]'(by omega) ∈ smooth3Set B :=
        (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
      exact Nat.cast_le.mpr (smooth3Set_pos_le hmem).2
    have hstrict : (N : ℝ) / Real.log (N : ℝ) <
        C * ((N : ℝ) / Real.log (Real.log (N : ℝ)) ^ (2 : ℝ)) := by
      have hll2_pos : 0 < Real.log (Real.log (N : ℝ)) ^ (2 : ℝ) :=
        Real.rpow_pos_of_pos hll_pos _
      rw [mul_div_assoc', div_lt_div_iff₀ hlog_pos hll2_pos]
      have h1 : (N : ℝ) * Real.log (Real.log (N : ℝ)) ^ (2 : ℝ) ≤
          (N : ℝ) * ((C / 2) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hll2 hN_pos.le
      have h2 : 0 < C * (N : ℝ) * Real.log (N : ℝ) := by positivity
      linarith only [h1, h2]
    exact lt_of_le_of_lt (le_trans hterm_le_B hB_le) hstrict

/-! ### Joint Non-Vacuity Witness on Intended-Domain Objects -/

/-- Concrete intended-domain witness confirming that the hypotheses of Theorems 1, 4, 5 and
Corollaries 1, 2 are jointly inhabited on a nontrivial gap sequence (`N = 16`, `L = [7, 3, 1]`). -/
public theorem main_theorems_nonvacuous :
    let N : ℕ := 16
    let L : List ℕ := [7, 3, 1]
    4 < N ∧ IsGapSeq L ∧ 2 ≤ L.length ∧ (∀ s ∈ L, s < N) ∧
      1 ≤ gapCount L N 3 ∧
      ∃ σ : Equiv.Perm (Fin N), 0 < shellsortSwaps N σ L := by
  refine ⟨by norm_num, IsGapSeq.mk (by decide) rfl, by decide, ?_, ?_, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  · obtain ⟨a, _, ha_mem⟩ := exists_fin_of_gapCount [7, 3, 1] 16 3
    obtain ⟨i, _⟩ := ha_mem 7 (by simp) (by norm_num) (by norm_num)
    exact Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  · obtain ⟨C₁, hC₁, hthm5⟩ := theorem_five
    have hL : IsGapSeq [7, 3, 1] := IsGapSeq.mk (by decide) rfl
    obtain ⟨σ, hσ⟩ := hthm5 16 (by norm_num) [7, 3, 1] hL (by decide)
    have hden : 0 < minGapDenom 16 [7, 3, 1] (by decide) := minGapDenom_pos hL (by decide)
    have hpos : (0 : ℝ) < (shellsortSwaps 16 σ [7, 3, 1] : ℝ) :=
      lt_trans (by positivity) hσ
    exact ⟨σ, Nat.cast_pos.mp hpos⟩

end Papers.arxiv_2607_08997

end
