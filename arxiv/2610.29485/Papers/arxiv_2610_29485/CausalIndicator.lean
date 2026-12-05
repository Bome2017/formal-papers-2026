module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis N. Páez-Chala, Alfred Peris,
   "Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime
   Transitions", arXiv:2610.29485, https://arxiv.org/abs/2610.29485. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WaveletMRA.DiscreteHaar.ATrous
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Papers.arxiv_2610_29485.MarkovRegimes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Causal Indicator $H_i^c$, Alarm Rules, and Daily Median Comparison (Sections 4.6 and 7.5)

Formalization under standard Lean axioms of the causal fluctuation-to-trend indicator $H_i^c$,
worked 4-point numerical examples, 60-day rolling quantile alarm protocol, episode capture /
latency / false-alarm definitions wired to Markov regime-switching transitions, and the Section 7.5
daily 5-minute median benchmark comparison from Sections 4.6 and 7.5 of Dennis N. Páez-Chala and
Alfred Peris, *"Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime
Transitions"* (`arXiv:2610.29485`):

1. **Causal Indicator $H_i^c$ (Section 4.6)**: `causalIndicatorH`, positive-series ratio
   `causalIndicatorH_eq_of_pos`, nonnegativity, positive scale invariance
   (`causalIndicatorH_smul_pos`), and strict causality (`causalIndicatorH_causal`).
2. **Worked 4-Point Examples (Section 4.6)**: `workedExampleIncreasingWindow` ($7 / 104$) and
   `workedExampleOscillatingWindow` ($1 / 201 < (1 / 13) \cdot (7 / 104)$).
3. **Rolling 60-Day Quantile Alarms, Capture, Latency, and False Alarms (Section 4.6)**:
   `rollingHistoryWindow`, `rollingQuantile`, `isIndicatorAlarm`, `isEpisodeCaptured`,
   `episodeLatency`, `isFalseAlarm`, together with concrete witnesses linking `causalIndicatorH`
   and `isIndicatorAlarm` directly to `isIsolatedTurbulenceOnset`
   (`exists_captured_isolated_turbulence_onset_witness`) and calm false alarms
   (`exists_falseAlarm_witness`).
4. **Daily 288-Slot Median Comparison (Section 7.5)**: `intradaySlotCount` (`288`),
   `dailyMedianAbsLogReturn`, and `dailyMedianCausalIndicatorH`, with nonnegativity and positive
   scale invariance (`dailyMedianCausalIndicatorH_smul_pos`).

## Main declarations

- `Papers.arxiv_2610_29485.causalIndicatorH`,
  `Papers.arxiv_2610_29485.causalIndicatorH_eq_of_pos`,
  `Papers.arxiv_2610_29485.causalIndicatorH_nonneg`,
  `Papers.arxiv_2610_29485.causalIndicatorH_smul_pos`,
  `Papers.arxiv_2610_29485.causalIndicatorH_causal`.
- `Papers.arxiv_2610_29485.workedExampleIncreasingWindow`,
  `Papers.arxiv_2610_29485.workedExampleOscillatingWindow`,
  `Papers.arxiv_2610_29485.workedExampleIncreasingWindow_indicator`,
  `Papers.arxiv_2610_29485.workedExampleOscillatingWindow_indicator`.
- `Papers.arxiv_2610_29485.rollingHistoryWindow`, `Papers.arxiv_2610_29485.rollingQuantile`,
  `Papers.arxiv_2610_29485.isIndicatorAlarm`, `Papers.arxiv_2610_29485.isEpisodeCaptured`,
  `Papers.arxiv_2610_29485.episodeLatency`, `Papers.arxiv_2610_29485.isFalseAlarm`,
  `Papers.arxiv_2610_29485.exists_isIndicatorAlarm_witness`,
  `Papers.arxiv_2610_29485.exists_captured_isolated_turbulence_onset_witness`,
  `Papers.arxiv_2610_29485.exists_falseAlarm_witness`.
- `Papers.arxiv_2610_29485.intradaySlotCount`,
  `Papers.arxiv_2610_29485.dailyMedianAbsLogReturn`,
  `Papers.arxiv_2610_29485.dailyMedianCausalIndicatorH`,
  `Papers.arxiv_2610_29485.dailyMedianAbsLogReturn_nonneg`,
  `Papers.arxiv_2610_29485.dailyMedianCausalIndicatorH_nonneg`,
  `Papers.arxiv_2610_29485.dailyMedianCausalIndicatorH_smul_pos`.

## Source correspondence

From `AMM_MRA.tex`:
- Section 4.6:
  `causalIndicatorH`, `workedExampleIncreasingWindow`, `workedExampleOscillatingWindow`,
  `rollingHistoryWindow`, `rollingQuantile`, `isIndicatorAlarm`, `isEpisodeCaptured`,
  `episodeLatency`, `isFalseAlarm`.
- Section 7.5 (288 daily 5-minute intervals, daily medians of `|r_t|` and `H_2^c`):
  `intradaySlotCount`, `dailyMedianAbsLogReturn`, `dailyMedianCausalIndicatorH`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29485

section CausalIndicatorAndAlarms

/-- Causal fluctuation-to-trend indicator
`H_i^c(t) = (∑_{j=1}^i |D_j(t)|) / |A~_i(t)|` of a discrete time series `x : ℕ → ℝ`
at decomposition depth `i` and time `t`. -/
noncomputable def causalIndicatorH (x : ℕ → ℝ) (i t : ℕ) : ℝ :=
  Analysis.atrousFluctuationRatio x i t

/-- Definitional unfolding of `causalIndicatorH`. -/
theorem causalIndicatorH_def (x : ℕ → ℝ) (i t : ℕ) :
    causalIndicatorH x i t = Analysis.atrousFluctuationRatio x i t := by rfl

/-- At depth `0`, `causalIndicatorH x 0 t` vanishes identically. -/
@[simp]
theorem causalIndicatorH_zero (x : ℕ → ℝ) (t : ℕ) :
    causalIndicatorH x 0 t = 0 := by
  simp [causalIndicatorH_def]

/-- On any constant series `fun _ ↦ c`, `causalIndicatorH` vanishes identically. -/
@[simp]
theorem causalIndicatorH_const (c : ℝ) (i t : ℕ) :
    causalIndicatorH (fun _ ↦ c) i t = 0 := by
  simp [causalIndicatorH_def]

/-- When `2 ^ i ≤ t` and `x` is strictly positive on `Finset.Icc (t + 1 - 2 ^ i) t`, the local
window median `Analysis.atrousWindowMedian x i t` is strictly positive and `causalIndicatorH x i t`
equals `(∑ j ∈ Finset.Icc 1 i, |Analysis.atrousDetail x j t|) / Analysis.atrousWindowMedian x i t`.
-/
theorem causalIndicatorH_eq_of_pos {x : ℕ → ℝ} {i t : ℕ} (ht : 2 ^ i ≤ t)
    (hx : ∀ s ∈ Finset.Icc (t + 1 - 2 ^ i) t, 0 < x s) :
    0 < Analysis.atrousWindowMedian x i t ∧
      causalIndicatorH x i t =
        (∑ j ∈ Finset.Icc 1 i, |Analysis.atrousDetail x j t|) /
          Analysis.atrousWindowMedian x i t :=
  ⟨Analysis.atrousWindowMedian_pos_of_pos ht hx,
    Analysis.atrousFluctuationRatio_eq_div_of_pos ht hx⟩

/-- Nonnegativity of `causalIndicatorH` for all signals, depths, and times. -/
theorem causalIndicatorH_nonneg (x : ℕ → ℝ) (i t : ℕ) :
    0 ≤ causalIndicatorH x i t :=
  Analysis.atrousFluctuationRatio_nonneg x i t

/-- Positive scale invariance of `causalIndicatorH`: multiplying `x` by any `c > 0` leaves
`causalIndicatorH x i t` unchanged. -/
theorem causalIndicatorH_smul_pos {c : ℝ} (hc : 0 < c) (x : ℕ → ℝ) (i t : ℕ) :
    causalIndicatorH (fun s ↦ c * x s) i t = causalIndicatorH x i t :=
  Analysis.atrousFluctuationRatio_smul_pos hc x i t

/-- Strict causality of `causalIndicatorH`: for `2 ^ i ≤ t`, `causalIndicatorH x i t` depends only
on the historical observations of `x` in `Finset.Icc (t + 1 - 2 ^ i) t`. -/
theorem causalIndicatorH_causal {x y : ℕ → ℝ} {i t : ℕ} (ht : 2 ^ i ≤ t)
    (h : ∀ s ∈ Finset.Icc (t + 1 - 2 ^ i) t, x s = y s) :
    causalIndicatorH x i t = causalIndicatorH y i t :=
  Analysis.atrousFluctuationRatio_congr_window ht h

/-- First worked 4-point example from Section 4.6: the monotonically increasing price window
`(100, 102, 106, 112)` at times `t = 1, 2, 3, 4` (and `0` elsewhere). -/
def workedExampleIncreasingWindow : ℕ → ℝ
  | 1 => 100
  | 2 => 102
  | 3 => 106
  | 4 => 112
  | _ => 0

/-- Definitional unfolding of `workedExampleIncreasingWindow`. -/
theorem workedExampleIncreasingWindow_def (t : ℕ) :
    workedExampleIncreasingWindow t =
      match t with
      | 1 => 100
      | 2 => 102
      | 3 => 106
      | 4 => 112
      | _ => 0 := by rfl

/-- Evaluation of `workedExampleIncreasingWindow` at `t = 0`. -/
@[simp] theorem workedExampleIncreasingWindow_zero : workedExampleIncreasingWindow 0 = 0 := by rfl

/-- Evaluation of `workedExampleIncreasingWindow` at `t = 1`. -/
@[simp] theorem workedExampleIncreasingWindow_one : workedExampleIncreasingWindow 1 = 100 := by rfl

/-- Evaluation of `workedExampleIncreasingWindow` at `t = 2`. -/
@[simp] theorem workedExampleIncreasingWindow_two : workedExampleIncreasingWindow 2 = 102 := by rfl

/-- Evaluation of `workedExampleIncreasingWindow` at `t = 3`. -/
@[simp] theorem workedExampleIncreasingWindow_three :
    workedExampleIncreasingWindow 3 = 106 := by rfl

/-- Evaluation of `workedExampleIncreasingWindow` at `t = 4`. -/
@[simp] theorem workedExampleIncreasingWindow_four : workedExampleIncreasingWindow 4 = 112 := by rfl

/-- Second worked 4-point example from Section 4.6: the oscillating window `(100, 101, 100, 101)`
at times `t = 1, 2, 3, 4` (and `0` elsewhere). -/
def workedExampleOscillatingWindow : ℕ → ℝ
  | 1 => 100
  | 2 => 101
  | 3 => 100
  | 4 => 101
  | _ => 0

/-- Definitional unfolding of `workedExampleOscillatingWindow`. -/
theorem workedExampleOscillatingWindow_def (t : ℕ) :
    workedExampleOscillatingWindow t =
      match t with
      | 1 => 100
      | 2 => 101
      | 3 => 100
      | 4 => 101
      | _ => 0 := by rfl

/-- Evaluation of `workedExampleOscillatingWindow` at `t = 0`. -/
@[simp] theorem workedExampleOscillatingWindow_zero : workedExampleOscillatingWindow 0 = 0 := by rfl

/-- Evaluation of `workedExampleOscillatingWindow` at `t = 1`. -/
@[simp] theorem workedExampleOscillatingWindow_one :
    workedExampleOscillatingWindow 1 = 100 := by rfl

/-- Evaluation of `workedExampleOscillatingWindow` at `t = 2`. -/
@[simp] theorem workedExampleOscillatingWindow_two :
    workedExampleOscillatingWindow 2 = 101 := by rfl

/-- Evaluation of `workedExampleOscillatingWindow` at `t = 3`. -/
@[simp] theorem workedExampleOscillatingWindow_three :
    workedExampleOscillatingWindow 3 = 100 := by rfl

/-- Evaluation of `workedExampleOscillatingWindow` at `t = 4`. -/
@[simp] theorem workedExampleOscillatingWindow_four :
    workedExampleOscillatingWindow 4 = 101 := by rfl

private lemma orderStatistic_of_monotone {n : ℕ} (k : Fin n) {w : Fin n → ℝ} (hw : Monotone w) :
    TauCeti.orderStatistic k w = w k := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff]
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun i : Fin n ↦ w i ≤ w k := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw (Finset.mem_Iic.mp hi)⟩
    have hcard : (k : ℕ) + 1 ≤ Finset.card (Finset.univ.filter fun i : Fin n ↦ w i ≤ w k) := by
      simpa [Fin.card_Iic] using Finset.card_le_card hsub
    omega
  · refine not_lt.mp fun hlt ↦ ?_
    rw [TauCeti.orderStatistic_lt_iff] at hlt
    have hsub : (Finset.univ.filter fun i : Fin n ↦ w i < w k) ⊆ Finset.Iio k := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      exact lt_of_not_ge fun hki ↦ not_lt_of_ge (hw hki) hi.2
    have hcard : Finset.card (Finset.univ.filter fun i : Fin n ↦ w i < w k) ≤ (k : ℕ) := by
      simpa [Fin.card_Iio] using Finset.card_le_card hsub
    omega

/-- Scale-1 causal approximation on `workedExampleIncreasingWindow` at `t = 4`:
`Analysis.atrousApprox workedExampleIncreasingWindow 1 4 = 109`. -/
theorem workedExampleIncreasingWindow_approx_one :
    Analysis.atrousApprox workedExampleIncreasingWindow 1 4 = 109 := by
  rw [Analysis.atrousApprox_def]
  simp [Finset.sum_range_succ]
  norm_num

/-- Scale-2 causal approximation on `workedExampleIncreasingWindow` at `t = 4`:
`Analysis.atrousApprox workedExampleIncreasingWindow 2 4 = 105`. -/
theorem workedExampleIncreasingWindow_approx_two :
    Analysis.atrousApprox workedExampleIncreasingWindow 2 4 = 105 := by
  rw [Analysis.atrousApprox_def]
  simp [Finset.sum_range_succ]
  norm_num

/-- Scale-1 causal detail on `workedExampleIncreasingWindow` at `t = 4`:
`Analysis.atrousDetail workedExampleIncreasingWindow 1 4 = 3`. -/
theorem workedExampleIncreasingWindow_detail_one :
    Analysis.atrousDetail workedExampleIncreasingWindow 1 4 = 3 := by
  rw [Analysis.atrousDetail_succ, Analysis.atrousApprox_zero,
    workedExampleIncreasingWindow_approx_one, workedExampleIncreasingWindow_four]
  norm_num

/-- Scale-2 causal detail on `workedExampleIncreasingWindow` at `t = 4`:
`Analysis.atrousDetail workedExampleIncreasingWindow 2 4 = 4`. -/
theorem workedExampleIncreasingWindow_detail_two :
    Analysis.atrousDetail workedExampleIncreasingWindow 2 4 = 4 := by
  rw [Analysis.atrousDetail_succ, workedExampleIncreasingWindow_approx_one,
    workedExampleIncreasingWindow_approx_two]
  norm_num

private lemma centralSampleMedian_fin4_of_monotone {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ProbabilityTheory.centralSampleMedian (![a, b, c, d] : Fin 4 → ℝ) = (b + c) / 2 := by
  have hmono : Monotone (![a, b, c, d] : Fin 4 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  rw [ProbabilityTheory.centralSampleMedian_two_mul 2,
    orderStatistic_of_monotone ⟨1, by omega⟩ hmono,
    orderStatistic_of_monotone ⟨2, by omega⟩ hmono]
  rfl

/-- Causal 4-point window median on `workedExampleIncreasingWindow` at `t = 4`:
`Analysis.atrousWindowMedian workedExampleIncreasingWindow 2 4 = 104`. -/
theorem workedExampleIncreasingWindow_median :
    Analysis.atrousWindowMedian workedExampleIncreasingWindow 2 4 = 104 := by
  rw [Analysis.atrousWindowMedian_def]
  have hwin : Analysis.atrousRecentWindow workedExampleIncreasingWindow 2 4 =
      ![100, 102, 106, 112] := by
    ext k
    rw [Analysis.atrousRecentWindow_apply]
    fin_cases k <;> simp
  rw [hwin, centralSampleMedian_fin4_of_monotone (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Exact value `causalIndicatorH workedExampleIncreasingWindow 2 4 = 7 / 104`. -/
theorem workedExampleIncreasingWindow_indicator :
    causalIndicatorH workedExampleIncreasingWindow 2 4 = 7 / 104 := by
  rw [causalIndicatorH_def, Analysis.atrousFluctuationRatio_two_eq _ (by omega)]
  have hwin :
      (![workedExampleIncreasingWindow (4 - 3), workedExampleIncreasingWindow (4 - 2),
        workedExampleIncreasingWindow (4 - 1), workedExampleIncreasingWindow 4] : Fin 4 → ℝ) =
        ![100, 102, 106, 112] := by
    ext k
    fin_cases k <;> simp
  rw [hwin, centralSampleMedian_fin4_of_monotone (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Exact value `causalIndicatorH workedExampleOscillatingWindow 2 4 = 1 / 201`. -/
theorem workedExampleOscillatingWindow_indicator :
    causalIndicatorH workedExampleOscillatingWindow 2 4 = 1 / 201 := by
  rw [causalIndicatorH_def, Analysis.atrousFluctuationRatio_two_eq _ (by omega)]
  have hwin :
      (![workedExampleOscillatingWindow (4 - 3), workedExampleOscillatingWindow (4 - 2),
        workedExampleOscillatingWindow (4 - 1), workedExampleOscillatingWindow 4] : Fin 4 → ℝ) =
        ![100, 101, 100, 101] := by
    ext k
    fin_cases k <;> simp
  have hperm : (![100, 101, 100, 101] : Fin 4 → ℝ) ∘ Equiv.swap (1 : Fin 4) 2 =
      ![100, 100, 101, 101] := by
    ext k
    fin_cases k <;> simp [Equiv.swap_apply_def]
  have hmed :
      ProbabilityTheory.centralSampleMedian (![100, 101, 100, 101] : Fin 4 → ℝ) = 201 / 2 := by
    rw [← ProbabilityTheory.centralSampleMedian_comp_perm _ (Equiv.swap (1 : Fin 4) 2), hperm,
      centralSampleMedian_fin4_of_monotone (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [hwin, hmed]
  norm_num

/-- Comparison between the two Section 4.6 worked examples: the oscillating window indicator
`1 / 201` is strictly less than `(1 / 13) * (7 / 104)`. -/
theorem workedExampleOscillatingWindow_lt_one_thirteenth_increasing :
    causalIndicatorH workedExampleOscillatingWindow 2 4 <
      (1 / 13 : ℝ) * causalIndicatorH workedExampleIncreasingWindow 2 4 := by
  rw [workedExampleOscillatingWindow_indicator, workedExampleIncreasingWindow_indicator]
  norm_num

/-- Preceding `W`-day historical window `fun k : Fin W ↦ h (t - W + k)` ending at day `t - 1`. -/
def rollingHistoryWindow (h : ℕ → ℝ) (W t : ℕ) : Fin W → ℝ :=
  fun k ↦ h (t - W + k)

/-- Definitional unfolding of `rollingHistoryWindow`. -/
theorem rollingHistoryWindow_def (h : ℕ → ℝ) (W t : ℕ) :
    rollingHistoryWindow h W t = fun k : Fin W ↦ h (t - W + (k : ℕ)) := by rfl

/-- Coordinate evaluation of `rollingHistoryWindow`. -/
@[simp]
theorem rollingHistoryWindow_apply (h : ℕ → ℝ) (W t : ℕ) (k : Fin W) :
    rollingHistoryWindow h W t k = h (t - W + (k : ℕ)) := by rfl

/-- Empirical quantile of order `q` over the preceding `W` days `t - W, ..., t - 1`, defined via
the empirical order statistic `TauCeti.orderStatistic` at rank `min (W - 1) ⌊q * (W - 1)⌋`. -/
noncomputable def rollingQuantile (h : ℕ → ℝ) (q : ℝ) (W t : ℕ) [NeZero W] : ℝ :=
  TauCeti.orderStatistic
    ⟨Nat.min (W - 1) (Nat.floor (q * ((W - 1 : ℕ) : ℝ))),
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (NeZero.pos W) Nat.one_pos)⟩
    (rollingHistoryWindow h W t)

/-- Definitional unfolding of `rollingQuantile`. -/
theorem rollingQuantile_def (h : ℕ → ℝ) (q : ℝ) (W t : ℕ) [NeZero W] :
    rollingQuantile h q W t =
      TauCeti.orderStatistic
        ⟨Nat.min (W - 1) (Nat.floor (q * ((W - 1 : ℕ) : ℝ))),
          Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (NeZero.pos W) Nat.one_pos)⟩
        (rollingHistoryWindow h W t) := by rfl

/-- On any constant series `fun _ ↦ c`, `rollingQuantile` evaluates to `c`. -/
@[simp]
theorem rollingQuantile_const (c q : ℝ) (W t : ℕ) [NeZero W] :
    rollingQuantile (fun _ ↦ c) q W t = c := by
  rw [rollingQuantile_def, TauCeti.orderStatistic_def]
  rfl

/-- Strict causality of `rollingQuantile`: for `W ≤ t`, `rollingQuantile h q W t` depends only on
the preceding `W` values `h (t - W), ..., h (t - 1)`. -/
theorem rollingQuantile_causal {h₁ h₂ : ℕ → ℝ} (q : ℝ) {W t : ℕ} [NeZero W] (hW : W ≤ t)
    (hh : ∀ s ∈ Finset.Icc (t - W) (t - 1), h₁ s = h₂ s) :
    rollingQuantile h₁ q W t = rollingQuantile h₂ q W t := by
  rw [rollingQuantile_def, rollingQuantile_def]
  have hwin : rollingHistoryWindow h₁ W t = rollingHistoryWindow h₂ W t := by
    ext k
    rw [rollingHistoryWindow_apply, rollingHistoryWindow_apply]
    refine hh _ (Finset.mem_Icc.mpr ?_)
    have hk : (k : ℕ) < W := k.isLt
    omega
  rw [hwin]

/-- Uniform upper bound on `rollingQuantile`: if `h s ≤ c` for all `s` in the preceding `W`-day
window `Finset.Icc (t - W) (t - 1)` (with `W ≤ t`), then `rollingQuantile h q W t ≤ c`. -/
theorem rollingQuantile_le_of_forall_le {h : ℕ → ℝ} {c : ℝ} (q : ℝ) {W t : ℕ} [NeZero W]
    (hW : W ≤ t) (hc : ∀ s ∈ Finset.Icc (t - W) (t - 1), h s ≤ c) :
    rollingQuantile h q W t ≤ c := by
  rw [rollingQuantile_def, TauCeti.orderStatistic_le_iff]
  have huniv :
      Finset.filter (fun k : Fin W ↦ rollingHistoryWindow h W t k ≤ c) Finset.univ =
        Finset.univ := by
    ext k
    rw [Finset.mem_filter, rollingHistoryWindow_apply]
    refine ⟨fun hk ↦ hk.1, fun hk ↦ ⟨hk, hc _ (Finset.mem_Icc.mpr ?_)⟩⟩
    have hlt : (k : ℕ) < W := k.isLt
    omega
  rw [huniv, Finset.card_univ, Fintype.card_fin]
  exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (NeZero.pos W) Nat.one_pos)

/-- Uniform lower bound on `rollingQuantile`: if `c ≤ h s` for all `s` in the preceding `W`-day
window `Finset.Icc (t - W) (t - 1)` (with `W ≤ t`), then `c ≤ rollingQuantile h q W t`. -/
theorem le_rollingQuantile_of_forall_le {h : ℕ → ℝ} {c : ℝ} (q : ℝ) {W t : ℕ} [NeZero W]
    (hW : W ≤ t) (hc : ∀ s ∈ Finset.Icc (t - W) (t - 1), c ≤ h s) :
    c ≤ rollingQuantile h q W t := by
  refine not_lt.mp fun hlt ↦ ?_
  rw [rollingQuantile_def, TauCeti.orderStatistic_lt_iff] at hlt
  have hempty :
      Finset.filter (fun k : Fin W ↦ rollingHistoryWindow h W t k < c) Finset.univ = ∅ := by
    ext k
    rw [Finset.mem_filter, rollingHistoryWindow_apply]
    refine ⟨fun hk ↦ ?_, fun hk ↦ (Finset.notMem_empty k hk).elim⟩
    have hle : c ≤ h (t - W + (k : ℕ)) := by
      refine hc _ (Finset.mem_Icc.mpr ?_)
      have hlt' : (k : ℕ) < W := k.isLt
      omega
    exact absurd hk.2 (not_lt.mpr hle)
  rw [hempty, Finset.card_empty] at hlt
  exact Nat.not_lt_zero _ hlt

/-- Rolling 60-day quantile crossing alarm on day `t`: `61 ≤ t`, `h (t - 1)` does not exceed the
60-day quantile ending at `t - 2`, and `h t` strictly exceeds the 60-day quantile ending at `t - 1`.
-/
def isIndicatorAlarm (h : ℕ → ℝ) (q : ℝ) (t : ℕ) : Prop :=
  61 ≤ t ∧ h (t - 1) ≤ rollingQuantile h q 60 (t - 1) ∧ rollingQuantile h q 60 t < h t

/-- Definitional unfolding of `isIndicatorAlarm`. -/
theorem isIndicatorAlarm_def (h : ℕ → ℝ) (q : ℝ) (t : ℕ) :
    isIndicatorAlarm h q t =
      (61 ≤ t ∧ h (t - 1) ≤ rollingQuantile h q 60 (t - 1) ∧ rollingQuantile h q 60 t < h t) :=
  by rfl

/-- Characterization of `isIndicatorAlarm`. -/
theorem isIndicatorAlarm_iff (h : ℕ → ℝ) (q : ℝ) (t : ℕ) :
    isIndicatorAlarm h q t ↔
      61 ≤ t ∧ h (t - 1) ≤ rollingQuantile h q 60 (t - 1) ∧ rollingQuantile h q 60 t < h t :=
  Iff.rfl

/-- Episode capture criterion: a turbulence onset on day `t₀` is captured if `alarm` holds on one
of the days in `{t₀, t₀ + 1, t₀ + 2}`. -/
def isEpisodeCaptured (alarm : ℕ → Prop) (t₀ : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 0 2, alarm (t₀ + k)

/-- Definitional unfolding of `isEpisodeCaptured`. -/
theorem isEpisodeCaptured_def (alarm : ℕ → Prop) (t₀ : ℕ) :
    isEpisodeCaptured alarm t₀ = (∃ k ∈ Finset.Icc 0 2, alarm (t₀ + k)) := by rfl

/-- Characterization of `isEpisodeCaptured`. -/
theorem isEpisodeCaptured_iff (alarm : ℕ → Prop) (t₀ : ℕ) :
    isEpisodeCaptured alarm t₀ ↔ ∃ k ∈ Finset.Icc 0 2, alarm (t₀ + k) :=
  Iff.rfl

/-- Detection latency (in days, `0`, `1`, or `2`) of a captured episode starting on day `t₀`,
returning the first offset `k ∈ {0, 1, 2}` where `alarm (t₀ + k)` holds. -/
noncomputable def episodeLatency (alarm : ℕ → Prop) (t₀ : ℕ) : ℕ := by
  classical
  exact if alarm t₀ then 0 else if alarm (t₀ + 1) then 1 else 2

/-- Definitional unfolding of `episodeLatency`. -/
theorem episodeLatency_def (alarm : ℕ → Prop) (t₀ : ℕ) :
    episodeLatency alarm t₀ =
      (by classical exact if alarm t₀ then 0 else if alarm (t₀ + 1) then 1 else 2) := by rfl

/-- When an alarm occurs on the onset day `t₀` itself, `episodeLatency` is `0`. -/
@[simp]
theorem episodeLatency_of_true {alarm : ℕ → Prop} {t₀ : ℕ} (h : alarm t₀) :
    episodeLatency alarm t₀ = 0 := by
  simp [episodeLatency_def, h]

/-- Upper bound `episodeLatency alarm t₀ ≤ 2`. -/
theorem episodeLatency_le_two (alarm : ℕ → Prop) (t₀ : ℕ) :
    episodeLatency alarm t₀ ≤ 2 := by
  rw [episodeLatency_def]
  split_ifs <;> omega

/-- For any captured episode (`isEpisodeCaptured alarm t₀`), an alarm is active at day
`t₀ + episodeLatency alarm t₀`. -/
theorem alarm_add_episodeLatency {alarm : ℕ → Prop} {t₀ : ℕ}
    (hc : isEpisodeCaptured alarm t₀) :
    alarm (t₀ + episodeLatency alarm t₀) := by
  rw [isEpisodeCaptured_iff] at hc
  obtain ⟨k, hk, halarm⟩ := hc
  rw [Finset.mem_Icc] at hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [episodeLatency_of_true (by simpa using halarm)]
    exact halarm
  · rw [episodeLatency_def]
    split_ifs with h0
    · simpa using h0
    · exact halarm
  · rw [episodeLatency_def]
    split_ifs with h0 h1
    · simpa using h0
    · exact h1
    · exact halarm

/-- False-alarm criterion: an alarm issued on a calm day `t` (`isCalm t` and `alarm t`) is false
if no episode onset occurs during the following three days `t + 1, t + 2, t + 3`. -/
def isFalseAlarm (isOnset isCalm alarm : ℕ → Prop) (t : ℕ) : Prop :=
  isCalm t ∧ alarm t ∧ ∀ k ∈ Finset.Icc 1 3, ¬ isOnset (t + k)

/-- Definitional unfolding of `isFalseAlarm`. -/
theorem isFalseAlarm_def (isOnset isCalm alarm : ℕ → Prop) (t : ℕ) :
    isFalseAlarm isOnset isCalm alarm t =
      (isCalm t ∧ alarm t ∧ ∀ k ∈ Finset.Icc 1 3, ¬ isOnset (t + k)) :=
  by rfl

/-- Characterization of `isFalseAlarm`. -/
theorem isFalseAlarm_iff (isOnset isCalm alarm : ℕ → Prop) (t : ℕ) :
    isFalseAlarm isOnset isCalm alarm t ↔
      isCalm t ∧ alarm t ∧ ∀ k ∈ Finset.Icc 1 3, ¬ isOnset (t + k) :=
  Iff.rfl

private lemma causalIndicatorH_spike_at_step {T : ℕ} (hT : 65 ≤ T) :
    let x : ℕ → ℝ := fun t ↦ if t = T then 2 else 1
    isIndicatorAlarm (causalIndicatorH x 2) (9 / 10) T := by
  intro x
  have hzero : ∀ s : ℕ, 4 ≤ s → s < T → causalIndicatorH x 2 s = 0 := by
    intro s hs4 hsT
    have hconst : ∀ u ∈ Finset.Icc (s + 1 - 2 ^ 2) s, x u = 1 := by
      intro u hu
      rw [Finset.mem_Icc] at hu
      have huT : u ≠ T := by omega
      simp [x, huT]
    rw [causalIndicatorH_causal (by omega) hconst, causalIndicatorH_const]
  have h_prev : causalIndicatorH x 2 (T - 1) = 0 := hzero (T - 1) (by omega) (by omega)
  have h_q_prev : rollingQuantile (causalIndicatorH x 2) (9 / 10) 60 (T - 1) = 0 := by
    refine le_antisymm ?_ ?_
    · refine rollingQuantile_le_of_forall_le (9 / 10) (by omega) fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      exact (hzero s (by omega) (by omega)).le
    · refine le_rollingQuantile_of_forall_le (9 / 10) (by omega) fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      exact (hzero s (by omega) (by omega)).ge
  have h_q_cur : rollingQuantile (causalIndicatorH x 2) (9 / 10) 60 T = 0 := by
    refine le_antisymm ?_ ?_
    · refine rollingQuantile_le_of_forall_le (9 / 10) (by omega) fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      exact (hzero s (by omega) (by omega)).le
    · refine le_rollingQuantile_of_forall_le (9 / 10) (by omega) fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      exact (hzero s (by omega) (by omega)).ge
  have h_cur : causalIndicatorH x 2 T = 3 / 4 := by
    rw [causalIndicatorH_def, Analysis.atrousFluctuationRatio_two_eq _ (by omega)]
    have h1 : T - 3 ≠ T := by omega
    have h2 : T - 2 ≠ T := by omega
    have h3 : T - 1 ≠ T := by omega
    have hwin : (![x (T - 3), x (T - 2), x (T - 1), x T] : Fin 4 → ℝ) = ![1, 1, 1, 2] := by
      ext k
      fin_cases k <;> simp [x, h1, h2, h3]
    rw [hwin, centralSampleMedian_fin4_of_monotone (by norm_num) (by norm_num) (by norm_num)]
    simp [x, h1, h2, h3]
    norm_num
  rw [isIndicatorAlarm_iff, h_prev, h_q_prev, h_q_cur, h_cur]
  refine ⟨by omega, by norm_num, by norm_num⟩

/-- Concrete witness of a 60-day quantile crossing alarm (`q = 9 / 10` on day `t = 65`) computed
directly from `causalIndicatorH x 2` on a price series with a unit jump at day `65`. -/
theorem exists_isIndicatorAlarm_witness :
    ∃ x : ℕ → ℝ, isIndicatorAlarm (causalIndicatorH x 2) (9 / 10) 65 :=
  ⟨fun t ↦ if t = 65 then 2 else 1, causalIndicatorH_spike_at_step (by omega)⟩

/-- Joint witness connecting `causalIndicatorH`, `isIndicatorAlarm`, `isEpisodeCaptured`,
`episodeLatency`, and `isIsolatedTurbulenceOnset`: on `benchmarkChain` with stationary prior, a
regime-switching shock and price spike on day `72` produce an isolated turbulence onset on day
`72` that is captured by `isIndicatorAlarm (causalIndicatorH x 2) (9 / 10)` with latency `0`. -/
theorem exists_captured_isolated_turbulence_onset_witness :
    ∃ (m : ProbabilityTheory.RegimeSwitchingChain) (ξ₀ : Bool → ℝ)
      (z x : ℕ → ℝ) (t₀ : ℕ),
      (∀ s, 0 ≤ ξ₀ s) ∧ (∑ s : Bool, ξ₀ s) = 1 ∧
      isIsolatedTurbulenceOnset m ξ₀ z t₀ ∧
      isEpisodeCaptured (isIndicatorAlarm (causalIndicatorH x 2) (9 / 10)) t₀ ∧
      episodeLatency (isIndicatorAlarm (causalIndicatorH x 2) (9 / 10)) t₀ = 0 := by
  let m := ProbabilityTheory.benchmarkChain
  let ξ₀ := ProbabilityTheory.stationaryDist m
  let z : ℕ → ℝ := fun n ↦ if n = 72 then 3 else 0
  let x : ℕ → ℝ := fun t ↦ if t = 72 then 2 else 1
  have hstay_lt : m.stayProb false + m.stayProb true < 2 := by
    simp [m, ProbabilityTheory.benchmarkChain_def]
    norm_num
  have hξ₀_nonneg : ∀ s, 0 ≤ ξ₀ s := ProbabilityTheory.stationaryDist_nonneg m
  have hξ₀_sum : (∑ s : Bool, ξ₀ s) = 1 := ProbabilityTheory.sum_stationaryDist_eq_one m hstay_lt
  have hcalm : ∀ n : ℕ, n ≤ 71 → ¬ isTurbulentDay m ξ₀ z n :=
    benchmarkChain_calm_of_zero_prefix fun k _ hk ↦ by
      have hk72 : k ≠ 72 := by omega
      simp [z, hk72]
  have h72_turb : isTurbulentDay m ξ₀ z 72 :=
    benchmarkChain_turbulent_of_shock_succ hξ₀_nonneg hξ₀_sum (d := 71) (by simp [z])
  have h72_iso : isIsolatedTurbulenceOnset m ξ₀ z 72 := by
    rw [isIsolatedTurbulenceOnset_iff, isTurbulenceOnset_iff]
    refine ⟨⟨by omega, hcalm 71 (by omega), h72_turb⟩, fun k hk _ ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    rw [isTurbulenceOnset_iff]
    rintro ⟨_, _, hturb⟩
    exact hcalm (72 - k) (by omega) hturb
  have halarm : isIndicatorAlarm (causalIndicatorH x 2) (9 / 10) 72 :=
    causalIndicatorH_spike_at_step (by omega)
  refine ⟨m, ξ₀, z, x, 72, hξ₀_nonneg, hξ₀_sum, h72_iso, ?_, episodeLatency_of_true halarm⟩
  exact ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa using halarm⟩

/-- Concrete witness of a false alarm (`isFalseAlarm`) for `isIndicatorAlarm (causalIndicatorH x 2)`
on day `t = 65` when the Markov chain remains in the calm state (`z ≡ 0`). -/
theorem exists_falseAlarm_witness :
    ∃ (m : ProbabilityTheory.RegimeSwitchingChain) (ξ₀ : Bool → ℝ)
      (z x : ℕ → ℝ) (t : ℕ),
      (∀ s, 0 ≤ ξ₀ s) ∧ (∑ s : Bool, ξ₀ s) = 1 ∧
      isFalseAlarm (isTurbulenceOnset m ξ₀ z) (fun d ↦ ¬ isTurbulentDay m ξ₀ z d)
        (isIndicatorAlarm (causalIndicatorH x 2) (9 / 10)) t := by
  let m := ProbabilityTheory.benchmarkChain
  let ξ₀ := ProbabilityTheory.stationaryDist m
  let z : ℕ → ℝ := fun _ ↦ 0
  let x : ℕ → ℝ := fun s ↦ if s = 65 then 2 else 1
  have hstay_lt : m.stayProb false + m.stayProb true < 2 := by
    simp [m, ProbabilityTheory.benchmarkChain_def]
    norm_num
  have hξ₀_nonneg : ∀ s, 0 ≤ ξ₀ s := ProbabilityTheory.stationaryDist_nonneg m
  have hξ₀_sum : (∑ s : Bool, ξ₀ s) = 1 := ProbabilityTheory.sum_stationaryDist_eq_one m hstay_lt
  have hcalm : ∀ n : ℕ, ¬ isTurbulentDay m ξ₀ z n := fun n ↦
    benchmarkChain_calm_of_zero_prefix (N := n) (fun _ _ _ ↦ rfl) n (le_refl n)
  have halarm : isIndicatorAlarm (causalIndicatorH x 2) (9 / 10) 65 :=
    causalIndicatorH_spike_at_step (by omega)
  refine ⟨m, ξ₀, z, x, 65, hξ₀_nonneg, hξ₀_sum, hcalm 65, halarm, fun k hk ↦ ?_⟩
  rw [isTurbulenceOnset_iff]
  rintro ⟨_, _, hturb⟩
  exact hcalm (65 + k) hturb

/-- Number of five-minute intervals in a day (`288 = 24 * 60 / 5`, Sections 6.1, 7.4, and 7.5). -/
def intradaySlotCount : ℕ := 288

/-- Definitional unfolding of `intradaySlotCount`. -/
theorem intradaySlotCount_def : intradaySlotCount = 288 := by rfl

/-- Benchmark intraday volatility estimator from Section 7.5: the daily median of the `288`
absolute five-minute logarithmic returns `|dailyLogReturn P (288 * d + k)|` on day `d`. -/
noncomputable def dailyMedianAbsLogReturn (P : ℕ → ℝ) (d : ℕ) : ℝ :=
  ProbabilityTheory.centralSampleMedian
    (fun k : Fin 288 ↦ |dailyLogReturn P (288 * d + (k : ℕ))|)

/-- Definitional unfolding of `dailyMedianAbsLogReturn`. -/
theorem dailyMedianAbsLogReturn_def (P : ℕ → ℝ) (d : ℕ) :
    dailyMedianAbsLogReturn P d =
      ProbabilityTheory.centralSampleMedian
        (fun k : Fin 288 ↦ |dailyLogReturn P (288 * d + (k : ℕ))|) := by rfl

/-- Nonnegativity of `dailyMedianAbsLogReturn`. -/
theorem dailyMedianAbsLogReturn_nonneg (P : ℕ → ℝ) (d : ℕ) :
    0 ≤ dailyMedianAbsLogReturn P d := by
  rw [dailyMedianAbsLogReturn_def]
  exact ProbabilityTheory.centralSampleMedian_nonneg_of_forall_nonneg fun k ↦ abs_nonneg _

/-- On any constant price series `fun _ ↦ c`, `dailyMedianAbsLogReturn` vanishes. -/
@[simp]
theorem dailyMedianAbsLogReturn_const (c : ℝ) (d : ℕ) :
    dailyMedianAbsLogReturn (fun _ ↦ c) d = 0 := by
  rw [dailyMedianAbsLogReturn_def]
  simp [ProbabilityTheory.centralSampleMedian_const]

/-- Daily multiresolution detector series from Section 7.5: the median over the `288` five-minute
intervals on day `d` of the causal indicator `causalIndicatorH P i (288 * d + k)`. -/
noncomputable def dailyMedianCausalIndicatorH (P : ℕ → ℝ) (i d : ℕ) : ℝ :=
  ProbabilityTheory.centralSampleMedian
    (fun k : Fin 288 ↦ causalIndicatorH P i (288 * d + (k : ℕ)))

/-- Definitional unfolding of `dailyMedianCausalIndicatorH`. -/
theorem dailyMedianCausalIndicatorH_def (P : ℕ → ℝ) (i d : ℕ) :
    dailyMedianCausalIndicatorH P i d =
      ProbabilityTheory.centralSampleMedian
        (fun k : Fin 288 ↦ causalIndicatorH P i (288 * d + (k : ℕ))) := by rfl

/-- Nonnegativity of `dailyMedianCausalIndicatorH`. -/
theorem dailyMedianCausalIndicatorH_nonneg (P : ℕ → ℝ) (i d : ℕ) :
    0 ≤ dailyMedianCausalIndicatorH P i d := by
  rw [dailyMedianCausalIndicatorH_def]
  exact ProbabilityTheory.centralSampleMedian_nonneg_of_forall_nonneg
    fun k ↦ causalIndicatorH_nonneg P i _

/-- On any constant price series `fun _ ↦ c`, `dailyMedianCausalIndicatorH` vanishes. -/
@[simp]
theorem dailyMedianCausalIndicatorH_const (c : ℝ) (i d : ℕ) :
    dailyMedianCausalIndicatorH (fun _ ↦ c) i d = 0 := by
  rw [dailyMedianCausalIndicatorH_def]
  simp [ProbabilityTheory.centralSampleMedian_const]

/-- Positive scale invariance of `dailyMedianCausalIndicatorH`: rescaling a price series `P` by
any `c > 0` leaves `dailyMedianCausalIndicatorH P i d` unchanged. -/
theorem dailyMedianCausalIndicatorH_smul_pos {c : ℝ} (hc : 0 < c) (P : ℕ → ℝ) (i d : ℕ) :
    dailyMedianCausalIndicatorH (fun t ↦ c * P t) i d = dailyMedianCausalIndicatorH P i d := by
  rw [dailyMedianCausalIndicatorH_def, dailyMedianCausalIndicatorH_def]
  congr 1
  ext k
  exact causalIndicatorH_smul_pos hc P i _

end CausalIndicatorAndAlarms

end Papers.arxiv_2610_29485
