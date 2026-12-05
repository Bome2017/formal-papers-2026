module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Xuan Di, Adam N.
   Elmachtoub, "Simple vs. Optimal Congestion Pricing", arXiv:2602.21495 (v3),
   https://arxiv.org/abs/2602.21495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_21495.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Macroscopic Fundamental Diagram (MFD) Core Definitions

This module defines the urban-system Macroscopic Fundamental Diagram (MFD) framework from
Section 4 (`sec:mfd`), including general MFDs satisfying Properties 1 and 2, triangular MFDs
(Figure `fig:triangular-mfd`), the state-dependent speed and waiting-time relations, and the
calibrated New York City Congestion Relief Zone witness.

## Main declarations
- `Papers.arxiv_2602_21495.MFD`: urban traffic system with state-dependent throughput `μ(n)`
  satisfying Properties 1 and 2 (linear free-flow up to critical accumulation `n_c` achieving
  peak throughput `μ_f`, non-increasing beyond `n_c` and strictly decreasing while positive).
- `Papers.arxiv_2602_21495.TriangularMFD`: triangular MFD with jam accumulation `n_j > n_c`,
  peak throughput `μ_f`, and representative trip distance `D`, together with its canonical
  embedding `Papers.arxiv_2602_21495.TriangularMFD.toMFD : MFD`.
- `Papers.arxiv_2602_21495.TriangularMFD.throughput_eq_throughputOfWait`: derivation of
  `μ(n) = n_j / (n_j / μ_f + w(n))` on the congested branch `[n_c, n_j)`.
- `Papers.arxiv_2602_21495.nycCRZInstance`: non-degenerate calibrated NYC CRZ triangular MFD
  witness (Table `tab:calibration_summary_nyc_mfd`).
- `Papers.arxiv_2602_21495.nycCRZSmoothMFD`: calibrated NYC CRZ general `MFD` witness with
  strictly decreasing congested throughput (`μ(n) = μ_f n_c / n` for `n > n_c`).
- `Papers.arxiv_2602_21495.nycCRZBottleneck`: calibrated NYC CRZ `Bottleneck` witness matching
  Table `tab:calibration_summary_nyc_mfd` (`μ = μ_f = 45000`, `Λ = 900000`, `z_C = 0.9`,
  `z_T = 1.8`).

## Source correspondence
Formalizes Section 4 (`sec:mfd`, Figure `fig:triangular-mfd`, and the MFD waiting-throughput
relation in `subsec:static-tolls-mfd`) of `arXiv:2602.21495v3`.
-/

public section

namespace Papers.arxiv_2602_21495

/-- Macroscopic Fundamental Diagram (MFD) urban traffic system satisfying Properties 1 and 2
of Section 4 (`sec:mfd`):
- **Property 1**: There exists a critical vehicle accumulation `n_c > 0` beyond which
  additional vehicles reduce total outflow (`μ` is antitone on `[n_c, ∞)` and strictly
  decreasing wherever `0 < μ(n₁)`, so `μ(n) < μ_f` for every `n > n_c`, including triangular
  MFDs that drop to `0` at jam accumulation `n_j`).
- **Property 2**: For `0 ≤ n ≤ n_c`, throughput is linear `μ(n) = (μ_f / n_c) n`, achieving
  its maximum `μ_f > 0` at `n = n_c`. -/
structure MFD where
  /-- Critical vehicle accumulation `n_c`. -/
  critAccum : ℝ
  /-- Maximum achievable system throughput `μ_f = μ(n_c)`. -/
  maxThroughput : ℝ
  /-- State-dependent system outflow capacity `μ(n)` as a function of vehicle accumulation `n`. -/
  throughput : ℝ → ℝ
  /-- Critical accumulation is positive. -/
  hCrit_pos : 0 < critAccum
  /-- Peak throughput is positive. -/
  hMaxThroughput_pos : 0 < maxThroughput
  /-- Throughput is nonnegative for all `n ≥ 0`. -/
  hThroughput_nonneg : ∀ n, 0 ≤ n → 0 ≤ throughput n
  /-- Property 2: linear free-flow throughput on `[0, n_c]`. -/
  hFreeFlow : ∀ n, 0 ≤ n → n ≤ critAccum →
    throughput n = maxThroughput / critAccum * n
  /-- Property 1 (monotonicity): throughput is non-increasing on the congested branch `n ≥ n_c`. -/
  hCongested_antitone : ∀ n₁ n₂, critAccum ≤ n₁ → n₁ ≤ n₂ → throughput n₂ ≤ throughput n₁
  /-- Property 1 (strict decrease while positive): beyond `n_c`, positive outflow strictly
  decreases with accumulation. -/
  hCongested_strictAnti_of_pos :
    ∀ n₁ n₂, critAccum ≤ n₁ → n₁ < n₂ → 0 < throughput n₁ → throughput n₂ < throughput n₁

namespace MFD

lemma throughput_at_crit (M : MFD) : M.throughput M.critAccum = M.maxThroughput := by
  rw [M.hFreeFlow M.critAccum M.hCrit_pos.le le_rfl]
  exact div_mul_cancel₀ M.maxThroughput M.hCrit_pos.ne'

lemma throughput_le_max (M : MFD) {n : ℝ} (hn : 0 ≤ n) :
    M.throughput n ≤ M.maxThroughput := by
  by_cases h : n ≤ M.critAccum
  · rw [M.hFreeFlow n hn h]
    calc
      M.maxThroughput / M.critAccum * n ≤ M.maxThroughput / M.critAccum * M.critAccum :=
        mul_le_mul_of_nonneg_left h (div_nonneg M.hMaxThroughput_pos.le M.hCrit_pos.le)
      _ = M.maxThroughput := div_mul_cancel₀ M.maxThroughput M.hCrit_pos.ne'
  · push Not at h
    rw [← M.throughput_at_crit]
    exact M.hCongested_antitone M.critAccum n le_rfl h.le

lemma throughput_lt_max_of_ne_crit (M : MFD) {n : ℝ} (hn : 0 ≤ n) (hne : n ≠ M.critAccum) :
    M.throughput n < M.maxThroughput := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [M.hFreeFlow n hn hlt.le]
    calc
      M.maxThroughput / M.critAccum * n < M.maxThroughput / M.critAccum * M.critAccum :=
        mul_lt_mul_of_pos_left hlt (div_pos M.hMaxThroughput_pos M.hCrit_pos)
      _ = M.maxThroughput := div_mul_cancel₀ M.maxThroughput M.hCrit_pos.ne'
  · have hpos : 0 < M.throughput M.critAccum := M.throughput_at_crit.symm ▸ M.hMaxThroughput_pos
    rw [← M.throughput_at_crit]
    exact M.hCongested_strictAnti_of_pos M.critAccum n le_rfl hgt hpos

end MFD

/-- Triangular Macroscopic Fundamental Diagram (Figure `fig:triangular-mfd` and
Section `subsec:static-tolls-mfd`) with critical accumulation `n_c`, jam accumulation
`n_j > n_c`, maximum throughput `μ_f`, average trip distance `D`, and free-flow speed
`v_f = D μ_f / n_c`. -/
@[ext]
structure TriangularMFD where
  /-- Critical vehicle accumulation `n_c`. -/
  critAccum : ℝ
  /-- Jam vehicle accumulation `n_j` at which outflow reaches zero. -/
  jamAccum : ℝ
  /-- Peak system throughput `μ_f`. -/
  maxThroughput : ℝ
  /-- Representative fixed trip distance `D`. -/
  tripDistance : ℝ
  /-- Critical accumulation is positive. -/
  hCrit_pos : 0 < critAccum
  /-- Jam accumulation strictly exceeds critical accumulation (`n_c < n_j`). -/
  hCrit_lt_jam : critAccum < jamAccum
  /-- Peak throughput is positive. -/
  hMaxThroughput_pos : 0 < maxThroughput
  /-- Trip distance is positive. -/
  hDistance_pos : 0 < tripDistance

namespace TriangularMFD

lemma jamAccum_pos (T : TriangularMFD) : 0 < T.jamAccum :=
  T.hCrit_pos.trans T.hCrit_lt_jam

/-- Free-flow speed `v_f = D · μ_f / n_c`. -/
noncomputable def freeFlowSpeed (T : TriangularMFD) : ℝ :=
  T.tripDistance * T.maxThroughput / T.critAccum

lemma freeFlowSpeed_def (T : TriangularMFD) :
    T.freeFlowSpeed = T.tripDistance * T.maxThroughput / T.critAccum := by rfl

lemma freeFlowSpeed_pos (T : TriangularMFD) : 0 < T.freeFlowSpeed := by
  rw [freeFlowSpeed_def]
  exact div_pos (mul_pos T.hDistance_pos T.hMaxThroughput_pos) T.hCrit_pos

/-- Free-flow travel time `t_f = D / v_f = n_c / μ_f`. -/
noncomputable def freeFlowTime (T : TriangularMFD) : ℝ :=
  T.tripDistance / T.freeFlowSpeed

lemma freeFlowTime_eq (T : TriangularMFD) :
    T.freeFlowTime = T.critAccum / T.maxThroughput := by
  rw [freeFlowTime, freeFlowSpeed_def]
  have hD : T.tripDistance ≠ 0 := T.hDistance_pos.ne'
  have hμ : T.maxThroughput ≠ 0 := T.hMaxThroughput_pos.ne'
  have hnc : T.critAccum ≠ 0 := T.hCrit_pos.ne'
  field_simp

/-- Triangular MFD outflow `μ(n)` for vehicle accumulation `n`: linear up to `n_c`,
linearly declining to `0` on `[n_c, n_j]`, and `0` beyond `n_j`. -/
noncomputable def throughput (T : TriangularMFD) (n : ℝ) : ℝ :=
  if n ≤ T.critAccum then
    T.maxThroughput / T.critAccum * n
  else if n ≤ T.jamAccum then
    T.maxThroughput * (T.jamAccum - n) / (T.jamAccum - T.critAccum)
  else
    0

lemma throughput_uncongested (T : TriangularMFD) {n : ℝ} (hn : n ≤ T.critAccum) :
    T.throughput n = T.maxThroughput / T.critAccum * n := by
  simp [throughput, hn]

lemma throughput_congested (T : TriangularMFD) {n : ℝ}
    (h1 : T.critAccum ≤ n) (h2 : n ≤ T.jamAccum) :
    T.throughput n = T.maxThroughput * (T.jamAccum - n) / (T.jamAccum - T.critAccum) := by
  by_cases hlt : n ≤ T.critAccum
  · have heq : n = T.critAccum := le_antisymm hlt h1
    subst heq
    rw [T.throughput_uncongested le_rfl]
    have hnc : T.critAccum ≠ 0 := T.hCrit_pos.ne'
    have hsub : T.jamAccum - T.critAccum ≠ 0 := (sub_pos.mpr T.hCrit_lt_jam).ne'
    field_simp
  · simp [throughput, hlt, h2]

lemma throughput_nonneg (T : TriangularMFD) {n : ℝ} (hn : 0 ≤ n) :
    0 ≤ T.throughput n := by
  by_cases h1 : n ≤ T.critAccum
  · rw [T.throughput_uncongested h1]
    exact mul_nonneg (div_nonneg T.hMaxThroughput_pos.le T.hCrit_pos.le) hn
  · push Not at h1
    by_cases h2 : n ≤ T.jamAccum
    · rw [T.throughput_congested h1.le h2]
      exact div_nonneg (mul_nonneg T.hMaxThroughput_pos.le (sub_nonneg.mpr h2))
        (sub_pos.mpr T.hCrit_lt_jam).le
    · simp [throughput, not_le.mpr h1, h2]

lemma throughput_le_max (T : TriangularMFD) (n : ℝ) :
    T.throughput n ≤ T.maxThroughput := by
  by_cases h1 : n ≤ T.critAccum
  · rw [T.throughput_uncongested h1]
    calc
      T.maxThroughput / T.critAccum * n ≤ T.maxThroughput / T.critAccum * T.critAccum :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg T.hMaxThroughput_pos.le T.hCrit_pos.le)
      _ = T.maxThroughput := div_mul_cancel₀ T.maxThroughput T.hCrit_pos.ne'
  · push Not at h1
    by_cases h2 : n ≤ T.jamAccum
    · rw [T.throughput_congested h1.le h2]
      have hsub : 0 < T.jamAccum - T.critAccum := sub_pos.mpr T.hCrit_lt_jam
      rw [div_le_iff₀ hsub]
      nlinarith [T.hMaxThroughput_pos]
    · simp [throughput, not_le.mpr h1, h2, T.hMaxThroughput_pos.le]

/-- System speed `v(n) = D · μ(n) / n` as trip distance times the slope from the origin
to `(n, μ(n))`. -/
noncomputable def speed (T : TriangularMFD) (n : ℝ) : ℝ :=
  T.tripDistance * T.throughput n / n

lemma speed_def (T : TriangularMFD) (n : ℝ) :
    T.speed n = T.tripDistance * T.throughput n / n := by rfl

/-- Queuing/waiting delay `w(n) = D / v(n) - D / v_f = n / μ(n) - n_c / μ_f` for
positive accumulation `n ∈ (0, n_j)`. -/
noncomputable def waitingTime (T : TriangularMFD) (n : ℝ) : ℝ :=
  T.tripDistance / T.speed n - T.freeFlowTime

lemma waitingTime_eq (T : TriangularMFD) {n : ℝ}
    (hn : 0 < n) (hμ : 0 < T.throughput n) :
    T.waitingTime n = n / T.throughput n - T.critAccum / T.maxThroughput := by
  rw [waitingTime, speed_def, T.freeFlowTime_eq]
  have hD : T.tripDistance ≠ 0 := T.hDistance_pos.ne'
  have hμ' : T.throughput n ≠ 0 := hμ.ne'
  have hn' : n ≠ 0 := hn.ne'
  field_simp

/-- Closed-form congested throughput as a function of waiting time `w ≥ 0`:
`μ = n_j / (n_j / μ_f + w)` (proof of Theorem `thm:rev-static-tolls-mfd`). -/
noncomputable def throughputOfWait (T : TriangularMFD) (w : ℝ) : ℝ :=
  T.jamAccum / (T.jamAccum / T.maxThroughput + w)

lemma throughputOfWait_def (T : TriangularMFD) (w : ℝ) :
    T.throughputOfWait w = T.jamAccum / (T.jamAccum / T.maxThroughput + w) := by rfl

lemma throughputOfWait_zero (T : TriangularMFD) :
    T.throughputOfWait 0 = T.maxThroughput := by
  rw [throughputOfWait_def, add_zero, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ T.jamAccum_pos.ne']

lemma throughputOfWait_pos (T : TriangularMFD) {w : ℝ} (hw : 0 ≤ w) :
    0 < T.throughputOfWait w := by
  rw [throughputOfWait_def]
  exact div_pos T.jamAccum_pos
    (add_pos_of_pos_of_nonneg (div_pos T.jamAccum_pos T.hMaxThroughput_pos) hw)

/-- On the congested branch `n ∈ [n_c, n_j)`, throughput satisfies
`μ(n) = n_j / (n_j / μ_f + w(n))`. -/
theorem throughput_eq_throughputOfWait (T : TriangularMFD) {n : ℝ}
    (h1 : T.critAccum ≤ n) (h2 : n < T.jamAccum) :
    T.throughput n = T.throughputOfWait (T.waitingTime n) := by
  have hn_pos : 0 < n := T.hCrit_pos.trans_le h1
  have hsub_pos : 0 < T.jamAccum - T.critAccum := sub_pos.mpr T.hCrit_lt_jam
  have hjn_pos : 0 < T.jamAccum - n := sub_pos.mpr h2
  have hμ_eq : T.throughput n =
      T.maxThroughput * (T.jamAccum - n) / (T.jamAccum - T.critAccum) :=
    T.throughput_congested h1 h2.le
  have hμ_pos : 0 < T.throughput n := by
    rw [hμ_eq]
    exact div_pos (mul_pos T.hMaxThroughput_pos hjn_pos) hsub_pos
  have hμf : T.maxThroughput ≠ 0 := T.hMaxThroughput_pos.ne'
  have hsub : T.jamAccum - T.critAccum ≠ 0 := hsub_pos.ne'
  have hjn : T.jamAccum - n ≠ 0 := hjn_pos.ne'
  have hnj : T.jamAccum ≠ 0 := T.jamAccum_pos.ne'
  have hden_eq : T.jamAccum / T.maxThroughput + T.waitingTime n =
      T.jamAccum * (T.jamAccum - T.critAccum) / (T.maxThroughput * (T.jamAccum - n)) := by
    rw [T.waitingTime_eq hn_pos hμ_pos, hμ_eq]
    field_simp
    ring
  rw [throughputOfWait_def, hden_eq, hμ_eq]
  field_simp

/-- On the congested branch `[n_c, n_j]`, triangular MFD throughput is strictly decreasing. -/
lemma throughput_strictAnti_on_congested (T : TriangularMFD) {n₁ n₂ : ℝ}
    (h1 : T.critAccum ≤ n₁) (hlt : n₁ < n₂) (h2 : n₂ ≤ T.jamAccum) :
    T.throughput n₂ < T.throughput n₁ := by
  rw [T.throughput_congested h1 (hlt.le.trans h2), T.throughput_congested (h1.trans hlt.le) h2]
  have hsub : 0 < T.jamAccum - T.critAccum := sub_pos.mpr T.hCrit_lt_jam
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left hlt T.jamAccum)
    T.hMaxThroughput_pos) hsub

/-- Inverse relation on the congested branch: accumulation `n` as a function of waiting
time `w ≥ 0`, satisfying `n_c ≤ n < n_j` and `w(n) = w`. -/
noncomputable def accumOfWait (T : TriangularMFD) (w : ℝ) : ℝ :=
  T.jamAccum - T.throughputOfWait w / T.maxThroughput * (T.jamAccum - T.critAccum)

lemma accumOfWait_def (T : TriangularMFD) (w : ℝ) :
    T.accumOfWait w =
      T.jamAccum - T.throughputOfWait w / T.maxThroughput * (T.jamAccum - T.critAccum) := by rfl

lemma critAccum_le_accumOfWait (T : TriangularMFD) {w : ℝ} (hw : 0 ≤ w) :
    T.critAccum ≤ T.accumOfWait w := by
  rw [accumOfWait_def, throughputOfWait_def]
  have hμf : 0 < T.maxThroughput := T.hMaxThroughput_pos
  have hnj : 0 < T.jamAccum := T.jamAccum_pos
  have hden : 0 < T.jamAccum / T.maxThroughput + w :=
    add_pos_of_pos_of_nonneg (div_pos hnj hμf) hw
  have hle : T.jamAccum / (T.jamAccum / T.maxThroughput + w) / T.maxThroughput ≤ 1 := by
    rw [div_le_one hμf, div_le_iff₀ hden]
    have : T.jamAccum / T.maxThroughput * T.maxThroughput = T.jamAccum :=
      div_mul_cancel₀ _ hμf.ne'
    nlinarith
  have hsub : 0 < T.jamAccum - T.critAccum := sub_pos.mpr T.hCrit_lt_jam
  nlinarith

lemma accumOfWait_lt_jamAccum (T : TriangularMFD) {w : ℝ} (hw : 0 ≤ w) :
    T.accumOfWait w < T.jamAccum := by
  rw [accumOfWait_def]
  have hpos : 0 < T.throughputOfWait w / T.maxThroughput * (T.jamAccum - T.critAccum) :=
    mul_pos (div_pos (T.throughputOfWait_pos hw) T.hMaxThroughput_pos) (sub_pos.mpr T.hCrit_lt_jam)
  linarith

lemma throughput_accumOfWait (T : TriangularMFD) {w : ℝ} (hw : 0 ≤ w) :
    T.throughput (T.accumOfWait w) = T.throughputOfWait w := by
  rw [T.throughput_congested (T.critAccum_le_accumOfWait hw) (T.accumOfWait_lt_jamAccum hw).le,
    accumOfWait_def]
  have hμf : T.maxThroughput ≠ 0 := T.hMaxThroughput_pos.ne'
  have hsub : T.jamAccum - T.critAccum ≠ 0 := (sub_pos.mpr T.hCrit_lt_jam).ne'
  field_simp
  ring

lemma waitingTime_accumOfWait (T : TriangularMFD) {w : ℝ} (hw : 0 ≤ w) :
    T.waitingTime (T.accumOfWait w) = w := by
  have hn_pos : 0 < T.accumOfWait w := T.hCrit_pos.trans_le (T.critAccum_le_accumOfWait hw)
  have hμ_eq : T.throughput (T.accumOfWait w) = T.throughputOfWait w := T.throughput_accumOfWait hw
  have hμ_pos : 0 < T.throughput (T.accumOfWait w) := hμ_eq ▸ T.throughputOfWait_pos hw
  rw [T.waitingTime_eq hn_pos hμ_pos, hμ_eq, accumOfWait_def, throughputOfWait_def]
  have hμf : T.maxThroughput ≠ 0 := T.hMaxThroughput_pos.ne'
  have hnj : T.jamAccum ≠ 0 := T.jamAccum_pos.ne'
  have hden2 : T.jamAccum + T.maxThroughput * w ≠ 0 :=
    (add_pos_of_pos_of_nonneg T.jamAccum_pos (mul_nonneg T.hMaxThroughput_pos.le hw)).ne'
  have hden : T.jamAccum / T.maxThroughput + w ≠ 0 :=
    (add_pos_of_pos_of_nonneg (div_pos T.jamAccum_pos T.hMaxThroughput_pos) hw).ne'
  field_simp
  ring

/-- Canonical embedding of a `TriangularMFD` into the general `MFD` class (confirming that
every triangular MFD satisfies Properties 1 and 2 of Section 4, `arxiv_oct2026.tex:1313, 1336`). -/
noncomputable def toMFD (T : TriangularMFD) : MFD where
  critAccum := T.critAccum
  maxThroughput := T.maxThroughput
  throughput := T.throughput
  hCrit_pos := T.hCrit_pos
  hMaxThroughput_pos := T.hMaxThroughput_pos
  hThroughput_nonneg := fun _ hn ↦ T.throughput_nonneg hn
  hFreeFlow := fun _ _ hn ↦ T.throughput_uncongested hn
  hCongested_antitone := by
    intro n₁ n₂ h1 hle
    by_cases h2j : n₂ ≤ T.jamAccum
    · rw [T.throughput_congested h1 (hle.trans h2j), T.throughput_congested (h1.trans hle) h2j]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) T.hMaxThroughput_pos.le)
        (sub_pos.mpr T.hCrit_lt_jam).le
    · push Not at h2j
      have hc_lt2 : ¬ n₂ ≤ T.critAccum := not_le.mpr (T.hCrit_lt_jam.trans h2j)
      rw [TriangularMFD.throughput, ite_eq_right_iff.mpr (fun h ↦ absurd h hc_lt2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr h2j))]
      exact T.throughput_nonneg (T.hCrit_pos.le.trans h1)
  hCongested_strictAnti_of_pos := by
    intro n₁ n₂ h1 hlt hpos
    have h1j : n₁ < T.jamAccum := by
      by_contra! hge
      have hc_lt1 : ¬ n₁ ≤ T.critAccum := not_le.mpr (T.hCrit_lt_jam.trans_le hge)
      by_cases heq : n₁ ≤ T.jamAccum
      · rw [T.throughput_congested h1 heq, le_antisymm heq hge, sub_self, mul_zero,
          zero_div] at hpos
        exact lt_irrefl 0 hpos
      · rw [TriangularMFD.throughput, ite_eq_right_iff.mpr (fun h ↦ absurd h hc_lt1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h heq)] at hpos
        exact lt_irrefl 0 hpos
    by_cases h2j : n₂ ≤ T.jamAccum
    · rw [T.throughput_congested h1 h1j.le, T.throughput_congested (h1.trans hlt.le) h2j]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (sub_lt_sub_left hlt _) T.hMaxThroughput_pos)
        (sub_pos.mpr T.hCrit_lt_jam)
    · push Not at h2j
      have hc_lt2 : ¬ n₂ ≤ T.critAccum := not_le.mpr (T.hCrit_lt_jam.trans h2j)
      rw [TriangularMFD.throughput, ite_eq_right_iff.mpr (fun h ↦ absurd h hc_lt2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr h2j))]
      exact hpos

@[simp] lemma toMFD_critAccum (T : TriangularMFD) : T.toMFD.critAccum = T.critAccum := by rfl
@[simp] lemma toMFD_maxThroughput (T : TriangularMFD) : T.toMFD.maxThroughput =
  T.maxThroughput := by
  rfl
@[simp] lemma toMFD_throughput (T : TriangularMFD) (n : ℝ) :
    T.toMFD.throughput n = T.throughput n := by rfl

end TriangularMFD

/-- Intended-domain witness: calibrated New York City CRZ triangular MFD
(Table `tab:calibration_summary_nyc_mfd`, `n_j = 70000`, `μ_f = 45000`, `D = 6`,
`v_f = 40`, `n_c = D μ_f / v_f = 6750`). -/
def nycCRZInstance : TriangularMFD where
  critAccum := 6750
  jamAccum := 70000
  maxThroughput := 45000
  tripDistance := 6
  hCrit_pos := by norm_num
  hCrit_lt_jam := by norm_num
  hMaxThroughput_pos := by norm_num
  hDistance_pos := by norm_num

/-- Intended-domain witness: calibrated New York City CRZ general MFD
(Table `tab:calibration_summary_nyc_mfd`, `n_c = 6750`, `μ_f = 45000`, with strictly decreasing
congested branch `μ(n) = μ_f n_c / n` for `n > n_c`). -/
noncomputable def nycCRZSmoothMFD : MFD where
  critAccum := 6750
  maxThroughput := 45000
  throughput := fun n ↦ if n ≤ 6750 then 45000 / 6750 * n else 45000 * 6750 / n
  hCrit_pos := by norm_num
  hMaxThroughput_pos := by norm_num
  hThroughput_nonneg := by
    intro n hn
    split_ifs
    · exact mul_nonneg (by norm_num) hn
    · exact div_nonneg (by norm_num) hn
  hFreeFlow := by
    intro n _ hn
    exact ite_eq_left_iff.mpr fun h ↦ absurd hn h
  hCongested_antitone := by
    intro n₁ n₂ h₁ hle
    have hlhs :
        (if n₂ ≤ 6750 then (45000 : ℝ) / 6750 * n₂ else 45000 * 6750 / n₂) =
          45000 * 6750 / n₂ := by
      split_ifs with h
      · have heq : n₂ = 6750 := le_antisymm h (h₁.trans hle)
        rw [heq]; norm_num
      · rfl
    have hrhs :
        (if n₁ ≤ 6750 then (45000 : ℝ) / 6750 * n₁ else 45000 * 6750 / n₁) =
          45000 * 6750 / n₁ := by
      split_ifs with h
      · have heq : n₁ = 6750 := le_antisymm h h₁
        rw [heq]; norm_num
      · rfl
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hle
  hCongested_strictAnti_of_pos := by
    intro n₁ n₂ h₁ hlt _
    have h₂ : ¬ n₂ ≤ 6750 := by linarith
    have hlhs :
        (if n₂ ≤ 6750 then (45000 : ℝ) / 6750 * n₂ else 45000 * 6750 / n₂) =
          45000 * 6750 / n₂ :=
      ite_eq_right_iff.mpr fun h ↦ absurd h h₂
    have hrhs :
        (if n₁ ≤ 6750 then (45000 : ℝ) / 6750 * n₁ else 45000 * 6750 / n₁) =
          45000 * 6750 / n₁ := by
      split_ifs with h
      · have heq : n₁ = 6750 := le_antisymm h h₁
        rw [heq]
        norm_num
      · rfl
    rw [hlhs, hrhs]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) hlt

/-- Intended-domain witness: calibrated New York City CRZ bottleneck instance
(Table `tab:calibration_summary_nyc_mfd`, `c_W = $40`, `$3` fare + `34.5` min transit time at
discomfort `η = 3`, giving `z_T = 72 / 40 = 9 / 5` and `z_T - z_C = 9 / 10`). -/
noncomputable def nycCRZBottleneck : Bottleneck where
  t₁ := 5
  t₂ := 10
  totalDemand := 900000
  capacity := 45000
  earlyPenalty := 61 / 100
  latePenalty := 24 / 10
  carCost := 9 / 10
  transitCost := 9 / 5
  ht_lt := by norm_num
  hDemand_pos := by norm_num
  hCapacity_pos := by norm_num
  hEarly_pos := by norm_num
  hEarly_lt_one := by norm_num
  hLate_pos := by norm_num

/-- The calibrated NYC CRZ bottleneck witness operates in the congested regime `μ < λ`. -/
lemma nycCRZBottleneck_congested : nycCRZBottleneck.IsCongested := by
  rw [Bottleneck.isCongested_iff, Bottleneck.arrivalRate_def]
  dsimp [nycCRZBottleneck]
  norm_num

/-- The calibrated NYC CRZ bottleneck witness has positive car cost advantage `z_T - z_C > 0`. -/
lemma nycCRZBottleneck_costDiff_pos : 0 < nycCRZBottleneck.costDiff := by
  rw [Bottleneck.costDiff_def]
  dsimp [nycCRZBottleneck]
  norm_num

/-- The calibrated NYC CRZ bottleneck capacity equals the peak smooth MFD throughput `μ_f`. -/
lemma nycCRZBottleneck_cap_eq :
    nycCRZBottleneck.capacity = nycCRZSmoothMFD.maxThroughput := by
  rfl

end Papers.arxiv_2602_21495

end
