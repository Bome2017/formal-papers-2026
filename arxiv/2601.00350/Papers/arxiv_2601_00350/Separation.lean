module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liang Hong, "The true detection probability versus the subjective detection probability of a
uniformly optimal search plan", arXiv:2601.00350 (v1), https://arxiv.org/abs/2601.00350.
Original paper copyright (c) 2026 Liang Hong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2601_00350/README.md. -/


public import Papers.arxiv_2601_00350.Defs

/-!
# Strict Separation of Subjective and True Detection Probabilities

Formalization of Section 3.2 of Liang Hong (`arXiv:2601.00350v1`), demonstrating strict separation
`P[φ*(·, t)] ≠ P#[φ*(·, t)]` for all `t > 0` under asymmetric two-cell discrete priors and
bivariate Gaussian priors.

## Main declarations

- **Asymmetric two-cell separation**:
  `Papers.arxiv_2601_00350.ex3_waterFillingPlan`,
  `Papers.arxiv_2601_00350.ex3_subjectiveDetectionProb`,
  `Papers.arxiv_2601_00350.ex3_trueDetectionProb`,
  `Papers.arxiv_2601_00350.ex3_trueDetectionProb_le_subjectiveDetectionProb_iff`,
  `Papers.arxiv_2601_00350.ex3_subjectiveDetectionProb_eq_trueDetectionProb_iff`,
  `Papers.arxiv_2601_00350.ex3_subjectiveDetectionProb_lt_trueDetectionProb`,
  `Papers.arxiv_2601_00350.ex3_counterexample_three_fourths`,
  `Papers.arxiv_2601_00350.ex3_subjectiveDetectionProb_ne_trueDetectionProb`.
- **Bivariate Gaussian separation**:
  `Papers.arxiv_2601_00350.ex4_isEffortSchedule`,
  `Papers.arxiv_2601_00350.ex4_waterFillingPlan`,
  `Papers.arxiv_2601_00350.ex4_subjectiveDetectionProb`,
  `Papers.arxiv_2601_00350.ex4_trueDetectionProb`,
  `Papers.arxiv_2601_00350.ex4_subjectiveDetectionProb_lt_trueDetectionProb`,
  `Papers.arxiv_2601_00350.ex4_subjectiveDetectionProb_ne_trueDetectionProb`.

## Source correspondence

Source paper: Liang Hong, *The true detection probability versus the subjective detection
probability of a uniformly optimal search plan*, `arXiv:2601.00350v1`
(`TrueVsSubjective_optimalsearch_Arvix_v1.tex`):

- Example 3 (`\label{ex:discrete2}`, lines 629–662).
- Example 4 (`\label{ex:continuous2}`, lines 667–699).

## Formalization Notes

One direction discrepancy in Section 3.2 of `arXiv:2601.00350v1` is resolved with an explicit
counterexample and sharp equivalence:

1. **Example 3 (`\label{ex:discrete2}`, line 661)**: states `P[φ*(·, t)] ≥ P#[φ*(·, t)] ↔ p ≥ 1/2`
   in the two-cell active regime, whereas `2 √(p (1 - p)) > √(1 / p - 1)` for `p > 1 / 2` yields
   the reversed direction `P#[φ*(·, t)] ≤ P[φ*(·, t)] ↔ p ≤ 1/2` (so `P < P#` when `1/2 < p < 1`).
-/

@[expose] public section

open Filter MeasureTheory Set Optimization.OptimalSearch
open scoped ENNReal Topology

namespace Papers.arxiv_2601_00350

/-! ### Section 3.2: Asymmetric two-cell and bivariate Gaussian separation -/

section Example3

private lemma exp_neg_half_add_log_odds {p K : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-((K + Real.log (p / (1 - p))) / 2)) =
      Real.sqrt (1 / p - 1) * Real.exp (-K / 2) := by
  have hp0 : 0 < p := hp.1
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp.2
  have hinv : Real.exp (-(Real.log (p / (1 - p)) / 2)) = Real.sqrt ((1 - p) / p) := by
    rw [← Real.log_sqrt (div_pos hp0 h1p0).le, Real.exp_neg,
      Real.exp_log (Real.sqrt_pos.mpr (div_pos hp0 h1p0)), ← Real.sqrt_inv, inv_div]
  have hsub_eq : (1 - p) / p = 1 / p - 1 := by field_simp [hp0.ne']
  rw [show -((K + Real.log (p / (1 - p))) / 2) = -(Real.log (p / (1 - p)) / 2) + (-K / 2) by ring,
    Real.exp_add, hinv, hsub_eq]

private lemma exp_neg_half_sub_log_odds {p K : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-((K - Real.log (p / (1 - p))) / 2)) =
      Real.sqrt (p / (1 - p)) * Real.exp (-K / 2) := by
  have hp0 : 0 < p := hp.1
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp.2
  have hfwd : Real.exp (Real.log (p / (1 - p)) / 2) = Real.sqrt (p / (1 - p)) := by
    rw [← Real.log_sqrt (div_pos hp0 h1p0).le,
      Real.exp_log (Real.sqrt_pos.mpr (div_pos hp0 h1p0))]
  rw [show -((K - Real.log (p / (1 - p))) / 2) = Real.log (p / (1 - p)) / 2 + (-K / 2) by ring,
    Real.exp_add, hfwd]

private lemma subjectiveDetectionProb_twoCell_of_abs_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {E : ℝ → ℝ} {t : ℝ} (hEt0 : 0 ≤ E t) (hL : |Real.log (p / (1 - p))| ≤ E t) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
          E x t) =
      1 - 2 * Real.sqrt (p * (1 - p)) * Real.exp (-E t / 2) := by
  have hp0 : 0 < p := hp.1
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp.2
  obtain ⟨h1, h2⟩ := waterFillingPlan_twoCell_of_abs_le zero_lt_one hp hEt0 (by simpa using hL)
  rw [div_one] at h1 h2
  rw [subjectiveDetectionProb_twoCellSet, h1, h2, expSensor_apply, expSensor_apply,
    twoCellDensity_one, twoCellDensity_two]
  simp only [neg_one_mul]
  rw [exp_neg_half_add_log_odds hp, exp_neg_half_sub_log_odds hp]
  have hs1 : p * Real.sqrt (1 / p - 1) = Real.sqrt (p * (1 - p)) := by
    calc p * Real.sqrt (1 / p - 1)
        = Real.sqrt (p ^ 2) * Real.sqrt (1 / p - 1) := by rw [Real.sqrt_sq hp0.le]
      _ = Real.sqrt (p ^ 2 * (1 / p - 1)) := (Real.sqrt_mul (sq_nonneg p) _).symm
      _ = Real.sqrt (p * (1 - p)) := by congr 1; field_simp [hp0.ne']
  have hs2 : (1 - p) * Real.sqrt (p / (1 - p)) = Real.sqrt (p * (1 - p)) := by
    calc (1 - p) * Real.sqrt (p / (1 - p))
        = Real.sqrt ((1 - p) ^ 2) * Real.sqrt (p / (1 - p)) := by rw [Real.sqrt_sq h1p0.le]
      _ = Real.sqrt ((1 - p) ^ 2 * (p / (1 - p))) := (Real.sqrt_mul (sq_nonneg (1 - p)) _).symm
      _ = Real.sqrt (p * (1 - p)) := by congr 1; field_simp [h1p0.ne']
  rw [show (1 - Real.sqrt (1 / p - 1) * Real.exp (-E t / 2)) * p +
      (1 - Real.sqrt (p / (1 - p)) * Real.exp (-E t / 2)) * (1 - p) =
      1 - (p * Real.sqrt (1 / p - 1) + (1 - p) * Real.sqrt (p / (1 - p))) *
        Real.exp (-E t / 2) by ring, hs1, hs2]
  ring

private lemma trueDetectionProb_twoCell_of_abs_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {E : ℝ → ℝ} {t : ℝ} (hEt0 : 0 ≤ E t) (hL : |Real.log (p / (1 - p))| ≤ E t) :
    trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E x t) =
      1 - Real.sqrt (1 / p - 1) * Real.exp (-E t / 2) := by
  obtain ⟨h1, _⟩ := waterFillingPlan_twoCell_of_abs_le zero_lt_one hp hEt0 (by simpa using hL)
  rw [div_one] at h1
  rw [trueDetectionProb_apply, h1, expSensor_apply, neg_one_mul, exp_neg_half_add_log_odds hp]

/-- Closed-form two-cell water-filling allocations `(E t ± log (p / (1 - p))) / 2` for `1 / 2 < p`,
`p < 1`, and `t > 0` when `log (p / (1 - p)) < E t`. -/
theorem ex3_waterFillingPlan {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) {E : ℝ → ℝ}
    (hE_gt : ∀ t > 0, Real.log (p / (1 - p)) < E t) {t : ℝ} (ht : 0 < t) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E 1 t =
        (E t + Real.log (p / (1 - p))) / 2 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E 2 t =
        (E t - Real.log (p / (1 - p))) / 2 := by
  obtain ⟨h1, h2⟩ := waterFillingPlan_twoCell_of_half_le_of_lt zero_lt_one ⟨by linarith, hp1⟩
    hp_half.le (by simpa using hE_gt t ht)
  rw [div_one] at h1 h2; exact ⟨h1, h2⟩

/-- Subjective detection probability `1 - 2 * √(p * (1 - p)) * exp (- E t / 2)` for `1 / 2 < p < 1`
and `t > 0` when `log (p / (1 - p)) < E t`. -/
theorem ex3_subjectiveDetectionProb {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) {E : ℝ → ℝ}
    (hE_gt : ∀ t > 0, Real.log (p / (1 - p)) < E t) {t : ℝ} (ht : 0 < t) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E x t) =
      1 - 2 * Real.sqrt (p * (1 - p)) * Real.exp (-E t / 2) := by
  have hlog_pos : 0 < Real.log (p / (1 - p)) :=
    Real.log_pos ((one_lt_div (sub_pos.mpr hp1)).mpr (by linarith))
  exact subjectiveDetectionProb_twoCell_of_abs_le ⟨by linarith, hp1⟩
    (hlog_pos.trans (hE_gt t ht)).le (by rw [abs_of_pos hlog_pos]; exact (hE_gt t ht).le)

/-- True detection probability `1 - √(1 / p - 1) * exp (- E t / 2)` at cell `1` for `1 / 2 < p < 1`
and `t > 0` when `log (p / (1 - p)) < E t`. -/
theorem ex3_trueDetectionProb {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) {E : ℝ → ℝ}
    (hE_gt : ∀ t > 0, Real.log (p / (1 - p)) < E t) {t : ℝ} (ht : 0 < t) :
    trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E x t) =
      1 - Real.sqrt (1 / p - 1) * Real.exp (-E t / 2) := by
  have hlog_pos : 0 < Real.log (p / (1 - p)) :=
    Real.log_pos ((one_lt_div (sub_pos.mpr hp1)).mpr (by linarith))
  exact trueDetectionProb_twoCell_of_abs_le ⟨by linarith, hp1⟩ (hlog_pos.trans (hE_gt t ht)).le
    (by rw [abs_of_pos hlog_pos]; exact (hE_gt t ht).le)

private lemma two_mul_sqrt_le_sqrt_inv_sub_one_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    2 * Real.sqrt (p * (1 - p)) ≤ Real.sqrt (1 / p - 1) ↔ p ≤ 1 / 2 := by
  have hp0 : 0 < p := hp.1
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp.2
  have hsub_eq : 1 / p - 1 = (1 - p) / p := by field_simp [hp0.ne']
  rw [hsub_eq, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (mul_nonneg hp0.le h1p0.le), Real.sq_sqrt (div_nonneg h1p0.le hp0.le),
    le_div_iff₀ hp0]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · linarith [(sq_le_sq₀ (by positivity) zero_le_one).mp (show (2 * p) ^ 2 ≤ 1 ^ 2 by nlinarith)]
  · have h4 : (2 * p) ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (by positivity) zero_le_one).mpr (by linarith)
    nlinarith

/-- Repaired comparison equivalence in the two-cell active regime (`p ∈ (0, 1)` and
`|log (p / (1 - p))| < E t`): `trueDetectionProb ≤ subjectiveDetectionProb ↔ p ≤ 1 / 2`. -/
theorem ex3_trueDetectionProb_le_subjectiveDetectionProb_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {E : ℝ → ℝ} {t : ℝ} (hL : |Real.log (p / (1 - p))| < E t) :
    trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E x t) ≤
      subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E x t) ↔
      p ≤ 1 / 2 := by
  have hEt0 : 0 ≤ E t := (abs_nonneg _).trans hL.le
  rw [trueDetectionProb_twoCell_of_abs_le hp hEt0 hL.le,
    subjectiveDetectionProb_twoCell_of_abs_le hp hEt0 hL.le, sub_le_sub_iff_left,
    mul_le_mul_iff_left₀ (Real.exp_pos (-E t / 2))]
  exact two_mul_sqrt_le_sqrt_inv_sub_one_iff hp

/-- Equality characterization in the two-cell active regime (`p ∈ (0, 1)` and
`|log (p / (1 - p))| < E t`): `subjectiveDetectionProb = trueDetectionProb ↔ p = 1 / 2`. -/
theorem ex3_subjectiveDetectionProb_eq_trueDetectionProb_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {E : ℝ → ℝ} {t : ℝ} (hL : |Real.log (p / (1 - p))| < E t) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E x t) =
      trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E x t) ↔
      p = 1 / 2 := by
  have hEt0 : 0 ≤ E t := (abs_nonneg _).trans hL.le
  have hexp_pos : 0 < Real.exp (-E t / 2) := Real.exp_pos _
  rw [subjectiveDetectionProb_twoCell_of_abs_le hp hEt0 hL.le,
    trueDetectionProb_twoCell_of_abs_le hp hEt0 hL.le]
  constructor
  · intro heq
    have hsq_eq : 2 * Real.sqrt (p * (1 - p)) = Real.sqrt (1 / p - 1) :=
      mul_right_cancel₀ hexp_pos.ne' (by linarith)
    have hle : p ≤ 1 / 2 := (two_mul_sqrt_le_sqrt_inv_sub_one_iff hp).mp hsq_eq.le
    by_contra hne
    have hsq_lt : (2 * p) ^ 2 < 1 ^ 2 :=
      (sq_lt_sq₀ (by linarith [hp.1]) zero_le_one).mpr (by linarith [lt_of_le_of_ne hle hne])
    have h1p0 : 0 < 1 - p := sub_pos.mpr hp.2
    have hprod_lt : 4 * (p * (1 - p)) < (1 - p) / p := by rw [lt_div_iff₀ hp.1]; nlinarith
    have hsub_eq : 1 / p - 1 = (1 - p) / p := by field_simp [hp.1.ne']
    have hboth := congrArg (· ^ 2) hsq_eq
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hp.1.le h1p0.le), hsub_eq,
      Real.sq_sqrt (div_nonneg h1p0.le hp.1.le)] at hboth; linarith
  · rintro rfl
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
      show (1 : ℝ) / (1 / 2) - 1 = 1 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]; ring

/-- Strict reversal `subjectiveDetectionProb < trueDetectionProb` whenever `1 / 2 < p < 1` and
`log (p / (1 - p)) < E t` for all `t > 0`. -/
theorem ex3_subjectiveDetectionProb_lt_trueDetectionProb {p : ℝ} (hp_half : 1 / 2 < p)
    (hp1 : p < 1) {E : ℝ → ℝ} (hE_gt : ∀ t > 0, Real.log (p / (1 - p)) < E t) {t : ℝ}
    (ht : 0 < t) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E x t) <
      trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
          E x t) := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hp1⟩
  have hlog_pos : 0 < Real.log (p / (1 - p)) :=
    Real.log_pos ((one_lt_div (sub_pos.mpr hp1)).mpr (by linarith))
  have hL : |Real.log (p / (1 - p))| < E t := by rw [abs_of_pos hlog_pos]; exact hE_gt t ht
  exact lt_of_not_ge fun hge ↦
    hp_half.not_ge ((ex3_trueDetectionProb_le_subjectiveDetectionProb_iff hp hL).mp hge)

/-- Concrete counterexample at `p = 3 / 4 ∈ (1 / 2, 1)` and valid effort schedule
`E t = log 3 + 1 + t`: all two-cell exponential hypotheses hold, yet `subjectiveDetectionProb <
trueDetectionProb` for all `t > 0`. -/
theorem ex3_counterexample_three_fourths :
    let p : ℝ := 3 / 4
    let E : ℝ → ℝ := fun t ↦ Real.log 3 + 1 + t
    1 / 2 < p ∧ p < 1 ∧ IsEffortSchedule E ∧ (∀ t > 0, Real.log (p / (1 - p)) < E t) ∧
      ∀ t > 0,
        subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
            (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
              E x t) <
          trueDetectionProb (expSensor 1) 1
            (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
              E x t) := by
  dsimp only
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hE : IsEffortSchedule (fun t ↦ Real.log 3 + 1 + t) :=
    ⟨fun _ ht ↦ add_nonneg (by positivity) ht, fun _ _ _ _ hle ↦ add_le_add_right hle _,
      fun _ ht ↦ add_pos (by positivity) ht⟩
  have hgt : ∀ t > 0, Real.log ((3 / 4 : ℝ) / (1 - 3 / 4)) < Real.log 3 + 1 + t := fun _ ht ↦ by
    rw [show (3 / 4 : ℝ) / (1 - 3 / 4) = 3 by norm_num]; linarith
  exact ⟨by norm_num, by norm_num, hE, hgt,
    fun _ ht ↦ ex3_subjectiveDetectionProb_lt_trueDetectionProb (by norm_num) (by norm_num) hgt ht⟩

/-- Strict separation `P[φ*(·, t)] ≠ P#[φ*(·, t)]` for all `t > 0` in the asymmetric two-cell
active regime (`1 / 2 < p < 1` and `log (p / (1 - p)) < E t`). -/
theorem ex3_subjectiveDetectionProb_ne_trueDetectionProb {p : ℝ} (hp_half : 1 / 2 < p)
    (hp1 : p < 1) {E : ℝ → ℝ} (hE_gt : ∀ t > 0, Real.log (p / (1 - p)) < E t) {t : ℝ}
    (ht : 0 < t) :
    subjectiveDetectionProb Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1) E x t) ≠
      trueDetectionProb (expSensor 1) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor 1)
          E x t) :=
  (ex3_subjectiveDetectionProb_lt_trueDetectionProb hp_half hp1 hE_gt ht).ne

end Example3

section Example4

/-- Constant-speed sweeping schedule `t ↦ W * v * t` is a valid cumulative effort schedule for
`W > 0` and `v > 0`. -/
theorem ex4_isEffortSchedule {W v : ℝ} (hW : 0 < W) (hv : 0 < v) :
    IsEffortSchedule (fun t ↦ W * v * t) :=
  ⟨fun _ ht ↦ mul_nonneg (mul_pos hW hv).le ht,
    fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_left hle (mul_pos hW hv).le,
    fun _ ht ↦ mul_pos (mul_pos hW hv) ht⟩

private lemma sqrt_sweeping_effort {σ W v t : ℝ} (hW : 0 < W) (hv : 0 < v) :
    Real.sqrt ((W * v * t) / (Real.pi * σ ^ 2)) =
      Real.sqrt (W * v / (Real.pi * σ ^ 2)) * Real.sqrt t := by
  rw [show (W * v * t) / (Real.pi * σ ^ 2) = (W * v / (Real.pi * σ ^ 2)) * t by ring,
    Real.sqrt_mul (by positivity)]

/-- Closed-form quadratic-cap water-filling allocation
`max (H * √t - ‖x‖ ^ 2 / (2 * σ ^ 2)) 0` (`H = √(W * v / (π * σ ^ 2))`) under `planarGaussian σ`
(`σ > 0`) and `E t = W * v * t` (`W > 0`, `v > 0`) for `t ≥ 0`. -/
theorem ex4_waterFillingPlan {σ W v : ℝ} (hσ : 0 < σ) (hW : 0 < W) (hv : 0 < v) {t : ℝ}
    (ht : 0 ≤ t) (x : Plane) :
    waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) (fun s ↦ W * v * s) x t =
      max (Real.sqrt (W * v / (Real.pi * σ ^ 2)) * Real.sqrt t - ‖x‖ ^ 2 / (2 * σ ^ 2)) 0 := by
  rw [waterFillingPlan_planarGaussian hσ (mul_nonneg (mul_pos hW hv).le ht) x,
    sqrt_sweeping_effort hW hv]

/-- Subjective detection probability `1 - (1 + H * √t) * exp (- H * √t)`
(`H = √(W * v / (π * σ ^ 2))`) under `planarGaussian σ` (`σ > 0`) and `E t = W * v * t` (`W > 0`,
`v > 0`) for `t ≥ 0`. -/
theorem ex4_subjectiveDetectionProb {σ W v : ℝ} (hσ : 0 < σ) (hW : 0 < W) (hv : 0 < v) {t : ℝ}
    (ht : 0 ≤ t) :
    subjectiveDetectionProb volume univ (planarGaussian σ) (expSensor 1)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) (fun s ↦ W * v * s)
          x t) =
      1 - (1 + Real.sqrt (W * v / (Real.pi * σ ^ 2)) * Real.sqrt t) *
        Real.exp (-Real.sqrt (W * v / (Real.pi * σ ^ 2)) * Real.sqrt t) := by
  rw [subjectiveDetectionProb_waterFillingPlan_planarGaussian (E := fun s ↦ W * v * s) hσ
      (mul_nonneg (mul_pos hW hv).le ht), sqrt_sweeping_effort hW hv, neg_mul]

/-- True detection probability `1 - exp (- H * √t)` at the origin `0 : Plane` under
`planarGaussian σ` (`σ > 0`) and `E t = W * v * t` (`W > 0`, `v > 0`) for `t ≥ 0`. -/
theorem ex4_trueDetectionProb {σ W v : ℝ} (hσ : 0 < σ) (hW : 0 < W) (hv : 0 < v) {t : ℝ}
    (ht : 0 ≤ t) :
    trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) (fun s ↦ W * v * s)
          x t) =
      1 - Real.exp (-Real.sqrt (W * v / (Real.pi * σ ^ 2)) * Real.sqrt t) := by
  rw [trueDetectionProb_waterFillingPlan_planarGaussian (E := fun s ↦ W * v * s) hσ
      (mul_nonneg (mul_pos hW hv).le ht), sqrt_sweeping_effort hW hv, neg_mul]

/-- Strict inequality `P[φ*(·, t)] < P#[φ*(·, t)]` for all `t > 0` under `planarGaussian σ`
(`σ > 0`), true location `0 : Plane`, and `E t = W * v * t` (`W > 0`, `v > 0`). -/
theorem ex4_subjectiveDetectionProb_lt_trueDetectionProb {σ W v : ℝ} (hσ : 0 < σ) (hW : 0 < W)
    (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    subjectiveDetectionProb volume univ (planarGaussian σ) (expSensor 1)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) (fun s ↦ W * v * s)
          x t) <
      trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) (fun s ↦ W * v * s)
          x t) := by
  rw [ex4_subjectiveDetectionProb hσ hW hv ht.le, ex4_trueDetectionProb hσ hW hv ht.le]
  have hH_pos : 0 < Real.sqrt (W * v / (Real.pi * σ ^ 2)) * Real.sqrt t :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr ht)
  nlinarith [Real.exp_pos (-Real.sqrt (W * v / (Real.pi * σ ^ 2)) * Real.sqrt t)]

/-- Strict separation `P[φ*(·, t)] ≠ P#[φ*(·, t)]` for all `t > 0` under `planarGaussian σ`
(`σ > 0`), true location `0 : Plane`, and `E t = W * v * t` (`W > 0`, `v > 0`). -/
theorem ex4_subjectiveDetectionProb_ne_trueDetectionProb {σ W v : ℝ} (hσ : 0 < σ) (hW : 0 < W)
    (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    subjectiveDetectionProb volume univ (planarGaussian σ) (expSensor 1)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) (fun s ↦ W * v * s)
          x t) ≠
      trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) (fun s ↦ W * v * s)
          x t) :=
  (ex4_subjectiveDetectionProb_lt_trueDetectionProb hσ hW hv ht).ne

end Example4

end Papers.arxiv_2601_00350
