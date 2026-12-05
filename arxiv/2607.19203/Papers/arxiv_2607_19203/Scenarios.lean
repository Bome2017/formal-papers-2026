module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, Henrique M.
   Oliveira, "Evolutionary Entropy Shapes Lifespan of the Greenland Shark", arXiv:2607.19203
   (v2), https://arxiv.org/abs/2607.19203. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19203.Basic
public import Papers.arxiv_2607_19203.Quantiles
public import Papers.arxiv_2607_19203.CriticalThreshold

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Greenland Shark Demographic Scenarios and Comparative Long-Lived Species Context

This module formalizes the demographic regime classification, interval-midpoint calibration,
longevity-calibrated Greenland shark (*Somniosus microcephalus*, `A = 156`) scenarios, quantile
sensitivity checks, Perron growth rate bound, and comparative supercritical scaling across
exceptionally long-lived species from Sections 2, 3, 4, and 5 of
*Evolutionary Entropy Shapes Lifespan of the Greenland Shark* (`arXiv:2607.19203v2`).

## Main declarations

- `IsSubcritical` and `IsSupercritical`: demographic persistence regime predicates `q < q_c(A)`
  and `q_c(A) < q`, characterized by the sign of `dH/dq`.
- `calibrationIntervalLower`, `calibrationIntervalUpper`, `calibrationMidpoint`, and
  `reproductiveQuantile_calibrationMidpoint`: exact target-age calibration interval endpoints and
  proof that their arithmetic midpoint achieves `B_p(A, q) = B`.
- `greenlandShark_criticalThreshold_bounds`, `greenlandShark_critical_secondDeriv_bounds`, and
  `greenlandShark_amplificationFactor_bounds`: rigorous bounds at `A = 156` (`0.976295 < q_c(156)
  < 0.97630`, `-9.26 < H''(156, q_c(156)) < -9.23`, and `41.18 < Γ(156) < 41.20`).
- `greenlandShark_lower_scenario`, `greenlandShark_central_scenario`,
  `greenlandShark_upper_scenario`, and `greenlandShark_central_growthRate_bound`: verification
  of the calibrated scenarios (`B_{95} ∈ {272, 392, 512}`), regime straddling across `q_c(156)`,
  and the Perron growth rate bound `log λ < 0.01267`.
- `normalizedSupercriticalPersistence`: common normalized supercritical calibration
  `q_i = q_{c,i} + η_ref (1 - q_{c,i})` (`\label{app:comparative_context}`), invariance of
  normalized critical distance, monotonicity in maturity age, and quantitative separation between
  *Somniosus microcephalus* (`A = 156`) and *Arctica islandica* (`A = 55`).

## Source correspondence

- `greenlandshark_EL.tex`, Section 2, Section 3 (Tables 1–2), Section 4, and Section 5
  (`\label{app:comparative_context}`, Table 4).
-/

public section

namespace Papers.arxiv_2607_19203

/-! ### Demographic Regime Classification and Calibration Midpoints -/

/-- Subcritical persistence regime `0 < q < q_c(A)`, where evolutionary entropy `H(A, q)` increases
monotonically with `q`. -/
def IsSubcritical (A q : ℝ) : Prop :=
  0 < q ∧ q < criticalThreshold A

/-- Definitional unfolding of `IsSubcritical`. -/
@[simp]
theorem isSubcritical_iff (A q : ℝ) :
    IsSubcritical A q ↔ 0 < q ∧ q < criticalThreshold A :=
  Iff.rfl

/-- Supercritical persistence regime `q_c(A) < q < 1`, where evolutionary entropy `H(A, q)`
decreases monotonically with `q` and admits a unique finite entropy-maximizing window. -/
def IsSupercritical (A q : ℝ) : Prop :=
  criticalThreshold A < q ∧ q < 1

/-- Definitional unfolding of `IsSupercritical`. -/
@[simp]
theorem isSupercritical_iff (A q : ℝ) :
    IsSupercritical A q ↔ criticalThreshold A < q ∧ q < 1 :=
  Iff.rfl

/-- For `A > 0` and `0 < q < 1`, subcriticality `q < q_c(A)` is equivalent to positive entropy
sensitivity `dH/dq(A, q) > 0`. -/
theorem isSubcritical_iff_deriv_pos {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    IsSubcritical A q ↔ 0 < deriv (evolutionaryEntropy A) q := by
  have hderiv := (hasDerivAt_evolutionaryEntropy hA hq0 hq1).deriv
  have hden : 0 < (A * (1 - q) + q) ^ 2 := by
    have : 0 < A * (1 - q) + q := by nlinarith
    positivity
  rw [isSubcritical_iff, hderiv, div_pos_iff_of_pos_right hden]
  refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hnum ↦ ⟨hq0, ?_⟩⟩
  · have hpow_lt : q ^ A < criticalThreshold A ^ A := Real.rpow_lt_rpow hq0.le hlt hA
    have hqc := criticalThreshold_spec hA
    have h1q : q ^ A < 1 - q := by linarith
    have hlog_lt : Real.log (q ^ A) < Real.log (1 - q) :=
      Real.log_lt_log (Real.rpow_pos_of_pos hq0 A) h1q
    rw [Real.log_rpow hq0] at hlog_lt
    linarith
  · have hlog_lt : Real.log (q ^ A) < Real.log (1 - q) := by
      rw [Real.log_rpow hq0]
      linarith
    have h1q : q ^ A < 1 - q :=
      (Real.log_lt_log_iff (Real.rpow_pos_of_pos hq0 A) (sub_pos.mpr hq1)).mp hlog_lt
    by_contra hle
    push Not at hle
    have hpow_ge : criticalThreshold A ^ A ≤ q ^ A :=
      Real.rpow_le_rpow (criticalThreshold_pos hA).le hle hA.le
    have hqc := criticalThreshold_spec hA
    linarith

/-- For `A > 0` and `0 < q < 1`, supercriticality `q_c(A) < q` is equivalent to negative entropy
sensitivity `dH/dq(A, q) < 0`. -/
theorem isSupercritical_iff_deriv_neg {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    IsSupercritical A q ↔ deriv (evolutionaryEntropy A) q < 0 := by
  have hderiv := (hasDerivAt_evolutionaryEntropy hA hq0 hq1).deriv
  have hden : 0 < (A * (1 - q) + q) ^ 2 := by
    have : 0 < A * (1 - q) + q := by nlinarith
    positivity
  rw [isSupercritical_iff, hderiv, div_neg_iff]
  refine ⟨fun ⟨hgt, _⟩ ↦ Or.inr ⟨?_, hden⟩, fun h ↦ ?_⟩
  · have hpow_gt : criticalThreshold A ^ A < q ^ A :=
      Real.rpow_lt_rpow (criticalThreshold_pos hA).le hgt hA
    have hqc := criticalThreshold_spec hA
    have h1q : 1 - q < q ^ A := by linarith
    have hlog_lt : Real.log (1 - q) < Real.log (q ^ A) :=
      Real.log_lt_log (sub_pos.mpr hq1) h1q
    rw [Real.log_rpow hq0] at hlog_lt
    linarith
  · rcases h with ⟨_, hden_neg⟩ | ⟨hnum, _⟩
    · linarith
    · have hlog_lt : Real.log (1 - q) < Real.log (q ^ A) := by
        rw [Real.log_rpow hq0]
        linarith
      have h1q : 1 - q < q ^ A :=
        (Real.log_lt_log_iff (sub_pos.mpr hq1) (Real.rpow_pos_of_pos hq0 A)).mp hlog_lt
      refine ⟨?_, hq1⟩
      by_contra hle
      push Not at hle
      have hpow_le : q ^ A ≤ criticalThreshold A ^ A := Real.rpow_le_rpow hq0.le hle hA.le
      have hqc := criticalThreshold_spec hA
      linarith

/-- Lower endpoint `(1 - p)^(1 / (B - A))` of the target-age calibration interval. -/
noncomputable def calibrationIntervalLower (A B : ℕ) (p : ℝ) : ℝ :=
  (1 - p) ^ ((1 : ℝ) / ((B : ℝ) - (A : ℝ)))

/-- Upper endpoint `(1 - p)^(1 / (B - A + 1))` of the target-age calibration interval. -/
noncomputable def calibrationIntervalUpper (A B : ℕ) (p : ℝ) : ℝ :=
  (1 - p) ^ ((1 : ℝ) / ((B : ℝ) - (A : ℝ) + 1))

/-- Arithmetic midpoint of the target-age calibration interval for `B_p(A, q) = B`. -/
noncomputable def calibrationMidpoint (A B : ℕ) (p : ℝ) : ℝ :=
  (calibrationIntervalLower A B p + calibrationIntervalUpper A B p) / 2

private lemma calibrationInterval_lt {A B : ℕ} (hAB : A < B) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    calibrationIntervalLower A B p < calibrationIntervalUpper A B p := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_lt : 1 - p < 1 := sub_lt_self 1 hp0
  have hBA_pos : (0 : ℝ) < (B : ℝ) - (A : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hAB)
  have hexp : (1 : ℝ) / ((B : ℝ) - (A : ℝ) + 1) < (1 : ℝ) / ((B : ℝ) - (A : ℝ)) :=
    one_div_lt_one_div_of_lt hBA_pos (by linarith)
  exact Real.rpow_lt_rpow_of_exponent_gt h1p_pos h1p_lt hexp

/-- For `A < B` and `0 < p < 1`, the interval midpoint lies strictly in `(0, 1)`. -/
theorem calibrationMidpoint_mem_Ioo {A B : ℕ} (hAB : A < B) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < calibrationMidpoint A B p ∧ calibrationMidpoint A B p < 1 := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_lt : 1 - p < 1 := sub_lt_self 1 hp0
  have hBA1_pos : (0 : ℝ) < (B : ℝ) - (A : ℝ) + 1 := by
    have : (0 : ℝ) < (B : ℝ) - (A : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hAB)
    linarith
  have hlo_pos : 0 < calibrationIntervalLower A B p := Real.rpow_pos_of_pos h1p_pos _
  have hlt := calibrationInterval_lt hAB hp0 hp1
  have hhi_lt : calibrationIntervalUpper A B p < 1 :=
    Real.rpow_lt_one h1p_pos.le h1p_lt (one_div_pos.mpr hBA1_pos)
  unfold calibrationMidpoint
  exact ⟨by linarith, by linarith⟩

/-- The arithmetic midpoint of the target-age calibration interval achieves `B_p(A, q) = B`. -/
theorem reproductiveQuantile_calibrationMidpoint {A B : ℕ} (hAB : A < B) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    reproductiveQuantile A (calibrationMidpoint A B p) p = B := by
  obtain ⟨hq0, hq1⟩ := calibrationMidpoint_mem_Ioo hAB hp0 hp1
  rw [reproductiveQuantile_eq_iff hAB hq0 hq1 hp0 hp1]
  have hlt := calibrationInterval_lt hAB hp0 hp1
  unfold calibrationMidpoint calibrationIntervalLower calibrationIntervalUpper at hlt ⊢
  exact ⟨by linarith, by linarith⟩

/-! ### Numerical Brackets and Greenland Shark (`A = 156`) Calibration Scenarios -/

private lemma criticalThreshold_gt_of_nat {n : ℕ} (hn : 0 < n) {a : ℝ} (_ha0 : 0 < a)
    (hneg : a ^ n + a - 1 < 0) :
    a < criticalThreshold (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqc := criticalThreshold_spec hn_pos
  rw [Real.rpow_natCast] at hqc
  by_contra hle
  push Not at hle
  have hpow : criticalThreshold (n : ℝ) ^ n ≤ a ^ n :=
    pow_le_pow_left₀ (criticalThreshold_pos hn_pos).le hle n
  linarith

private lemma criticalThreshold_lt_of_nat {n : ℕ} (hn : 0 < n) {b : ℝ} (hb0 : 0 ≤ b)
    (hpos : 0 < b ^ n + b - 1) :
    criticalThreshold (n : ℝ) < b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqc := criticalThreshold_spec hn_pos
  rw [Real.rpow_natCast] at hqc
  by_contra hle
  push Not at hle
  have hpow : b ^ n ≤ criticalThreshold (n : ℝ) ^ n :=
    pow_le_pow_left₀ hb0 hle n
  linarith

private lemma reproductiveQuantile_eq_of_pow {A B : ℕ} (hAB : A < B) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hlo : 1 - p < q ^ (B - A)) (hhi : q ^ (B - A + 1) ≤ 1 - p) :
    reproductiveQuantile A q p = B := by
  rw [reproductiveQuantile_eq_iff hAB hq0 hq1 hp0 hp1]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hBA_pos : (0 : ℝ) < (B : ℝ) - (A : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hAB)
  have hBA1_pos : (0 : ℝ) < (B : ℝ) - (A : ℝ) + 1 := by linarith
  have h1 : (1 - p) ^ ((1 : ℝ) / ((B : ℝ) - (A : ℝ))) < q := by
    rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg h1p.le _) hq0.le hBA_pos, ← Real.rpow_mul h1p.le,
      one_div_mul_cancel hBA_pos.ne', Real.rpow_one, ← Nat.cast_sub hAB.le, Real.rpow_natCast]
    exact hlo
  have h2 : q ≤ (1 - p) ^ ((1 : ℝ) / ((B : ℝ) - (A : ℝ) + 1)) := by
    rw [← Real.rpow_le_rpow_iff hq0.le (Real.rpow_nonneg h1p.le _) hBA1_pos, ← Real.rpow_mul h1p.le,
      one_div_mul_cancel hBA1_pos.ne', Real.rpow_one]
    have hcast : (B : ℝ) - (A : ℝ) + 1 = ((B - A + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hAB.le, Nat.cast_one]
    rw [hcast, Real.rpow_natCast]
    exact hhi
  exact ⟨h1, h2⟩

private lemma pow_split_add {q : ℝ} {a b c : ℕ} (h : a + b = c) :
    q ^ c = q ^ a * q ^ b := by
  rw [← h, pow_add]

/-- Rigorous enclosure `0.976295 < q_c(156) < 0.97630` for the Greenland shark critical
persistence threshold at maturity age `A = 156` years. -/
theorem greenlandShark_criticalThreshold_bounds :
    (0.976295 : ℝ) < criticalThreshold 156 ∧ criticalThreshold 156 < 0.97630 := by
  refine ⟨criticalThreshold_gt_of_nat (by norm_num) (by norm_num) (by norm_num),
    criticalThreshold_lt_of_nat (by norm_num) (by norm_num) (by norm_num)⟩

/-- Bounds on the normalized amplification factor `Γ(156) = q_c(156) / (1 - q_c(156))` at
`A = 156`, verifying `41.18 < Γ(156) < 41.20` (reported as `41.19` in equation
`\label{eq:amplification-factor}`). -/
theorem greenlandShark_amplificationFactor_bounds :
    (41.18 : ℝ) < criticalThreshold 156 / (1 - criticalThreshold 156) ∧
      criticalThreshold 156 / (1 - criticalThreshold 156) < 41.20 := by
  obtain ⟨hlo, hhi⟩ := greenlandShark_criticalThreshold_bounds
  have h1qc : 0 < 1 - criticalThreshold 156 := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ h1qc]
    linarith
  · rw [div_lt_iff₀ h1qc]
    linarith

/-- Second-derivative curvature bounds `-9.26 < (d²H/dq²)(156, q_c(156)) < -9.23` at the critical
peak for `A = 156` (reported as `-9.246` in Section 4). -/
theorem greenlandShark_critical_secondDeriv_bounds :
    (-9.26 : ℝ) < deriv (deriv (evolutionaryEntropy 156)) (criticalThreshold 156) ∧
      deriv (deriv (evolutionaryEntropy 156)) (criticalThreshold 156) < -9.23 := by
  rw [(hasDerivAt_deriv_evolutionaryEntropy_critical (by norm_num : (0 : ℝ) < 156)).deriv]
  obtain ⟨hlo, hhi⟩ := greenlandShark_criticalThreshold_bounds
  set qc := criticalThreshold 156
  have hq1_lo : (0.02370 : ℝ) < 1 - qc := by linarith
  have hq1_hi : 1 - qc < 0.023705 := by linarith
  have hprod1_lo : (0.976295 : ℝ) * 0.02370 < qc * (1 - qc) := by nlinarith
  have hprod1_hi : qc * (1 - qc) < 0.97630 * 0.023705 := by nlinarith
  have hlin_lo : (4.6735 : ℝ) < 156 * (1 - qc) + qc := by linarith
  have hlin_hi : 156 * (1 - qc) + qc < 4.6743 := by linarith
  have hden_lo : (0.1080 : ℝ) < qc * (1 - qc) * (156 * (1 - qc) + qc) := by nlinarith
  have hden_hi : qc * (1 - qc) * (156 * (1 - qc) + qc) < 0.1083 := by nlinarith
  have hden_pos : 0 < qc * (1 - qc) * (156 * (1 - qc) + qc) := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    linarith
  · rw [div_lt_iff₀ hden_pos]
    linarith

/-- Lower longevity-calibrated Greenland shark scenario (`A = 156`, `B_{95} = 272`,
`q = 0.974613`): lies strictly in the subcritical regime `q < q_c(156)` and yields
`(B_{50}, B_{75}, B_{90}, B_{95}) = (182, 209, 245, 272)`. -/
theorem greenlandShark_lower_scenario :
    IsSubcritical 156 0.974613 ∧
      reproductiveQuantile 156 0.974613 0.50 = 182 ∧
      reproductiveQuantile 156 0.974613 0.75 = 209 ∧
      reproductiveQuantile 156 0.974613 0.90 = 245 ∧
      reproductiveQuantile 156 0.974613 0.95 = 272 := by
  obtain ⟨hlo, _⟩ := greenlandShark_criticalThreshold_bounds
  refine ⟨⟨by norm_num, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Central longevity-calibrated Greenland shark scenario (`A = 156`, `B_{95} = 392`,
`q = 0.987413`): lies strictly in the supercritical regime `q > q_c(156)` and yields
`(B_{50}, B_{75}, B_{90}, B_{95}, B_{99}) = (210, 265, 337, 392, 519)`. -/
theorem greenlandShark_central_scenario :
    IsSupercritical 156 0.987413 ∧
      reproductiveQuantile 156 0.987413 0.50 = 210 ∧
      reproductiveQuantile 156 0.987413 0.75 = 265 ∧
      reproductiveQuantile 156 0.987413 0.90 = 337 ∧
      reproductiveQuantile 156 0.987413 0.95 = 392 ∧
      reproductiveQuantile 156 0.987413 0.99 = 519 := by
  obtain ⟨_, hhi⟩ := greenlandShark_criticalThreshold_bounds
  refine ⟨⟨by linarith, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · rw [pow_split_add (by norm_num : 200 + 163 = 519 - 156)]
      norm_num
    · rw [pow_split_add (by norm_num : 200 + 164 = 519 - 156 + 1)]
      norm_num

/-- Upper longevity-calibrated Greenland shark scenario (`A = 156`, `B_{95} = 512`,
`q = 0.991632`): lies strictly in the supercritical regime `q > q_c(156)` and yields
`(B_{50}, B_{75}, B_{90}, B_{95}) = (238, 320, 430, 512)`. -/
theorem greenlandShark_upper_scenario :
    IsSupercritical 156 0.991632 ∧
      reproductiveQuantile 156 0.991632 0.50 = 238 ∧
      reproductiveQuantile 156 0.991632 0.75 = 320 ∧
      reproductiveQuantile 156 0.991632 0.90 = 430 ∧
      reproductiveQuantile 156 0.991632 0.95 = 512 := by
  obtain ⟨_, hhi⟩ := greenlandShark_criticalThreshold_bounds
  refine ⟨⟨by linarith, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · rw [pow_split_add (by norm_num : 150 + 124 = 430 - 156)]
      norm_num
    · rw [pow_split_add (by norm_num : 150 + 125 = 430 - 156 + 1)]
      norm_num
  · refine reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · rw [pow_split_add (by norm_num : 200 + 156 = 512 - 156)]
      norm_num
    · rw [pow_split_add (by norm_num : 200 + 157 = 512 - 156 + 1)]
      norm_num

/-- Quantile sensitivity check (Table 2): assigning the central longevity estimate `392` years
successively to `B_{90}`, `B_{95}`, and `B_{99}` yields supercritical persistence parameters
(`q ∈ {0.990311, 0.987413, 0.980716}`) in every case. -/
theorem greenlandShark_quantile_sensitivity :
    (IsSupercritical 156 0.990311 ∧ reproductiveQuantile 156 0.990311 0.90 = 392) ∧
      (IsSupercritical 156 0.987413 ∧ reproductiveQuantile 156 0.987413 0.95 = 392) ∧
      (IsSupercritical 156 0.980716 ∧ reproductiveQuantile 156 0.980716 0.99 = 392) := by
  obtain ⟨_, hhi⟩ := greenlandShark_criticalThreshold_bounds
  refine ⟨⟨⟨by linarith, by norm_num⟩, ?_⟩, ⟨⟨by linarith, by norm_num⟩, ?_⟩,
    ⟨⟨by linarith, by norm_num⟩, ?_⟩⟩
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact reproductiveQuantile_eq_of_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Numerical Perron growth rate bound at the central Greenland shark scenario `q = 0.987413`:
if `0 < ρ ≤ 1`, `λ > 0`, and `0.987413 = ρ / λ`, then `log λ ≤ -log(0.987413) < 0.01267`
(Section 2, line 281). -/
theorem greenlandShark_central_growthRate_bound {ρ growthRate : ℝ}
    (hrho0 : 0 < ρ) (hrho1 : ρ ≤ 1) (hlam : 0 < growthRate)
    (hq : (0.987413 : ℝ) = ρ / growthRate) :
    Real.log growthRate ≤ -Real.log 0.987413 ∧ Real.log growthRate < 0.01267 := by
  have hbound := (log_growthRate_le_neg_log_persistence hrho0 hrho1 hlam hq).2
  refine ⟨hbound, ?_⟩
  have hexp : (1 : ℝ) + 0.01267 + (0.01267 : ℝ) ^ 2 / 2 ≤ Real.exp 0.01267 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.01267) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum ⊢
    linarith
  have hprod : (1 : ℝ) < 0.987413 * Real.exp 0.01267 := by nlinarith
  have hlog : Real.log 1 < Real.log (0.987413 * Real.exp 0.01267) :=
    Real.log_lt_log zero_lt_one hprod
  rw [Real.log_one, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

/-! ### Comparative Supercritical Scaling Across Long-Lived Species -/

/-- Supercritical persistence parameter `q_i = q_c(A_i) + η_ref (1 - q_c(A_i))` assigned to a
species with maturity age `A_i` at common normalized supercritical distance `η_ref` (Section 5,
`\label{app:comparative_context}`). -/
noncomputable def normalizedSupercriticalPersistence (A_i η_ref : ℝ) : ℝ :=
  criticalThreshold A_i + η_ref * (1 - criticalThreshold A_i)

/-- Definitional expansion of `normalizedSupercriticalPersistence`. -/
theorem normalizedSupercriticalPersistence_def (A_i η_ref : ℝ) :
    normalizedSupercriticalPersistence A_i η_ref =
      criticalThreshold A_i + η_ref * (1 - criticalThreshold A_i) := by
  unfold normalizedSupercriticalPersistence
  rfl

/-- For any `A_i > 0` and `0 < η_ref < 1`, `normalizedSupercriticalPersistence A_i η_ref` lies
strictly in the supercritical regime `(q_c(A_i), 1)`. -/
theorem isSupercritical_normalizedSupercriticalPersistence {A_i η_ref : ℝ}
    (hA : 0 < A_i) (heta0 : 0 < η_ref) (heta1 : η_ref < 1) :
    IsSupercritical A_i (normalizedSupercriticalPersistence A_i η_ref) := by
  have h1qc : 0 < 1 - criticalThreshold A_i := sub_pos.mpr (criticalThreshold_lt_one hA)
  unfold IsSupercritical normalizedSupercriticalPersistence
  exact ⟨by nlinarith, by nlinarith⟩

/-- Normalized distance invariance: `(q_i - q_c(A_i)) / (1 - q_c(A_i)) = η_ref`. -/
theorem normalizedDistance_normalizedSupercriticalPersistence {A_i η_ref : ℝ} (hA : 0 < A_i) :
    (normalizedSupercriticalPersistence A_i η_ref - criticalThreshold A_i) /
      (1 - criticalThreshold A_i) = η_ref := by
  have h1qc : 1 - criticalThreshold A_i ≠ 0 :=
    sub_ne_zero.mpr (criticalThreshold_lt_one hA).ne'
  unfold normalizedSupercriticalPersistence
  field_simp [h1qc]
  ring

/-- At fixed normalized supercritical position `0 < η_ref < 1`, `normalizedSupercriticalPersistence`
is strictly increasing in the age at first reproduction `A_i > 0`. -/
theorem strictMonoOn_normalizedSupercriticalPersistence {η_ref : ℝ}
    (_heta0 : 0 < η_ref) (heta1 : η_ref < 1) :
    StrictMonoOn (fun A_i ↦ normalizedSupercriticalPersistence A_i η_ref) (Set.Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  have hqc : criticalThreshold A₁ < criticalThreshold A₂ :=
    strictMonoOn_criticalThreshold hA₁ hA₂ hlt
  unfold normalizedSupercriticalPersistence
  nlinarith

/-- Rigorous enclosure `0.947745 < q_c(55) < 0.94775` for the ocean quahog (*Arctica islandica*,
`A = 55`), the next largest critical threshold among the comparative species in Table 4. -/
theorem arcticaIslandica_criticalThreshold_bounds :
    (0.947745 : ℝ) < criticalThreshold 55 ∧ criticalThreshold 55 < 0.94775 := by
  refine ⟨criticalThreshold_gt_of_nat (by norm_num) (by norm_num) (by norm_num),
    criticalThreshold_lt_of_nat (by norm_num) (by norm_num) (by norm_num)⟩

/-- Comparative demographic separation (Section 5, lines 834–864): at the common normalized
supercritical position `η_ref ∈ (0.46896, 0.46897)` of the Greenland shark reference scenario,
*Somniosus microcephalus* (`A = 156`) exhibits a strictly larger critical threshold, generation
time (`> 234` vs `< 91` years), and `99%` reproductive quantile (`≥ 519` vs `≤ 218` years) than
*Arctica islandica* (`A = 55`). -/
theorem greenlandShark_vs_arcticaIslandica_separation {η_ref : ℝ}
    (heta_lo : 0.46896 < η_ref) (heta_hi : η_ref < 0.46897) :
    criticalThreshold 55 < criticalThreshold 156 ∧
      generationTime 55 (normalizedSupercriticalPersistence 55 η_ref) < 91 ∧
      234 < generationTime 156 (normalizedSupercriticalPersistence 156 η_ref) ∧
      reproductiveQuantile 55 (normalizedSupercriticalPersistence 55 η_ref) 0.99 ≤ 218 ∧
      519 ≤ reproductiveQuantile 156 (normalizedSupercriticalPersistence 156 η_ref) 0.99 := by
  obtain ⟨h55_lo, h55_hi⟩ := arcticaIslandica_criticalThreshold_bounds
  obtain ⟨h156_lo, h156_hi⟩ := greenlandShark_criticalThreshold_bounds
  set q55 := normalizedSupercriticalPersistence 55 η_ref
  set q156 := normalizedSupercriticalPersistence 156 η_ref
  have hq55_bounds : (0.97225 : ℝ) < q55 ∧ q55 < 0.97226 := by
    dsimp only [q55, normalizedSupercriticalPersistence]
    exact ⟨by nlinarith, by nlinarith⟩
  have hq156_bounds : (0.98741 : ℝ) < q156 ∧ q156 < 0.98742 := by
    dsimp only [q156, normalizedSupercriticalPersistence]
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · rw [generationTime_def]
    have h1q : 0 < 1 - q55 := by linarith [hq55_bounds.2]
    have hdiv : q55 / (1 - q55) < 36 := by
      rw [div_lt_iff₀ h1q]
      linarith [hq55_bounds.1, hq55_bounds.2]
    linarith
  · rw [generationTime_def]
    have h1q : 0 < 1 - q156 := by linarith [hq156_bounds.2]
    have hdiv : 78 < q156 / (1 - q156) := by
      rw [lt_div_iff₀ h1q]
      linarith [hq156_bounds.1, hq156_bounds.2]
    linarith
  · rw [reproductiveQuantile_le_iff_one_sub_pow (by norm_num) (by linarith [hq55_bounds.1])
      (by linarith [hq55_bounds.2]) (by norm_num) (by norm_num)]
    have hpow : q55 ^ (218 - 55 + 1) ≤ (0.97226 : ℝ) ^ 164 :=
      pow_le_pow_left₀ (by linarith [hq55_bounds.1]) hq55_bounds.2.le 164
    norm_num at hpow ⊢
    linarith
  · by_contra hlt
    push Not at hlt
    have hle : reproductiveQuantile 156 q156 0.99 ≤ 518 := by omega
    rw [reproductiveQuantile_le_iff_one_sub_pow (by norm_num) (by linarith [hq156_bounds.1])
      (by linarith [hq156_bounds.2]) (by norm_num) (by norm_num)] at hle
    have hpow : (0.98741 : ℝ) ^ 363 ≤ q156 ^ (519 - 1 - 156 + 1) :=
      pow_le_pow_left₀ (by norm_num) hq156_bounds.1.le 363
    rw [pow_split_add (by norm_num : 200 + 163 = 363)] at hpow
    norm_num at hpow hle
    linarith

end Papers.arxiv_2607_19203
