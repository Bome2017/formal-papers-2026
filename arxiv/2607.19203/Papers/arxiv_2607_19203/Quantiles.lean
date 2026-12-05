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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Interval

/-!
# Reproductive Quantiles and Target-Age Calibration Intervals

This module formalizes cumulative reproductive contributions, discrete reproductive quantiles
`B_p`, their least-age variational characterization, the target-age interval inversion theorem,
and rigid translation invariance with respect to age at first reproduction from Section 3 and
Subsection 4.1 of *Evolutionary Entropy Shapes Lifespan of the Greenland Shark*
(`arXiv:2607.19203v2`).

## Main declarations

- `sum_reproductivePMF_Icc`: closed-form cumulative reproductive contribution
  `∑_{j = A}^B p_j = 1 - q^(B - A + 1)` for `A ≤ B`.
- `quantileOffset` and `reproductiveQuantile`: discrete reproductive quantile
  `B_p(A, q) = A + ⌈log(1 - p) / log q⌉ - 1 = A + C_p(q)`.
- `reproductiveQuantile_le_iff`: characterization of `B_p(A, q)` as the smallest age `B ≥ A`
  at which cumulative reproductive output reaches `p`.
- `reproductiveQuantile_eq_iff`: exact interval characterization
  `B_p(A, q) = B ↔ (1 - p)^(1 / (B - A)) < q ∧ q ≤ (1 - p)^(1 / (B - A + 1))` for `B > A`.
- `reproductiveQuantile_add_shift`: rigid translation `B_p(A + δ, q) = δ + B_p(A, q)` under
  shifts in age at first reproduction.

## Source correspondence

- `greenlandshark_EL.tex`, Section 3 (`\label{eq:quantile-age}`,
  `\label{eq:quantile-interval}`) and Subsection 4.1 (`B_p = A + C_p(q)`).
-/

public section

namespace Papers.arxiv_2607_19203

/-- Closed-form cumulative reproductive contribution up to age `B ≥ A` for `reproductivePMF`:
`∑_{j = A}^B p_j = 1 - q^(B - A + 1)`. -/
theorem sum_reproductivePMF_Icc {A B : ℕ} (hAB : A ≤ B) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑ j ∈ Finset.Icc A B, (reproductivePMF A q hq0 hq1 j).toReal) = 1 - q ^ (B - A + 1) := by
  have hshift :
      (∑ j ∈ Finset.Icc A B, (reproductivePMF A q hq0 hq1 j).toReal) =
        ∑ k ∈ Finset.range (B - A + 1), (1 - q) * q ^ k := by
    refine Finset.sum_bij (fun j _ ↦ j - A) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨A + k, Finset.mem_Icc.mpr ⟨Nat.le_add_right A k, by omega⟩,
        Nat.add_sub_cancel_left A k⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact reproductivePMF_toReal_of_le hj.1 q hq0 hq1
  rw [hshift, ← Finset.mul_sum, mul_comm (1 - q), geom_sum_mul_neg]

/-- Maturity-independent reproductive quantile offset `C_p(q) = ⌈log(1 - p) / log q⌉ - 1`. -/
noncomputable def quantileOffset (q p : ℝ) : ℕ :=
  Int.toNat ⌈Real.log (1 - p) / Real.log q⌉ - 1

/-- Definitional expansion of `quantileOffset`. -/
theorem quantileOffset_def (q p : ℝ) :
    quantileOffset q p = Int.toNat ⌈Real.log (1 - p) / Real.log q⌉ - 1 := by
  unfold quantileOffset
  rfl

/-- Discrete reproductive quantile `B_p(A, q) = A + ⌈log(1 - p) / log q⌉ - 1`, the smallest age
at which cumulative reproductive contribution reaches `p ∈ (0, 1)`. -/
noncomputable def reproductiveQuantile (A : ℕ) (q p : ℝ) : ℕ :=
  A + quantileOffset q p

/-- Definitional expansion of `reproductiveQuantile`. -/
theorem reproductiveQuantile_def (A : ℕ) (q p : ℝ) :
    reproductiveQuantile A q p = A + quantileOffset q p := by
  unfold reproductiveQuantile
  rfl

/-- Rigid translation of reproductive quantiles under shifts in age at first reproduction:
`B_p(A₁ + A₂, q) = A₁ + B_p(A₂, q)`. -/
theorem reproductiveQuantile_add_shift (A₁ A₂ : ℕ) (q p : ℝ) :
    reproductiveQuantile (A₁ + A₂) q p = A₁ + reproductiveQuantile A₂ q p := by
  unfold reproductiveQuantile
  omega

private lemma log_one_sub_div_log_pos {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < Real.log (1 - p) / Real.log q := by
  have hlogp : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  exact div_pos_of_neg_of_neg hlogp hlogq

private lemma one_le_ceil_log_div {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (1 : ℤ) ≤ ⌈Real.log (1 - p) / Real.log q⌉ :=
  Int.ceil_pos.mpr (log_one_sub_div_log_pos hq0 hq1 hp0 hp1)

private lemma one_le_toNat_ceil_log_div {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ Int.toNat ⌈Real.log (1 - p) / Real.log q⌉ := by
  have h := one_le_ceil_log_div hq0 hq1 hp0 hp1
  omega

/-- For `0 < q < 1` and `0 < p < 1`, the reproductive quantile `B_p(A, q)` is always at least
`A`. -/
theorem self_le_reproductiveQuantile (A : ℕ) (q p : ℝ) :
    A ≤ reproductiveQuantile A q p := by
  unfold reproductiveQuantile
  exact Nat.le_add_right A _

/-- Least-age threshold characterization: for `B ≥ A`, `B_p(A, q) ≤ B` if and only if the
cumulative reproductive contribution up to age `B` is at least `p`. -/
theorem reproductiveQuantile_le_iff_one_sub_pow {A B : ℕ} (hAB : A ≤ B) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    reproductiveQuantile A q p ≤ B ↔ p ≤ 1 - q ^ (B - A + 1) := by
  have hceil1 : 1 ≤ Int.toNat ⌈Real.log (1 - p) / Real.log q⌉ :=
    one_le_toNat_ceil_log_div hq0 hq1 hp0 hp1
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpow_pos : 0 < q ^ (B - A + 1) := pow_pos hq0 _
  have hnat :
      reproductiveQuantile A q p ≤ B ↔
        ⌈Real.log (1 - p) / Real.log q⌉ ≤ ((B - A + 1 : ℕ) : ℤ) := by
    unfold reproductiveQuantile quantileOffset
    omega
  rw [hnat, Int.ceil_le]
  have hcast : (((B - A + 1 : ℕ) : ℤ) : ℝ) = (B : ℝ) - (A : ℝ) + 1 := by
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_sub hAB, Nat.cast_one]
  rw [hcast]
  constructor
  · intro hdiv
    have hmul : ((B : ℝ) - (A : ℝ) + 1) * Real.log q ≤ Real.log (1 - p) := by
      have h := mul_le_mul_of_nonpos_right hdiv hlogq.le
      rwa [div_mul_cancel₀ _ hlogq.ne] at h
    have hlogpow : Real.log (q ^ (B - A + 1)) ≤ Real.log (1 - p) := by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_sub hAB, Nat.cast_one]
      exact hmul
    have hpow_le : q ^ (B - A + 1) ≤ 1 - p := (Real.log_le_log_iff hpow_pos h1p).mp hlogpow
    linarith
  · intro hp_le
    have hpow_le : q ^ (B - A + 1) ≤ 1 - p := by linarith
    have hlogpow : Real.log (q ^ (B - A + 1)) ≤ Real.log (1 - p) :=
      (Real.log_le_log_iff hpow_pos h1p).mpr hpow_le
    rw [Real.log_pow, Nat.cast_add, Nat.cast_sub hAB, Nat.cast_one] at hlogpow
    exact (div_le_iff_of_neg hlogq).mpr hlogpow

/-- Least-age characterization directly in terms of the partial sum of `reproductivePMF`:
`B_p(A, q)` is the smallest integer age `B ≥ A` at which `∑_{j = A}^B p_j ≥ p`. -/
theorem reproductiveQuantile_le_iff {A B : ℕ} (hAB : A ≤ B) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    reproductiveQuantile A q p ≤ B ↔
      p ≤ ∑ j ∈ Finset.Icc A B, (reproductivePMF A q hq0 hq1 j).toReal := by
  rw [sum_reproductivePMF_Icc hAB hq0 hq1,
    reproductiveQuantile_le_iff_one_sub_pow hAB hq0 hq1 hp0 hp1]

/-- Target-age interval characterization (`\label{eq:quantile-interval}`): for any prescribed
integer target age `B > A`, `B_p(A, q) = B` if and only if
`(1 - p)^(1 / (B - A)) < q ≤ (1 - p)^(1 / (B - A + 1))`. -/
theorem reproductiveQuantile_eq_iff {A B : ℕ} (hAB : A < B) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    reproductiveQuantile A q p = B ↔
      (1 - p) ^ ((1 : ℝ) / ((B : ℝ) - (A : ℝ))) < q ∧
        q ≤ (1 - p) ^ ((1 : ℝ) / ((B : ℝ) - (A : ℝ) + 1)) := by
  have hceil1 : 1 ≤ Int.toNat ⌈Real.log (1 - p) / Real.log q⌉ :=
    one_le_toNat_ceil_log_div hq0 hq1 hp0 hp1
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hBA_pos : (0 : ℝ) < (B : ℝ) - (A : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hAB)
  have hBA1_pos : (0 : ℝ) < (B : ℝ) - (A : ℝ) + 1 := by linarith
  have hnat :
      reproductiveQuantile A q p = B ↔
        ((B - A : ℕ) : ℤ) < ⌈Real.log (1 - p) / Real.log q⌉ ∧
          ⌈Real.log (1 - p) / Real.log q⌉ ≤ ((B - A + 1 : ℕ) : ℤ) := by
    unfold reproductiveQuantile quantileOffset
    omega
  rw [hnat, Int.lt_ceil, Int.ceil_le]
  have hcast0 : (((B - A : ℕ) : ℤ) : ℝ) = (B : ℝ) - (A : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sub hAB.le]
  have hcast1 : (((B - A + 1 : ℕ) : ℤ) : ℝ) = (B : ℝ) - (A : ℝ) + 1 := by
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_sub hAB.le, Nat.cast_one]
  rw [hcast0, hcast1]
  constructor
  · rintro ⟨hlt, hle⟩
    have hmul_lt : Real.log (1 - p) < ((B : ℝ) - (A : ℝ)) * Real.log q :=
      (lt_div_iff_of_neg hlogq).mp hlt
    have hmul_le : ((B : ℝ) - (A : ℝ) + 1) * Real.log q ≤ Real.log (1 - p) :=
      (div_le_iff_of_neg hlogq).mp hle
    have hlog_lt : Real.log ((1 - p) ^ ((1 : ℝ) / ((B : ℝ) - (A : ℝ)))) < Real.log q := by
      rw [Real.log_rpow h1p]
      calc (1 / ((B : ℝ) - (A : ℝ))) * Real.log (1 - p)
          = Real.log (1 - p) / ((B : ℝ) - (A : ℝ)) := by ring
        _ < Real.log q := (div_lt_iff₀ hBA_pos).mpr (by linarith)
    have hlog_le : Real.log q ≤ Real.log ((1 - p) ^ ((1 : ℝ) / ((B : ℝ) - (A : ℝ) + 1))) := by
      rw [Real.log_rpow h1p]
      calc Real.log q
          ≤ Real.log (1 - p) / ((B : ℝ) - (A : ℝ) + 1) :=
            (le_div_iff₀ hBA1_pos).mpr (by linarith)
        _ = (1 / ((B : ℝ) - (A : ℝ) + 1)) * Real.log (1 - p) := by ring
    exact ⟨(Real.log_lt_log_iff (Real.rpow_pos_of_pos h1p _) hq0).mp hlog_lt,
      (Real.log_le_log_iff hq0 (Real.rpow_pos_of_pos h1p _)).mp hlog_le⟩
  · rintro ⟨hq_gt, hq_le⟩
    have hlog_lt : Real.log ((1 - p) ^ ((1 : ℝ) / ((B : ℝ) - (A : ℝ)))) < Real.log q :=
      (Real.log_lt_log_iff (Real.rpow_pos_of_pos h1p _) hq0).mpr hq_gt
    have hlog_le : Real.log q ≤ Real.log ((1 - p) ^ ((1 : ℝ) / ((B : ℝ) - (A : ℝ) + 1))) :=
      (Real.log_le_log_iff hq0 (Real.rpow_pos_of_pos h1p _)).mpr hq_le
    rw [Real.log_rpow h1p] at hlog_lt hlog_le
    have hmul_lt : Real.log (1 - p) < ((B : ℝ) - (A : ℝ)) * Real.log q := by
      have h := (div_lt_iff₀ hBA_pos).mp
        (by simpa [one_div, div_eq_inv_mul] using hlog_lt :
          Real.log (1 - p) / ((B : ℝ) - (A : ℝ)) < Real.log q)
      linarith
    have hmul_le : ((B : ℝ) - (A : ℝ) + 1) * Real.log q ≤ Real.log (1 - p) := by
      have h := (le_div_iff₀ hBA1_pos).mp
        (by simpa [one_div, div_eq_inv_mul] using hlog_le :
          Real.log q ≤ Real.log (1 - p) / ((B : ℝ) - (A : ℝ) + 1))
      linarith
    exact ⟨(lt_div_iff_of_neg hlogq).mpr hmul_lt, (div_le_iff_of_neg hlogq).mpr hmul_le⟩

/-- Monotonicity of the reproductive quantile `B_p(A, q)` with respect to persistence `q ∈ (0, 1)`:
higher adult persistence spreads reproductive output over later ages. -/
theorem reproductiveQuantile_mono_persistence (A : ℕ) {q₁ q₂ p : ℝ}
    (hq₁0 : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂1 : q₂ < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    reproductiveQuantile A q₁ p ≤ reproductiveQuantile A q₂ p := by
  have hlogp : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
  have hlogq₁ : Real.log q₁ < 0 := Real.log_neg hq₁0 (hq₁₂.trans_lt hq₂1)
  have hlogq₂ : Real.log q₂ < 0 := Real.log_neg (hq₁0.trans_le hq₁₂) hq₂1
  have hlog_le : Real.log q₁ ≤ Real.log q₂ := Real.log_le_log hq₁0 hq₁₂
  have hdiv : Real.log (1 - p) / Real.log q₁ ≤ Real.log (1 - p) / Real.log q₂ := by
    rw [← neg_div_neg_eq (Real.log (1 - p)) (Real.log q₁),
      ← neg_div_neg_eq (Real.log (1 - p)) (Real.log q₂)]
    exact div_le_div_of_nonneg_left (neg_nonneg.mpr hlogp.le) (neg_pos.mpr hlogq₂)
      (neg_le_neg hlog_le)
  have hceil : ⌈Real.log (1 - p) / Real.log q₁⌉ ≤ ⌈Real.log (1 - p) / Real.log q₂⌉ :=
    Int.ceil_mono hdiv
  unfold reproductiveQuantile quantileOffset
  omega

/-- Monotonicity of the reproductive quantile `B_p(A, q)` with respect to the cumulative quantile
level `p ∈ (0, 1)`. -/
theorem reproductiveQuantile_mono_level (A : ℕ) {q p₁ p₂ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (_hp₁0 : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ < 1) :
    reproductiveQuantile A q p₁ ≤ reproductiveQuantile A q p₂ := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂1
  have hlog_le : Real.log (1 - p₂) ≤ Real.log (1 - p₁) :=
    Real.log_le_log h1p₂ (by linarith)
  have hdiv : Real.log (1 - p₁) / Real.log q ≤ Real.log (1 - p₂) / Real.log q := by
    rw [← neg_div_neg_eq (Real.log (1 - p₁)) (Real.log q),
      ← neg_div_neg_eq (Real.log (1 - p₂)) (Real.log q)]
    exact div_le_div_of_nonneg_right (neg_le_neg hlog_le) (neg_nonneg.mpr hlogq.le)
  have hceil : ⌈Real.log (1 - p₁) / Real.log q⌉ ≤ ⌈Real.log (1 - p₂) / Real.log q⌉ :=
    Int.ceil_mono hdiv
  unfold reproductiveQuantile quantileOffset
  omega

end Papers.arxiv_2607_19203
