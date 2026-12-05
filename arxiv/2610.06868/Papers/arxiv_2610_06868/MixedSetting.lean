/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On equivalent
   reformulations of condition derivation closedness", arXiv:2610.06868,
   https://arxiv.org/abs/2610.06868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06868.WeightChar

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Mixed Weight-Sequence Setting and Source Discrepancy Witnesses (Section 5.2 & Section 3.3)

This module formalizes Section 5.2 (`mixedsection`) of Gerhard Schindl, *On equivalent
reformulations of condition derivation closedness* (`arXiv:2610.06868`), together with explicit Lean
witnesses for the three source discrepancies:

* **Section 5.2 `(A)–(H)`**: weight-matrix Roumieu/Beurling derivation closedness `(A)`,
  equivalence between mixed `(dc)` (`IsMixedDiffStable M N`) and mixed logarithm absorption
  `HasMixedAssocLogAbsorb N M` `(B)` plus `m`-step multi-log iteration, mixed root-sequence
  condition `(D)`, mixed quotient-difference / series equivalence `(E)`, the forward-shift
  separation `(F)` with both a repaired witness (`a_j = 2j - 1`) and a counterexample to the
  paper's overly broad index condition (`a_j = 2^j`), mixed `L^p` integral bounds and sandwich
  `(G)`, and the BMT log-power weight `ω_{3/2}` separation `(H)`.
* **Section 3.3 errata witnesses**: non-normalization of `ω_2(t) = max 0 ((log t)^2)` at
  `t = 1/2`, and exclusion of `M^{(1/2)}` from `{W^{(ℓ)} : ℓ > 0}`.

## Main declarations

* `Papers.arxiv_2610_06868.isMixedDiffStable_shiftSeq`,
  `Papers.arxiv_2610_06868.isMatrixRoumieuDiffClosed_iff_mixed`,
  `Papers.arxiv_2610_06868.isMatrixBeurlingDiffClosed_iff_mixed`,
  `Papers.arxiv_2610_06868.isMixedDiffStable_iff_hasMixedAssocLogAbsorb`,
  `Papers.arxiv_2610_06868.hasMixedAssocLogAbsorb_chain`
* `Papers.arxiv_2610_06868.isMixedRootSeqDiffClosed_of_isMixedDiffStable`,
  `Papers.arxiv_2610_06868.isMixedQuotDiffBound_iff_hasMixedQuotSeriesBound`
* `Papers.arxiv_2610_06868.mixedShift_quotDiffBound_repair_witness`,
  `Papers.arxiv_2610_06868.mixedShift_quotDiffBound_erratum_witness`
* `Papers.arxiv_2610_06868.hasMixedAssocIntegralBound_of_hasMixedAssocLogAbsorb`,
  `Papers.arxiv_2610_06868.hasMixedAssocIntegralBound_of_two_step_logAbsorb`,
  `Papers.arxiv_2610_06868.mixedAssocWeight_integral_upper_bounds`,
  `Papers.arxiv_2610_06868.bmtLogPowerWeight_three_halves_mixed_witness`
* `Papers.arxiv_2610_06868.omegaTwo_half_pos`,
  `Papers.arxiv_2610_06868.qGevreySeq_half_not_mem_range_bmtMatrixSeq`

## Source correspondence

* Section 5.2 (`Characterizationdifferencegrowth.tex`, lines 695–744, `mixedsection`, `(A)–(H)`).
* Section 3.3 (`Characterizationdifferencegrowth.tex`, lines 442, 451, 457).

## Formalization Notes

* Section 3.3 (lines 442 & 451): `ω_2(t) := max{0, (log t)^2}` is positive at `t = 1/2`.
* Section 3.3 (line 457): `M^{(1/2)}` does not lie in `{W^{(ℓ)} : ℓ > 0}` (requires `ℓ > 1`).
* Section 5.2 `(F)` (lines 731–736): arbitrary `a_j + 1 < a_{j+1}` with `b_{j+1} - b_j ≥ j^j` does
  not violate `(mudiffmix)` when `a_j = 2^j` (`j ≥ 2`); repaired by `a_j = 2j - 1`.
-/

namespace Papers.arxiv_2610_06868

open Filter MeasureTheory Set Topology Ultradifferentiable
open scoped Nat Real

public section

/-! ### Section 5.2 `(A)` & `(B)`: Weight matrices, mixed `(dc)`, and logarithm absorption -/

/-- Section 5.2 opening note (line 701): `(M, M^{+1})_{dc}` holds unconditionally for any `M`. -/
theorem isMixedDiffStable_shiftSeq (M : ℕ → ℝ) : IsMixedDiffStable M (shiftSeq M) :=
  (isMixedDiffStable_iff M (shiftSeq M)).mpr ⟨1, le_rfl, fun k ↦ by simp [shiftSeq_def]⟩

/-- Section 5.2 `(A)` (Roumieu case): matrix Roumieu derivation closedness is equivalent to
mixed Roumieu derivation stability `(ℳ_{l₁}, ℳ_{l₂})_{dc}`. -/
theorem isMatrixRoumieuDiffClosed_iff_mixed {d : ℕ} [NeZero d] {ℳ : ℝ → ℕ → ℝ}
    (hlc : ∀ l > (0 : ℝ), IsLogConvexWeight (ℳ l)) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUne : U.Nonempty) :
    IsMatrixRoumieuDiffClosed ℳ U ↔ IsMatrixRoumieuDiffStable ℳ :=
  isMatrixRoumieuDiffClosed_iff_isMatrixRoumieuDiffStable hlc hU hUne

/-- Section 5.2 `(A)` (Beurling case): matrix Beurling derivation closedness is equivalent to
mixed Beurling derivation stability `(ℳ_{l₁}, ℳ_{l₂})_{dc}`. -/
theorem isMatrixBeurlingDiffClosed_iff_mixed {d : ℕ} [NeZero d] {ℳ : ℝ → ℕ → ℝ}
    (hlc : ∀ l > (0 : ℝ), IsLogConvexWeight (ℳ l)) (hp : ∀ l > (0 : ℝ), IsProperWeight (ℳ l))
    (hmono : ∀ {l₁ l₂ : ℝ}, 0 < l₁ → l₁ ≤ l₂ → ∀ k : ℕ, ℳ l₁ k ≤ ℳ l₂ k)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    IsMatrixBeurlingDiffClosed ℳ U ↔ IsMatrixBeurlingDiffStable ℳ :=
  isMatrixBeurlingDiffClosed_iff_isMatrixBeurlingDiffStable hlc hp hmono hU hUne

/-- Section 5.2 `(B)`: `(M, N)_{dc}` is equivalent to mixed logarithm absorption
`ω_N(t) + log t ≤ ω_M(A t) + B` without requiring `M 0 = 1 = N 0`. -/
theorem isMixedDiffStable_iff_hasMixedAssocLogAbsorb {M N : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hpM : IsProperWeight M) (hN : IsLogConvexWeight N) (hpN : IsProperWeight N) :
    IsMixedDiffStable M N ↔ HasMixedAssocLogAbsorb N M := by
  rw [isMixedDiffStable_iff, hasMixedAssocLogAbsorb_iff]
  constructor
  · rintro ⟨D, hD1, hD⟩
    have hD0 : 0 < D := zero_lt_one.trans_le hD1
    let B : ℝ := max 1 (Real.log (N 0 / M 0) + 1)
    have hB0 : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨D, hD1, B, hB0, fun t ht ↦ ?_⟩
    rw [normAssocWeight_def, assocWeight_def]
    have hlog_le : Real.log (N 0 / M 0) ≤ B := by
      have : Real.log (N 0 / M 0) + 1 ≤ B := le_max_right _ _
      linarith
    have hsup_le : (⨆ k : ℕ, Real.log (t ^ k / (N k / N 0))) ≤
        normAssocWeight M (D * t) - Real.log t + B := by
      refine ciSup_le fun k ↦ ?_
      have hterm : t ^ k / (N k / N 0) ≤
          ((D * t) ^ (k + 1) / (M (k + 1) / M 0)) * (N 0 / (M 0 * t)) := by
        have h1 : M (k + 1) ≤ D ^ (k + 1) * N k := hD k
        have hpos1 : 0 < N k / N 0 := div_pos (hN.pos k) (hN.pos 0)
        rw [div_le_iff₀ hpos1]
        have hmul : ((D * t) ^ (k + 1) / (M (k + 1) / M 0)) * (N 0 / (M 0 * t)) * (N k / N 0) =
            t ^ k * (D ^ (k + 1) * N k / M (k + 1)) := by
          rw [mul_pow, pow_succ D k, pow_succ t k]
          field_simp [(hM.ne_zero 0), (hN.ne_zero 0), (hM.ne_zero (k + 1)), ht.ne', hD0.ne']
        rw [hmul]
        exact le_mul_of_one_le_right (pow_nonneg ht.le k)
          ((one_le_div (hM.pos (k + 1))).mpr h1)
      have hlog := Real.log_le_log (div_pos (pow_pos ht k) (div_pos (hN.pos k) (hN.pos 0))) hterm
      have hlog_rhs : Real.log (((D * t) ^ (k + 1) / (M (k + 1) / M 0)) * (N 0 / (M 0 * t))) =
          Real.log ((D * t) ^ (k + 1) / (M (k + 1) / M 0)) + Real.log (N 0 / M 0) - Real.log t := by
        rw [Real.log_mul (div_pos (pow_pos (mul_pos hD0 ht) (k + 1))
          (div_pos (hM.pos (k + 1)) (hM.pos 0))).ne'
          (div_pos (hN.pos 0) (mul_pos (hM.pos 0) ht)).ne',
          show N 0 / (M 0 * t) = (N 0 / M 0) / t by ring,
          Real.log_div (div_pos (hN.pos 0) (hM.pos 0)).ne' ht.ne']
        ring
      have hle_M := hM.le_normAssocWeight hpM (mul_pos hD0 ht) (k + 1)
      linarith
    linarith
  · rintro ⟨A, hA1, B, hB0, habs⟩
    have hA0 : 0 < A := zero_lt_one.trans_le hA1
    let C : ℝ := max ((M 0 / N 0) * Real.exp B) 1
    have hC1 : 1 ≤ C := le_max_right _ _
    let D : ℝ := C * A
    have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC1 hA1
    refine ⟨D, hD1, fun k ↦ ?_⟩
    have hne : {x : ℝ | ∃ s > (0 : ℝ), x = s ^ (k + 1) / Real.exp (normAssocWeight M s)}.Nonempty :=
      ⟨1 ^ (k + 1) / Real.exp (normAssocWeight M 1), ⟨1, zero_lt_one, rfl⟩⟩
    have hsup_le :
        sSup {x : ℝ | ∃ s > (0 : ℝ), x = s ^ (k + 1) / Real.exp (normAssocWeight M s)} ≤
          A ^ (k + 1) * Real.exp B * (N k / N 0) := by
      refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      let t := s / A
      have ht : 0 < t := div_pos hs hA0
      have hAt : A * t = s := mul_div_cancel₀ s hA0.ne'
      have hexp_le : Real.exp (normAssocWeight N t) * t ≤
          Real.exp (normAssocWeight M s) * Real.exp B := by
        have h1 := habs t ht
        rw [hAt] at h1
        have := Real.exp_le_exp.mpr h1
        rwa [Real.exp_add, Real.exp_log ht, Real.exp_add] at this
      have hdual_k := hN.pow_mul_exp_neg_normAssocWeight_le hpN ht k
      rw [Real.exp_neg, ← div_eq_mul_inv] at hdual_k
      have ht_le : t ^ k / Real.exp (normAssocWeight N t) ≤ N k / N 0 := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (hN.pos 0)]
        have h1 := (div_le_iff₀ (Real.exp_pos _)).mp hdual_k
        linarith
      calc s ^ (k + 1) / Real.exp (normAssocWeight M s)
          = A ^ (k + 1) * (t ^ k * t) / Real.exp (normAssocWeight M s) := by
              congr 1; rw [← hAt, mul_pow, pow_succ]; ring
        _ ≤ A ^ (k + 1) * Real.exp B * (t ^ k / Real.exp (normAssocWeight N t)) := by
            conv_rhs => rw [mul_div_assoc']
            rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
            calc A ^ (k + 1) * (t ^ k * t) * Real.exp (normAssocWeight N t)
                = A ^ (k + 1) * t ^ k * (Real.exp (normAssocWeight N t) * t) := by ring
              _ ≤ A ^ (k + 1) * t ^ k * (Real.exp (normAssocWeight M s) * Real.exp B) :=
                  mul_le_mul_of_nonneg_left hexp_le (by positivity)
              _ = A ^ (k + 1) * Real.exp B * t ^ k * Real.exp (normAssocWeight M s) := by ring
        _ ≤ A ^ (k + 1) * Real.exp B * (N k / N 0) :=
            mul_le_mul_of_nonneg_left ht_le (by positivity)
    have hC_pow : C ≤ C ^ (k + 1) := by
      simpa using pow_le_pow_right₀ hC1 (Nat.succ_pos k)
    calc M (k + 1) = M 0 *
          sSup {x : ℝ | ∃ s > (0 : ℝ), x = s ^ (k + 1) / Real.exp (normAssocWeight M s)} :=
            komatsu_weight_duality hM hpM (k + 1)
      _ ≤ M 0 * (A ^ (k + 1) * Real.exp B * (N k / N 0)) :=
          mul_le_mul_of_nonneg_left hsup_le (hM.pos 0).le
      _ = ((M 0 / N 0) * Real.exp B) * A ^ (k + 1) * N k := by
          field_simp [(hN.ne_zero 0)]
      _ ≤ C * A ^ (k + 1) * N k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hA0.le _)) (hN.pos k).le
      _ ≤ C ^ (k + 1) * A ^ (k + 1) * N k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_pow (pow_nonneg hA0.le _)) (hN.pos k).le
      _ = D ^ (k + 1) * N k := by rw [mul_pow]

/-- Section 5.2 `(B)` / `[nuclearglobal2, Lemma 4]`: `m`-step iteration of mixed logarithm
absorption absorbs `m * log t`. -/
theorem hasMixedAssocLogAbsorb_chain {M : ℕ → ℕ → ℝ} {m : ℕ}
    (hstep : ∀ i : ℕ, i < m → HasMixedAssocLogAbsorb (M i) (M (i + 1))) :
    ∃ A ≥ (1 : ℝ), ∃ B > (0 : ℝ), ∀ t > (0 : ℝ),
      normAssocWeight (M 0) t + (m : ℝ) * Real.log t ≤ normAssocWeight (M m) (A * t) + B := by
  induction m with
  | zero =>
    refine ⟨1, le_rfl, 1, zero_lt_one, fun t _ ↦ ?_⟩
    simp
  | succ m ih =>
    obtain ⟨A₁, hA₁1, B₁, hB₁0, h1⟩ := ih fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)
    obtain ⟨A₂, hA₂1, B₂, hB₂0, h2⟩ :=
      (hasMixedAssocLogAbsorb_iff _ _).mp (hstep m (Nat.lt_succ_self m))
    have hA₁0 : 0 < A₁ := zero_lt_one.trans_le hA₁1
    have hA₂0 : 0 < A₂ := zero_lt_one.trans_le hA₂1
    refine ⟨A₂ * A₁, one_le_mul_of_one_le_of_one_le hA₂1 hA₁1, B₁ + B₂, add_pos hB₁0 hB₂0,
      fun t ht ↦ ?_⟩
    have hlog_le : Real.log t ≤ Real.log (A₁ * t) :=
      Real.log_le_log ht (le_mul_of_one_le_left ht.le hA₁1)
    have hstep1 := h1 t ht
    have hstep2 := h2 (A₁ * t) (mul_pos hA₁0 ht)
    have hmul : A₂ * (A₁ * t) = A₂ * A₁ * t := by ring
    rw [hmul] at hstep2
    have hcast : (((m + 1 : ℕ) : ℝ)) * Real.log t = (m : ℝ) * Real.log t + Real.log t := by
      push_cast; ring
    rw [hcast]
    linarith

/-! ### Section 5.2 `(D)` & `(E)`: Mixed root-sequence and quotient-series conditions -/

/-- Section 5.2 `(D)`: if `(M, N)_{dc}` holds and `N_ι > 0`, then `IsMixedRootSeqDiffClosed M N`. -/
theorem isMixedRootSeqDiffClosed_of_isMixedDiffStable {M N : ℕ → ℝ}
    (hM : ∀ j : ℕ, 0 < M j) (hN : ∀ j : ℕ, 0 < N j)
    (hdc : IsMixedDiffStable M N) (hlo : (0 : EReal) < lowerRootLim N) :
    IsMixedRootSeqDiffClosed M N := by
  obtain ⟨D, hD1, hD⟩ := (isMixedDiffStable_iff M N).mp hdc
  obtain ⟨ε, hε, hε_le⟩ := (lowerRootLim_pos_iff hN).mp hlo
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_inv1 : 1 ≤ ε₀⁻¹ := (one_le_inv₀ hε₀_pos).mpr hε₀_le1
  let A : ℝ := D * ε₀⁻¹
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hD1 hε₀_inv1
  refine (isMixedRootSeqDiffClosed_iff M N).mpr ⟨A, hA1, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hj10 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrpow_N : ((N j) ^ ((j : ℝ)⁻¹)) ^ j = N j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hN j).le, inv_mul_cancel₀ hj0, Real.rpow_one]
  have hroot_ge : 1 ≤ (N j) ^ ((j : ℝ)⁻¹) / ε₀ :=
    (one_le_div hε₀_pos).mpr ((min_le_left ε 1).trans (hε_le j hj))
  have hpow_le : M (j + 1) ≤ (A * (N j) ^ ((j : ℝ)⁻¹)) ^ (j + 1) := by
    calc M (j + 1)
        ≤ D ^ (j + 1) * N j := hD j
      _ = (D ^ (j + 1) * N j) * 1 := (mul_one _).symm
      _ ≤ (D ^ (j + 1) * N j) * ((N j) ^ ((j : ℝ)⁻¹) / ε₀) :=
          mul_le_mul_of_nonneg_left hroot_ge
            (mul_nonneg (pow_nonneg (zero_le_one.trans hD1) _) (hN j).le)
      _ = (D ^ (j + 1) * ε₀⁻¹) * (N j * (N j) ^ ((j : ℝ)⁻¹)) := by ring
      _ ≤ (D ^ (j + 1) * (ε₀⁻¹) ^ (j + 1)) * (N j * (N j) ^ ((j : ℝ)⁻¹)) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (hN j).le (Real.rpow_nonneg (hN j).le _))
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hD1) _)
          calc ε₀⁻¹ = (ε₀⁻¹) ^ 1 := (pow_one _).symm
            _ ≤ (ε₀⁻¹) ^ (j + 1) := pow_le_pow_right₀ hε₀_inv1 hj1
      _ = A ^ (j + 1) * (((N j) ^ ((j : ℝ)⁻¹)) ^ j * (N j) ^ ((j : ℝ)⁻¹)) := by
          rw [mul_pow, hrpow_N]
      _ = (A * (N j) ^ ((j : ℝ)⁻¹)) ^ (j + 1) := by
          rw [← pow_succ ((N j) ^ ((j : ℝ)⁻¹)) j, ← mul_pow]
  have hbase_nn : 0 ≤ A * (N j) ^ ((j : ℝ)⁻¹) :=
    mul_nonneg (zero_le_one.trans hA1) (Real.rpow_nonneg (hN j).le _)
  calc (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹)
      ≤ ((A * (N j) ^ ((j : ℝ)⁻¹)) ^ (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (hM (j + 1)).le hpow_le (by positivity)
    _ = A * (N j) ^ ((j : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, mul_inv_cancel₀ hj10, Real.rpow_one]

/-- Section 5.2 `(E)`: when `μ_j ≤ ν_{j+1}` for all `j ≥ 1` and `1 ≤ p`, mixed quotient-difference
growth (`\eqref{mudiffmix}`) is equivalent to convergence of the mixed weighted quotient-difference
series (`\eqref{newseriescondmix}`). -/
theorem isMixedQuotDiffBound_iff_hasMixedQuotSeriesBound {M N : ℕ → ℝ}
    (hle : ∀ j : ℕ, 1 ≤ j → weightQuot M j ≤ weightQuot N (j + 1))
    {p : ℝ} (hp : 1 ≤ p) :
    IsMixedQuotDiffBound M N ↔ HasMixedQuotSeriesBound M N p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [isMixedQuotDiffBound_iff, hasMixedQuotSeriesBound_iff]
  constructor
  · rintro ⟨A, hA1, hA⟩
    have hA0 : 0 < A := zero_lt_one.trans_le hA1
    let h : ℝ := 1
    let h' : ℝ := (2 * A) ^ p⁻¹
    have h2A_gt1 : 1 < 2 * A := by linarith
    have hh'1 : 1 < h' := Real.one_lt_rpow h2A_gt1 (inv_pos.mpr hp0)
    have hr_eq : ∀ j : ℕ, (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) = ((2 * A)⁻¹) ^ (j + 1) := by
      intro j
      have hdiv : h / h' = (2 * A) ^ (-p⁻¹) := by
        rw [one_div, ← Real.rpow_neg (by positivity)]
      rw [hdiv, ← Real.rpow_natCast ((2 * A)⁻¹) (j + 1), ← Real.rpow_mul (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1; field_simp [hp0.ne']
    refine ⟨h, h', zero_lt_one, hh'1, ?_⟩
    have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hgeom
    · exact mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_one (zero_lt_one.trans hh'1).le) _)
        (sub_nonneg.mpr (hle (j + 1) (Nat.succ_pos j)))
    · rw [hr_eq j]
      calc ((2 * A)⁻¹) ^ (j + 1) * (weightQuot N (j + 2) - weightQuot M (j + 1))
          ≤ ((2 * A)⁻¹) ^ (j + 1) * A ^ (j + 1) :=
            mul_le_mul_of_nonneg_left (hA (j + 1) (Nat.succ_pos j))
              (pow_nonneg (inv_nonneg.mpr (by positivity)) (j + 1))
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
            rw [mul_inv, mul_pow]
            have hA_cancel : A⁻¹ ^ (j + 1) * A ^ (j + 1) = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ hA0.ne', one_pow]
            calc ((2 : ℝ)⁻¹ ^ (j + 1) * A⁻¹ ^ (j + 1)) * A ^ (j + 1)
                = (2 : ℝ)⁻¹ ^ (j + 1) * (A⁻¹ ^ (j + 1) * A ^ (j + 1)) := by ring
              _ = (2 : ℝ)⁻¹ ^ (j + 1) := by rw [hA_cancel, mul_one]
              _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by rw [one_div, pow_succ' ((2 : ℝ)⁻¹) j]
  · rintro ⟨h, h', hh0, hhh', hsum⟩
    have hh'0 : 0 < h' := hh0.trans hhh'
    let r : ℝ := (h / h') ^ p
    have hr0 : 0 < r := by dsimp [r]; positivity
    have hsum' : Summable fun j : ℕ ↦
        r ^ (j + 1) * (weightQuot N (j + 2) - weightQuot M (j + 1)) :=
      hsum.congr fun j ↦ by
        rw [Real.rpow_mul (div_nonneg hh0.le hh'0.le), Real.rpow_natCast]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hsum'.tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one))
    let C : ℝ := (Finset.range (N₀ + 1)).sup' Finset.nonempty_range_add_one
      fun j ↦ weightQuot N (j + 2) - weightQuot M (j + 1)
    let A : ℝ := max (max r⁻¹ C) 1
    have hA1 : 1 ≤ A := le_max_right _ _
    have hrinv_le : r⁻¹ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
    refine ⟨A, hA1, fun k hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
    by_cases hjN : N₀ ≤ j
    · have hlt : r ^ (j + 1) * (weightQuot N (j + 2) - weightQuot M (j + 1)) < 1 := hN₀ j hjN
      have hle_rinv : weightQuot N (j + 2) - weightQuot M (j + 1) ≤ (r⁻¹) ^ (j + 1) := by
        have h1 : weightQuot N (j + 2) - weightQuot M (j + 1) ≤ 1 / r ^ (j + 1) :=
          (le_div_iff₀' (pow_pos hr0 (j + 1))).mpr hlt.le
        simpa only [one_div, inv_pow] using h1
      exact hle_rinv.trans (pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hrinv_le (j + 1))
    · have hj_mem : j ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      have hle_C : weightQuot N (j + 2) - weightQuot M (j + 1) ≤ C :=
        Finset.le_sup' (fun i ↦ weightQuot N (i + 2) - weightQuot M (i + 1)) hj_mem
      calc weightQuot N (j + 2) - weightQuot M (j + 1)
          ≤ C := hle_C
        _ ≤ A := (le_max_right r⁻¹ C).trans (le_max_left _ _)
        _ = A ^ 1 := (pow_one A).symm
        _ ≤ A ^ (j + 1) := pow_le_pow_right₀ hA1 (Nat.succ_pos j)

/-! ### Section 5.2 `(F)`: Forward-shift separation, repair, and erratum witness -/

private def stepBlockIndex (a : ℕ → ℕ) (p : ℕ) : ℕ :=
  ((Finset.Icc 1 p).filter fun j ↦ a j ≤ p).sup id

private def stepProdSeq (a : ℕ → ℕ) (b : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 p, b (stepBlockIndex a k)

private lemma stepProdSeq_zero (a : ℕ → ℕ) (b : ℕ → ℝ) : stepProdSeq a b 0 = 1 := by
  simp [stepProdSeq]

private lemma stepProdSeq_succ (a : ℕ → ℕ) (b : ℕ → ℝ) (p : ℕ) :
    stepProdSeq a b (p + 1) = stepProdSeq a b p * b (stepBlockIndex a (p + 1)) := by
  simp only [stepProdSeq]
  rw [show Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) by ext i; simp; omega,
    Finset.prod_insert (by simp), mul_comm]

private lemma le_of_strictMono_Ici_nat {f : ℕ → ℕ} (hf1 : f 1 = 1)
    (hf : ∀ j : ℕ, 1 ≤ j → f j < f (j + 1)) {j : ℕ} (hj : 1 ≤ j) : j ≤ f j := by
  induction j, hj using Nat.le_induction with
  | base => omega
  | succ m hm ih => have hlt := hf m hm; omega

private lemma strictMonoOn_of_succ_lt_nat {f : ℕ → ℕ}
    (hf : ∀ j : ℕ, 1 ≤ j → f j < f (j + 1)) : StrictMonoOn f (Ici 1) := by
  intro i hi j hj hij
  induction j, hij using Nat.le_induction with
  | base => exact hf i hi
  | succ m hm ih =>
    exact lt_trans (ih (le_trans hi (Nat.le_of_lt hm))) (hf m (le_trans hi (Nat.le_of_lt hm)))

private lemma one_le_stepBlockIndex {a : ℕ → ℕ} (ha1 : a 1 = 1) {p : ℕ} (hp : 1 ≤ p) :
    1 ≤ stepBlockIndex a p :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hp⟩, by omega⟩)

private lemma a_stepBlockIndex_le {a : ℕ → ℕ} (ha1 : a 1 = 1) {p : ℕ} (hp : 1 ≤ p) :
    a (stepBlockIndex a p) ≤ p := by
  have hmem : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ j ∧ a j ≤ p) → 1 ≤ s.sup id → a (s.sup id) ≤ p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s' hk ih =>
      intro hall hsup
      rw [Finset.sup_insert] at hsup ⊢
      dsimp only [id] at hsup ⊢
      rcases Nat.eq_zero_or_pos (s'.sup id) with hs0 | hspos
      · rw [hs0, Nat.max_eq_left (Nat.zero_le _)]
        exact (hall k (Finset.mem_insert_self k s')).2
      · rcases max_choice k (s'.sup id) with h1 | h2
        · rw [h1]; exact (hall k (Finset.mem_insert_self k s')).2
        · rw [h2]; exact ih (fun j hj ↦ hall j (Finset.mem_insert_of_mem hj)) hspos
  refine hmem _ (fun j hj ↦ ?_) (one_le_stepBlockIndex ha1 hp)
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj
  exact ⟨hj.1.1, hj.2⟩

private lemma lt_a_stepBlockIndex_succ {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1)) {p : ℕ} (hp : 1 ≤ p) :
    p < a (stepBlockIndex a p + 1) := by
  by_contra hnot; push Not at hnot
  have hj1 : 1 ≤ stepBlockIndex a p := one_le_stepBlockIndex ha1 hp
  have hle_self : stepBlockIndex a p + 1 ≤ a (stepBlockIndex a p + 1) :=
    le_of_strictMono_Ici_nat ha1 ha (by omega)
  have hmem : stepBlockIndex a p + 1 ∈ (Finset.Icc 1 p).filter fun j ↦ a j ≤ p :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_trans hle_self hnot⟩, hnot⟩
  have hmax : stepBlockIndex a p + 1 ≤ stepBlockIndex a p := Finset.le_sup (f := id) hmem
  omega

private lemma stepBlockIndex_eq_of_mem {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1)) {j p : ℕ}
    (hj : 1 ≤ j) (hlo : a j ≤ p) (hhi : p < a (j + 1)) :
    stepBlockIndex a p = j := by
  have hj_le_a : j ≤ a j := le_of_strictMono_Ici_nat ha1 ha hj
  have hp : 1 ≤ p := le_trans hj (le_trans hj_le_a hlo)
  have hge : j ≤ stepBlockIndex a p :=
    Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, le_trans hj_le_a hlo⟩, hlo⟩)
  have hlt : stepBlockIndex a p < j + 1 := by
    by_contra hnot; push Not at hnot
    have hmon := (strictMonoOn_of_succ_lt_nat ha).monotoneOn
      (mem_Ici.mpr (show 1 ≤ j + 1 by omega)) (mem_Ici.mpr (one_le_stepBlockIndex ha1 hp)) hnot
    have hale := a_stepBlockIndex_le ha1 hp
    omega
  omega

private lemma stepBlockIndex_mono {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1)) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    stepBlockIndex a p ≤ stepBlockIndex a q := by
  have hq : 1 ≤ q := le_trans hp hpq
  have hlt : stepBlockIndex a p < stepBlockIndex a q + 1 := by
    by_contra hnot; push Not at hnot
    have hmon := (strictMonoOn_of_succ_lt_nat ha).monotoneOn
      (mem_Ici.mpr (show 1 ≤ stepBlockIndex a q + 1 by omega))
      (mem_Ici.mpr (one_le_stepBlockIndex ha1 hp)) hnot
    have hale := a_stepBlockIndex_le ha1 hp
    have hqlt := lt_a_stepBlockIndex_succ ha1 ha hq
    omega
  omega

private lemma tendsto_stepBlockIndex_atTop {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1)) :
    Tendsto (stepBlockIndex a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  let J := max 1 K
  refine ⟨a J, fun p hp ↦ le_trans (le_max_right 1 K) ?_⟩
  have hJ1 : 1 ≤ J := le_max_left 1 K
  have hp1 : 1 ≤ p := le_trans hJ1 (le_trans (le_of_strictMono_Ici_nat ha1 ha hJ1) hp)
  have hlt : J < stepBlockIndex a p + 1 := by
    by_contra hnot; push Not at hnot
    have hmon := (strictMonoOn_of_succ_lt_nat ha).monotoneOn
      (mem_Ici.mpr (show 1 ≤ stepBlockIndex a p + 1 by omega)) (mem_Ici.mpr hJ1) hnot
    have hplt := lt_a_stepBlockIndex_succ ha1 ha hp1
    omega
  omega

private noncomputable def selfPowJumpSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | j + 2 => selfPowJumpSeq (j + 1) + ((j + 1 : ℕ) : ℝ) ^ (j + 1)

private lemma selfPowJumpSeq_one : selfPowJumpSeq 1 = 1 := rfl

private lemma selfPowJumpSeq_succ {j : ℕ} (hj : 1 ≤ j) :
    selfPowJumpSeq (j + 1) = selfPowJumpSeq j + (j : ℝ) ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.succ_pred_eq_of_pos hj).symm⟩
  rfl

private lemma selfPowJumpSeq_ge_cast {j : ℕ} (hj : 1 ≤ j) : (j : ℝ) ≤ selfPowJumpSeq j := by
  induction j, hj using Nat.le_induction with
  | base => simp [selfPowJumpSeq_one]
  | succ m hm ih =>
    rw [selfPowJumpSeq_succ hm, Nat.cast_add, Nat.cast_one]
    have hpow1 : (1 : ℝ) ≤ (m : ℝ) ^ m :=
      one_le_pow₀ (by exact_mod_cast hm)
    linarith

private lemma selfPowJumpSeq_pos {j : ℕ} (hj : 1 ≤ j) : 0 < selfPowJumpSeq j :=
  lt_of_lt_of_le (by exact_mod_cast hj) (selfPowJumpSeq_ge_cast hj)

private lemma selfPowJumpSeq_strictMono {j : ℕ} (hj : 1 ≤ j) :
    selfPowJumpSeq j < selfPowJumpSeq (j + 1) := by
  rw [selfPowJumpSeq_succ hj]
  have hpow : (0 : ℝ) < (j : ℝ) ^ j := pow_pos (by exact_mod_cast hj) j
  linarith

private lemma selfPowJumpSeq_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    selfPowJumpSeq i ≤ selfPowJumpSeq j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (selfPowJumpSeq_strictMono (hi.trans hm)).le

private lemma selfPowJumpSeq_tendsto_atTop : Tendsto selfPowJumpSeq atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro r
  obtain ⟨N, hN⟩ := exists_nat_ge (max r 1)
  refine ⟨max N 1, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  have hNj : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_max_left _ _).trans hj
  exact (le_max_left r 1).trans (hN.trans (hNj.trans (selfPowJumpSeq_ge_cast hj1)))

private lemma stepProdSeq_inLCClass {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1)) :
    InLCClass (stepProdSeq a selfPowJumpSeq) := by
  let M := stepProdSeq a selfPowJumpSeq
  have hM_pos : ∀ p : ℕ, 0 < M p := fun p ↦ by
    induction p with
    | zero => simp [M, stepProdSeq_zero]
    | succ p ih =>
      rw [show M (p + 1) = stepProdSeq a selfPowJumpSeq (p + 1) from rfl, stepProdSeq_succ]
      exact mul_pos ih (selfPowJumpSeq_pos (one_le_stepBlockIndex ha1 (Nat.succ_pos p)))
  have hquot : ∀ p : ℕ, 1 ≤ p → weightQuot M p = selfPowJumpSeq (stepBlockIndex a p) := by
    intro p hp
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp).symm⟩
    rw [weightQuot_succ, show M (k + 1) = stepProdSeq a selfPowJumpSeq (k + 1) from rfl,
      stepProdSeq_succ, mul_div_cancel_left₀ _ (hM_pos k).ne']
  have hblock1 : stepBlockIndex a 1 = 1 :=
    stepBlockIndex_eq_of_mem ha1 ha le_rfl (by omega) (lt_of_le_of_lt (by omega) (ha 1 le_rfl))
  have hnorm : IsNormalizedWeight M := by
    rw [isNormalizedWeight_iff]
    have h0 : M 0 = 1 := stepProdSeq_zero a selfPowJumpSeq
    have h1 : M 1 = 1 := by
      rw [show M 1 = stepProdSeq a selfPowJumpSeq (0 + 1) from rfl, stepProdSeq_succ,
        stepProdSeq_zero, hblock1, selfPowJumpSeq_one, mul_one]
    exact ⟨h0, by linarith⟩
  have hlc : IsLogConvexWeight M := by
    rw [isLogConvexWeight_iff]
    refine ⟨hM_pos, fun k hk ↦ ?_⟩
    have hq_le : weightQuot M k ≤ weightQuot M (k + 1) := by
      rw [hquot k hk, hquot (k + 1) (by omega)]
      exact selfPowJumpSeq_mono (one_le_stepBlockIndex ha1 hk)
        (stepBlockIndex_mono ha1 ha hk (Nat.le_succ k))
    rw [weightQuot_def, weightQuot_succ,
      div_le_div_iff₀ (hM_pos (k - 1)) (hM_pos k)] at hq_le
    simpa only [sq, mul_comm (M (k + 1))] using hq_le
  have hprop : IsProperWeight M := by
    rw [hlc.isProperWeight_iff_tendsto_weightQuot, tendsto_atTop_atTop]
    intro r
    obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.mp selfPowJumpSeq_tendsto_atTop r
    obtain ⟨P, hP⟩ := tendsto_atTop_atTop.mp (tendsto_stepBlockIndex_atTop ha1 ha) (max J 1)
    refine ⟨max P 1, fun p hp ↦ ?_⟩
    have hp1 : 1 ≤ p := (le_max_right _ _).trans hp
    rw [hquot p hp1]
    exact hJ _ ((le_max_left J 1).trans (hP p ((le_max_left P 1).trans hp)))
  exact (inLCClass_iff M).mpr ⟨hnorm, hlc, hprop⟩

/-- Section 5.2 `(F)` (repaired witness): taking `a_j = 2j - 1` and `b_{j+1} - b_j = j^j` yields
`M ∈ ℒ𝒞` satisfying `(M, M^{+1})_{dc}` while violating `IsMixedQuotDiffBound M (shiftSeq M)`. -/
theorem mixedShift_quotDiffBound_repair_witness :
    ∃ M : ℕ → ℝ, InLCClass M ∧ IsMixedDiffStable M (shiftSeq M) ∧
      ¬ IsMixedQuotDiffBound M (shiftSeq M) := by
  let a : ℕ → ℕ := fun j ↦ 2 * j - 1
  have ha1 : a 1 = 1 := rfl
  have ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1) := fun j hj ↦ by dsimp [a]; omega
  let M : ℕ → ℝ := stepProdSeq a selfPowJumpSeq
  have hM_lc : InLCClass M := stepProdSeq_inLCClass ha1 ha
  have hM_log : IsLogConvexWeight M := ((inLCClass_iff M).mp hM_lc).2.1
  refine ⟨M, hM_lc, isMixedDiffStable_shiftSeq M, ?_⟩
  rw [isMixedQuotDiffBound_iff]
  rintro ⟨A, hA1, hA⟩
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hquot : ∀ p : ℕ, 1 ≤ p → weightQuot M p = selfPowJumpSeq (stepBlockIndex a p) := by
    intro p hp
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp).symm⟩
    rw [weightQuot_succ, show M (k + 1) = stepProdSeq a selfPowJumpSeq (k + 1) from rfl,
      stepProdSeq_succ, mul_div_cancel_left₀ _ (hM_log.ne_zero k)]
  have hbound : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ A ^ 2 := by
    intro j hj
    let k := 2 * j - 1
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hbk : stepBlockIndex a k = j :=
      stepBlockIndex_eq_of_mem ha1 ha hj (by dsimp [a, k]; omega) (by dsimp [a, k]; omega)
    have hbk2 : stepBlockIndex a (k + 2) = j + 1 :=
      stepBlockIndex_eq_of_mem ha1 ha (by omega) (by dsimp [a, k]; omega) (by dsimp [a, k]; omega)
    have hshift_q : weightQuot (shiftSeq M) (k + 1) = weightQuot M (k + 2) := by
      rw [weightQuot_succ, weightQuot_succ, shiftSeq_def, shiftSeq_def]
    have hstep := hA k hk1
    rw [hshift_q, hquot (k + 2) (by omega), hquot k hk1, hbk2, hbk,
      selfPowJumpSeq_succ hj, add_sub_cancel_left] at hstep
    have hpow_le : (j : ℝ) ^ j ≤ (A ^ 2) ^ j := by
      calc (j : ℝ) ^ j ≤ A ^ k := hstep
        _ ≤ A ^ (2 * j) := pow_le_pow_right₀ hA1 (by dsimp [k]; omega)
        _ = (A ^ 2) ^ j := pow_mul A 2 j
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg j) (sq_nonneg A) (by omega)).mp hpow_le
  obtain ⟨J, hJ⟩ := exists_nat_gt (A ^ 2)
  linarith [hbound (J + 1) (Nat.succ_pos J),
    show (J : ℝ) ≤ ((J + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ J]

private lemma sq_le_two_pow_succ_sub_two {j : ℕ} (hj : 2 ≤ j) : j ^ 2 ≤ 2 ^ (j + 1) - 2 := by
  have hlin : ∀ n : ℕ, 2 * n + 1 ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      have h2 : 2 ≤ 2 ^ (m + 1) :=
        (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos m))
      rw [pow_succ]; omega
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm1 := hlin m
    have hpow : 4 ≤ 2 ^ (m + 1) :=
      (by norm_num : 4 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsq : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
    rw [hsq, pow_succ (2 : ℕ) (m + 1)]
    omega

/-- Section 5.2 `(F)` (erratum witness): taking `a_1 = 1`, `a_j = 2^j` (`j ≥ 2`), and
`b_{j+1} - b_j = j^j` satisfies all standing block conditions (`a_1 = 1`, `a_j + 1 < a_{j+1}`,
`b_1 = 1`, `b_j < b_{j+1}`, `b_{j+1} - b_j ≥ j^j`) with `M ∈ ℒ𝒞` and `(M, M^{+1})_{dc}`, yet
`IsMixedQuotDiffBound M (shiftSeq M)` holds. -/
theorem mixedShift_quotDiffBound_erratum_witness :
    ∃ (a : ℕ → ℕ) (b M : ℕ → ℝ),
      a 1 = 1 ∧ (∀ j : ℕ, 1 ≤ j → a j + 1 < a (j + 1)) ∧
      b 1 = 1 ∧ (∀ j : ℕ, 1 ≤ j → b j < b (j + 1)) ∧
      (∀ j : ℕ, 1 ≤ j → (j : ℝ) ^ j ≤ b (j + 1) - b j) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, a j ≤ p → p ≤ a (j + 1) - 1 → weightQuot M p = b j) ∧
      InLCClass M ∧ IsMixedDiffStable M (shiftSeq M) ∧
      IsMixedQuotDiffBound M (shiftSeq M) := by
  let a : ℕ → ℕ := fun j ↦ if j ≤ 1 then 1 else 2 ^ j
  have ha1 : a 1 = 1 := rfl
  have ha_step : ∀ j : ℕ, 1 ≤ j → a j + 1 < a (j + 1) := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hj2
    · norm_num [a]
    · have h1 : ¬ j ≤ 1 := by omega
      have h2 : ¬ j + 1 ≤ 1 := by omega
      simp only [a, h1, h2, ↓reduceIte, pow_succ]
      have hp4 : 4 ≤ 2 ^ j :=
        (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
  have ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1) := fun j hj ↦ by have := ha_step j hj; omega
  let M : ℕ → ℝ := stepProdSeq a selfPowJumpSeq
  have hM_lc : InLCClass M := stepProdSeq_inLCClass ha1 ha
  have hM_log : IsLogConvexWeight M := ((inLCClass_iff M).mp hM_lc).2.1
  have hquot : ∀ p : ℕ, 1 ≤ p → weightQuot M p = selfPowJumpSeq (stepBlockIndex a p) := by
    intro p hp
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp).symm⟩
    rw [weightQuot_succ, show M (k + 1) = stepProdSeq a selfPowJumpSeq (k + 1) from rfl,
      stepProdSeq_succ, mul_div_cancel_left₀ _ (hM_log.ne_zero k)]
  refine ⟨a, selfPowJumpSeq, M, ha1, ha_step, selfPowJumpSeq_one,
    fun j hj ↦ selfPowJumpSeq_strictMono hj,
    fun j hj ↦ by rw [selfPowJumpSeq_succ hj, add_sub_cancel_left],
    fun j hj p hlo hhi ↦ ?_, hM_lc, isMixedDiffStable_shiftSeq M, ?_⟩
  · have hp1 : 1 ≤ p := le_trans hj (le_trans (le_of_strictMono_Ici_nat ha1 ha hj) hlo)
    rw [hquot p hp1, stepBlockIndex_eq_of_mem ha1 ha hj hlo (by have := ha j hj; omega)]
  · rw [isMixedQuotDiffBound_iff]
    refine ⟨2, by norm_num, fun k hk ↦ ?_⟩
    have hshift_q : weightQuot (shiftSeq M) (k + 1) = weightQuot M (k + 2) := by
      rw [weightQuot_succ, weightQuot_succ, shiftSeq_def, shiftSeq_def]
    rw [hshift_q, hquot (k + 2) (by omega), hquot k hk]
    let j := stepBlockIndex a k
    have hj1 : 1 ≤ j := one_le_stepBlockIndex ha1 hk
    have hlt_aj1 : k < a (j + 1) := lt_a_stepBlockIndex_succ ha1 ha hk
    have hlt_aj2 : k + 2 < a (j + 2) := by
      have h1 := ha_step (j + 1) (by omega)
      rw [show j + 1 + 1 = j + 2 by omega] at h1
      omega
    have hbk2_le : stepBlockIndex a (k + 2) ≤ j + 1 := by
      by_contra hnot; push Not at hnot
      have hmon := (strictMonoOn_of_succ_lt_nat ha).monotoneOn
        (mem_Ici.mpr (show 1 ≤ j + 2 by omega))
        (mem_Ici.mpr (one_le_stepBlockIndex ha1 (by omega : 1 ≤ k + 2))) hnot
      have hale := a_stepBlockIndex_le ha1 (by omega : 1 ≤ k + 2)
      omega
    rcases Nat.eq_or_lt_of_le hbk2_le with heq | hlt
    · rw [heq, selfPowJumpSeq_succ hj1, add_sub_cancel_left]
      have hle_k : a (j + 1) - 2 ≤ k := by
        have := a_stepBlockIndex_le ha1 (by omega : 1 ≤ k + 2)
        rw [heq] at this
        omega
      rcases eq_or_lt_of_le hj1 with hj_eq | hj2
      · rw [← hj_eq, Nat.cast_one, one_pow]
        calc (1 : ℝ) = 2 ^ 0 := (pow_zero 2).symm
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.zero_le k)
      · have hnot1 : ¬ j + 1 ≤ 1 := by omega
        have haj1 : a (j + 1) = 2 ^ (j + 1) := by simp [a, hnot1]
        have hj_le_2j : (j : ℝ) ≤ (2 : ℝ) ^ j := by
          exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
        have hexp_le : j ^ 2 ≤ k := (sq_le_two_pow_succ_sub_two hj2).trans (haj1 ▸ hle_k)
        calc (j : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le_2j j
          _ = (2 : ℝ) ^ (j ^ 2) := by rw [← pow_mul, sq]
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hexp_le
    · have hmono_b : selfPowJumpSeq (stepBlockIndex a (k + 2)) ≤ selfPowJumpSeq j :=
        selfPowJumpSeq_mono (one_le_stepBlockIndex ha1 (by omega)) (by omega)
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]

/-! ### Section 5.2 `(G)`: Mixed `L^p` integral bounds and sandwich -/

private lemma measurable_normAssocWeight {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) : Measurable (normAssocWeight M) := by
  have hmono : Monotone fun s : ℝ ↦ normAssocWeight M (max s 0) := fun s t hst ↦
    hM.monotoneOn_normAssocWeight hp (mem_Ici.mpr (le_max_right s 0))
      (mem_Ici.mpr (le_max_right t 0)) (max_le_max hst le_rfl)
  have heq : normAssocWeight M = fun t : ℝ ↦ normAssocWeight M (max |t| 0) := by
    ext t
    rw [max_eq_left (abs_nonneg t)]
    simp only [normAssocWeight_def, assocWeight_def]
    congr 1 with k
    have hMk0 : 0 < M k / M 0 := div_pos (hM.pos k) (hM.pos 0)
    rw [← Real.log_abs (t ^ k / (M k / M 0)), abs_div, abs_pow, abs_of_pos hMk0]
  rw [heq]
  exact hmono.measurable.comp measurable_norm

private lemma hasMixedAssocIntegralBound_of_rpow_absorb {M N : ℕ → ℝ}
    (hM : IsLogConvexWeight M) (hpM : IsProperWeight M)
    (hN : IsLogConvexWeight N) (hpN : IsProperWeight N)
    {p q A B : ℝ} (hp0 : 0 < p) (hq : 1 < q) (hA1 : 1 ≤ A)
    (habs : ∀ t > (0 : ℝ),
      p * normAssocWeight N t + q * Real.log t ≤ p * normAssocWeight M (A * t) + B) :
    HasMixedAssocIntegralBound M N p := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  let h : ℝ := 1
  let h' : ℝ := 2 * A
  have hh0 : 0 < h := zero_lt_one
  have hhh' : h < h' := by dsimp [h, h']; linarith
  have hmeas_M := measurable_normAssocWeight hM hpM
  have hmeas_N := measurable_normAssocWeight hN hpN
  let f : ℝ → ℝ := fun t ↦
    Real.exp (p * normAssocWeight N (h * t) - p * normAssocWeight M (h' * t))
  have hmeas_f : Measurable f :=
    Real.measurable_exp.comp
      ((measurable_const.mul (hmeas_N.comp (measurable_const.mul measurable_id))).sub
        (measurable_const.mul (hmeas_M.comp (measurable_const.mul measurable_id))))
  rw [hasMixedAssocIntegralBound_iff]
  refine ⟨h, h', hh0, hhh', ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp (p * normAssocWeight N 1)) (Ioc 0 1) :=
      integrableOn_const (hs := by simp) (hC := by simp)
    refine hconst.mono' hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ?_
    have hN_le : normAssocWeight N (h * t) ≤ normAssocWeight N 1 :=
      hN.monotoneOn_normAssocWeight hpN (mem_Ici.mpr (mul_nonneg hh0.le ht.1.le))
        (mem_Ici.mpr zero_le_one) (by dsimp [h]; linarith [ht.2])
    have hM_nn : 0 ≤ normAssocWeight M (h' * t) :=
      hM.normAssocWeight_nonneg hpM (mul_nonneg (by positivity) ht.1.le)
    nlinarith
  · have hrpow : IntegrableOn (fun t : ℝ ↦ Real.exp B * t ^ (-q)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (Real.exp B)
    refine hrpow.mono' hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hM_mono : normAssocWeight M (A * t) ≤ normAssocWeight M (h' * t) :=
      hM.monotoneOn_normAssocWeight hpM (mem_Ici.mpr (by positivity))
        (mem_Ici.mpr (by positivity)) (by dsimp [h']; nlinarith)
    have h1 := habs t ht0
    have hht : h * t = t := one_mul t
    have hexp_le : p * normAssocWeight N (h * t) - p * normAssocWeight M (h' * t) ≤
        B - q * Real.log t := by
      rw [hht]; nlinarith
    calc Real.exp (p * normAssocWeight N (h * t) - p * normAssocWeight M (h' * t))
        ≤ Real.exp (B - q * Real.log t) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp B * Real.exp (-q * Real.log t) := by
          rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      _ = Real.exp B * t ^ (-q) := by
          rw [Real.rpow_def_of_pos ht0, mul_comm (-q) (Real.log t)]

/-- Section 5.2 `(G)`: for proper log-convex `M, N`, single-step mixed logarithm absorption
`HasMixedAssocLogAbsorb N M` implies `HasMixedAssocIntegralBound M N p` for every `p > 1`. -/
theorem hasMixedAssocIntegralBound_of_hasMixedAssocLogAbsorb {M N : ℕ → ℝ}
    (hM : IsLogConvexWeight M) (hpM : IsProperWeight M)
    (hN : IsLogConvexWeight N) (hpN : IsProperWeight N)
    {p : ℝ} (hp : 1 < p) (habs : HasMixedAssocLogAbsorb N M) :
    HasMixedAssocIntegralBound M N p := by
  obtain ⟨A, hA1, B, _, hAB⟩ := (hasMixedAssocLogAbsorb_iff N M).mp habs
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine hasMixedAssocIntegralBound_of_rpow_absorb (B := p * B) hM hpM hN hpN hp0 hp hA1
    fun t ht ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (hAB t ht) hp0.le
  linarith

/-- Section 5.2 `(G)` + `(B)`: two-step mixed logarithm absorption (`HasMixedAssocLogAbsorb N P`
and `HasMixedAssocLogAbsorb P M`) absorbs `2 log t` and implies `HasMixedAssocIntegralBound M N p`
for every `p ≥ 1`. -/
theorem hasMixedAssocIntegralBound_of_two_step_logAbsorb {M P N : ℕ → ℝ}
    (hM : IsLogConvexWeight M) (hpM : IsProperWeight M)
    (hN : IsLogConvexWeight N) (hpN : IsProperWeight N)
    {p : ℝ} (hp : 1 ≤ p)
    (hNP : HasMixedAssocLogAbsorb N P) (hPM : HasMixedAssocLogAbsorb P M) :
    HasMixedAssocIntegralBound M N p := by
  let seq : ℕ → ℕ → ℝ := fun i ↦ if i = 0 then N else if i = 1 then P else M
  have hchain := hasMixedAssocLogAbsorb_chain (M := seq) (m := 2) fun i hi ↦ by
    rcases i with _ | _ | i
    · simpa [seq] using hNP
    · simpa [seq] using hPM
    · omega
  obtain ⟨A, hA1, B, _, hAB⟩ := hchain
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine hasMixedAssocIntegralBound_of_rpow_absorb (B := p * B) hM hpM hN hpN hp0
    (by linarith : 1 < p * 2) hA1 fun t ht ↦ ?_
  have hstep : normAssocWeight N t + (2 : ℕ) * Real.log t ≤ normAssocWeight M (A * t) + B := by
    simpa [seq] using hAB t ht
  have h1 := mul_le_mul_of_nonneg_left hstep hp0.le
  push_cast at h1
  linarith

private lemma normAssocWeight_le_of_weightQuot_le {M N : ℕ → ℝ}
    (hM : IsLogConvexWeight M) (hpM : IsProperWeight M)
    (hN : IsLogConvexWeight N) (hpN : IsProperWeight N)
    (hle : ∀ j : ℕ, 1 ≤ j → weightQuot M j ≤ weightQuot N j)
    {u : ℝ} (hu : 0 ≤ u) :
    normAssocWeight N u ≤ normAssocWeight M u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [normAssocWeight_zero (hN.ne_zero 0), normAssocWeight_zero (hM.ne_zero 0)]
  · have hq_le : ∀ x : ℝ, quotCount N x ≤ quotCount M x := fun x ↦ by
      rcases Nat.eq_zero_or_pos (quotCount N x) with h0 | hpos
      · simp [h0]
      · exact (hM.le_quotCount_iff hpM x hpos).mpr
          ((hle (quotCount N x) hpos).trans ((hN.le_quotCount_iff hpN x hpos).mp le_rfl))
    rw [hM.normAssocWeight_eq_sum_quotCount hpM hu_pos,
      hN.normAssocWeight_eq_sum_quotCount hpN hu_pos]
    have hsub_sum : ∑ k ∈ Finset.Icc 1 (quotCount N u), Real.log (u / weightQuot N k) ≤
        ∑ k ∈ Finset.Icc 1 (quotCount N u), Real.log (u / weightQuot M k) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      exact Real.log_le_log (div_pos hu_pos (hN.weightQuot_pos k))
        (div_le_div_of_nonneg_left hu_pos.le (hM.weightQuot_pos k) (hle k hk.1))
    refine hsub_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (hq_le u)) fun k hk _ ↦ ?_)
    simp only [Finset.mem_Icc] at hk
    exact Real.log_nonneg ((one_le_div (hM.weightQuot_pos k)).mpr
      ((hM.le_quotCount_iff hpM u hk.1).mp hk.2))

private lemma normAssocWeight_sub_le_quotCount_mul_log {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {h h' t : ℝ} (hh0 : 0 < h) (hhh' : h < h') (ht : 0 < t) :
    (quotCount M (h * t) : ℝ) * Real.log (h' / h) ≤
      normAssocWeight M (h' * t) - normAssocWeight M (h * t) ∧
    normAssocWeight M (h' * t) - normAssocWeight M (h * t) ≤
      (quotCount M (h' * t) : ℝ) * Real.log (h' / h) := by
  have hh'0 : 0 < h' := hh0.trans hhh'
  have ha : 0 < h * t := mul_pos hh0 ht
  have hb : 0 < h' * t := mul_pos hh'0 ht
  have hab : h * t ≤ h' * t := mul_le_mul_of_nonneg_right hhh'.le ht.le
  have hint_q : ∀ {a b : ℝ}, 0 < a → 0 < b →
      IntervalIntegrable (fun u : ℝ ↦ (quotCount M u : ℝ) / u) volume a b := by
    intro a b ha' hb'
    have h1 : IntervalIntegrable (fun u : ℝ ↦ (quotCount M u : ℝ)) volume a b :=
      (Nat.mono_cast.comp (hM.quotCount_mono hp)).intervalIntegrable
    have h2 : ContinuousOn (fun u : ℝ ↦ u⁻¹) (uIcc a b) := by
      refine ContinuousOn.inv₀ continuousOn_id fun u hu ↦ ?_
      rw [mem_uIcc] at hu
      rcases hu with ⟨h1', _⟩ | ⟨h1', _⟩ <;> linarith
    simpa only [div_eq_mul_inv, mul_comm] using h1.continuousOn_mul h2
  have hint_inv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume (h * t) (h' * t) := by
    refine (ContinuousOn.inv₀ continuousOn_id fun u hu ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hab] at hu
    exact (lt_of_lt_of_le ha hu.1).ne'
  have hsub : normAssocWeight M (h' * t) - normAssocWeight M (h * t) =
      ∫ u in (h * t)..(h' * t), (quotCount M u : ℝ) / u := by
    rw [hM.normAssocWeight_eq_intervalIntegral_quot hp hb.le,
      hM.normAssocWeight_eq_intervalIntegral_quot hp ha.le, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint_q (hM.weightQuot_pos 1) ha) (hint_q ha hb)).symm
  rw [hsub]
  have hlog_eq : ∫ u in (h * t)..(h' * t), u⁻¹ = Real.log (h' / h) := by
    rw [integral_inv_of_pos ha hb, mul_div_mul_right _ _ ht.ne']
  refine ⟨?_, ?_⟩
  · rw [← hlog_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hint_inv.const_mul _) (hint_q ha hb) fun u hu ↦ ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM.quotCount_mono hp hu.1))
      (inv_nonneg.mpr (lt_of_lt_of_le ha hu.1).le)
  · rw [← hlog_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hint_q ha hb) (hint_inv.const_mul _) fun u hu ↦ ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM.quotCount_mono hp hu.2))
      (inv_nonneg.mpr (lt_of_lt_of_le ha hu.1).le)

/-- Section 5.2 `(G)`: for proper log-convex `M, N` with `μ_j ≤ ν_j` (`j ≥ 1`), `0 < h < h'`,
`0 < p`, and `t > 0`, the mixed integrand `exp (p ω_N(h t) - p ω_M(h' t))` admits the two upper
bounds `(h / h') ^ (p Σ_M(h t))` and `(h / h') ^ (p Σ_N(h t))`. -/
theorem mixedAssocWeight_integral_upper_bounds {M N : ℕ → ℝ}
    (hM : IsLogConvexWeight M) (hpM : IsProperWeight M)
    (hN : IsLogConvexWeight N) (hpN : IsProperWeight N)
    (hle : ∀ j : ℕ, 1 ≤ j → weightQuot M j ≤ weightQuot N j)
    {h h' p t : ℝ} (hh0 : 0 < h) (hhh' : h < h') (hp0 : 0 < p) (ht : 0 < t) :
    Real.exp (p * normAssocWeight N (h * t) - p * normAssocWeight M (h' * t)) ≤
      (h / h') ^ (p * (quotCount M (h * t) : ℝ)) ∧
    Real.exp (p * normAssocWeight N (h * t) - p * normAssocWeight M (h' * t)) ≤
      (h / h') ^ (p * (quotCount N (h * t) : ℝ)) := by
  have hh'0 : 0 < h' := hh0.trans hhh'
  have hrpow_eq : ∀ n : ℝ, (h / h') ^ (p * n) = Real.exp (-p * n * Real.log (h' / h)) := by
    intro n
    rw [Real.rpow_def_of_pos (div_pos hh0 hh'0), ← inv_div h' h, Real.log_inv]
    ring_nf
  have hω_ht : normAssocWeight N (h * t) ≤ normAssocWeight M (h * t) :=
    normAssocWeight_le_of_weightQuot_le hM hpM hN hpN hle (mul_nonneg hh0.le ht.le)
  have hω_h't : normAssocWeight N (h' * t) ≤ normAssocWeight M (h' * t) :=
    normAssocWeight_le_of_weightQuot_le hM hpM hN hpN hle (mul_nonneg hh'0.le ht.le)
  obtain ⟨hM_lo, _⟩ := normAssocWeight_sub_le_quotCount_mul_log hM hpM hh0 hhh' ht
  obtain ⟨hN_lo, _⟩ := normAssocWeight_sub_le_quotCount_mul_log hN hpN hh0 hhh' ht
  rw [hrpow_eq, hrpow_eq]
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
  · have hneg1 : -(quotCount M (h * t) : ℝ) * Real.log (h' / h) =
        -((quotCount M (h * t) : ℝ) * Real.log (h' / h)) := by ring
    have hdiff_M : normAssocWeight N (h * t) - normAssocWeight M (h' * t) ≤
        -(quotCount M (h * t) : ℝ) * Real.log (h' / h) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_M hp0.le
    linarith
  · have hneg2 : -(quotCount N (h * t) : ℝ) * Real.log (h' / h) =
        -((quotCount N (h * t) : ℝ) * Real.log (h' / h)) := by ring
    have hdiff_N : normAssocWeight N (h * t) - normAssocWeight M (h' * t) ≤
        -(quotCount N (h * t) : ℝ) * Real.log (h' / h) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_N hp0.le
    linarith

/-! ### Section 5.2 `(H)`: BMT log-power weight `ω_{3/2}` mixed separation -/

/-- Section 5.2 `(H)`: for `ω_{3/2}(t) = (max 0 (log t))^{3/2}` and any `ℓ > 0`, the associated
matrix sequences `M = W^{(ℓ)}` and `N = W^{(2ℓ)}` belong to `ℒ𝒞` and satisfy `(M, N)_{dc}`,
yet neither `M` nor `N` satisfies Mandelbrojt growth `IsMandelbrojtDiffClosed` or quadratic
associated-function lower growth `HasAssocQuadLower`. -/
theorem bmtLogPowerWeight_three_halves_mixed_witness {l : ℝ} (hl : 0 < l) :
    let M := bmtMatrixSeq (bmtLogPowerWeight (3 / 2)) l
    let N := bmtMatrixSeq (bmtLogPowerWeight (3 / 2)) (2 * l)
    InLCClass M ∧ InLCClass N ∧ IsMixedDiffStable M N ∧
      ¬ IsMandelbrojtDiffClosed M ∧ ¬ IsMandelbrojtDiffClosed N ∧
      ¬ HasAssocQuadLower M ∧ ¬ HasAssocQuadLower N := by
  dsimp only
  have hs : (1 : ℝ) < 3 / 2 := by norm_num
  let M := bmtMatrixSeq (bmtLogPowerWeight (3 / 2)) l
  let N := bmtMatrixSeq (bmtLogPowerWeight (3 / 2)) (2 * l)
  have hM_ws : IsWeightSeq M := bmtMatrixSeq_bmtLogPowerWeight_isWeightSeq hs hl
  have hN_ws : IsWeightSeq N := bmtMatrixSeq_bmtLogPowerWeight_isWeightSeq hs (by linarith)
  have hM_lc : IsLogConvexWeight M := hM_ws.toIsLogConvexWeight
  have hN_lc : IsLogConvexWeight N := hN_ws.toIsLogConvexWeight
  have hM_prop : IsProperWeight M := bmtMatrixSeq_bmtLogPowerWeight_isProperWeight hs hl
  have hN_prop : IsProperWeight N :=
    bmtMatrixSeq_bmtLogPowerWeight_isProperWeight hs (by linarith)
  have hM_in : InLCClass M :=
    (inLCClass_iff M).mpr
      ⟨(isNormalizedWeight_iff M).mpr
          ⟨hM_ws.zero_eq, hM_ws.zero_eq ▸ hM_ws.monotone (Nat.zero_le 1)⟩,
        hM_lc, hM_prop⟩
  have hN_in : InLCClass N :=
    (inLCClass_iff N).mpr
      ⟨(isNormalizedWeight_iff N).mpr
          ⟨hN_ws.zero_eq, hN_ws.zero_eq ▸ hN_ws.monotone (Nat.zero_le 1)⟩,
        hN_lc, hN_prop⟩
  have hR_val :
      (3 / 2 : ℝ) ^ (-((3 / 2 : ℝ) - 1)⁻¹) - (3 / 2 : ℝ) ^ (-((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1))) =
        4 / 27 := by
    have he1 : -((3 / 2 : ℝ) - 1)⁻¹ = (-2 : ℤ) := by norm_num
    have he2 : -((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1)) = (-3 : ℤ) := by norm_num
    rw [he1, he2, Real.rpow_intCast, Real.rpow_intCast]
    norm_num
  have hexp_val : (3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1) = (3 : ℕ) := by norm_num
  have hpow_val : ((3 / 2 : ℝ) - 1)⁻¹ = (2 : ℕ) := by norm_num
  have hM_eq : ∀ j : ℕ, M j = Real.exp ((4 / 27) * l ^ 2 * (j : ℝ) ^ 3) := fun j ↦ by
    dsimp only [M]
    rw [bmtMatrixSeq_bmtLogPowerWeight hs hl j, hR_val, hpow_val, hexp_val,
      Real.rpow_natCast, Real.rpow_natCast]
  have hN_eq : ∀ j : ℕ, N j = Real.exp ((16 / 27) * l ^ 2 * (j : ℝ) ^ 3) := fun j ↦ by
    dsimp only [N]
    rw [bmtMatrixSeq_bmtLogPowerWeight hs (by linarith) j, hR_val, hpow_val, hexp_val,
      Real.rpow_natCast, Real.rpow_natCast]
    congr 1; ring
  have hmixed : IsMixedDiffStable M N := by
    rw [isMixedDiffStable_iff]
    let D : ℝ := Real.exp ((16 / 27) * l ^ 2)
    have hD1 : 1 ≤ D := Real.one_le_exp (by positivity)
    refine ⟨D, hD1, fun k ↦ ?_⟩
    rw [hM_eq (k + 1), hN_eq k]
    have hDpow : D ^ (k + 1) = Real.exp ((16 / 27) * l ^ 2 * ((k + 1 : ℕ) : ℝ)) := by
      dsimp only [D]
      rw [← Real.rpow_natCast, ← Real.exp_mul]
    rw [hDpow, ← Real.exp_add, Real.exp_le_exp]
    have hcubic : ((k + 1 : ℕ) : ℝ) ^ 3 - 4 * (k : ℝ) ^ 3 ≤ 4 * ((k + 1 : ℕ) : ℝ) := by
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · push_cast
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [sq_nonneg (k : ℝ)]
    have hscale := mul_le_mul_of_nonneg_left hcubic (by positivity : (0 : ℝ) ≤ (4 / 27) * l ^ 2)
    linarith
  have hnot_mand_M : ¬ IsMandelbrojtDiffClosed M := by
    rw [isMandelbrojtDiffClosed_iff]
    rintro ⟨C, hC1, hC⟩
    have hC0 : 0 < C := zero_lt_one.trans_le hC1
    let K : ℝ := max (Real.log C) 1
    have hK0 : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
    have hlin : ∀ j : ℕ, 1 ≤ j → (4 / 27) * l ^ 2 * (j : ℝ) ≤ 2 * K := fun j hj ↦ by
      have h1 := Real.log_le_log (hM_ws.pos j) (hC j)
      rw [hM_eq j, Real.log_exp, Real.log_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h1
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hj_sq_pos : 0 < (j : ℝ) ^ 2 := by positivity
      have h2 : ((j : ℝ) ^ 2 + 1) * Real.log C ≤ (2 * (j : ℝ) ^ 2) * K := by
        nlinarith [one_le_pow₀ (n := 2) hj1, Real.log_nonneg hC1, le_max_left (Real.log C) 1]
      have h3 : (4 / 27) * l ^ 2 * (j : ℝ) * (j : ℝ) ^ 2 ≤ (2 * K) * (j : ℝ) ^ 2 := by
        nlinarith
      exact le_of_mul_le_mul_right h3 hj_sq_pos
    obtain ⟨J, hJ⟩ := exists_nat_gt ((2 * K) / ((4 / 27) * l ^ 2))
    have hJ1 : 1 ≤ J + 1 := Nat.succ_pos J
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (4 / 27) * l ^ 2)).mp hJ
    have h2 := hlin (J + 1) hJ1
    have hJ_le : (J : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ J
    nlinarith
  have hnot_mand_N : ¬ IsMandelbrojtDiffClosed N := by
    intro hN_mand
    apply hnot_mand_M
    obtain ⟨C, hC1, hC⟩ := (isMandelbrojtDiffClosed_iff N).mp hN_mand
    refine (isMandelbrojtDiffClosed_iff M).mpr ⟨C, hC1, fun j ↦ ?_⟩
    have hMN : M j ≤ N j := by
      rw [hM_eq j, hN_eq j, Real.exp_le_exp]
      nlinarith [sq_nonneg l, pow_nonneg (Nat.cast_nonneg (α := ℝ) j) 3]
    exact hMN.trans (hC j)
  have hnot_quad_M : ¬ HasAssocQuadLower M :=
    fun hq ↦ hnot_mand_M ((fourthcharprop hM_lc hM_prop).mpr hq)
  have hnot_quad_N : ¬ HasAssocQuadLower N :=
    fun hq ↦ hnot_mand_N ((fourthcharprop hN_lc hN_prop).mpr hq)
  exact ⟨hM_in, hN_in, hmixed, hnot_mand_M, hnot_mand_N, hnot_quad_M, hnot_quad_N⟩

/-! ### Section 3.3 errata witnesses -/

/-- Section 3.3 erratum witness (lines 442 & 451): `ω_2(t) = max 0 ((log t)^2)` is strictly
positive at `t = 1/2`. -/
theorem omegaTwo_half_pos : 0 < omegaTwo (1 / 2) := by
  rw [omegaTwo_def]
  have hlog : Real.log (1 / 2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  exact lt_max_of_lt_right (sq_pos_of_ne_zero hlog)

/-- Section 3.3 erratum witness (line 457): `M^{(1/2)}` does not belong to the associated weight
matrix `{W^{(ℓ)}}` of `ω_2` (which consists of `M^{(ℓ)}` for `ℓ > 1`). -/
theorem qGevreySeq_half_not_mem_range_bmtMatrixSeq :
    qGevreySeq (1 / 2) ∉ Set.range (bmtMatrixSeq omegaTwoNorm) := by
  rintro ⟨l, hl_eq⟩
  have h1 := congr_fun hl_eq 1
  rw [qGevreySeq_def, one_pow, pow_one] at h1
  by_cases hl : 0 < l
  · rw [qGevreySeq_eq_bmtMatrixSeq hl, qGevreySeq_def, one_pow, pow_one] at h1
    have hexp : 1 < Real.exp (l / 4) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  · push Not at hl
    have hyc : bmtYoungConj omegaTwoNorm (l * (1 : ℕ)) = 0 := by
      rw [bmtYoungConj_def]
      refine IsGreatest.csSup_eq ⟨⟨0, le_rfl, ?_⟩, ?_⟩
      · simp [omegaTwoNorm_def, bmtLogPowerWeight_apply]
      · rintro _ ⟨y, hy, rfl⟩
        have hly : l * ((1 : ℕ) : ℝ) * y ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by simpa using hl) hy
        have hω : 0 ≤ omegaTwoNorm (Real.exp y) := by
          rw [omegaTwoNorm_def, bmtLogPowerWeight_apply, Real.log_exp, max_eq_right hy]
          positivity
        linarith
    rw [bmtMatrixSeq_def, hyc, mul_zero, Real.exp_zero] at h1
    linarith

end

end Papers.arxiv_2610_06868
