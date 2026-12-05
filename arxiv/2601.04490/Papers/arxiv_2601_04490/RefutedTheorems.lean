module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "A Weighted Kolmogorov
   Metric under Sub-Cubic Moments: Admissible Parameters and an Obstruction", arXiv:2601.04490
   (v2), https://arxiv.org/abs/2601.04490. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04490.Defs
public import Papers.arxiv_2601_04490.MetricAndWeights
public import Papers.arxiv_2601_04490.FourierGaussianCounterexample
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2601_04490.TruncationAndMoments

/-!
# Verification of Retracted `v1` Univariate $O(n^{-1/2})$ Rate Claims (Appendix A Items 1–2)

This module provides standard-Lean-axioms disproofs of the retracted January 2026
(`arXiv:2601.04490v1`) univariate rate and parameter-selection claims catalogued in Appendix A
Items 1–2 (`esson_born.tex:573-583`) of `esson_born.tex`
(`arXiv:2601.04490v2`):

* Joint non-vacuity (`nonvacuity_subCubic_tailRemainder_witness`) showing `gaussSymParetoProb` /
  `gaussSymParetoRV` with `h = abs`, `δ = η = q = 1 / 4`, and `β = 2` jointly satisfies all
  standing and tail-remainder hypotheses of `v1` Theorem 3.9 and `v1` Corollary 4.4 while having
  infinite third moment.
* Refutations of `v1` Theorem 3.9 (`thm:global-nhalf`) and `v1` Corollary 4.4 (`cor:global`)
  both for every fixed locally bounded regular exhaustion `h` and `q > 0` and in their universal
  literal statements (`exists_counterexample_thm_global_nhalf`, `refute_thm_global_nhalf`,
  `refute_cor_global`).
* Refutations of `v1` Proposition 4.2 (`prop:opt-beta-q`): universal failure of the three-term
  trade-off bound to be $O(n^{-1/2})$ whenever `δ ∈ (0, 1)` and `β > 0`, inconsistency and
  monotonicity failure of the balanced and smaller-$R_n$ formulas
  (`refute_prop_opt_beta_q_algebraic`), and distributional divergence/obstruction on
  `gaussSymParetoRV` (`refute_prop_opt_beta_q`).

## Source correspondence

Staged source: `esson_born.tex` (`arXiv:2601.04490v2`).
* Appendix A Item 1 (`esson_born.tex:573-577`, retracting `arXiv:2601.04490v1` Theorem 3.9 and
  Corollary 4.4): `nonvacuity_subCubic_tailRemainder_witness`,
  `exists_counterexample_thm_global_nhalf`, `refute_thm_global_nhalf`, `refute_cor_global`.
* Appendix A Item 2 (`esson_born.tex:578-583`, retracting `arXiv:2601.04490v1` Proposition 4.2):
  `refute_prop_opt_beta_q_algebraic`, `refute_prop_opt_beta_q`.

## Formalization notes

The retracted `arXiv:2601.04490v1` claims (`v1` Theorem 3.9, Proposition 4.2, and Corollary 4.4)
are disproved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
corroborating Appendix A Items 1–2 of `arXiv:2601.04490v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_04490

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics

/-! ### 1. Asymptotic Lower-Bound Exclusion Helper -/

/-- Any nonnegative sequence eventually bounded below by `c * n ^ (-1 / 4)` with `c > 0` cannot
be `O(n ^ (-1 / 2))`. -/
theorem not_isBigO_neg_half_of_lower_neg_quarter {f : ℕ → ℝ} (hf_nn : ∀ n : ℕ, 0 ≤ f n)
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN₀ : ∀ n ≥ N₀, c * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ f n) :
    ¬ Asymptotics.IsBigO atTop f (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  let C' : ℝ := max C 1
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hev_big := (htend.eventually (eventually_gt_atTop (C' / c))).and
    (hC.and (eventually_ge_atTop (max N₀ 1)))
  obtain ⟨n, hn_gt, hn_bd, hn_ge⟩ := hev_big.exists
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hfn_low : c * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ f n := hN₀ n ((le_max_left N₀ 1).trans hn_ge)
  have hfn_up : f n ≤ C' * (n : ℝ) ^ (-1 / 2 : ℝ) := by
    have hnorm1 : ‖f n‖ = f n := Real.norm_of_nonneg (hf_nn n)
    have hnorm2 : ‖(n : ℝ) ^ (-1 / 2 : ℝ)‖ = (n : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)
    rw [hnorm1, hnorm2] at hn_bd
    exact hn_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hn_pos.le _))
  have hmul := hfn_low.trans hfn_up
  have hstep : c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ C' := by
    have h1 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ))
    have hp1 : (n : ℝ) ^ (-1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have hp2 : (n : ℝ) ^ (-1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hn_pos, show (-1 / 2 + 1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero]
    rw [mul_assoc, hp1, mul_assoc, hp2, mul_one] at h1
    exact h1
  have hgt' : C' < c * (n : ℝ) ^ (1 / 4 : ℝ) := (div_lt_iff₀' hc).mp hn_gt
  linarith

private lemma not_le_div_sqrt_of_lower_neg_quarter {f : ℕ → ℝ} (hf_nn : ∀ n : ℕ, 0 ≤ f n)
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN₀ : ∀ n ≥ N₀, c * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ f n) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → f n ≤ C / √(n : ℝ) := by
  rintro ⟨C, hC⟩
  apply not_isBigO_neg_half_of_lower_neg_quarter hf_nn hc hN₀
  refine Asymptotics.IsBigO.of_bound (max C 0) ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.norm_of_nonneg (hf_nn n), Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have hsq : √(n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hrpow : (√(n : ℝ))⁻¹ = (n : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [hsq, ← Real.rpow_neg hn_pos.le, show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
  exact (hC n hn).trans (by
    rw [div_eq_mul_inv, hrpow]
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hn_pos.le _))

/-! ### 2. Univariate Joint Non-Vacuity and Refutation of `thm:global-nhalf` and `cor:global` -/

/-- Joint non-vacuity witness for the standing, moment, regularity, and tail-remainder hypotheses of
`thm:global-nhalf` and `cor:global`: `gaussSymParetoProb` and `gaussSymParetoRV` with `h = abs`,
`δ = 1 / 4`, `η = 1 / 4`, `q = 1 / 4`, and `β = 2` jointly satisfy all assumptions while failing to
have a finite third moment. -/
theorem nonvacuity_subCubic_tailRemainder_witness :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → ℝ) → ℝ)
      (h : ℝ → ℝ) (c₁ c₂ t₀ δ η q β : ℝ),
      iIndepFun X P ∧ (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
      HasSubCubicMoment (X 0) P δ ∧ ¬ Integrable (fun ω ↦ |X 0 ω| ^ 3) P ∧
      IsRegularExhaustion h c₁ c₂ t₀ ∧ IsLocallyBoundedExhaustion h ∧
      (∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀, tailRemainder h (X 0) P δ R ≤ K * R ^ (-η)) ∧
      0 < η ∧ 0 < q ∧ η ≤ q ∧ 0 < β ∧ 1 / 2 ≤ β * η ∧ 1 / 2 ≤ β * q ∧ β = (2 * η)⁻¹ := by
  refine ⟨gaussSymParetoProb, isProbabilityMeasure_gaussSymParetoProb, gaussSymParetoRV, abs,
    1, 1, 0, 1 / 4, 1 / 4, 1 / 4, 2, iIndepFun_gaussSymParetoRV, identDistrib_gaussSymParetoRV,
    hasSubCubicMoment_gaussSymParetoRV, not_integrable_cube_gaussSymParetoRV,
    isRegularExhaustion_abs_zero, isLocallyBoundedExhaustion_abs, ?_, by norm_num⟩
  simpa only [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num] using
    gaussSymParetoRV_tailRemainder_le isRegularExhaustion_abs_zero isLocallyBoundedExhaustion_abs

/-- Witnessed Case 2 counterexample to `thm:global-nhalf` and `cor:global` for every regular
locally bounded exhaustion `h` and every weight exponent `q > 0`. -/
theorem exists_counterexample_thm_global_nhalf {h : ℝ → ℝ} {c₁ c₂ t₀ q : ℝ}
    (hh : IsRegularExhaustion h c₁ c₂ t₀) (hlb : IsLocallyBoundedExhaustion h) (hq : 0 < q) :
    let β : ℝ := max 2 (2 * q)⁻¹
    iIndepFun gaussSymParetoRV gaussSymParetoProb ∧
      (∀ j : ℕ, IdentDistrib (gaussSymParetoRV j) (gaussSymParetoRV 0)
        gaussSymParetoProb gaussSymParetoProb) ∧
      HasSubCubicMoment (gaussSymParetoRV 0) gaussSymParetoProb (1 / 4) ∧
      ¬ Integrable (fun ω ↦ |gaussSymParetoRV 0 ω| ^ 3) gaussSymParetoProb ∧
      (∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
        tailRemainder h (gaussSymParetoRV 0) gaussSymParetoProb (1 / 4) R ≤
          K * R ^ (-(1 / 4 : ℝ))) ∧
      0 < β ∧ 1 / 2 ≤ β * (1 / 4) ∧ 1 / 2 ≤ β * q ∧
      (¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        weightedKolmogorovMeasureDist h q (gaussSymParetoProb.map
          (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) (gaussianReal 0 1) ≤
          C / √(n : ℝ)) ∧
      ¬ Asymptotics.IsBigO atTop (fun n : ℕ ↦ weightedKolmogorovMeasureDist h q
        (gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n))
        (gaussianReal 0 1)) (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  intro β
  obtain ⟨_, hh_nn, _, _, _, _, _⟩ := isRegularExhaustion_iff.mp hh
  obtain ⟨c, hc, _, _, hlow⟩ :=
    exists_weightedKolmogorovMeasureDist_gaussSymPareto_lower_bound hh hlb hq.le
  have hβ_ge2 : (2 : ℝ) ≤ β := le_max_left 2 (2 * q)⁻¹
  have hβ_ge_q : (2 * q)⁻¹ ≤ β := le_max_right 2 (2 * q)⁻¹
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) hβ_ge2
  have hβη : (1 / 2 : ℝ) ≤ β * (1 / 4) := by linarith
  have hβq : (1 / 2 : ℝ) ≤ β * q := by
    have hmul := mul_le_mul_of_nonneg_right hβ_ge_q hq.le
    rw [show (2 * q)⁻¹ * q = 1 / 2 by field_simp [hq.ne']] at hmul
    exact hmul
  have htail : ∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      tailRemainder h (gaussSymParetoRV 0) gaussSymParetoProb (1 / 4) R ≤
        K * R ^ (-(1 / 4 : ℝ)) := by
    simpa only [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num] using
      gaussSymParetoRV_tailRemainder_le hh hlb
  have hf_nn : ∀ n : ℕ, 0 ≤ weightedKolmogorovMeasureDist h q
      (gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n))
      (gaussianReal 0 1) :=
    fun n ↦ weightedKolmogorovMeasureDist_nonneg hh_nn q _ _
  refine ⟨iIndepFun_gaussSymParetoRV, identDistrib_gaussSymParetoRV,
    hasSubCubicMoment_gaussSymParetoRV, not_integrable_cube_gaussSymParetoRV, htail, hβ_pos,
    hβη, hβq, not_le_div_sqrt_of_lower_neg_quarter hf_nn hc hlow,
    not_isBigO_neg_half_of_lower_neg_quarter hf_nn hc hlow⟩

/-- Formal refutation of retracted `arXiv:2601.04490v1` Theorem 3.9 (`thm:global-nhalf`;
catalogued in `v2` Appendix A Item 1, `esson_born.tex:573-577`) strictly under standard Lean
axioms, retaining all standing and local hypotheses. -/
theorem refute_thm_global_nhalf :
    ¬ ∀ (P : Measure (ℕ → ℝ)) [IsProbabilityMeasure P] (X : ℕ → (ℕ → ℝ) → ℝ)
      (h : ℝ → ℝ) (c₁ c₂ t₀ δ η K R₀ β q : ℝ),
      iIndepFun X P → (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
      HasSubCubicMoment (X 0) P δ → IsRegularExhaustion h c₁ c₂ t₀ →
      0 < η → 0 < K → 0 < R₀ →
      (∀ R ≥ R₀, tailRemainder h (X 0) P δ R ≤ K * R ^ (-η)) →
      0 < β → 0 < q → 1 / 2 ≤ β * η → 1 / 2 ≤ β * q →
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1) ≤
          C / √(n : ℝ) := by
  intro hall
  have hw := exists_counterexample_thm_global_nhalf isRegularExhaustion_abs_zero
    isLocallyBoundedExhaustion_abs (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨hind, hident, hsub, _, ⟨K, hK, R₀, hR₀, htail⟩, hβ, hβη, hβq, hno, _⟩ := hw
  exact hno (hall gaussSymParetoProb gaussSymParetoRV abs 1 1 0 (1 / 4) (1 / 4) K R₀
    (max 2 (2 * (1 / 4 : ℝ))⁻¹) (1 / 4) hind hident hsub isRegularExhaustion_abs_zero
    (by norm_num) hK hR₀ htail hβ (by norm_num) hβη hβq)

/-- Formal refutation of retracted `arXiv:2601.04490v1` Corollary 4.4 (`cor:global`;
catalogued in `v2` Appendix A Item 1, `esson_born.tex:573-577`) strictly under standard Lean
axioms, retaining all standing and local hypotheses. -/
theorem refute_cor_global :
    ¬ ∀ (P : Measure (ℕ → ℝ)) [IsProbabilityMeasure P] (X : ℕ → (ℕ → ℝ) → ℝ)
      (h : ℝ → ℝ) (c₁ c₂ t₀ δ η K R₀ β q : ℝ),
      iIndepFun X P → (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
      HasSubCubicMoment (X 0) P δ → IsRegularExhaustion h c₁ c₂ t₀ →
      0 < η → 0 < K → 0 < R₀ →
      (∀ R ≥ R₀, tailRemainder h (X 0) P δ R ≤ K * R ^ (-η)) →
      0 < β → 0 < q → 1 / 2 ≤ β * η → 1 / 2 ≤ β * q →
      Asymptotics.IsBigO atTop (fun n : ℕ ↦
        weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  intro hall
  have hw := exists_counterexample_thm_global_nhalf isRegularExhaustion_abs_zero
    isLocallyBoundedExhaustion_abs (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨hind, hident, hsub, _, ⟨K, hK, R₀, hR₀, htail⟩, hβ, hβη, hβq, _, hnoO⟩ := hw
  exact hnoO (hall gaussSymParetoProb gaussSymParetoRV abs 1 1 0 (1 / 4) (1 / 4) K R₀
    (max 2 (2 * (1 / 4 : ℝ))⁻¹) (1 / 4) hind hident hsub isRegularExhaustion_abs_zero
    (by norm_num) hK hR₀ htail hβ (by norm_num) hβη hβq)

/-! ### 3. Refutation of Retracted `v1` Proposition 4.2 (`prop:opt-beta-q`) -/

/-- Algebraic and rate refutation of retracted `arXiv:2601.04490v1` Proposition 4.2
(`prop:opt-beta-q`; catalogued in `v2` Appendix A Item 2, `esson_born.tex:578-583`):
1. For every sub-cubic `δ ∈ (0, 1)`, `η > 0`, `q > 0`, `β > 0`, `A > 0`, `K ≥ 0`, `C ≥ 0`
   (including parameters satisfying `β * (1 - δ) ≤ 1 / 2`, `1 / 2 ≤ β * η`, `1 / 2 ≤ β * q`, e.g.
   `δ = 1 / 2, η = 1, q = 1, β = 1`), the three-term trade-off bound is strictly NOT `O(n^(-1/2))`.
2. Whenever `η < 1 - δ`, the system `β * (1 - δ) ≤ 1 / 2 ∧ 1 / 2 ≤ β * η` is inconsistent and
   the balanced choice `β⋆ = (2 * η)⁻¹` violates `β⋆ * (1 - δ) ≤ 1 / 2`.
3. The alternative "smaller $R_n$" formula `β_alt = max (2*η)⁻¹ (max (2*q)⁻¹ (2*(1-δ))⁻¹)` is
   never smaller than `β⋆`, satisfies `1 / 2 ≤ β_alt * (1 - δ)` (preventing the core term from
   converging to `0`), and violates `β_alt * (1 - δ) ≤ 1 / 2` whenever `η < 1 - δ` or `q < 1 - δ`.
-/
theorem refute_prop_opt_beta_q_algebraic :
    (∀ {δ η q β A K C : ℝ}, 0 < δ → δ < 1 → 0 < η → 0 < q → 0 < β → 0 < A → 0 ≤ K → 0 ≤ C →
      ¬ Asymptotics.IsBigO atTop (fun n : ℕ ↦
        A * (1 + (n : ℝ) ^ β) ^ (1 - δ) / √(n : ℝ) + K * (n : ℝ) ^ (-(β * η)) +
          C * (n : ℝ) ^ (-(β * q)))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ))) ∧
    ((∃ δ η q β : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ 0 < q ∧ 0 < β ∧
        β * (1 - δ) ≤ 1 / 2 ∧ 1 / 2 ≤ β * η ∧ 1 / 2 ≤ β * q) ∧
      ∀ {δ η q : ℝ}, 0 < δ → δ < 1 → 0 < η → 0 < q →
        let βStar : ℝ := (2 * η)⁻¹
        let βAlt : ℝ := max (2 * η)⁻¹ (max (2 * q)⁻¹ (2 * (1 - δ))⁻¹)
        (η < 1 - δ → (¬ βStar * (1 - δ) ≤ 1 / 2) ∧
          ¬ ∃ β : ℝ, 0 < β ∧ β * (1 - δ) ≤ 1 / 2 ∧ 1 / 2 ≤ β * η) ∧
        βStar ≤ βAlt ∧ (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ βStar ≤ (n : ℝ) ^ βAlt) ∧
        (∀ A : ℝ, 0 < A → ∀ n : ℕ, 1 ≤ n → A ≤ A * (1 + (n : ℝ) ^ βAlt) ^ (1 - δ) / √(n : ℝ)) ∧
        (η < 1 - δ ∨ q < 1 - δ → ¬ βAlt * (1 - δ) ≤ 1 / 2)) := by
  refine ⟨fun {δ η q β A K C} _ hδ1 _ _ hβ hA hK hC hO ↦ ?_,
    ⟨⟨1 / 2, 1, 1, 1, by norm_num⟩, fun {δ η q} hδ0 hδ1 hη hq ↦ ?_⟩⟩
  · obtain ⟨M, hM⟩ := hO.bound
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hp : 0 < β * (1 - δ) := mul_pos hβ h1δ
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β * (1 - δ))) atTop atTop :=
      (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
    let M' : ℝ := max M 0
    have hev := (htend.eventually (eventually_gt_atTop (M' / A))).and
      (hM.and (eventually_ge_atTop (1 : ℕ)))
    obtain ⟨n, hngt, hnbd, hn1⟩ := hev.exists
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlow1 : A * (n : ℝ) ^ (β * (1 - δ)) / √(n : ℝ) ≤
        A * (1 + (n : ℝ) ^ β) ^ (1 - δ) / √(n : ℝ) := by
      have hpow : (n : ℝ) ^ (β * (1 - δ)) ≤ (1 + (n : ℝ) ^ β) ^ (1 - δ) := by
        rw [Real.rpow_mul hn_pos.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) (by linarith) h1δ.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA.le) (Real.sqrt_nonneg _)
    have hrem_nn : 0 ≤ K * (n : ℝ) ^ (-(β * η)) + C * (n : ℝ) ^ (-(β * q)) :=
      add_nonneg (mul_nonneg hK (Real.rpow_nonneg hn_pos.le _))
        (mul_nonneg hC (Real.rpow_nonneg hn_pos.le _))
    have htot_nn : 0 ≤ A * (1 + (n : ℝ) ^ β) ^ (1 - δ) / √(n : ℝ) +
        K * (n : ℝ) ^ (-(β * η)) + C * (n : ℝ) ^ (-(β * q)) := by
      have : 0 ≤ A * (1 + (n : ℝ) ^ β) ^ (1 - δ) / √(n : ℝ) := by positivity
      linarith
    rw [Real.norm_of_nonneg htot_nn, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hnbd
    have hup : A * (n : ℝ) ^ (β * (1 - δ)) / √(n : ℝ) ≤ M' * (n : ℝ) ^ (-1 / 2 : ℝ) := by
      have hm : M ≤ M' := le_max_left M 0
      have h1 := hnbd.trans (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hn_pos.le _))
      linarith
    have hsqrt_eq : (√(n : ℝ))⁻¹ = (n : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
    rw [div_eq_mul_inv, hsqrt_eq] at hup
    have hle_M' : A * (n : ℝ) ^ (β * (1 - δ)) ≤ M' := by
      have hr : 0 < (n : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      exact le_of_mul_le_mul_right hup hr
    have hgt' : M' < A * (n : ℝ) ^ (β * (1 - δ)) := (div_lt_iff₀' hA).mp hngt
    linarith
  · intro βStar βAlt
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hStar_le : βStar ≤ βAlt := le_max_left _ _
    have hq_le : (2 * q)⁻¹ ≤ βAlt := (le_max_left _ _).trans (le_max_right _ _)
    have h1δ_le : (2 * (1 - δ))⁻¹ ≤ βAlt := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨fun hη_lt ↦ ⟨fun hle ↦ ?_, ?_⟩, hStar_le, fun n hn ↦ ?_, fun A hA n hn ↦ ?_,
      fun hor hle ↦ ?_⟩
    · have : 1 / 2 < βStar * (1 - δ) := by
        dsimp only [βStar]
        rw [inv_mul_eq_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * η)]
        linarith
      linarith
    · rintro ⟨β, _, h1, h2⟩
      have hprod : 1 / 2 * (1 - δ) ≤ β * (1 - δ) * η := by
        have hm := mul_le_mul_of_nonneg_right h2 h1δ.le
        linarith
      have hprod2 : β * (1 - δ) * η ≤ 1 / 2 * η := mul_le_mul_of_nonneg_right h1 hη.le
      nlinarith
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hStar_le
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h12 : 1 / 2 ≤ βAlt * (1 - δ) := by
        have hm := mul_le_mul_of_nonneg_right h1δ_le (by linarith : 0 ≤ 2 * (1 - δ))
        rw [inv_mul_cancel₀ (by linarith : 2 * (1 - δ) ≠ 0)] at hm
        linarith
      have hpow_ge : √(n : ℝ) ≤ (1 + (n : ℝ) ^ βAlt) ^ (1 - δ) := by
        rw [Real.sqrt_eq_rpow]
        have hn_pow : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (βAlt * (1 - δ)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 h12
        refine hn_pow.trans ?_
        rw [Real.rpow_mul hn_pos.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) (by linarith) h1δ.le
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      exact mul_le_mul_of_nonneg_left hpow_ge hA.le
    · rcases hor with hlt | hlt
      · have : 1 / 2 < βStar * (1 - δ) := by
          dsimp only [βStar]
          rw [inv_mul_eq_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * η)]
          linarith
        nlinarith [mul_le_mul_of_nonneg_right hStar_le h1δ.le]
      · have : 1 / 2 < (2 * q)⁻¹ * (1 - δ) := by
          rw [inv_mul_eq_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)]
          linarith
        nlinarith [mul_le_mul_of_nonneg_right hq_le h1δ.le]

/-- Distributional refutation of retracted `arXiv:2601.04490v1` Proposition 4.2
(`prop:opt-beta-q`; catalogued in `v2` Appendix A Item 2, `esson_born.tex:578-583`) on
`gaussSymParetoProb` / `gaussSymParetoRV`: at `δ = 1/4, η = 1/4` and the balanced parameters
`β⋆ = (2 * η)⁻¹ = 2`, `q⋆ = η = 1 / 4`, the core upper-bound term `(1 + n ^ 2) ^ (1 - 1 / 4) / √n`
diverges to `+∞` while `d_{K,h,q⋆}(L(Z_n), Φ)` fails to be `O(n^(-1/2))` for every locally bounded
regular exhaustion `h`. -/
theorem refute_prop_opt_beta_q :
    Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) ^ (2 : ℝ)) ^ (1 - (1 / 4 : ℝ)) / √(n : ℝ)) atTop atTop ∧
      ∀ {h : ℝ → ℝ} {c₁ c₂ t₀ : ℝ}, IsRegularExhaustion h c₁ c₂ t₀ →
        IsLocallyBoundedExhaustion h →
        ¬ Asymptotics.IsBigO atTop (fun n : ℕ ↦ weightedKolmogorovMeasureDist h (1 / 4)
          (gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n))
          (gaussianReal 0 1)) (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  refine ⟨?_, fun hh hlb ↦ (exists_counterexample_thm_global_nhalf hh hlb
    (by norm_num : (0 : ℝ) < 1 / 4)).2.2.2.2.2.2.2.2.2⟩
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop one_pos).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_) htend
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : (n : ℝ) ^ (1 : ℝ) * √(n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; congr 1; norm_num
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (1 + (n : ℝ) ^ (2 : ℝ)) ^ (1 - (1 / 4 : ℝ)) := by
    have hr : (n : ℝ) ^ (3 / 2 : ℝ) = ((n : ℝ) ^ (2 : ℝ)) ^ (1 - (1 / 4 : ℝ)) := by
      rw [← Real.rpow_mul hn_pos.le]; congr 1; norm_num
    rw [hr]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) (by linarith) (by norm_num)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos), hsq]
  exact hpow

end Papers.arxiv_2601_04490
