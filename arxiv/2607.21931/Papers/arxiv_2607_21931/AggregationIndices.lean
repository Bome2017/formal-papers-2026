module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madison Carlton, Ross McVinish, "Lorenz and
   convex ordering of parasite burden distributions with density-dependent deaths",
   arXiv:2607.21931, https://arxiv.org/abs/2607.21931. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Lorenz
public import Papers.arxiv_2607_21931.Model

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Aggregation Indices and Non-Monotonicity in Infection Rate and Mean Burden

This module formalizes Section 2.3 of Madison Carlton and Ross McVinish, "Lorenz and convex
ordering of parasite burden distributions with density-dependent deaths" (`arXiv:2607.21931`):

1. **Zero-burden probability monotonicity and Lorenz-order direction constraint**:
   * `Papers.arxiv_2607_21931.burdenRealMeasure_singleton_zero` and
     `Papers.arxiv_2607_21931.burdenRealMeasure_singleton_zero_eq_one_div`: exact evaluation of
     `(burdenRealMeasure φ σ).real {0}` as `burdenPMF φ σ 0` and `1 / normConst φ σ`.
   * `Papers.arxiv_2607_21931.strictAntiOn_burdenRealMeasure_singleton_zero` and
     `Papers.arxiv_2607_21931.strictAntiOn_burdenRealMeasure_singleton_zero_Ioi`: strict
     antitonicity of `(burdenRealMeasure φ σ).real {0}` in `φ`.
   * `Papers.arxiv_2607_21931.not_lorenzOrder_burdenRealMeasure_of_lt` and
     `Papers.arxiv_2607_21931.not_lorenzOrder_burdenMeanRealMeasure_of_lt`: failure of upward
     Lorenz ordering for `φ₁ < φ₂` and `μ₁ < μ₂`.
   * `Papers.arxiv_2607_21931.lorenzOrder_burdenRealMeasure_iff_burdenMeanRealMeasure` and
     `Papers.arxiv_2607_21931.lorenzOrder_chain_burdenRealMeasure_iff_burdenMeanRealMeasure`:
     equivalence between Lorenz ordering (and total comparability) of the rate-parametrised family
     `{burdenRealMeasure φ σ | φ > 0}` and the mean-parametrised family
     `{burdenMeanRealMeasure μ σ | μ > 0}` via `Papers.arxiv_2607_21931.bijOn_burdenMean`.
2. **Discrete series formulas and small-mean Pietra identity**:
   * `Papers.arxiv_2607_21931.pietraIndex_burdenRealMeasure`: discrete mean-absolute-deviation
     series formula for `pietraIndex (burdenRealMeasure φ σ)`.
   * `Papers.arxiv_2607_21931.pietraIndex_burdenRealMeasure_of_mean_le_one` and
     `Papers.arxiv_2607_21931.pietraIndex_burdenRealMeasure_of_mean_le_one_eq_one_div`: identity
     `pietraIndex (burdenRealMeasure φ σ) = burdenPMF φ σ 0 = 1 / normConst φ σ` whenever
     `burdenMean φ σ ≤ 1`.
   * `Papers.arxiv_2607_21931.burdenMean_cmpRate_le_one_of_mem_Ioc`,
     `Papers.arxiv_2607_21931.pietraIndex_cmpRealMeasure_of_mem_Ioc`,
     `Papers.arxiv_2607_21931.strictMonoOn_pietraIndex_cmpRealMeasure_of_mem_Ioc`, together with
     their specializations `burdenMean_cmpRate_quarter_le_one`,
     `pietraIndex_cmpRealMeasure_quarter`, and
     `strictMonoOn_pietraIndex_cmpRealMeasure_quarter`: for every fixed small infection rate
     `φ ∈ (0, 1 / 2]`, the Conway–Maxwell–Poisson mean burden stays at most `1` for all `ν > 0`
     and the Pietra index strictly increases with `ν`.
3. **Asymptotic collapse at integer means vs. uniform lower bounds at half-integer mean**:
   * `Papers.arxiv_2607_21931.tendsto_pietraIndex_cmpMeanRealMeasure_natCast` and
     `Papers.arxiv_2607_21931.tendsto_giniIndex_cmpMeanRealMeasure_natCast`: convergence of both
     indices of `cmpMeanRealMeasure k ν` to `0` as `ν → ∞` for every positive integer `k ≥ 1`.
   * `Papers.arxiv_2607_21931.one_sixth_le_pietraIndex_cmpMeanRealMeasure_three_halves` and
     `Papers.arxiv_2607_21931.one_div_twentyFour_le_giniIndex_cmpMeanRealMeasure_three_halves`:
     uniform lower bounds `1 / 6 ≤ pietraIndex (cmpMeanRealMeasure (3 / 2) ν)` and
     `1 / 24 ≤ giniIndex (cmpMeanRealMeasure (3 / 2) ν)` for all `ν > 0`.
4. **Non-monotonicity in `μ` and `φ` and Lorenz incomparability**:
   * `Papers.arxiv_2607_21931.exists_cmpMeanRealMeasure_indices_nonmonotone`: for sufficiently
     large `ν ≥ 1`, both `pietraIndex` and `giniIndex` of `cmpMeanRealMeasure μ ν` strictly
     increase from `μ = 1` to `μ = 3 / 2` and strictly decrease from `μ = 3 / 2` to `μ = 2`, while
     `cmpMeanRealMeasure 1 ν` and `cmpMeanRealMeasure (3 / 2) ν` are incomparable in the Lorenz
     order.
   * `Papers.arxiv_2607_21931.exists_cmpRealMeasure_indices_nonmonotone_in_rate`: corresponding
     strict increase-then-decrease non-monotonicity of both indices in the infection rate `φ` for
     `cmpRealMeasure φ ν`.

## Source correspondence

* Section 2.3 (zero-burden probability and Lorenz ordering direction):
  `burdenRealMeasure_singleton_zero`, `burdenRealMeasure_singleton_zero_eq_one_div`,
  `strictAntiOn_burdenRealMeasure_singleton_zero`,
  `strictAntiOn_burdenRealMeasure_singleton_zero_Ioi`,
  `not_lorenzOrder_burdenRealMeasure_of_lt`, `not_lorenzOrder_burdenMeanRealMeasure_of_lt`,
  `lorenzOrder_burdenRealMeasure_iff_burdenMeanRealMeasure`,
  `lorenzOrder_chain_burdenRealMeasure_iff_burdenMeanRealMeasure`.
* Section 2.3 (small-`φ` monotonicity of Pietra index in `ν` for Conway–Maxwell–Poisson):
  `pietraIndex_burdenRealMeasure`, `pietraIndex_burdenRealMeasure_of_mean_le_one`,
  `pietraIndex_burdenRealMeasure_of_mean_le_one_eq_one_div`,
  `burdenMean_cmpRate_le_one_of_mem_Ioc`, `pietraIndex_cmpRealMeasure_of_mem_Ioc`,
  `strictMonoOn_pietraIndex_cmpRealMeasure_of_mem_Ioc`,
  `burdenMean_cmpRate_quarter_le_one`, `pietraIndex_cmpRealMeasure_quarter`,
  `strictMonoOn_pietraIndex_cmpRealMeasure_quarter`.
* Section 2.3 (integer-mean collapse and non-integer lower bounds for Conway–Maxwell–Poisson):
  `tendsto_pietraIndex_cmpMeanRealMeasure_natCast`,
  `tendsto_giniIndex_cmpMeanRealMeasure_natCast`,
  `one_sixth_le_pietraIndex_cmpMeanRealMeasure_three_halves`,
  `one_div_twentyFour_le_giniIndex_cmpMeanRealMeasure_three_halves`.
* Section 2.3 (non-monotonicity of Gini and Pietra indices in `μ` and `φ` and Lorenz
  incomparability): `exists_cmpMeanRealMeasure_indices_nonmonotone`,
  `exists_cmpRealMeasure_indices_nonmonotone_in_rate`.

## Formalization Notes

See `README.md#formalization-notes` (Section 2.1 mean upper bound at `Arxiv_version.tex`,
line 119).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2607_21931

/-! ### 1. Zero-burden probability monotonicity and Lorenz-order direction constraint -/

section ZeroBurdenMonotonicity

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, the point mass at `0` under
`burdenRealMeasure φ σ` equals `burdenPMF φ σ 0`. -/
theorem burdenRealMeasure_singleton_zero {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) :
    (burdenRealMeasure φ σ).real ({0} : Set ℝ) = burdenPMF φ σ 0 := by
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' ({0} : Set ℝ) = ({0} : Set ℕ) := by
    ext m
    simp
  rw [measureReal_def, burdenRealMeasure_apply φ σ (measurableSet_singleton (0 : ℝ)), hpre,
    ← measureReal_def, burdenMeasure_real_singleton hφ hσ 0]

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, the point mass at `0` under
`burdenRealMeasure φ σ` equals `1 / normConst φ σ`. -/
theorem burdenRealMeasure_singleton_zero_eq_one_div {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) :
    (burdenRealMeasure φ σ).real ({0} : Set ℝ) = 1 / normConst φ σ := by
  rw [burdenRealMeasure_singleton_zero hφ hσ, burdenPMF_zero]

/-- For an admissible death-rate sequence `σ`, the zero-burden probability
`φ ↦ (burdenRealMeasure φ σ).real {0}` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_burdenRealMeasure_singleton_zero {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) :
    StrictAntiOn (fun φ ↦ (burdenRealMeasure φ σ).real ({0} : Set ℝ)) (Set.Ici 0) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hφ₁₂
  dsimp only
  rw [burdenRealMeasure_singleton_zero_eq_one_div hφ₁ hσ,
    burdenRealMeasure_singleton_zero_eq_one_div hφ₂ hσ]
  exact one_div_lt_one_div_of_lt (normConst_pos hφ₁ hσ)
    (strictMonoOn_normConst_Ici hσ hφ₁ hφ₂ hφ₁₂)

/-- For an admissible death-rate sequence `σ`, the zero-burden probability
`φ ↦ (burdenRealMeasure φ σ).real {0}` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_burdenRealMeasure_singleton_zero_Ioi {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) :
    StrictAntiOn (fun φ ↦ (burdenRealMeasure φ σ).real ({0} : Set ℝ)) (Set.Ioi 0) :=
  (strictAntiOn_burdenRealMeasure_singleton_zero hσ).mono Set.Ioi_subset_Ici_self

/-- For an admissible death-rate sequence `σ` and `0 < φ₁ < φ₂`, `burdenRealMeasure φ₁ σ` cannot
be smaller than `burdenRealMeasure φ₂ σ` in the Lorenz order. -/
theorem not_lorenzOrder_burdenRealMeasure_of_lt {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) {φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁) (hφ₁₂ : φ₁ < φ₂) :
    ¬ LorenzOrder (burdenRealMeasure φ₁ σ) (burdenRealMeasure φ₂ σ) := by
  intro h
  have hle := h.measureReal_singleton_zero_le
  have hlt := strictAntiOn_burdenRealMeasure_singleton_zero_Ioi hσ hφ₁ (hφ₁.trans hφ₁₂) hφ₁₂
  linarith

/-- For an admissible death-rate sequence `σ` and `0 < μ₁ < μ₂`, `burdenMeanRealMeasure μ₁ σ`
cannot be smaller than `burdenMeanRealMeasure μ₂ σ` in the Lorenz order. -/
theorem not_lorenzOrder_burdenMeanRealMeasure_of_lt {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) :
    ¬ LorenzOrder (burdenMeanRealMeasure μ₁ σ) (burdenMeanRealMeasure μ₂ σ) := by
  rw [burdenMeanRealMeasure_def, burdenMeanRealMeasure_def]
  exact not_lorenzOrder_burdenRealMeasure_of_lt hσ (invRate_pos hμ₁ hσ)
    (strictMonoOn_invRate hσ hμ₁ (hμ₁.trans hμ₁₂) hμ₁₂)

/-- For an admissible death-rate sequence `σ`, the rate-parametrised family
`{burdenRealMeasure φ σ | φ > 0}` is ordered in the Lorenz sense (necessarily decreasing in `φ`)
if and only if the mean-parametrised family `{burdenMeanRealMeasure μ σ | μ > 0}` is ordered in
the Lorenz sense (decreasing in `μ`). -/
theorem lorenzOrder_burdenRealMeasure_iff_burdenMeanRealMeasure {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) :
    (∀ ⦃φ₁ φ₂ : ℝ⦄, 0 < φ₁ → φ₁ < φ₂ →
      LorenzOrder (burdenRealMeasure φ₂ σ) (burdenRealMeasure φ₁ σ)) ↔
    (∀ ⦃μ₁ μ₂ : ℝ⦄, 0 < μ₁ → μ₁ < μ₂ →
      LorenzOrder (burdenMeanRealMeasure μ₂ σ) (burdenMeanRealMeasure μ₁ σ)) := by
  have hbij := bijOn_burdenMean hσ
  have hmono := strictMonoOn_burdenMean hσ
  constructor
  · intro h μ₁ μ₂ hμ₁ hμ₁₂
    obtain ⟨φ₁, hφ₁, rfl⟩ := hbij.surjOn hμ₁
    obtain ⟨φ₂, hφ₂, rfl⟩ := hbij.surjOn (hμ₁.trans hμ₁₂)
    have hφ₁₂ : φ₁ < φ₂ := by
      by_contra hle
      push Not at hle
      exact hμ₁₂.not_ge (hmono.monotoneOn hφ₂ hφ₁ hle)
    rw [burdenMeanRealMeasure_def, burdenMeanRealMeasure_def,
      invRate_burdenMean hφ₁ hσ, invRate_burdenMean hφ₂ hσ]
    exact h hφ₁ hφ₁₂
  · intro h φ₁ φ₂ hφ₁ hφ₁₂
    have hμ₁ : 0 < burdenMean φ₁ σ := hbij.mapsTo hφ₁
    have hμ₁₂ : burdenMean φ₁ σ < burdenMean φ₂ σ := hmono hφ₁ (hφ₁.trans hφ₁₂) hφ₁₂
    have hord := h hμ₁ hμ₁₂
    rwa [burdenMeanRealMeasure_def, burdenMeanRealMeasure_def,
      invRate_burdenMean hφ₁ hσ, invRate_burdenMean (hφ₁.trans hφ₁₂) hσ] at hord

/-- For an admissible death-rate sequence `σ`, the family `{burdenRealMeasure φ σ | φ > 0}` is a
chain in the Lorenz order if and only if `{burdenMeanRealMeasure μ σ | μ > 0}` is a chain in the
Lorenz order. -/
theorem lorenzOrder_chain_burdenRealMeasure_iff_burdenMeanRealMeasure {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) :
    (∀ ⦃φ₁ φ₂ : ℝ⦄, 0 < φ₁ → 0 < φ₂ →
      LorenzOrder (burdenRealMeasure φ₁ σ) (burdenRealMeasure φ₂ σ) ∨
      LorenzOrder (burdenRealMeasure φ₂ σ) (burdenRealMeasure φ₁ σ)) ↔
    (∀ ⦃μ₁ μ₂ : ℝ⦄, 0 < μ₁ → 0 < μ₂ →
      LorenzOrder (burdenMeanRealMeasure μ₁ σ) (burdenMeanRealMeasure μ₂ σ) ∨
      LorenzOrder (burdenMeanRealMeasure μ₂ σ) (burdenMeanRealMeasure μ₁ σ)) := by
  have hanti_phi :
      (∀ ⦃φ₁ φ₂ : ℝ⦄, 0 < φ₁ → 0 < φ₂ →
        LorenzOrder (burdenRealMeasure φ₁ σ) (burdenRealMeasure φ₂ σ) ∨
        LorenzOrder (burdenRealMeasure φ₂ σ) (burdenRealMeasure φ₁ σ)) ↔
      (∀ ⦃φ₁ φ₂ : ℝ⦄, 0 < φ₁ → φ₁ < φ₂ →
        LorenzOrder (burdenRealMeasure φ₂ σ) (burdenRealMeasure φ₁ σ)) := by
    refine ⟨fun h φ₁ φ₂ hφ₁ hφ₁₂ ↦ ?_, fun h φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
    · rcases h hφ₁ (hφ₁.trans hφ₁₂) with hbad | hok
      · exact absurd hbad (not_lorenzOrder_burdenRealMeasure_of_lt hσ hφ₁ hφ₁₂)
      · exact hok
    · rcases lt_trichotomy φ₁ φ₂ with hlt | rfl | hgt
      · exact Or.inr (h hφ₁ hlt)
      · have : IsProbabilityMeasure (burdenRealMeasure φ₁ σ) :=
          isProbabilityMeasure_burdenRealMeasure hφ₁.le hσ
        exact Or.inl (LorenzOrder.refl (hasFiniteFirstMoment_burdenRealMeasure hφ₁.le hσ)
          (ae_nonneg_burdenRealMeasure φ₁ σ)
          ((integral_id_burdenRealMeasure hφ₁.le hσ).symm ▸ burdenMean_pos hφ₁ hσ))
      · exact Or.inl (h hφ₂ hgt)
  have hanti_mu :
      (∀ ⦃μ₁ μ₂ : ℝ⦄, 0 < μ₁ → 0 < μ₂ →
        LorenzOrder (burdenMeanRealMeasure μ₁ σ) (burdenMeanRealMeasure μ₂ σ) ∨
        LorenzOrder (burdenMeanRealMeasure μ₂ σ) (burdenMeanRealMeasure μ₁ σ)) ↔
      (∀ ⦃μ₁ μ₂ : ℝ⦄, 0 < μ₁ → μ₁ < μ₂ →
        LorenzOrder (burdenMeanRealMeasure μ₂ σ) (burdenMeanRealMeasure μ₁ σ)) := by
    refine ⟨fun h μ₁ μ₂ hμ₁ hμ₁₂ ↦ ?_, fun h μ₁ μ₂ hμ₁ hμ₂ ↦ ?_⟩
    · rcases h hμ₁ (hμ₁.trans hμ₁₂) with hbad | hok
      · exact absurd hbad (not_lorenzOrder_burdenMeanRealMeasure_of_lt hσ hμ₁ hμ₁₂)
      · exact hok
    · rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
      · exact Or.inr (h hμ₁ hlt)
      · have : IsProbabilityMeasure (burdenMeanRealMeasure μ₁ σ) :=
          isProbabilityMeasure_burdenMeanRealMeasure hμ₁ hσ
        exact Or.inl (LorenzOrder.refl (hasFiniteFirstMoment_burdenMeanRealMeasure hμ₁ hσ)
          (ae_nonneg_burdenMeanRealMeasure μ₁ σ)
          ((integral_id_burdenMeanRealMeasure hμ₁ hσ).symm ▸ hμ₁))
      · exact Or.inl (h hμ₂ hgt)
  exact hanti_phi.trans ((lorenzOrder_burdenRealMeasure_iff_burdenMeanRealMeasure hσ).trans
    hanti_mu.symm)

end ZeroBurdenMonotonicity

/-! ### 2. Discrete series formulas and small-mean Pietra identity -/

section DiscreteSeriesAndSmallMean

private lemma natCast_le_three_halves_pow : ∀ n : ℕ, (n : ℝ) ≤ (3 / 2 : ℝ) ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | n + 3 => by
    have ih := natCast_le_three_halves_pow (n + 2)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast at ih ⊢
    have hlin : (n : ℝ) + 3 ≤ (3 / 2 : ℝ) * ((n : ℝ) + 2) := by linarith
    calc (n : ℝ) + 3
        ≤ (3 / 2 : ℝ) * ((n : ℝ) + 2) := hlin
      _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (n + 2) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (3 / 2 : ℝ) ^ (n + 3) := by rw [← pow_succ']

private lemma sum_range_natCast_add_one_mul_pow (r : ℝ) (n : ℕ) :
    (1 - r) ^ 2 * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * r ^ k =
      1 - ((n + 1 : ℕ) : ℝ) * r ^ n + (n : ℝ) * r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma hasSum_natCast_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k) (1 / (1 - r) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have h1r : (1 - r) ^ 2 ≠ 0 := by
    have : 1 - r ≠ 0 := by linarith
    exact pow_ne_zero 2 this
  have hsum_eq : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * r ^ k) =
      fun n : ℕ ↦ (1 - ((n + 1 : ℕ) : ℝ) * r ^ n + (n : ℝ) * r ^ (n + 1)) / (1 - r) ^ 2 := by
    ext n
    rw [eq_div_iff h1r, mul_comm]
    exact sum_range_natCast_add_one_mul_pow r n
  rw [hsum_eq]
  have hq0 : 0 ≤ (3 / 2 : ℝ) * r := by positivity
  have hq1 : (3 / 2 : ℝ) * r < 1 := by linarith
  have hq_tend : Tendsto (fun n : ℕ ↦ ((3 / 2 : ℝ) * r) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hterm : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_tend
      (fun n ↦ by positivity) (fun n ↦ ?_)
    calc (n : ℝ) * r ^ n
        ≤ (3 / 2 : ℝ) ^ n * r ^ n :=
          mul_le_mul_of_nonneg_right (natCast_le_three_halves_pow n) (pow_nonneg hr0 n)
      _ = ((3 / 2 : ℝ) * r) ^ n := (mul_pow (3 / 2 : ℝ) r n).symm
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) atTop (𝓝 0) := by
    have hsplit : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) =
        fun n : ℕ ↦ (n : ℝ) * r ^ n + r ^ n := by
      ext n; push_cast; ring
    rw [hsplit]
    simpa using hterm.add (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (by linarith))
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ (n + 1)) atTop (𝓝 0) := by
    have hsplit : (fun n : ℕ ↦ (n : ℝ) * r ^ (n + 1)) =
        fun n : ℕ ↦ ((n : ℝ) * r ^ n) * r := by
      ext n; ring
    rw [hsplit]
    simpa using hterm.mul_const r
  have hnum : Tendsto (fun n : ℕ ↦ 1 - ((n + 1 : ℕ) : ℝ) * r ^ n + (n : ℝ) * r ^ (n + 1))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub h1).add h2
  exact hnum.div_const ((1 - r) ^ 2)

private lemma tsum_natCast_add_one_mul_pow_succ_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) ≤ 4 * r := by
  have hs := (hasSum_natCast_add_one_mul_pow hr0 hr1).mul_left r
  have hcongr : (fun k : ℕ ↦ r * (((k + 1 : ℕ) : ℝ) * r ^ k)) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by
    ext k; ring
  rw [hcongr] at hs
  rw [hs.tsum_eq]
  have hden : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
  calc r * (1 / (1 - r) ^ 2)
      = r / (1 - r) ^ 2 := by ring
    _ ≤ r / (1 / 4 : ℝ) := div_le_div_of_nonneg_left hr0 (by norm_num) hden
    _ = 4 * r := by ring

private lemma tsum_natCast_add_one_mul_pow_succ_le_quarter {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1 / 4) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) ≤ 2 * r := by
  have hs := (hasSum_natCast_add_one_mul_pow hr0 (hr1.trans (by norm_num))).mul_left r
  have hcongr : (fun k : ℕ ↦ r * (((k + 1 : ℕ) : ℝ) * r ^ k)) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by
    ext k; ring
  rw [hcongr] at hs
  rw [hs.tsum_eq]
  have hden : (9 / 16 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
  calc r * (1 / (1 - r) ^ 2)
      = r / (1 - r) ^ 2 := by ring
    _ ≤ r / (9 / 16 : ℝ) := div_le_div_of_nonneg_left hr0 (by norm_num) hden
    _ = (16 / 9 : ℝ) * r := by ring
    _ ≤ 2 * r := by linarith

/-- Discrete series representation of the Pietra index of `burdenRealMeasure φ σ` for `φ > 0`
and admissible `σ`. -/
theorem pietraIndex_burdenRealMeasure {φ : ℝ} (hφ : 0 < φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) :
    pietraIndex (burdenRealMeasure φ σ) =
      (∑' m : ℕ, |(m : ℝ) - burdenMean φ σ| * burdenPMF φ σ m) /
        (2 * burdenMean φ σ) := by
  have hfm : HasFiniteFirstMoment (burdenRealMeasure φ σ) :=
    hasFiniteFirstMoment_burdenRealMeasure hφ.le hσ
  have hmean : ∫ y, y ∂(burdenRealMeasure φ σ) = burdenMean φ σ :=
    integral_id_burdenRealMeasure hφ.le hσ
  have hmean_pos : 0 < ∫ y, y ∂(burdenRealMeasure φ σ) := hmean.symm ▸ burdenMean_pos hφ hσ
  have hmeas : Measurable (fun x : ℝ ↦ |x - burdenMean φ σ|) :=
    continuous_abs.measurable.comp (measurable_id.sub measurable_const)
  rw [pietraIndex_eq_integral_abs_sub hfm hmean_pos, hmean,
    integral_burdenRealMeasure hφ.le hσ hmeas]
  refine congrArg (· / (2 * burdenMean φ σ)) (tsum_congr fun m ↦ mul_comm _ _)

private lemma summable_abs_sub_mul_burdenPMF {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) (c : ℝ) :
    Summable (fun m : ℕ ↦ |(m : ℝ) - c| * burdenPMF φ σ m) := by
  have hdom : Summable (fun m : ℕ ↦ (m : ℝ) * burdenPMF φ σ m + |c| * burdenPMF φ σ m) :=
    (summable_natCast_mul_burdenPMF hφ hσ).add ((summable_burdenPMF hφ hσ).mul_left |c|)
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (abs_nonneg _) (burdenPMF_nonneg hφ hσ m)) (fun m ↦ ?_) hdom
  calc |(m : ℝ) - c| * burdenPMF φ σ m
      ≤ (|(m : ℝ)| + |c|) * burdenPMF φ σ m :=
        mul_le_mul_of_nonneg_right (abs_sub (m : ℝ) c) (burdenPMF_nonneg hφ hσ m)
    _ = (m : ℝ) * burdenPMF φ σ m + |c| * burdenPMF φ σ m := by
        rw [Nat.abs_cast, add_mul]

/-- Small-mean Pietra identity: whenever `φ > 0`, `σ` is admissible, and `burdenMean φ σ ≤ 1`,
the Pietra index of `burdenRealMeasure φ σ` equals `burdenPMF φ σ 0`. -/
theorem pietraIndex_burdenRealMeasure_of_mean_le_one {φ : ℝ} (hφ : 0 < φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) (hμ : burdenMean φ σ ≤ 1) :
    pietraIndex (burdenRealMeasure φ σ) = burdenPMF φ σ 0 := by
  set μ : ℝ := burdenMean φ σ
  have hμ_pos : 0 < μ := burdenMean_pos hφ hσ
  have hsub_summ : Summable (fun m : ℕ ↦ ((m : ℝ) - μ) * burdenPMF φ σ m) := by
    have h1 := summable_natCast_mul_burdenPMF hφ.le hσ
    have h2 := (summable_burdenPMF hφ.le hσ).mul_left μ
    simpa only [sub_mul, mul_comm μ] using h1.sub h2
  have hzero_sum : ∑' m : ℕ, ((m : ℝ) - μ) * burdenPMF φ σ m = 0 := by
    have h1 := summable_natCast_mul_burdenPMF hφ.le hσ
    have h2 := (summable_burdenPMF hφ.le hσ).mul_left μ
    have hcongr : (fun m : ℕ ↦ ((m : ℝ) - μ) * burdenPMF φ σ m) =
        fun m : ℕ ↦ (m : ℝ) * burdenPMF φ σ m - μ * burdenPMF φ σ m := by
      ext m; ring
    rw [hcongr, h1.tsum_sub h2, ← burdenMean_def, tsum_mul_left, tsum_burdenPMF hφ.le hσ,
      mul_one, sub_self]
  have htail_eq : ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) - μ) * burdenPMF φ σ (k + 1) =
      μ * burdenPMF φ σ 0 := by
    have hsplit := hsub_summ.tsum_eq_zero_add
    rw [hzero_sum] at hsplit
    simp only [Nat.cast_zero, zero_sub, neg_mul] at hsplit
    linarith
  have habs_summ : Summable (fun m : ℕ ↦ |(m : ℝ) - μ| * burdenPMF φ σ m) :=
    summable_abs_sub_mul_burdenPMF hφ.le hσ μ
  have habs_eq : ∑' m : ℕ, |(m : ℝ) - μ| * burdenPMF φ σ m = 2 * μ * burdenPMF φ σ 0 := by
    rw [habs_summ.tsum_eq_zero_add]
    have h0 : |((0 : ℕ) : ℝ) - μ| * burdenPMF φ σ 0 = μ * burdenPMF φ σ 0 := by
      rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hμ_pos]
    have htail_congr :
        (∑' k : ℕ, |((k + 1 : ℕ) : ℝ) - μ| * burdenPMF φ σ (k + 1)) =
          ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) - μ) * burdenPMF φ σ (k + 1) := by
      refine tsum_congr fun k ↦ ?_
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
      rw [abs_of_nonneg (by linarith)]
    rw [h0, htail_congr, htail_eq]
    ring
  rw [pietraIndex_burdenRealMeasure hφ hσ, habs_eq]
  change (2 * μ * burdenPMF φ σ 0) / (2 * μ) = burdenPMF φ σ 0
  have h2μ : 2 * μ ≠ 0 := by linarith
  field_simp [h2μ]

/-- Small-mean Pietra identity expressed via `normConst`: whenever `φ > 0`, `σ` is admissible,
and `burdenMean φ σ ≤ 1`, `pietraIndex (burdenRealMeasure φ σ) = 1 / normConst φ σ`. -/
theorem pietraIndex_burdenRealMeasure_of_mean_le_one_eq_one_div {φ : ℝ} (hφ : 0 < φ)
    {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) (hμ : burdenMean φ σ ≤ 1) :
    pietraIndex (burdenRealMeasure φ σ) = 1 / normConst φ σ := by
  rw [pietraIndex_burdenRealMeasure_of_mean_le_one hφ hσ hμ, burdenPMF_zero]

/-- For every infection rate `φ ∈ (0, 1 / 2]` and dispersion parameter `ν > 0`, the
Conway–Maxwell–Poisson distribution satisfies `burdenMean φ (cmpRate ν) ≤ 1`. -/
theorem burdenMean_cmpRate_le_one_of_mem_Ioc {φ : ℝ} (hφ : φ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {ν : ℝ} (hν : 0 < ν) :
    burdenMean φ (cmpRate ν) ≤ 1 := by
  have hφ_pos : 0 < φ := hφ.1
  have hφ_le : φ ≤ 1 / 2 := hφ.2
  have hσ := isAdmissibleDeathRate_cmpRate hν
  have hZ : 0 < normConst φ (cmpRate ν) := normConst_pos hφ_pos.le hσ
  rw [burdenMean_eq_tsum_div, div_le_iff₀ hZ, one_mul, normConst_def]
  have hw := summable_burdenWeight hφ_pos.le hσ
  have hmw := summable_natCast_mul_burdenWeight hφ_pos.le hσ
  let g : ℕ → ℝ := fun m ↦
    (m : ℝ) * burdenWeight φ (cmpRate ν) m - burdenWeight φ (cmpRate ν) m
  have hg_summ : Summable g := hmw.sub hw
  have hsplit := hg_summ.sum_add_tsum_nat_add 2
  have hsum2 : ∑ i ∈ Finset.range 2, g i = -1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [g, Nat.cast_zero, zero_mul, zero_sub, burdenWeight_zero, Nat.cast_one, one_mul,
      sub_self, add_zero]
  have htail_le : ∑' k : ℕ, g (k + 2) ≤ 1 := by
    have hhs := (hasSum_natCast_add_one_mul_pow hφ_pos.le hφ_le).mul_left (φ ^ 2)
    have hcongr : (fun k : ℕ ↦ φ ^ 2 * (((k + 1 : ℕ) : ℝ) * φ ^ k)) =
        fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * φ ^ (k + 2) := by
      ext k; ring
    rw [hcongr] at hhs
    have htsum_eq : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * φ ^ (k + 2) = (φ / (1 - φ)) ^ 2 := by
      rw [hhs.tsum_eq, div_pow]
      ring
    have hratio_le1 : φ / (1 - φ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hsq_le1 : (φ / (1 - φ)) ^ 2 ≤ 1 := by
      nlinarith [div_nonneg hφ_pos.le (by linarith : 0 ≤ 1 - φ)]
    have hle_series : ∑' k : ℕ, g (k + 2) ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * φ ^ (k + 2) := by
      refine ((summable_nat_add_iff 2).mpr hg_summ).tsum_le_tsum (fun k ↦ ?_) hhs.summable
      have hg_eq : g (k + 2) =
          ((k + 1 : ℕ) : ℝ) * (φ ^ (k + 2) / (((k + 2).factorial : ℝ) ^ ν)) := by
        dsimp only [g]
        rw [burdenWeight_cmpRate]
        push_cast
        ring
      rw [hg_eq]
      have hfac1 : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos (k + 2))
      have hpow1 : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) ^ ν :=
        Real.one_le_rpow hfac1 hν.le
      exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hpow1) (Nat.cast_nonneg _)
    linarith [hle_series, htsum_eq, hsq_le1]
  have hg_le : ∑' m : ℕ, g m ≤ 0 := by linarith
  have hg_sub : ∑' m : ℕ, g m =
      (∑' m : ℕ, (m : ℝ) * burdenWeight φ (cmpRate ν) m) -
        ∑' m : ℕ, burdenWeight φ (cmpRate ν) m :=
    hmw.tsum_sub hw
  linarith

/-- For every `φ ∈ (0, 1 / 2]` and `ν > 0`, the Pietra index of `cmpRealMeasure φ ν` equals
`1 / normConst φ (cmpRate ν)`. -/
theorem pietraIndex_cmpRealMeasure_of_mem_Ioc {φ : ℝ} (hφ : φ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {ν : ℝ} (hν : 0 < ν) :
    pietraIndex (cmpRealMeasure φ ν) = 1 / normConst φ (cmpRate ν) := by
  rw [cmpRealMeasure_def]
  exact pietraIndex_burdenRealMeasure_of_mean_le_one_eq_one_div hφ.1
    (isAdmissibleDeathRate_cmpRate hν) (burdenMean_cmpRate_le_one_of_mem_Ioc hφ hν)

/-- For every fixed small infection rate `φ ∈ (0, 1 / 2]`, the Pietra index of the
Conway–Maxwell–Poisson distribution is strictly increasing in the dispersion parameter `ν` on
`(0, ∞)`. -/
theorem strictMonoOn_pietraIndex_cmpRealMeasure_of_mem_Ioc {φ : ℝ}
    (hφ : φ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    StrictMonoOn (fun ν ↦ pietraIndex (cmpRealMeasure φ ν)) (Set.Ioi 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hν₁₂
  dsimp only
  have hφ_pos : 0 < φ := hφ.1
  rw [pietraIndex_cmpRealMeasure_of_mem_Ioc hφ hν₁,
    pietraIndex_cmpRealMeasure_of_mem_Ioc hφ hν₂]
  have hZ₂_pos : 0 < normConst φ (cmpRate ν₂) :=
    normConst_pos hφ_pos.le (isAdmissibleDeathRate_cmpRate hν₂)
  refine one_div_lt_one_div_of_lt hZ₂_pos ?_
  rw [normConst_def, normConst_def]
  refine hasSum_lt (i := 2) (fun m ↦ ?_) ?_
    (summable_burdenWeight hφ_pos.le (isAdmissibleDeathRate_cmpRate hν₂)).hasSum
    (summable_burdenWeight hφ_pos.le (isAdmissibleDeathRate_cmpRate hν₁)).hasSum
  · rw [burdenWeight_cmpRate, burdenWeight_cmpRate]
    have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos m)
    have hpow_le : (m.factorial : ℝ) ^ ν₁ ≤ (m.factorial : ℝ) ^ ν₂ :=
      Real.rpow_le_rpow_of_exponent_le hfac1 hν₁₂.le
    have hpow_pos : 0 < (m.factorial : ℝ) ^ ν₁ :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) ν₁
    exact div_le_div_of_nonneg_left (by positivity) hpow_pos hpow_le
  · rw [burdenWeight_cmpRate, burdenWeight_cmpRate]
    have hfac1 : (1 : ℝ) < ((2 : ℕ).factorial : ℝ) := by norm_num
    have hpow_lt : ((2 : ℕ).factorial : ℝ) ^ ν₁ < ((2 : ℕ).factorial : ℝ) ^ ν₂ :=
      Real.rpow_lt_rpow_of_exponent_lt hfac1 hν₁₂
    have hpow_pos : 0 < ((2 : ℕ).factorial : ℝ) ^ ν₁ := by positivity
    exact div_lt_div_of_pos_left (by positivity) hpow_pos hpow_lt

/-- For `ν ≥ 1`, the Conway–Maxwell–Poisson distribution with infection rate `φ = 1 / 4` has
mean burden at most `1`. -/
theorem burdenMean_cmpRate_quarter_le_one {ν : ℝ} (hν : 1 ≤ ν) :
    burdenMean (1 / 4) (cmpRate ν) ≤ 1 :=
  burdenMean_cmpRate_le_one_of_mem_Ioc ⟨by norm_num, by norm_num⟩ (lt_of_lt_of_le zero_lt_one hν)

/-- For `ν ≥ 1`, the Pietra index of `cmpRealMeasure (1 / 4) ν` equals
`1 / normConst (1 / 4) (cmpRate ν)`. -/
theorem pietraIndex_cmpRealMeasure_quarter {ν : ℝ} (hν : 1 ≤ ν) :
    pietraIndex (cmpRealMeasure (1 / 4) ν) = 1 / normConst (1 / 4) (cmpRate ν) :=
  pietraIndex_cmpRealMeasure_of_mem_Ioc ⟨by norm_num, by norm_num⟩ (lt_of_lt_of_le zero_lt_one hν)

/-- For fixed small infection rate `φ = 1 / 4`, the Pietra index of the Conway–Maxwell–Poisson
distribution is strictly increasing in the dispersion parameter `ν` on `[1, ∞)`. -/
theorem strictMonoOn_pietraIndex_cmpRealMeasure_quarter :
    StrictMonoOn (fun ν ↦ pietraIndex (cmpRealMeasure (1 / 4) ν)) (Set.Ici 1) :=
  (strictMonoOn_pietraIndex_cmpRealMeasure_of_mem_Ioc ⟨by norm_num, by norm_num⟩).mono
    fun _ hν ↦ lt_of_lt_of_le zero_lt_one hν

end DiscreteSeriesAndSmallMean

/-! ### 3. Large-`ν` collapse at integer means vs. uniform lower bounds at `μ = 3 / 2` -/

section LargeDispersionAndHalfIntegerBounds

private lemma factorial_le_factorial_mul_pow :
    ∀ {m k : ℕ}, m ≤ k → k.factorial ≤ m.factorial * k ^ (k - m)
  | m, 0, hmk => by
    have hm : m = 0 := Nat.le_zero.mp hmk
    subst hm
    simp
  | m, k + 1, hmk => by
    rcases hmk.eq_or_lt with rfl | hlt
    · simp
    · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hsub : k + 1 - m = (k - m) + 1 := by omega
      rw [Nat.factorial_succ, hsub, pow_succ]
      calc (k + 1) * k.factorial
          ≤ (k + 1) * (m.factorial * k ^ (k - m)) :=
            Nat.mul_le_mul_left (k + 1) (factorial_le_factorial_mul_pow hle)
        _ ≤ (k + 1) * (m.factorial * (k + 1) ^ (k - m)) :=
            Nat.mul_le_mul_left (k + 1)
              (Nat.mul_le_mul_left m.factorial (Nat.pow_le_pow_left (Nat.le_succ k) (k - m)))
        _ = m.factorial * ((k + 1) ^ (k - m) * (k + 1)) := by ring

private lemma factorial_mul_pow_le_factorial_add (k : ℕ) :
    ∀ j : ℕ, k.factorial * (k + 1) ^ (j + 1) ≤ (k + 1 + j).factorial
  | 0 => by
    rw [zero_add, pow_one, Nat.add_zero, Nat.factorial_succ, mul_comm]
  | j + 1 => by
    have ih := factorial_mul_pow_le_factorial_add k j
    calc k.factorial * (k + 1) ^ (j + 1 + 1)
        = (k.factorial * (k + 1) ^ (j + 1)) * (k + 1) := by ring
      _ ≤ (k + 1 + j).factorial * (k + 1 + (j + 1)) :=
          Nat.mul_le_mul ih (by omega)
      _ = (k + 1 + (j + 1)).factorial := by
          rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega, Nat.factorial_succ, mul_comm]

private lemma rpow_natCast_mul_comm (x : ℝ) (hx : 0 ≤ x) (d : ℕ) (ν : ℝ) :
    (x ^ d) ^ ν = (x ^ ν) ^ d := by
  rw [← Real.rpow_natCast x d, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx,
    Real.rpow_natCast]

private lemma burdenWeight_cmpRate_div_le_left {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 ≤ ν)
    {m k : ℕ} (hmk : m ≤ k) :
    burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k ≤
      ((k : ℝ) ^ ν / φ) ^ (k - m) := by
  set d : ℕ := k - m
  have hk : k = m + d := (Nat.add_sub_of_le hmk).symm
  rw [burdenWeight_cmpRate, burdenWeight_cmpRate]
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdiv_eq : (φ ^ m / ((m.factorial : ℝ) ^ ν)) / (φ ^ k / ((k.factorial : ℝ) ^ ν)) =
      ((k.factorial : ℝ) / (m.factorial : ℝ)) ^ ν / φ ^ d := by
    rw [Real.div_rpow hk_pos.le hm_pos.le, hk, pow_add]
    have h1 : (m.factorial : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hm_pos ν).ne'
    have h2 : (k.factorial : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hk_pos ν).ne'
    field_simp [h1, h2, hφ.ne']
  rw [hdiv_eq, div_pow, ← rpow_natCast_mul_comm (k : ℝ) (Nat.cast_nonneg k) d ν]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hφ.le d)
  refine Real.rpow_le_rpow (div_nonneg hk_pos.le hm_pos.le) ?_ hν
  rw [div_le_iff₀ hm_pos, mul_comm]
  exact_mod_cast factorial_le_factorial_mul_pow hmk

private lemma burdenWeight_cmpRate_pred_div_eq {φ ν : ℝ} (hφ : 0 < φ) {k : ℕ} (hk : 1 ≤ k) :
    burdenWeight φ (cmpRate ν) (k - 1) / burdenWeight φ (cmpRate ν) k = (k : ℝ) ^ ν / φ := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [burdenWeight_cmpRate, burdenWeight_cmpRate]
  have hm_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow_k : φ ^ k = φ ^ (k - 1) * φ := by
    conv_lhs => rw [hk_eq, pow_succ]
  have hfac_eq : (k.factorial : ℝ) ^ ν = (k : ℝ) ^ ν * ((k - 1).factorial : ℝ) ^ ν := by
    conv_lhs => rw [hk_eq, Nat.factorial_succ, Nat.cast_mul, ← hk_eq]
    exact Real.mul_rpow hk_pos.le hm_pos.le
  rw [hpow_k, hfac_eq]
  have h1 : ((k - 1).factorial : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hm_pos ν).ne'
  have h2 : (k : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hk_pos ν).ne'
  field_simp [h1, h2, hφ.ne']

private lemma burdenWeight_cmpRate_div_le_right {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 ≤ ν)
    (k j : ℕ) :
    burdenWeight φ (cmpRate ν) (k + 1 + j) / burdenWeight φ (cmpRate ν) k ≤
      (φ / ((k + 1 : ℕ) : ℝ) ^ ν) ^ (j + 1) := by
  rw [burdenWeight_cmpRate, burdenWeight_cmpRate]
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hkj_pos : (0 : ℝ) < ((k + 1 + j).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1 + j))
  have hdiv_eq : (φ ^ (k + 1 + j) / (((k + 1 + j).factorial : ℝ) ^ ν)) /
      (φ ^ k / ((k.factorial : ℝ) ^ ν)) =
      ((k.factorial : ℝ) / ((k + 1 + j).factorial : ℝ)) ^ ν * φ ^ (j + 1) := by
    rw [Real.div_rpow hk_pos.le hkj_pos.le,
      show k + 1 + j = k + (j + 1) by omega, pow_add]
    have h1 : (k.factorial : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hk_pos ν).ne'
    have h2 : ((k + 1 + j).factorial : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hkj_pos ν).ne'
    field_simp [h1, h2, hφ.ne']
  rw [hdiv_eq, mul_comm _ (φ ^ (j + 1)), div_pow, ← mul_one_div (φ ^ (j + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hφ.le (j + 1))
  have h1div : ((k.factorial : ℝ) / ((k + 1 + j).factorial : ℝ)) ^ ν ≤
      1 / (((k + 1 : ℕ) : ℝ) ^ ν) ^ (j + 1) := by
    rw [← rpow_natCast_mul_comm ((k + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) (j + 1) ν,
      one_div, ← Real.inv_rpow (pow_nonneg (Nat.cast_nonneg _) (j + 1))]
    refine Real.rpow_le_rpow (div_nonneg hk_pos.le hkj_pos.le) ?_ hν
    rw [← one_div, div_le_div_iff₀ hkj_pos (by positivity), one_mul]
    exact_mod_cast factorial_mul_pow_le_factorial_add k j
  exact h1div

private lemma burdenWeight_cmpRate_succ_div_eq {φ ν : ℝ} (hφ : 0 < φ) (k : ℕ) :
    burdenWeight φ (cmpRate ν) (k + 1) / burdenWeight φ (cmpRate ν) k =
      φ / ((k + 1 : ℕ) : ℝ) ^ ν := by
  rw [burdenWeight_cmpRate, burdenWeight_cmpRate, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg (k + 1)) (Nat.cast_nonneg k.factorial)]
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have h1 : (k.factorial : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hk_pos ν).ne'
  have h2 : ((k + 1 : ℕ) : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hk1_pos ν).ne'
  field_simp [h1, h2, hφ.ne']

private lemma burdenWeight_cmpRate_balance_natCast {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 < ν)
    (k : ℕ) (hmean : burdenMean φ (cmpRate ν) = (k : ℝ)) :
    ∑ m ∈ Finset.range k,
        ((k - m : ℕ) : ℝ) * (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k) =
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
        (burdenWeight φ (cmpRate ν) (k + 1 + j) / burdenWeight φ (cmpRate ν) k) := by
  have hσ := isAdmissibleDeathRate_cmpRate hν
  have hw := summable_burdenWeight hφ.le hσ
  have hmw := summable_natCast_mul_burdenWeight hφ.le hσ
  have hZ : 0 < normConst φ (cmpRate ν) := normConst_pos hφ.le hσ
  have hsum_mw : ∑' m : ℕ, (m : ℝ) * burdenWeight φ (cmpRate ν) m =
      (k : ℝ) * normConst φ (cmpRate ν) := by
    rw [burdenMean_eq_tsum_div, div_eq_iff hZ.ne'] at hmean
    exact hmean
  have hdiff_summ : Summable (fun m : ℕ ↦
      ((m : ℝ) - (k : ℝ)) * burdenWeight φ (cmpRate ν) m) := by
    simpa only [sub_mul, mul_comm (k : ℝ)] using hmw.sub (hw.mul_left (k : ℝ))
  have hdiff_zero : ∑' m : ℕ, ((m : ℝ) - (k : ℝ)) * burdenWeight φ (cmpRate ν) m = 0 := by
    have hcongr : (fun m : ℕ ↦ ((m : ℝ) - (k : ℝ)) * burdenWeight φ (cmpRate ν) m) =
        fun m : ℕ ↦ (m : ℝ) * burdenWeight φ (cmpRate ν) m -
          (k : ℝ) * burdenWeight φ (cmpRate ν) m := by
      ext m; ring
    rw [hcongr, hmw.tsum_sub (hw.mul_left (k : ℝ)), hsum_mw, tsum_mul_left, ← normConst_def,
      sub_self]
  have hsplit := hdiff_summ.sum_add_tsum_nat_add (k + 1)
  rw [hdiff_zero] at hsplit
  have hleft_eq : ∑ m ∈ Finset.range (k + 1),
      ((m : ℝ) - (k : ℝ)) * burdenWeight φ (cmpRate ν) m =
      - ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) m := by
    rw [Finset.sum_range_succ, sub_self, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := (Finset.mem_range.mp hm).le
    rw [Nat.cast_sub hmk]
    ring
  have hright_eq : (∑' j : ℕ, (((j + (k + 1) : ℕ) : ℝ) - (k : ℝ)) *
      burdenWeight φ (cmpRate ν) (j + (k + 1))) =
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) (k + 1 + j) := by
    refine tsum_congr fun j ↦ ?_
    rw [show j + (k + 1) = k + 1 + j by omega]
    push_cast
    ring
  rw [hleft_eq, hright_eq] at hsplit
  have hbal_w : ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) m =
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) (k + 1 + j) := by
    linarith
  have hdiv := congrArg (· / burdenWeight φ (cmpRate ν) k) hbal_w
  have hleft_div : (∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) m) /
      burdenWeight φ (cmpRate ν) k =
      ∑ m ∈ Finset.range k,
        ((k - m : ℕ) : ℝ) * (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ mul_div_assoc _ _ _
  have hright_div : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) (k + 1 + j)) /
      burdenWeight φ (cmpRate ν) k =
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
        (burdenWeight φ (cmpRate ν) (k + 1 + j) / burdenWeight φ (cmpRate ν) k) := by
    rw [← tsum_div_const]
    refine tsum_congr fun j ↦ mul_div_assoc _ _ _
  rwa [hleft_div, hright_div] at hdiv

private lemma sum_range_sub_mul_le_of_ratio_le {f : ℕ → ℝ}
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (k : ℕ)
    (hbound : ∀ m ∈ Finset.range k, f m ≤ x ^ (k - m)) :
    ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * f m ≤ 4 * x := by
  have hle1 : ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * f m ≤
      ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * x ^ (k - m) :=
    Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hbound m hm) (Nat.cast_nonneg _)
  have hrefl : ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * x ^ (k - m) =
      ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) * x ^ (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j ↦ ((j + 1 : ℕ) : ℝ) * x ^ (j + 1)) k]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m < k := Finset.mem_range.mp hm
    have hsub : k - 1 - m + 1 = k - m := by omega
    rw [hsub]
  have hsumm : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * x ^ (j + 1)) := by
    have hs := (hasSum_natCast_add_one_mul_pow hx0 hx1).mul_left x
    exact hs.summable.congr fun j ↦ by ring
  have hle2 : ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) * x ^ (j + 1) ≤
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * x ^ (j + 1) :=
    hsumm.sum_le_tsum (Finset.range k) (fun j _ ↦ by positivity)
  exact hle1.trans (hrefl.trans_le (hle2.trans (tsum_natCast_add_one_mul_pow_succ_le hx0 hx1)))

private lemma tsum_add_one_mul_le_of_ratio_le {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hbound : ∀ j : ℕ, g j ≤ x ^ (j + 1)) :
    ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * g j ≤ 4 * x := by
  have hsumm : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * x ^ (j + 1)) := by
    have hs := (hasSum_natCast_add_one_mul_pow hx0 hx1).mul_left x
    exact hs.summable.congr fun j ↦ by ring
  have hle : ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * g j ≤
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * x ^ (j + 1) := by
    refine Summable.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hbound j) (Nat.cast_nonneg _))
      ?_ hsumm
    exact Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (Nat.cast_nonneg _) (hg j))
      (fun j ↦ mul_le_mul_of_nonneg_left (hbound j) (Nat.cast_nonneg _)) hsumm
  exact hle.trans (tsum_natCast_add_one_mul_pow_succ_le hx0 hx1)

private lemma invRate_cmpRate_natCast_bounds {k : ℕ} (hk : 1 ≤ k) {M ν : ℝ}
    (hM : 4 ≤ M) (hν : 0 < ν)
    (hsmall : M * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ ν ≤ 1 / (8 * M)) :
    M * (k : ℝ) ^ ν < invRate (k : ℝ) (cmpRate ν) ∧
      invRate (k : ℝ) (cmpRate ν) < (1 / M) * ((k + 1 : ℕ) : ℝ) ^ ν := by
  have hσ := isAdmissibleDeathRate_cmpRate hν
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  set φ : ℝ := invRate (k : ℝ) (cmpRate ν)
  have hφ_pos : 0 < φ := invRate_pos hk_pos hσ
  have hw := summable_burdenWeight hφ_pos.le hσ
  have hmw := summable_natCast_mul_burdenWeight hφ_pos.le hσ
  have hmean : burdenMean φ (cmpRate ν) = (k : ℝ) := burdenMean_invRate hk_pos hσ
  have hbal := burdenWeight_cmpRate_balance_natCast hφ_pos hν k hmean
  set x : ℝ := M * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ ν
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    have hM_pos : 0 < M := by linarith
    have hle1 : 1 / (8 * M) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hsmall.trans hle1
  have h4x : 4 * x < 1 / M := by
    have hM_pos : 0 < M := by linarith
    have hlt : 4 * (1 / (8 * M)) < 1 / M := by
      rw [show 4 * (1 / (8 * M)) = 1 / (2 * M) by ring]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hpow_div : ((k : ℝ) ^ ν) / (((k + 1 : ℕ) : ℝ) ^ ν) =
      ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ ν :=
    (Real.div_rpow hk_pos.le hk1_pos.le ν).symm
  have hM_pos : 0 < M := by linarith
  constructor
  · by_contra hle
    push Not at hle
    have hlhs : 1 / M ≤ ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) *
        (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k) := by
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (Nat.sub_lt hk zero_lt_one)
      have hterm : 1 / M ≤ ((k - (k - 1) : ℕ) : ℝ) *
          (burdenWeight φ (cmpRate ν) (k - 1) / burdenWeight φ (cmpRate ν) k) := by
        rw [show k - (k - 1) = 1 by omega, Nat.cast_one, one_mul,
          burdenWeight_cmpRate_pred_div_eq hφ_pos hk]
        calc 1 / M
            = (k : ℝ) ^ ν / (M * (k : ℝ) ^ ν) := by
              field_simp [(Real.rpow_pos_of_pos hk_pos ν).ne', hM_pos.ne']
          _ ≤ (k : ℝ) ^ ν / φ :=
              div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hk_pos ν).le hφ_pos hle
      exact hterm.trans (Finset.single_le_sum
        (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (burdenWeight_nonneg hφ_pos.le hσ m) (burdenWeight_pos hφ_pos hσ k).le))
        hmem)
    have hrhs : ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
        (burdenWeight φ (cmpRate ν) (k + 1 + j) / burdenWeight φ (cmpRate ν) k) ≤ 4 * x := by
      refine tsum_add_one_mul_le_of_ratio_le
        (fun j ↦ div_nonneg (burdenWeight_nonneg hφ_pos.le hσ _)
          (burdenWeight_pos hφ_pos hσ k).le)
        hx0 hx1 fun j ↦ ?_
      refine (burdenWeight_cmpRate_div_le_right hφ_pos hν.le k j).trans
        (pow_le_pow_left₀ (by positivity) ?_ (j + 1))
      calc φ / ((k + 1 : ℕ) : ℝ) ^ ν
          ≤ (M * (k : ℝ) ^ ν) / ((k + 1 : ℕ) : ℝ) ^ ν :=
            div_le_div_of_nonneg_right hle (by positivity)
        _ = M * (((k : ℝ) ^ ν) / ((k + 1 : ℕ) : ℝ) ^ ν) := by ring
        _ = x := by rw [hpow_div]
    linarith
  · by_contra hle
    push Not at hle
    have hrhs : 1 / M ≤ ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
        (burdenWeight φ (cmpRate ν) (k + 1 + j) / burdenWeight φ (cmpRate ν) k) := by
      have hsumm : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) *
          (burdenWeight φ (cmpRate ν) (k + 1 + j) / burdenWeight φ (cmpRate ν) k)) := by
        have h1 := ((summable_nat_add_iff (k + 1)).mpr hmw).div_const
          (burdenWeight φ (cmpRate ν) k)
        have h2 := (((summable_nat_add_iff (k + 1)).mpr hw).div_const
          (burdenWeight φ (cmpRate ν) k)).mul_left (k : ℝ)
        refine (h1.sub h2).congr fun j ↦ ?_
        rw [show j + (k + 1) = k + 1 + j by omega]
        push_cast
        ring
      have hterm : 1 / M ≤ ((0 + 1 : ℕ) : ℝ) *
          (burdenWeight φ (cmpRate ν) (k + 1 + 0) / burdenWeight φ (cmpRate ν) k) := by
        rw [zero_add, Nat.cast_one, one_mul, Nat.add_zero,
          burdenWeight_cmpRate_succ_div_eq hφ_pos k, le_div_iff₀ (by positivity)]
        exact hle
      exact hterm.trans (le_hasSum hsumm.hasSum 0 fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (burdenWeight_nonneg hφ_pos.le hσ _) (burdenWeight_pos hφ_pos hσ k).le))
    have hlhs : ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) *
        (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k) ≤ 4 * x := by
      refine sum_range_sub_mul_le_of_ratio_le hx0 hx1 k fun m hm ↦ ?_
      have hmk : m ≤ k := (Finset.mem_range.mp hm).le
      refine (burdenWeight_cmpRate_div_le_left hφ_pos hν.le hmk).trans
        (pow_le_pow_left₀ (by positivity) ?_ (k - m))
      calc (k : ℝ) ^ ν / φ
          ≤ (k : ℝ) ^ ν / ((1 / M) * ((k + 1 : ℕ) : ℝ) ^ ν) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hle
        _ = M * (((k : ℝ) ^ ν) / ((k + 1 : ℕ) : ℝ) ^ ν) := by
            field_simp [(Real.rpow_pos_of_pos hk_pos ν).ne',
              (Real.rpow_pos_of_pos hk1_pos ν).ne', hM_pos.ne']
        _ = x := by rw [hpow_div]
    linarith

private lemma hasFiniteFirstMoment_cmpMeanRealMeasure {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    HasFiniteFirstMoment (cmpMeanRealMeasure μ ν) := by
  rw [cmpMeanRealMeasure_def]
  exact hasFiniteFirstMoment_burdenMeanRealMeasure hμ (isAdmissibleDeathRate_cmpRate hν)

private lemma integral_id_cmpMeanRealMeasure {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    ∫ x, x ∂(cmpMeanRealMeasure μ ν) = μ := by
  rw [cmpMeanRealMeasure_def,
    integral_id_burdenMeanRealMeasure hμ (isAdmissibleDeathRate_cmpRate hν)]

/-- For every positive integer mean `k ≥ 1`, the Pietra index of `cmpMeanRealMeasure k ν`
converges to `0` as `ν → ∞`. -/
theorem tendsto_pietraIndex_cmpMeanRealMeasure_natCast {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun ν : ℝ ↦ pietraIndex (cmpMeanRealMeasure (k : ℝ) ν)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set M : ℝ := max 4 (3 / ((k : ℝ) * ε))
  have hM4 : 4 ≤ M := le_max_left 4 _
  have hM_pos : 0 < M := by linarith
  have hM_bound : 2 / ((k : ℝ) * M) < ε := by
    have h1 : 3 / ((k : ℝ) * ε) ≤ M := le_max_right 4 _
    have h2 : 2 / ((k : ℝ) * M) ≤ 2 / ((k : ℝ) * (3 / ((k : ℝ) * ε))) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left h1 hk_pos.le)
    have h3 : 2 / ((k : ℝ) * (3 / ((k : ℝ) * ε))) = (2 / 3 : ℝ) * ε := by
      field_simp [hk_pos.ne', hε.ne']
    linarith
  set q : ℝ := (k : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]
    push_cast
    linarith
  have hq_tend : Tendsto (fun ν : ℝ ↦ M * q ^ ν) atTop (𝓝 0) := by
    have hexp : Tendsto (fun ν : ℝ ↦ q ^ ν) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (Real.log_neg hq_pos hq_lt))).congr
        fun ν ↦ (Real.rpow_def_of_pos hq_pos ν).symm
    simpa only [mul_zero] using hexp.const_mul M
  have hev : ∀ᶠ ν : ℝ in atTop, 1 ≤ ν ∧ M * q ^ ν ≤ 1 / (8 * M) :=
    (eventually_ge_atTop 1).and (hq_tend.eventually (eventually_le_nhds (by positivity)))
  obtain ⟨ν₀, hν₀⟩ := eventually_atTop.mp hev
  refine ⟨ν₀, fun ν hν ↦ ?_⟩
  obtain ⟨hν1, hsmall⟩ := hν₀ ν hν
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν1
  have hσ := isAdmissibleDeathRate_cmpRate hν_pos
  have hfm : HasFiniteFirstMoment (cmpMeanRealMeasure (k : ℝ) ν) :=
    hasFiniteFirstMoment_cmpMeanRealMeasure hk_pos hν_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pietraIndex_nonneg hfm)]
  obtain ⟨hφ_low, hφ_high⟩ := invRate_cmpRate_natCast_bounds hk hM4 hν_pos hsmall
  set φ : ℝ := invRate (k : ℝ) (cmpRate ν)
  have hφ_pos : 0 < φ := invRate_pos hk_pos hσ
  have hmean : burdenMean φ (cmpRate ν) = (k : ℝ) := burdenMean_invRate hk_pos hσ
  have hZ : 0 < normConst φ (cmpRate ν) := normConst_pos hφ_pos.le hσ
  have htk_pos : 0 < burdenWeight φ (cmpRate ν) k := burdenWeight_pos hφ_pos hσ k
  have htk_le_Z : burdenWeight φ (cmpRate ν) k ≤ normConst φ (cmpRate ν) := by
    rw [normConst_def]
    exact le_hasSum (summable_burdenWeight hφ_pos.le hσ).hasSum k
      (fun m _ ↦ burdenWeight_nonneg hφ_pos.le hσ m)
  have h1M_pos : 0 < 1 / M := by positivity
  have h1M_le : 1 / M ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hM4
  have hratio_left : (k : ℝ) ^ ν / φ ≤ 1 / M := by
    rw [div_le_iff₀ hφ_pos]
    calc (k : ℝ) ^ ν
        = (1 / M) * (M * (k : ℝ) ^ ν) := by field_simp [hM_pos.ne']
      _ ≤ (1 / M) * φ := mul_le_mul_of_nonneg_left hφ_low.le h1M_pos.le
  have hratio_right : φ / ((k + 1 : ℕ) : ℝ) ^ ν ≤ 1 / M := by
    rw [div_le_iff₀ (by positivity)]
    exact hφ_high.le
  have hsum_abs_div : ∑' m : ℕ, |(m : ℝ) - (k : ℝ)| *
      (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k) ≤ 4 / M := by
    have hs_abs : Summable (fun m : ℕ ↦ |(m : ℝ) - (k : ℝ)| *
        (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k)) := by
      have hs0 := (summable_abs_sub_mul_burdenPMF hφ_pos.le hσ (k : ℝ)).mul_left
        (normConst φ (cmpRate ν) / burdenWeight φ (cmpRate ν) k)
      refine hs0.congr fun m ↦ ?_
      rw [burdenPMF_apply]
      field_simp [hZ.ne', htk_pos.ne']
    have hsplit := hs_abs.sum_add_tsum_nat_add (k + 1)
    have hleft_sum : ∑ m ∈ Finset.range (k + 1), |(m : ℝ) - (k : ℝ)| *
        (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k) ≤ 2 / M := by
      rw [Finset.sum_range_succ, sub_self, abs_zero, zero_mul, add_zero]
      have hcongr : ∑ m ∈ Finset.range k, |(m : ℝ) - (k : ℝ)| *
          (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k) =
          ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) *
            (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≤ k := (Finset.mem_range.mp hm).le
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hmk)), neg_sub, Nat.cast_sub hmk]
      rw [hcongr]
      have h1 : ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) *
          (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k) ≤
          ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * (1 / M) ^ (k - m) :=
        Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
          ((burdenWeight_cmpRate_div_le_left hφ_pos hν_pos.le
            (Finset.mem_range.mp hm).le).trans
            (pow_le_pow_left₀ (by positivity) hratio_left (k - m))) (Nat.cast_nonneg _)
      have h2 : ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * (1 / M) ^ (k - m) =
          ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) * (1 / M) ^ (j + 1) := by
        rw [← Finset.sum_range_reflect (fun j ↦ ((j + 1 : ℕ) : ℝ) * (1 / M) ^ (j + 1)) k]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m < k := Finset.mem_range.mp hm
        have hsub : k - 1 - m + 1 = k - m := by omega
        rw [hsub]
      have hs_g : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * (1 / M) ^ (j + 1)) := by
        have hs := (hasSum_natCast_add_one_mul_pow h1M_pos.le
          (h1M_le.trans (by norm_num))).mul_left (1 / M)
        exact hs.summable.congr fun j ↦ by ring
      have h3 := hs_g.sum_le_tsum (Finset.range k) (fun j _ ↦ by positivity)
      have h4 := tsum_natCast_add_one_mul_pow_succ_le_quarter h1M_pos.le h1M_le
      have h2M : 2 * (1 / M) = 2 / M := by ring
      linarith
    have hright_sum : ∑' j : ℕ, |((j + (k + 1) : ℕ) : ℝ) - (k : ℝ)| *
        (burdenWeight φ (cmpRate ν) (j + (k + 1)) / burdenWeight φ (cmpRate ν) k) ≤ 2 / M := by
      have hcongr : (fun j : ℕ ↦ |((j + (k + 1) : ℕ) : ℝ) - (k : ℝ)| *
          (burdenWeight φ (cmpRate ν) (j + (k + 1)) / burdenWeight φ (cmpRate ν) k)) =
          fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) *
            (burdenWeight φ (cmpRate ν) (k + 1 + j) / burdenWeight φ (cmpRate ν) k) := by
        ext j
        rw [show j + (k + 1) = k + 1 + j by omega]
        have hge : (k : ℝ) ≤ ((k + 1 + j : ℕ) : ℝ) := by norm_cast; omega
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        push_cast
        ring
      rw [hcongr]
      have hs_g : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * (1 / M) ^ (j + 1)) := by
        have hs := (hasSum_natCast_add_one_mul_pow h1M_pos.le
          (h1M_le.trans (by norm_num))).mul_left (1 / M)
        exact hs.summable.congr fun j ↦ by ring
      have hle_j : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) *
          (burdenWeight φ (cmpRate ν) (k + 1 + j) / burdenWeight φ (cmpRate ν) k) ≤
          ((j + 1 : ℕ) : ℝ) * (1 / M) ^ (j + 1) := fun j ↦
        mul_le_mul_of_nonneg_left
          ((burdenWeight_cmpRate_div_le_right hφ_pos hν_pos.le k j).trans
            (pow_le_pow_left₀ (by positivity) hratio_right (j + 1)))
          (Nat.cast_nonneg _)
      have hs_lhs : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) *
          (burdenWeight φ (cmpRate ν) (k + 1 + j) / burdenWeight φ (cmpRate ν) k)) :=
        Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (burdenWeight_nonneg hφ_pos.le hσ _) htk_pos.le)) hle_j hs_g
      have h4 := tsum_natCast_add_one_mul_pow_succ_le_quarter h1M_pos.le h1M_le
      have h2M : 2 * (1 / M) = 2 / M := by ring
      linarith [hs_lhs.tsum_le_tsum hle_j hs_g]
    have htot := hsplit ▸ add_le_add hleft_sum hright_sum
    exact htot.trans_eq (by ring)
  have hpietra_le : pietraIndex (cmpMeanRealMeasure (k : ℝ) ν) ≤ 2 / ((k : ℝ) * M) := by
    rw [cmpMeanRealMeasure_def, burdenMeanRealMeasure_def,
      pietraIndex_burdenRealMeasure hφ_pos hσ, hmean]
    have hcongr : (fun m : ℕ ↦ |(m : ℝ) - (k : ℝ)| * burdenPMF φ (cmpRate ν) m) =
        fun m : ℕ ↦ (burdenWeight φ (cmpRate ν) k / normConst φ (cmpRate ν)) *
          (|(m : ℝ) - (k : ℝ)| *
            (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k)) := by
      ext m
      rw [burdenPMF_apply]
      field_simp [hZ.ne', htk_pos.ne']
    rw [hcongr, tsum_mul_left]
    have hratio_le_one : burdenWeight φ (cmpRate ν) k / normConst φ (cmpRate ν) ≤ 1 :=
      (div_le_one hZ).mpr htk_le_Z
    have hsum_nn : 0 ≤ ∑' m : ℕ, |(m : ℝ) - (k : ℝ)| *
        (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k) :=
      tsum_nonneg fun m ↦ mul_nonneg (abs_nonneg _)
        (div_nonneg (burdenWeight_nonneg hφ_pos.le hσ m) htk_pos.le)
    have hnum_le : (burdenWeight φ (cmpRate ν) k / normConst φ (cmpRate ν)) *
        (∑' m : ℕ, |(m : ℝ) - (k : ℝ)| *
          (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k)) ≤ 4 / M := by
      calc (burdenWeight φ (cmpRate ν) k / normConst φ (cmpRate ν)) *
            (∑' m : ℕ, |(m : ℝ) - (k : ℝ)| *
              (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k))
          ≤ 1 * (4 / M) := mul_le_mul hratio_le_one hsum_abs_div hsum_nn zero_le_one
        _ = 4 / M := one_mul _
    calc ((burdenWeight φ (cmpRate ν) k / normConst φ (cmpRate ν)) *
          (∑' m : ℕ, |(m : ℝ) - (k : ℝ)| *
            (burdenWeight φ (cmpRate ν) m / burdenWeight φ (cmpRate ν) k))) / (2 * (k : ℝ))
        ≤ (4 / M) / (2 * (k : ℝ)) := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 2 / ((k : ℝ) * M) := by ring
  exact hpietra_le.trans_lt hM_bound

/-- For every positive integer mean `k ≥ 1`, the Gini index of `cmpMeanRealMeasure k ν`
converges to `0` as `ν → ∞`. -/
theorem tendsto_giniIndex_cmpMeanRealMeasure_natCast {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun ν : ℝ ↦ giniIndex (cmpMeanRealMeasure (k : ℝ) ν)) atTop (𝓝 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2p : Tendsto (fun ν : ℝ ↦ 2 * pietraIndex (cmpMeanRealMeasure (k : ℝ) ν)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pietraIndex_cmpMeanRealMeasure_natCast hk).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2p ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    exact giniIndex_nonneg (hasFiniteFirstMoment_cmpMeanRealMeasure hk_pos hν)
      ((integral_id_cmpMeanRealMeasure hk_pos hν).symm ▸ hk_pos)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    exact giniIndex_le_two_mul_pietraIndex (hasFiniteFirstMoment_cmpMeanRealMeasure hk_pos hν)

/-- At half-integer mean `μ = 3 / 2`, the Pietra index of `cmpMeanRealMeasure (3 / 2) ν` is at
least `1 / 6` for every `ν > 0`. -/
theorem one_sixth_le_pietraIndex_cmpMeanRealMeasure_three_halves {ν : ℝ} (hν : 0 < ν) :
    (1 / 6 : ℝ) ≤ pietraIndex (cmpMeanRealMeasure (3 / 2) ν) := by
  have hσ := isAdmissibleDeathRate_cmpRate hν
  set φ : ℝ := invRate (3 / 2) (cmpRate ν)
  have hφ : 0 < φ := invRate_pos (by norm_num) hσ
  have hmean : burdenMean φ (cmpRate ν) = 3 / 2 := burdenMean_invRate (by norm_num) hσ
  rw [cmpMeanRealMeasure_def, burdenMeanRealMeasure_def, pietraIndex_burdenRealMeasure hφ hσ,
    hmean]
  have hsumm_half : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * burdenPMF φ (cmpRate ν) m) :=
    (summable_burdenPMF hφ.le hσ).mul_left (1 / 2)
  have hsumm_abs : Summable (fun m : ℕ ↦ |(m : ℝ) - 3 / 2| * burdenPMF φ (cmpRate ν) m) :=
    summable_abs_sub_mul_burdenPMF hφ.le hσ (3 / 2)
  have hle_sum : (1 / 2 : ℝ) ≤ ∑' m : ℕ, |(m : ℝ) - 3 / 2| * burdenPMF φ (cmpRate ν) m := by
    calc (1 / 2 : ℝ)
        = (1 / 2 : ℝ) * ∑' m : ℕ, burdenPMF φ (cmpRate ν) m := by
          rw [tsum_burdenPMF hφ.le hσ, mul_one]
      _ = ∑' m : ℕ, (1 / 2 : ℝ) * burdenPMF φ (cmpRate ν) m := tsum_mul_left.symm
      _ ≤ ∑' m : ℕ, |(m : ℝ) - 3 / 2| * burdenPMF φ (cmpRate ν) m := by
          refine hsumm_half.tsum_le_tsum (fun m ↦ ?_) hsumm_abs
          refine mul_le_mul_of_nonneg_right ?_ (burdenPMF_nonneg hφ.le hσ m)
          rcases le_or_gt m 1 with hm | hm
          · have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            rw [abs_of_nonneg (by linarith)]
            linarith
  linarith

private lemma cmpRate_pmf_succ {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 < ν) (m : ℕ) :
    burdenPMF φ (cmpRate ν) (m + 1) =
      (φ / ((m + 1 : ℕ) : ℝ) ^ ν) * burdenPMF φ (cmpRate ν) m := by
  have hσ := isAdmissibleDeathRate_cmpRate hν
  have hZ : 0 < normConst φ (cmpRate ν) := normConst_pos hφ.le hσ
  rw [burdenPMF_apply, burdenPMF_apply, burdenWeight_cmpRate, burdenWeight_cmpRate,
    pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg (m + 1)) (Nat.cast_nonneg m.factorial)]
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have h1 : (m.factorial : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hm_pos ν).ne'
  have h2 : ((m + 1 : ℕ) : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hm1_pos ν).ne'
  field_simp [h1, h2, hZ.ne']

private lemma burdenRealMeasure_Iic_one_add_Ici_two {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) :
    (burdenRealMeasure φ σ).real (Set.Iic (1 : ℝ)) = burdenPMF φ σ 0 + burdenPMF φ σ 1 ∧
      (burdenRealMeasure φ σ).real (Set.Ici (2 : ℝ)) = ∑' k : ℕ, burdenPMF φ σ (k + 2) := by
  have : IsProbabilityMeasure (burdenMeasure φ σ) := isProbabilityMeasure_burdenMeasure hφ hσ
  have hpre01 : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic (1 : ℝ) = ({0, 1} : Set ℕ) := by
    ext m
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hm
      have hm' : m ≤ 1 := by exact_mod_cast hm
      omega
    · rintro (rfl | rfl) <;> norm_num
  have hpre2 : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici (2 : ℝ) = ({0, 1} : Set ℕ)ᶜ := by
    ext m
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro hm
      have hm' : 2 ≤ m := by exact_mod_cast hm
      omega
    · intro hm
      have hm' : 2 ≤ m := by omega
      exact_mod_cast hm'
  have hIic : (burdenRealMeasure φ σ).real (Set.Iic (1 : ℝ)) =
      burdenPMF φ σ 0 + burdenPMF φ σ 1 := by
    rw [measureReal_def, burdenRealMeasure_apply φ σ measurableSet_Iic, hpre01,
      Set.insert_eq, measure_union (by simp) (measurableSet_singleton (1 : ℕ)),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
      ← measureReal_def, burdenMeasure_real_singleton hφ hσ 0, burdenMeasure_real_singleton hφ hσ 1]
  have hIci : (burdenRealMeasure φ σ).real (Set.Ici (2 : ℝ)) =
      ∑' k : ℕ, burdenPMF φ σ (k + 2) := by
    have hcompl : (burdenRealMeasure φ σ).real (Set.Ici (2 : ℝ)) =
        1 - (burdenRealMeasure φ σ).real (Set.Iic (1 : ℝ)) := by
      rw [measureReal_def, burdenRealMeasure_apply φ σ measurableSet_Ici, hpre2,
        ← measureReal_def, measureReal_compl ((measurableSet_singleton (1 : ℕ)).insert 0),
        measureReal_def, measure_univ, ENNReal.toReal_one, ← hpre01, measureReal_def,
        ← burdenRealMeasure_apply φ σ measurableSet_Iic, ← measureReal_def]
    have hsplit := (summable_burdenPMF hφ hσ).sum_add_tsum_nat_add 2
    rw [tsum_burdenPMF hφ hσ, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    linarith
  exact ⟨hIic, hIci⟩

/-- At half-integer mean `μ = 3 / 2`, the Gini index of `cmpMeanRealMeasure (3 / 2) ν` is at
least `1 / 24` for every `ν > 0`. -/
theorem one_div_twentyFour_le_giniIndex_cmpMeanRealMeasure_three_halves {ν : ℝ} (hν : 0 < ν) :
    (1 / 24 : ℝ) ≤ giniIndex (cmpMeanRealMeasure (3 / 2) ν) := by
  have hσ := isAdmissibleDeathRate_cmpRate hν
  set φ : ℝ := invRate (3 / 2) (cmpRate ν)
  have hφ : 0 < φ := invRate_pos (by norm_num) hσ
  have hmean : burdenMean φ (cmpRate ν) = 3 / 2 := burdenMean_invRate (by norm_num) hσ
  set ξ : Measure ℝ := cmpMeanRealMeasure (3 / 2) ν
  have hξ_eq : ξ = burdenRealMeasure φ (cmpRate ν) :=
    (cmpMeanRealMeasure_def (3 / 2) ν).trans (burdenMeanRealMeasure_def (3 / 2) (cmpRate ν))
  have : IsProbabilityMeasure ξ := by
    rw [hξ_eq]
    exact isProbabilityMeasure_burdenRealMeasure hφ.le hσ
  have hfm : HasFiniteFirstMoment ξ := hasFiniteFirstMoment_cmpMeanRealMeasure (by norm_num) hν
  have hmean_int : ∫ x, x ∂ξ = 3 / 2 := integral_id_cmpMeanRealMeasure (by norm_num) hν
  have hmean_pos : 0 < ∫ x, x ∂ξ := by linarith
  set p : ℕ → ℝ := burdenPMF φ (cmpRate ν)
  set A : ℝ := p 0 + p 1
  set B : ℝ := ∑' k : ℕ, p (k + 2)
  have hp_nn : ∀ m, 0 ≤ p m := fun m ↦ burdenPMF_nonneg hφ.le hσ m
  have hAB_one : A + B = 1 := by
    have hsplit := (summable_burdenPMF hφ.le hσ).sum_add_tsum_nat_add 2
    rw [tsum_burdenPMF hφ.le hσ, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    exact hsplit
  have hmean_split : p 1 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * p (k + 2) = 3 / 2 := by
    have hsplit := (summable_natCast_mul_burdenPMF hφ.le hσ).sum_add_tsum_nat_add 2
    rw [← burdenMean_def, hmean, Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero,
      zero_mul, zero_add, Nat.cast_one, one_mul] at hsplit
    exact hsplit
  have hA_low : 1 / 4 ≤ A := by
    have h2B : 2 * B ≤ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * p (k + 2) := by
      have hs1 : Summable (fun k : ℕ ↦ 2 * p (k + 2)) :=
        ((summable_nat_add_iff 2).mpr (summable_burdenPMF hφ.le hσ)).mul_left 2
      have hs2 : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p (k + 2)) :=
        (summable_nat_add_iff 2).mpr (summable_natCast_mul_burdenPMF hφ.le hσ)
      rw [← tsum_mul_left]
      refine hs1.tsum_le_tsum (fun k ↦ ?_) hs2
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
      exact mul_le_mul_of_nonneg_right hk2 (hp_nn (k + 2))
    linarith [hp_nn 1]
  have hB_low : 1 / 12 ≤ B := by
    set r : ℝ := φ / (2 : ℝ) ^ ν
    have hr_nn : 0 ≤ r := by positivity
    have hp1 : p 1 = φ * p 0 := by
      have h0 := cmpRate_pmf_succ hφ hν 0
      simpa only [zero_add, Nat.cast_one, Real.one_rpow, div_one] using h0
    have hp2 : p 2 = r * p 1 := by
      have h1 := cmpRate_pmf_succ hφ hν 1
      simpa only [one_add_one_eq_two, Nat.cast_ofNat] using h1
    have hp_tail : ∀ k : ℕ, p (k + 2) ≤ p 2 * r ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := cmpRate_pmf_succ hφ hν (k + 2)
        have hpow_le : (2 : ℝ) ^ ν ≤ ((k + 3 : ℕ) : ℝ) ^ ν :=
          Real.rpow_le_rpow (by norm_num) (by norm_cast; omega) hν.le
        have hratio : φ / ((k + 3 : ℕ) : ℝ) ^ ν ≤ r :=
          div_le_div_of_nonneg_left hφ.le (by positivity) hpow_le
        calc p (k + 1 + 2)
            = p (k + 2 + 1) := by ring_nf
          _ = (φ / ((k + 2 + 1 : ℕ) : ℝ) ^ ν) * p (k + 2) := hstep
          _ ≤ r * p (k + 2) := mul_le_mul_of_nonneg_right hratio (hp_nn (k + 2))
          _ ≤ r * (p 2 * r ^ k) := mul_le_mul_of_nonneg_left ih hr_nn
          _ = p 2 * r ^ (k + 1) := by ring
    rcases le_or_gt (1 / 2 : ℝ) r with hr_ge | hr_lt
    · have h2ν : (1 : ℝ) ≤ (2 : ℝ) ^ ν := Real.one_le_rpow (by norm_num) hν.le
      have hφ_ge : (1 / 2 : ℝ) ≤ φ := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := by ring
          _ ≤ r * (2 : ℝ) ^ ν := mul_le_mul hr_ge h2ν zero_le_one hr_nn
          _ = φ := div_mul_cancel₀ φ (by positivity)
      have hp0_le : p 0 ≤ 2 * p 1 := by
        calc p 0 = (φ * p 0) / φ := (mul_div_cancel_left₀ (p 0) hφ.ne').symm
          _ = p 1 / φ := by rw [hp1]
          _ ≤ p 1 / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (hp_nn 1) (by norm_num) hφ_ge
          _ = 2 * p 1 := by ring
      have hp1_le : p 1 ≤ 2 * p 2 := by nlinarith [hp_nn 1]
      have hp2_le_B : p 2 ≤ B :=
        le_hasSum ((summable_nat_add_iff 2).mpr (summable_burdenPMF hφ.le hσ)).hasSum 0
          (fun k _ ↦ hp_nn (k + 2))
      linarith
    · have hs_geom : HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) 6 := by
        have h1 := hasSum_natCast_add_one_mul_pow (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        have h2 := hasSum_geometric_two
        have hsum := h1.add h2
        have hval : (1 / (1 - (1 / 2 : ℝ)) ^ 2 + 2 : ℝ) = 6 := by norm_num
        rw [hval] at hsum
        refine hsum.congr_fun fun k ↦ ?_
        push_cast
        ring
      have htail_le : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * p (k + 2) ≤ 6 * p 2 := by
        have hs_p2 := hs_geom.mul_left (p 2)
        have hs_lhs : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p (k + 2)) :=
          (summable_nat_add_iff 2).mpr (summable_natCast_mul_burdenPMF hφ.le hσ)
        have hle_k : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) * p (k + 2) ≤
            p 2 * (((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := fun k ↦ by
          have hpow : r ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hr_nn hr_lt.le k
          calc ((k + 2 : ℕ) : ℝ) * p (k + 2)
              ≤ ((k + 2 : ℕ) : ℝ) * (p 2 * r ^ k) :=
                mul_le_mul_of_nonneg_left (hp_tail k) (Nat.cast_nonneg _)
            _ ≤ ((k + 2 : ℕ) : ℝ) * (p 2 * (1 / 2 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (hp_nn 2))
                  (Nat.cast_nonneg _)
            _ = p 2 * (((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by ring
        have hts := hs_lhs.tsum_le_tsum hle_k hs_p2.summable
        rwa [hs_p2.tsum_eq, mul_comm (p 2) 6] at hts
      have hp1_le_1 : p 1 ≤ 1 := by linarith [hp_nn 0, show 0 ≤ B from tsum_nonneg fun k ↦ hp_nn _]
      have hp2_le_B : p 2 ≤ B :=
        le_hasSum ((summable_nat_add_iff 2).mpr (summable_burdenPMF hφ.le hσ)).hasSum 0
          (fun k _ ↦ hp_nn (k + 2))
      linarith
  have hAB_prod : 1 / 16 ≤ A * B := by nlinarith
  obtain ⟨hIic, hIci⟩ := burdenRealMeasure_Iic_one_add_Ici_two hφ.le hσ
  have hξ_Iic : ξ.real (Set.Iic (1 : ℝ)) = A := hξ_eq ▸ hIic
  have hξ_Ici : ξ.real (Set.Ici (2 : ℝ)) = B := hξ_eq ▸ hIci
  let S₁ : Set (ℝ × ℝ) := Set.Iic (1 : ℝ) ×ˢ Set.Ici (2 : ℝ)
  let S₂ : Set (ℝ × ℝ) := Set.Ici (2 : ℝ) ×ˢ Set.Iic (1 : ℝ)
  have hS₁ : MeasurableSet S₁ := measurableSet_Iic.prod measurableSet_Ici
  have hS₂ : MeasurableSet S₂ := measurableSet_Ici.prod measurableSet_Iic
  have hdisj : Disjoint S₁ S₂ := by
    refine Set.disjoint_left.mpr fun q hq1 hq2 ↦ ?_
    simp only [S₁, S₂, Set.mem_prod, Set.mem_Iic, Set.mem_Ici] at hq1 hq2
    linarith
  have hint1 : Integrable (S₁.indicator (fun _ ↦ (1 : ℝ))) (ξ.prod ξ) :=
    (integrable_const (1 : ℝ)).indicator hS₁
  have hint2 : Integrable (S₂.indicator (fun _ ↦ (1 : ℝ))) (ξ.prod ξ) :=
    (integrable_const (1 : ℝ)).indicator hS₂
  have habs_int : Integrable (fun q : ℝ × ℝ ↦ |q.1 - q.2|) (ξ.prod ξ) :=
    ((hfm.integrable_id.comp_fst ξ).sub (hfm.integrable_id.comp_snd ξ)).abs
  have hle_pt : ∀ q : ℝ × ℝ,
      S₁.indicator (fun _ ↦ (1 : ℝ)) q + S₂.indicator (fun _ ↦ (1 : ℝ)) q ≤ |q.1 - q.2| := by
    intro q
    by_cases hq1 : q ∈ S₁
    · have hq2 : q ∉ S₂ := Set.disjoint_left.mp hdisj hq1
      simp only [S₁, Set.mem_prod, Set.mem_Iic, Set.mem_Ici] at hq1
      rw [Set.indicator_of_mem hq1, Set.indicator_of_notMem hq2, add_zero, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      linarith
    · by_cases hq2 : q ∈ S₂
      · have hq2' := hq2
        simp only [S₂, Set.mem_prod, Set.mem_Iic, Set.mem_Ici] at hq2'
        rw [Set.indicator_of_notMem hq1, Set.indicator_of_mem hq2, zero_add,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [Set.indicator_of_notMem hq1, Set.indicator_of_notMem hq2, add_zero]
        exact abs_nonneg _
  have hint_S₁ : ∫ q, S₁.indicator (fun _ ↦ (1 : ℝ)) q ∂(ξ.prod ξ) = A * B := by
    rw [integral_indicator hS₁, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, hξ_Iic, hξ_Ici]
  have hint_S₂ : ∫ q, S₂.indicator (fun _ ↦ (1 : ℝ)) q ∂(ξ.prod ξ) = A * B := by
    rw [integral_indicator hS₂, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, hξ_Ici, hξ_Iic, mul_comm]
  have hint_abs : 2 * (A * B) ≤ ∫ q, |q.1 - q.2| ∂(ξ.prod ξ) := by
    have hadd : ∫ q, (S₁.indicator (fun _ ↦ (1 : ℝ)) q +
        S₂.indicator (fun _ ↦ (1 : ℝ)) q) ∂(ξ.prod ξ) = 2 * (A * B) := by
      rw [integral_add hint1 hint2, hint_S₁, hint_S₂]
      ring
    exact hadd.symm.trans_le (integral_mono (hint1.add hint2) habs_int hle_pt)
  rw [giniIndex_eq_integral_abs_sub_prod hfm, hmean_int]
  linarith

end LargeDispersionAndHalfIntegerBounds

/-! ### 4. Non-monotonicity in `μ` and `φ` and Lorenz incomparability -/

section NonMonotonicityAndIncomparability

/-- For sufficiently large dispersion parameter `ν ≥ 1`, both the Pietra and Gini indices of
`cmpMeanRealMeasure μ ν` strictly increase from `μ = 1` to `μ = 3 / 2` and strictly decrease
from `μ = 3 / 2` to `μ = 2`, and `cmpMeanRealMeasure 1 ν` and `cmpMeanRealMeasure (3 / 2) ν`
are incomparable in the Lorenz order. -/
theorem exists_cmpMeanRealMeasure_indices_nonmonotone :
    ∃ ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν →
      pietraIndex (cmpMeanRealMeasure 1 ν) < pietraIndex (cmpMeanRealMeasure (3 / 2) ν) ∧
      pietraIndex (cmpMeanRealMeasure 2 ν) < pietraIndex (cmpMeanRealMeasure (3 / 2) ν) ∧
      giniIndex (cmpMeanRealMeasure 1 ν) < giniIndex (cmpMeanRealMeasure (3 / 2) ν) ∧
      giniIndex (cmpMeanRealMeasure 2 ν) < giniIndex (cmpMeanRealMeasure (3 / 2) ν) ∧
      ¬ LorenzOrder (cmpMeanRealMeasure 1 ν) (cmpMeanRealMeasure (3 / 2) ν) ∧
      ¬ LorenzOrder (cmpMeanRealMeasure (3 / 2) ν) (cmpMeanRealMeasure 1 ν) := by
  have hp1 := (tendsto_pietraIndex_cmpMeanRealMeasure_natCast (k := 1) le_rfl).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 6))
  have hp2 := (tendsto_pietraIndex_cmpMeanRealMeasure_natCast (k := 2) (by omega)).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 6))
  have hg1 := (tendsto_giniIndex_cmpMeanRealMeasure_natCast (k := 1) le_rfl).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 24))
  have hg2 := (tendsto_giniIndex_cmpMeanRealMeasure_natCast (k := 2) (by omega)).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 24))
  have hev := (eventually_ge_atTop (1 : ℝ)).and (hp1.and (hp2.and (hg1.and hg2)))
  obtain ⟨ν₀, hν₀⟩ := eventually_atTop.mp hev
  obtain ⟨hν₀_one, _⟩ := hν₀ ν₀ le_rfl
  refine ⟨ν₀, hν₀_one, fun ν hν ↦ ?_⟩
  obtain ⟨hν1, hp1_lt, hp2_lt, hg1_lt, hg2_lt⟩ := hν₀ ν hν
  have h1_cast : ((1 : ℕ) : ℝ) = 1 := by norm_num
  have h2_cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h1_cast] at hp1_lt hg1_lt
  rw [h2_cast] at hp2_lt hg2_lt
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν1
  have hσ := isAdmissibleDeathRate_cmpRate hν_pos
  have hp_low := one_sixth_le_pietraIndex_cmpMeanRealMeasure_three_halves hν_pos
  have hg_low := one_div_twentyFour_le_giniIndex_cmpMeanRealMeasure_three_halves hν_pos
  have hp1_strict :
      pietraIndex (cmpMeanRealMeasure 1 ν) < pietraIndex (cmpMeanRealMeasure (3 / 2) ν) :=
    hp1_lt.trans_le hp_low
  have hp2_strict :
      pietraIndex (cmpMeanRealMeasure 2 ν) < pietraIndex (cmpMeanRealMeasure (3 / 2) ν) :=
    hp2_lt.trans_le hp_low
  have hg1_strict :
      giniIndex (cmpMeanRealMeasure 1 ν) < giniIndex (cmpMeanRealMeasure (3 / 2) ν) :=
    hg1_lt.trans_le hg_low
  have hg2_strict :
      giniIndex (cmpMeanRealMeasure 2 ν) < giniIndex (cmpMeanRealMeasure (3 / 2) ν) :=
    hg2_lt.trans_le hg_low
  have hnot12 : ¬ LorenzOrder (cmpMeanRealMeasure 1 ν) (cmpMeanRealMeasure (3 / 2) ν) := by
    rw [cmpMeanRealMeasure_def, cmpMeanRealMeasure_def]
    exact not_lorenzOrder_burdenMeanRealMeasure_of_lt hσ zero_lt_one (by norm_num)
  have hnot21 : ¬ LorenzOrder (cmpMeanRealMeasure (3 / 2) ν) (cmpMeanRealMeasure 1 ν) := by
    intro hord
    linarith [hord.pietraIndex_le]
  exact ⟨hp1_strict, hp2_strict, hg1_strict, hg2_strict, hnot12, hnot21⟩

/-- For sufficiently large dispersion parameter `ν ≥ 1`, setting `φ₁ = invRate 1 (cmpRate ν)`,
`φ₂ = invRate (3 / 2) (cmpRate ν)`, and `φ₃ = invRate 2 (cmpRate ν)`, we have
`0 < φ₁ < φ₂ < φ₃`, while both the Pietra and Gini indices of `cmpRealMeasure · ν` strictly
increase from `φ₁` to `φ₂` and strictly decrease from `φ₂` to `φ₃`. -/
theorem exists_cmpRealMeasure_indices_nonmonotone_in_rate :
    ∃ ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν →
      let φ₁ := invRate 1 (cmpRate ν)
      let φ₂ := invRate (3 / 2) (cmpRate ν)
      let φ₃ := invRate 2 (cmpRate ν)
      0 < φ₁ ∧ φ₁ < φ₂ ∧ φ₂ < φ₃ ∧
        pietraIndex (cmpRealMeasure φ₁ ν) < pietraIndex (cmpRealMeasure φ₂ ν) ∧
        pietraIndex (cmpRealMeasure φ₃ ν) < pietraIndex (cmpRealMeasure φ₂ ν) ∧
        giniIndex (cmpRealMeasure φ₁ ν) < giniIndex (cmpRealMeasure φ₂ ν) ∧
        giniIndex (cmpRealMeasure φ₃ ν) < giniIndex (cmpRealMeasure φ₂ ν) := by
  obtain ⟨ν₀, hν₀_one, hmain⟩ := exists_cmpMeanRealMeasure_indices_nonmonotone
  refine ⟨ν₀, hν₀_one, fun ν hν ↦ ?_⟩
  obtain ⟨hp1, hp2, hg1, hg2, _, _⟩ := hmain ν hν
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one (hν₀_one.trans hν)
  have hσ := isAdmissibleDeathRate_cmpRate hν_pos
  have hφ₁_pos : 0 < invRate 1 (cmpRate ν) := invRate_pos zero_lt_one hσ
  have hφ₁₂ : invRate 1 (cmpRate ν) < invRate (3 / 2) (cmpRate ν) :=
    strictMonoOn_invRate hσ zero_lt_one (by norm_num) (by norm_num)
  have hφ₂₃ : invRate (3 / 2) (cmpRate ν) < invRate 2 (cmpRate ν) :=
    strictMonoOn_invRate hσ (by norm_num) (by norm_num) (by norm_num)
  have h1 : cmpRealMeasure (invRate 1 (cmpRate ν)) ν = cmpMeanRealMeasure 1 ν := by
    rw [cmpRealMeasure_def, ← burdenMeanRealMeasure_def, ← cmpMeanRealMeasure_def]
  have h2 : cmpRealMeasure (invRate (3 / 2) (cmpRate ν)) ν = cmpMeanRealMeasure (3 / 2) ν := by
    rw [cmpRealMeasure_def, ← burdenMeanRealMeasure_def, ← cmpMeanRealMeasure_def]
  have h3 : cmpRealMeasure (invRate 2 (cmpRate ν)) ν = cmpMeanRealMeasure 2 ν := by
    rw [cmpRealMeasure_def, ← burdenMeanRealMeasure_def, ← cmpMeanRealMeasure_def]
  dsimp only
  rw [h1, h2, h3]
  exact ⟨hφ₁_pos, hφ₁₂, hφ₂₃, hp1, hp2, hg1, hg2⟩

end NonMonotonicityAndIncomparability

end Papers.arxiv_2607_21931
