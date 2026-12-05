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

public import PaperLib.Probability.ConvexOrder.DiscreteTwoCrossing
public import PaperLib.Probability.ConvexOrder.Lorenz
public import Papers.arxiv_2607_21931.Model

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Convex and Lorenz Ordering of Parasite Burden Distributions

This module formalizes Section 2.2 of Madison Carlton and Ross McVinish, "Lorenz and convex
ordering of parasite burden distributions with density-dependent deaths" (`arXiv:2607.21931`):

1. **General convex and Lorenz ordering in the death-rate sequence (`thm:cx_order`)**:
   * `Papers.arxiv_2607_21931.burdenMeanRealMeasure_convexOrder_of_ratio_antitone`,
     `Papers.arxiv_2607_21931.burdenMeanRealMeasure_lorenzOrder_of_ratio_antitone`, and
     `Papers.arxiv_2607_21931.burdenMeanRealMeasure_convexOrder_of_isPositiveDensityDependent`:
     if `m ↦ σ₂ m / σ₁ m` is antitone on `{m : ℕ | 1 ≤ m}`, then the mean-parametrised
     stationary parasite burden distributions with common mean `μ > 0` satisfy
     `ConvexOrder (burdenMeanRealMeasure μ σ₁) (burdenMeanRealMeasure μ σ₂)` and
     `LorenzOrder (burdenMeanRealMeasure μ σ₁) (burdenMeanRealMeasure μ σ₂)`.
2. **Comparison with the Poisson distribution (`cor:cx_order`)**:
   * `Papers.arxiv_2607_21931.burdenMeanRealMeasure_convexOrder_poisson` and
     `Papers.arxiv_2607_21931.burdenMeanRealMeasure_lorenzOrder_poisson`: every positive
     density-dependent death-rate sequence yields a mean-parametrised burden distribution
     preceding the equal-mean Poisson distribution in convex and Lorenz order.
3. **Conway–Maxwell–Poisson ordering**:
   * `Papers.arxiv_2607_21931.cmpMeanRealMeasure_convexOrder_of_le`,
     `Papers.arxiv_2607_21931.cmpMeanRealMeasure_lorenzOrder_of_le`,
     `Papers.arxiv_2607_21931.cmpMeanRealMeasure_convexOrder_poisson`, and
     `Papers.arxiv_2607_21931.poisson_convexOrder_cmpMeanRealMeasure`: monotonic decrease of the
     mean-parametrised Conway–Maxwell–Poisson distribution in `ν > 0`, and bidirectional
     comparison with the Poisson distribution across `ν ≥ 1` and `0 < ν ≤ 1`.
4. **Discrete Bessel ordering and index monotonicity**:
   * `Papers.arxiv_2607_21931.besselMeanRealMeasure_convexOrder_of_le`,
     `Papers.arxiv_2607_21931.besselMeanRealMeasure_lorenzOrder_of_le`,
     `Papers.arxiv_2607_21931.besselMeanRealMeasure_convexOrder_poisson`, and
     `Papers.arxiv_2607_21931.besselMeanRealMeasure_lorenzOrder_poisson`: monotonic increase of
     the mean-parametrised discrete Bessel distribution in `ν > -1` and dominance by the Poisson
     distribution.
   * `Papers.arxiv_2607_21931.giniIndex_cmpMeanRealMeasure_anti`,
     `Papers.arxiv_2607_21931.pietraIndex_cmpMeanRealMeasure_anti`,
     `Papers.arxiv_2607_21931.giniIndex_besselMeanRealMeasure_mono`, and
     `Papers.arxiv_2607_21931.pietraIndex_besselMeanRealMeasure_mono`: monotonicity of the Gini
     and Pietra indices in `ν` at fixed mean `μ > 0`.
5. **Intended-domain non-vacuity and strictness witnesses**:
   * `Papers.arxiv_2607_21931.cmpMeanRealMeasure_one_six_ne_one`,
     `Papers.arxiv_2607_21931.not_convexOrder_cmpMeanRealMeasure_one_one_six`,
     `Papers.arxiv_2607_21931.exists_ne_cmpMeanRealMeasure_convexOrder`,
     `Papers.arxiv_2607_21931.besselMeanRealMeasure_one_zero_convexOrder_poisson`,
     `Papers.arxiv_2607_21931.exists_isPositiveDensityDependent_cmp_bessel`, and
     `Papers.arxiv_2607_21931.exists_ne_besselMeanRealMeasure_poisson_convexOrder`: concrete
     witnesses at `μ = 1` establishing distinctness, non-reversibility via zero-atom
     monotonicity, and joint satisfiability of positive density dependence.

## Source correspondence

* Section 2.2 (`thm:cx_order`):
  `burdenMeanRealMeasure_convexOrder_of_ratio_antitone`,
  `burdenMeanRealMeasure_lorenzOrder_of_ratio_antitone`,
  `burdenMeanRealMeasure_convexOrder_of_isPositiveDensityDependent`,
  `burdenMeanRealMeasure_lorenzOrder_of_isPositiveDensityDependent`.
* Section 2.2 (`cor:cx_order`):
  `burdenMeanRealMeasure_convexOrder_poisson`,
  `burdenMeanRealMeasure_lorenzOrder_poisson`.
* Section 2.2 (Conway–Maxwell–Poisson ordering example):
  `cmpMeanRealMeasure_convexOrder_of_le`, `cmpMeanRealMeasure_lorenzOrder_of_le`,
  `cmpMeanRealMeasure_convexOrder_poisson`, `poisson_convexOrder_cmpMeanRealMeasure`,
  `cmpMeanRealMeasure_lorenzOrder_poisson`, `poisson_lorenzOrder_cmpMeanRealMeasure`,
  `giniIndex_cmpMeanRealMeasure_anti`, `pietraIndex_cmpMeanRealMeasure_anti`.
* Section 2.2 (discrete Bessel ordering example):
  `besselMeanRealMeasure_convexOrder_of_le`, `besselMeanRealMeasure_lorenzOrder_of_le`,
  `besselMeanRealMeasure_convexOrder_poisson`, `besselMeanRealMeasure_lorenzOrder_poisson`,
  `giniIndex_besselMeanRealMeasure_mono`, `pietraIndex_besselMeanRealMeasure_mono`.

## Formalization Notes

See `README.md#formalization-notes` (Section 2.1 mean upper bound at `Arxiv_version.tex`,
line 119).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2607_21931

/-! ### General convex and Lorenz ordering in the death-rate sequence -/

section GeneralOrdering

/-- **Convex ordering of mean-parametrised parasite burden distributions**: if `σ₁` and `σ₂`
are admissible death-rate sequences such that `m ↦ σ₂ m / σ₁ m` is antitone on `{m : ℕ | 1 ≤ m}`,
then for every target mean `μ > 0`, `burdenMeanRealMeasure μ σ₁` precedes
`burdenMeanRealMeasure μ σ₂` in `ProbabilityTheory.ConvexOrder`. -/
theorem burdenMeanRealMeasure_convexOrder_of_ratio_antitone
    {μ : ℝ} (hμ : 0 < μ) {σ₁ σ₂ : ℕ → ℝ}
    (hσ₁ : IsAdmissibleDeathRate σ₁) (hσ₂ : IsAdmissibleDeathRate σ₂)
    (hratio : AntitoneOn (fun m : ℕ ↦ σ₂ m / σ₁ m) (Set.Ici 1)) :
    ConvexOrder (burdenMeanRealMeasure μ σ₁) (burdenMeanRealMeasure μ σ₂) := by
  let φ₁ : ℝ := invRate μ σ₁
  let φ₂ : ℝ := invRate μ σ₂
  have hφ₁ : 0 < φ₁ := invRate_pos hμ hσ₁
  have hφ₂ : 0 < φ₂ := invRate_pos hμ hσ₂
  have hp₁ : IsProbabilityMeasure (burdenMeasure φ₁ σ₁) :=
    isProbabilityMeasure_burdenMeasure hφ₁.le hσ₁
  have hp₂ : IsProbabilityMeasure (burdenMeasure φ₂ σ₂) :=
    isProbabilityMeasure_burdenMeasure hφ₂.le hσ₂
  have hpos₁ : ∀ m : ℕ, 0 < (burdenMeasure φ₁ σ₁).real {m} := fun m ↦ by
    rw [burdenMeasure_real_singleton hφ₁.le hσ₁ m]
    exact burdenPMF_pos hφ₁ hσ₁ m
  have hpos₂ : ∀ m : ℕ, 0 < (burdenMeasure φ₂ σ₂).real {m} := fun m ↦ by
    rw [burdenMeasure_real_singleton hφ₂.le hσ₂ m]
    exact burdenPMF_pos hφ₂ hσ₂ m
  have hmean₁ : Summable (fun m : ℕ ↦ (m : ℝ) * (burdenMeasure φ₁ σ₁).real {m}) := by
    simpa only [burdenMeasure_real_singleton hφ₁.le hσ₁] using
      summable_natCast_mul_burdenPMF hφ₁.le hσ₁
  have hmean₂ : Summable (fun m : ℕ ↦ (m : ℝ) * (burdenMeasure φ₂ σ₂).real {m}) := by
    simpa only [burdenMeasure_real_singleton hφ₂.le hσ₂] using
      summable_natCast_mul_burdenPMF hφ₂.le hσ₂
  have hmean_eq :
      ∑' m : ℕ, (m : ℝ) * (burdenMeasure φ₁ σ₁).real {m} =
        ∑' m : ℕ, (m : ℝ) * (burdenMeasure φ₂ σ₂).real {m} := by
    simp only [burdenMeasure_real_singleton hφ₁.le hσ₁, burdenMeasure_real_singleton hφ₂.le hσ₂,
      ← burdenMean_def]
    rw [burdenMean_invRate hμ hσ₁, burdenMean_invRate hμ hσ₂]
  have hr_pos : ∀ m : ℕ, 0 < burdenPMF φ₂ σ₂ m / burdenPMF φ₁ σ₁ m := fun m ↦
    div_pos (burdenPMF_pos hφ₂ hσ₂ m) (burdenPMF_pos hφ₁ hσ₁ m)
  have hr_step : ∀ m : ℕ,
      (burdenPMF φ₂ σ₂ (m + 1) / burdenPMF φ₁ σ₁ (m + 1)) /
          (burdenPMF φ₂ σ₂ m / burdenPMF φ₁ σ₁ m) =
        (φ₂ / φ₁) * (σ₁ (m + 1) / σ₂ (m + 1)) := by
    intro m
    have hZ₁ : normConst φ₁ σ₁ ≠ 0 := (normConst_pos hφ₁.le hσ₁).ne'
    have hZ₂ : normConst φ₂ σ₂ ≠ 0 := (normConst_pos hφ₂.le hσ₂).ne'
    have hw₁ : burdenWeight φ₁ σ₁ m ≠ 0 := (burdenWeight_pos hφ₁ hσ₁ m).ne'
    have hw₂ : burdenWeight φ₂ σ₂ m ≠ 0 := (burdenWeight_pos hφ₂ hσ₂ m).ne'
    have hs₁ : σ₁ (m + 1) ≠ 0 := (hσ₁.pos_of_one_le (Nat.le_add_left 1 m)).ne'
    have hs₂ : σ₂ (m + 1) ≠ 0 := (hσ₂.pos_of_one_le (Nat.le_add_left 1 m)).ne'
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [burdenPMF_apply, burdenPMF_apply, burdenPMF_apply, burdenPMF_apply,
      burdenWeight_succ, burdenWeight_succ]
    field_simp [hZ₁, hZ₂, hw₁, hw₂, hs₁, hs₂, hm1, hφ₁.ne', hφ₂.ne']
  have hlog :
      IsLogConvexSeq
        (fun m : ℕ ↦ (burdenMeasure φ₂ σ₂).real {m} / (burdenMeasure φ₁ σ₁).real {m}) := by
    simp only [burdenMeasure_real_singleton hφ₁.le hσ₁, burdenMeasure_real_singleton hφ₂.le hσ₂]
    rw [isLogConvexSeq_iff]
    refine ⟨fun m ↦ (hr_pos m).le, fun m ↦ ?_⟩
    have hm1_mem : m + 1 ∈ Set.Ici 1 := Nat.le_add_left 1 m
    have hm2_mem : m + 2 ∈ Set.Ici 1 := Nat.le_add_left 1 (m + 1)
    have hanti : σ₂ (m + 2) / σ₁ (m + 2) ≤ σ₂ (m + 1) / σ₁ (m + 1) :=
      hratio hm1_mem hm2_mem (Nat.le_succ (m + 1))
    have hpos_m2 : 0 < σ₂ (m + 2) / σ₁ (m + 2) :=
      div_pos (hσ₂.pos_of_one_le hm2_mem) (hσ₁.pos_of_one_le hm2_mem)
    have hinv_le : σ₁ (m + 1) / σ₂ (m + 1) ≤ σ₁ (m + 2) / σ₂ (m + 2) := by
      rw [← inv_div (σ₂ (m + 1)) (σ₁ (m + 1)), ← inv_div (σ₂ (m + 2)) (σ₁ (m + 2))]
      exact inv_anti₀ hpos_m2 hanti
    have hstep_le :
        (burdenPMF φ₂ σ₂ (m + 1) / burdenPMF φ₁ σ₁ (m + 1)) /
            (burdenPMF φ₂ σ₂ m / burdenPMF φ₁ σ₁ m) ≤
          (burdenPMF φ₂ σ₂ (m + 2) / burdenPMF φ₁ σ₁ (m + 2)) /
            (burdenPMF φ₂ σ₂ (m + 1) / burdenPMF φ₁ σ₁ (m + 1)) := by
      rw [hr_step m, hr_step (m + 1)]
      exact mul_le_mul_of_nonneg_left hinv_le (div_pos hφ₂ hφ₁).le
    rw [div_le_div_iff₀ (hr_pos m) (hr_pos (m + 1))] at hstep_le
    simpa only [sq, mul_comm] using hstep_le
  rw [burdenMeanRealMeasure_def, burdenRealMeasure_def,
    burdenMeanRealMeasure_def, burdenRealMeasure_def]
  exact convexOrder_map_natCast_of_logConvex_ratio hpos₁ hpos₂ hmean₁ hmean₂ hmean_eq hlog

/-- **Lorenz ordering of mean-parametrised parasite burden distributions**: if `σ₁` and `σ₂`
are admissible death-rate sequences such that `m ↦ σ₂ m / σ₁ m` is antitone on `{m : ℕ | 1 ≤ m}`,
then for every target mean `μ > 0`, `burdenMeanRealMeasure μ σ₁` precedes
`burdenMeanRealMeasure μ σ₂` in `ProbabilityTheory.LorenzOrder`. -/
theorem burdenMeanRealMeasure_lorenzOrder_of_ratio_antitone
    {μ : ℝ} (hμ : 0 < μ) {σ₁ σ₂ : ℕ → ℝ}
    (hσ₁ : IsAdmissibleDeathRate σ₁) (hσ₂ : IsAdmissibleDeathRate σ₂)
    (hratio : AntitoneOn (fun m : ℕ ↦ σ₂ m / σ₁ m) (Set.Ici 1)) :
    LorenzOrder (burdenMeanRealMeasure μ σ₁) (burdenMeanRealMeasure μ σ₂) := by
  refine (burdenMeanRealMeasure_convexOrder_of_ratio_antitone hμ hσ₁ hσ₂ hratio).lorenzOrder
    (ae_nonneg_burdenMeanRealMeasure μ σ₁) (ae_nonneg_burdenMeanRealMeasure μ σ₂) ?_
  rw [integral_id_burdenMeanRealMeasure hμ hσ₁]
  exact hμ

/-- **Convex ordering under positive density dependence**: specialization of
`burdenMeanRealMeasure_convexOrder_of_ratio_antitone` to positive density-dependent death-rate
sequences `σ₁` and `σ₂`. -/
theorem burdenMeanRealMeasure_convexOrder_of_isPositiveDensityDependent
    {μ : ℝ} (hμ : 0 < μ) {σ₁ σ₂ : ℕ → ℝ}
    (hσ₁ : IsPositiveDensityDependent σ₁) (hσ₂ : IsPositiveDensityDependent σ₂)
    (hratio : AntitoneOn (fun m : ℕ ↦ σ₂ m / σ₁ m) (Set.Ici 1)) :
    ConvexOrder (burdenMeanRealMeasure μ σ₁) (burdenMeanRealMeasure μ σ₂) :=
  burdenMeanRealMeasure_convexOrder_of_ratio_antitone hμ
    hσ₁.isAdmissibleDeathRate hσ₂.isAdmissibleDeathRate hratio

/-- **Lorenz ordering under positive density dependence**: specialization of
`burdenMeanRealMeasure_lorenzOrder_of_ratio_antitone` to positive density-dependent death-rate
sequences `σ₁` and `σ₂`. -/
theorem burdenMeanRealMeasure_lorenzOrder_of_isPositiveDensityDependent
    {μ : ℝ} (hμ : 0 < μ) {σ₁ σ₂ : ℕ → ℝ}
    (hσ₁ : IsPositiveDensityDependent σ₁) (hσ₂ : IsPositiveDensityDependent σ₂)
    (hratio : AntitoneOn (fun m : ℕ ↦ σ₂ m / σ₁ m) (Set.Ici 1)) :
    LorenzOrder (burdenMeanRealMeasure μ σ₁) (burdenMeanRealMeasure μ σ₂) :=
  burdenMeanRealMeasure_lorenzOrder_of_ratio_antitone hμ
    hσ₁.isAdmissibleDeathRate hσ₂.isAdmissibleDeathRate hratio

end GeneralOrdering

/-! ### Comparison with the Poisson distribution -/

section PoissonComparison

private lemma cmpMeanRealMeasure_one_eq_map_poissonMeasure {μ : ℝ} (hμ : 0 < μ) :
    cmpMeanRealMeasure μ 1 = (poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast := by
  rw [cmpMeanRealMeasure_def, burdenMeanRealMeasure_def, burdenRealMeasure_def,
    ← burdenMeanMeasure_def, ← cmpMeanMeasure_def, cmpMeanMeasure_one_eq_poissonMeasure hμ]

private lemma antitoneOn_cmpRate_one_div {σ : ℕ → ℝ} (hσ : IsPositiveDensityDependent σ) :
    AntitoneOn (fun m : ℕ ↦ cmpRate 1 m / σ m) (Set.Ici 1) := by
  intro a ha b hb hab
  have hmono : MonotoneOn σ (Set.Ici 1) := (isPositiveDensityDependent_iff.mp hσ).2
  dsimp only
  rw [cmpRate_one, cmpRate_one]
  exact one_div_le_one_div_of_le (hσ.pos_of_one_le ha) (hmono ha hb hab)

/-- **Poisson upper bound in convex order**: for any positive density-dependent death-rate sequence
`σ` and any target mean `μ > 0`, `burdenMeanRealMeasure μ σ` precedes the equal-mean Poisson
distribution `(poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast` in `ProbabilityTheory.ConvexOrder`. -/
theorem burdenMeanRealMeasure_convexOrder_poisson
    {μ : ℝ} (hμ : 0 < μ) {σ : ℕ → ℝ} (hσ : IsPositiveDensityDependent σ) :
    ConvexOrder (burdenMeanRealMeasure μ σ) ((poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast) := by
  have hcx := burdenMeanRealMeasure_convexOrder_of_ratio_antitone hμ
    hσ.isAdmissibleDeathRate (isAdmissibleDeathRate_cmpRate zero_lt_one)
    (antitoneOn_cmpRate_one_div hσ)
  rwa [← cmpMeanRealMeasure_def, cmpMeanRealMeasure_one_eq_map_poissonMeasure hμ] at hcx

/-- **Poisson upper bound in Lorenz order**: for any positive density-dependent death-rate sequence
`σ` and any target mean `μ > 0`, `burdenMeanRealMeasure μ σ` precedes the equal-mean Poisson
distribution `(poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast` in `ProbabilityTheory.LorenzOrder`. -/
theorem burdenMeanRealMeasure_lorenzOrder_poisson
    {μ : ℝ} (hμ : 0 < μ) {σ : ℕ → ℝ} (hσ : IsPositiveDensityDependent σ) :
    LorenzOrder (burdenMeanRealMeasure μ σ) ((poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast) := by
  have hlorenz := burdenMeanRealMeasure_lorenzOrder_of_ratio_antitone hμ
    hσ.isAdmissibleDeathRate (isAdmissibleDeathRate_cmpRate zero_lt_one)
    (antitoneOn_cmpRate_one_div hσ)
  rwa [← cmpMeanRealMeasure_def, cmpMeanRealMeasure_one_eq_map_poissonMeasure hμ] at hlorenz

end PoissonComparison

/-! ### Example 3: Conway–Maxwell–Poisson convex and Lorenz ordering -/

section ConwayMaxwellPoissonOrdering

private lemma antitoneOn_cmpRate_div {ν₁ ν₂ : ℝ} (hν : ν₂ ≤ ν₁) :
    AntitoneOn (fun m : ℕ ↦ cmpRate ν₂ m / cmpRate ν₁ m) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsub_eq : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) →
      cmpRate ν₂ m / cmpRate ν₁ m = ((m : ℝ) ^ (ν₁ - ν₂))⁻¹ := fun m hm ↦ by
    rw [cmpRate_apply, cmpRate_apply, ← Real.rpow_sub hm, ← Real.rpow_neg hm.le]
    congr 1
    ring
  dsimp only
  rw [hsub_eq a ha_pos, hsub_eq b hb_pos]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _)
    (Real.rpow_le_rpow ha_pos.le (Nat.cast_le.mpr hab) (sub_nonneg.mpr hν))

/-- **Conway–Maxwell–Poisson convex ordering in `ν`**: for `μ > 0` and `0 < ν₂ ≤ ν₁`,
`cmpMeanRealMeasure μ ν₁` precedes `cmpMeanRealMeasure μ ν₂` in `ProbabilityTheory.ConvexOrder`.
-/
theorem cmpMeanRealMeasure_convexOrder_of_le
    {μ ν₁ ν₂ : ℝ} (hμ : 0 < μ) (hν₂ : 0 < ν₂) (hν : ν₂ ≤ ν₁) :
    ConvexOrder (cmpMeanRealMeasure μ ν₁) (cmpMeanRealMeasure μ ν₂) := by
  rw [cmpMeanRealMeasure_def, cmpMeanRealMeasure_def]
  exact burdenMeanRealMeasure_convexOrder_of_ratio_antitone hμ
    (isAdmissibleDeathRate_cmpRate (hν₂.trans_le hν))
    (isAdmissibleDeathRate_cmpRate hν₂)
    (antitoneOn_cmpRate_div hν)

/-- **Conway–Maxwell–Poisson Lorenz ordering in `ν`**: for `μ > 0` and `0 < ν₂ ≤ ν₁`,
`cmpMeanRealMeasure μ ν₁` precedes `cmpMeanRealMeasure μ ν₂` in `ProbabilityTheory.LorenzOrder`.
-/
theorem cmpMeanRealMeasure_lorenzOrder_of_le
    {μ ν₁ ν₂ : ℝ} (hμ : 0 < μ) (hν₂ : 0 < ν₂) (hν : ν₂ ≤ ν₁) :
    LorenzOrder (cmpMeanRealMeasure μ ν₁) (cmpMeanRealMeasure μ ν₂) := by
  rw [cmpMeanRealMeasure_def, cmpMeanRealMeasure_def]
  exact burdenMeanRealMeasure_lorenzOrder_of_ratio_antitone hμ
    (isAdmissibleDeathRate_cmpRate (hν₂.trans_le hν))
    (isAdmissibleDeathRate_cmpRate hν₂)
    (antitoneOn_cmpRate_div hν)

/-- **Conway–Maxwell–Poisson vs Poisson for `ν ≥ 1` (convex order)**: under-dispersed
Conway–Maxwell–Poisson laws (`ν ≥ 1`) precede the equal-mean Poisson distribution in
`ProbabilityTheory.ConvexOrder`. -/
theorem cmpMeanRealMeasure_convexOrder_poisson
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 1 ≤ ν) :
    ConvexOrder (cmpMeanRealMeasure μ ν) ((poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast) := by
  rw [← cmpMeanRealMeasure_one_eq_map_poissonMeasure hμ]
  exact cmpMeanRealMeasure_convexOrder_of_le hμ zero_lt_one hν

/-- **Poisson vs Conway–Maxwell–Poisson for `0 < ν ≤ 1` (convex order)**: the Poisson distribution
precedes over-dispersed Conway–Maxwell–Poisson laws (`0 < ν ≤ 1`) of the same mean `μ > 0` in
`ProbabilityTheory.ConvexOrder`. -/
theorem poisson_convexOrder_cmpMeanRealMeasure
    {μ ν : ℝ} (hμ : 0 < μ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ConvexOrder ((poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast) (cmpMeanRealMeasure μ ν) := by
  rw [← cmpMeanRealMeasure_one_eq_map_poissonMeasure hμ]
  exact cmpMeanRealMeasure_convexOrder_of_le hμ hν0 hν1

/-- **Conway–Maxwell–Poisson vs Poisson for `ν ≥ 1` (Lorenz order)**: under-dispersed
Conway–Maxwell–Poisson laws (`ν ≥ 1`) precede the equal-mean Poisson distribution in
`ProbabilityTheory.LorenzOrder`. -/
theorem cmpMeanRealMeasure_lorenzOrder_poisson
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 1 ≤ ν) :
    LorenzOrder (cmpMeanRealMeasure μ ν) ((poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast) := by
  rw [← cmpMeanRealMeasure_one_eq_map_poissonMeasure hμ]
  exact cmpMeanRealMeasure_lorenzOrder_of_le hμ zero_lt_one hν

/-- **Poisson vs Conway–Maxwell–Poisson for `0 < ν ≤ 1` (Lorenz order)**: the Poisson distribution
precedes over-dispersed Conway–Maxwell–Poisson laws (`0 < ν ≤ 1`) of the same mean `μ > 0` in
`ProbabilityTheory.LorenzOrder`. -/
theorem poisson_lorenzOrder_cmpMeanRealMeasure
    {μ ν : ℝ} (hμ : 0 < μ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    LorenzOrder ((poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast) (cmpMeanRealMeasure μ ν) := by
  rw [← cmpMeanRealMeasure_one_eq_map_poissonMeasure hμ]
  exact cmpMeanRealMeasure_lorenzOrder_of_le hμ hν0 hν1

end ConwayMaxwellPoissonOrdering

/-! ### Example 4: Discrete Bessel convex and Lorenz ordering -/

section DiscreteBesselOrdering

private lemma antitoneOn_besselRate_div {ν₁ ν₂ : ℝ} (hν₁ : -1 < ν₁) (hν : ν₁ ≤ ν₂) :
    AntitoneOn (fun m : ℕ ↦ besselRate ν₂ m / besselRate ν₁ m) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have ha_pos : (0 : ℝ) < ν₁ + (a : ℝ) := by linarith
  have hab_le : ν₁ + (a : ℝ) ≤ ν₁ + (b : ℝ) := by
    linarith [Nat.cast_le (α := ℝ).mpr hab]
  have hdiv_eq : ∀ m : ℕ, 1 ≤ m →
      besselRate ν₂ m / besselRate ν₁ m = 1 + (ν₂ - ν₁) / (ν₁ + (m : ℝ)) := fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hm_ne : ν₁ + (m : ℝ) ≠ 0 := by linarith
    rw [besselRate_apply, besselRate_apply]
    field_simp [hm_ne]
    ring
  dsimp only
  rw [hdiv_eq a ha, hdiv_eq b hb]
  exact add_le_add_right (div_le_div_of_nonneg_left (sub_nonneg.mpr hν) ha_pos hab_le) 1

/-- **Discrete Bessel convex ordering in `ν`**: for `μ > 0` and `-1 < ν₁ ≤ ν₂`,
`besselMeanRealMeasure μ ν₁` precedes `besselMeanRealMeasure μ ν₂` in
`ProbabilityTheory.ConvexOrder`. -/
theorem besselMeanRealMeasure_convexOrder_of_le
    {μ ν₁ ν₂ : ℝ} (hμ : 0 < μ) (hν₁ : -1 < ν₁) (hν : ν₁ ≤ ν₂) :
    ConvexOrder (besselMeanRealMeasure μ ν₁) (besselMeanRealMeasure μ ν₂) := by
  rw [besselMeanRealMeasure_def, besselMeanRealMeasure_def]
  exact burdenMeanRealMeasure_convexOrder_of_ratio_antitone hμ
    (isAdmissibleDeathRate_besselRate hν₁)
    (isAdmissibleDeathRate_besselRate (hν₁.trans_le hν))
    (antitoneOn_besselRate_div hν₁ hν)

/-- **Discrete Bessel Lorenz ordering in `ν`**: for `μ > 0` and `-1 < ν₁ ≤ ν₂`,
`besselMeanRealMeasure μ ν₁` precedes `besselMeanRealMeasure μ ν₂` in
`ProbabilityTheory.LorenzOrder`. -/
theorem besselMeanRealMeasure_lorenzOrder_of_le
    {μ ν₁ ν₂ : ℝ} (hμ : 0 < μ) (hν₁ : -1 < ν₁) (hν : ν₁ ≤ ν₂) :
    LorenzOrder (besselMeanRealMeasure μ ν₁) (besselMeanRealMeasure μ ν₂) := by
  rw [besselMeanRealMeasure_def, besselMeanRealMeasure_def]
  exact burdenMeanRealMeasure_lorenzOrder_of_ratio_antitone hμ
    (isAdmissibleDeathRate_besselRate hν₁)
    (isAdmissibleDeathRate_besselRate (hν₁.trans_le hν))
    (antitoneOn_besselRate_div hν₁ hν)

/-- **Discrete Bessel vs Poisson (convex order)**: for every `μ > 0` and `ν > -1`,
`besselMeanRealMeasure μ ν` precedes the equal-mean Poisson distribution
`(poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast` in `ProbabilityTheory.ConvexOrder`. -/
theorem besselMeanRealMeasure_convexOrder_poisson
    {μ ν : ℝ} (hμ : 0 < μ) (hν : -1 < ν) :
    ConvexOrder (besselMeanRealMeasure μ ν) ((poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast) := by
  rw [besselMeanRealMeasure_def]
  exact burdenMeanRealMeasure_convexOrder_poisson hμ (isPositiveDensityDependent_besselRate hν)

/-- **Discrete Bessel vs Poisson (Lorenz order)**: for every `μ > 0` and `ν > -1`,
`besselMeanRealMeasure μ ν` precedes the equal-mean Poisson distribution
`(poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast` in `ProbabilityTheory.LorenzOrder`. -/
theorem besselMeanRealMeasure_lorenzOrder_poisson
    {μ ν : ℝ} (hμ : 0 < μ) (hν : -1 < ν) :
    LorenzOrder (besselMeanRealMeasure μ ν) ((poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast) := by
  rw [besselMeanRealMeasure_def]
  exact burdenMeanRealMeasure_lorenzOrder_poisson hμ (isPositiveDensityDependent_besselRate hν)

/-- For fixed mean `μ > 0`, the Gini index of `cmpMeanRealMeasure μ ν` is decreasing in
`ν > 0`. -/
theorem giniIndex_cmpMeanRealMeasure_anti
    {μ ν₁ ν₂ : ℝ} (hμ : 0 < μ) (hν₂ : 0 < ν₂) (hν : ν₂ ≤ ν₁) :
    giniIndex (cmpMeanRealMeasure μ ν₁) ≤ giniIndex (cmpMeanRealMeasure μ ν₂) :=
  (cmpMeanRealMeasure_lorenzOrder_of_le hμ hν₂ hν).giniIndex_le

/-- For fixed mean `μ > 0`, the Pietra index of `cmpMeanRealMeasure μ ν` is decreasing in
`ν > 0`. -/
theorem pietraIndex_cmpMeanRealMeasure_anti
    {μ ν₁ ν₂ : ℝ} (hμ : 0 < μ) (hν₂ : 0 < ν₂) (hν : ν₂ ≤ ν₁) :
    pietraIndex (cmpMeanRealMeasure μ ν₁) ≤ pietraIndex (cmpMeanRealMeasure μ ν₂) :=
  (cmpMeanRealMeasure_lorenzOrder_of_le hμ hν₂ hν).pietraIndex_le

/-- For fixed mean `μ > 0`, the Gini index of `besselMeanRealMeasure μ ν` is increasing in
`ν > -1`. -/
theorem giniIndex_besselMeanRealMeasure_mono
    {μ ν₁ ν₂ : ℝ} (hμ : 0 < μ) (hν₁ : -1 < ν₁) (hν : ν₁ ≤ ν₂) :
    giniIndex (besselMeanRealMeasure μ ν₁) ≤ giniIndex (besselMeanRealMeasure μ ν₂) :=
  (besselMeanRealMeasure_lorenzOrder_of_le hμ hν₁ hν).giniIndex_le

/-- For fixed mean `μ > 0`, the Pietra index of `besselMeanRealMeasure μ ν` is increasing in
`ν > -1`. -/
theorem pietraIndex_besselMeanRealMeasure_mono
    {μ ν₁ ν₂ : ℝ} (hμ : 0 < μ) (hν₁ : -1 < ν₁) (hν : ν₁ ≤ ν₂) :
    pietraIndex (besselMeanRealMeasure μ ν₁) ≤ pietraIndex (besselMeanRealMeasure μ ν₂) :=
  (besselMeanRealMeasure_lorenzOrder_of_le hμ hν₁ hν).pietraIndex_le

end DiscreteBesselOrdering

/-! ### Intended-domain non-vacuity and strictness witnesses -/

section Witnesses

private lemma burdenMeanRealMeasure_real_singleton_zero
    {μ : ℝ} (hμ : 0 < μ) {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) :
    (burdenMeanRealMeasure μ σ).real {(0 : ℝ)} = 1 / normConst (invRate μ σ) σ := by
  have hφ : 0 < invRate μ σ := invRate_pos hμ hσ
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(0 : ℝ)} = {(0 : ℕ)} := by
    ext m
    simp
  rw [burdenMeanRealMeasure_def, measureReal_def,
    burdenRealMeasure_apply _ _ (measurableSet_singleton (0 : ℝ)), hpre,
    burdenMeasure_singleton, burdenPMF_zero,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (normConst_pos hφ.le hσ).le)]

private lemma normConst_cmpRate_one (φ : ℝ) :
    normConst φ (cmpRate 1) = Real.exp φ := by
  rw [normConst_def, Real.exp_eq_exp_ℝ]
  refine (tsum_congr fun m ↦ ?_).trans (NormedSpace.expSeries_div_hasSum_exp φ).tsum_eq
  rw [burdenWeight_cmpRate, Real.rpow_one]

private lemma tsum_le_two_mul_of_step_half {a : ℕ → ℝ}
    (ha_sum : Summable a) {c : ℝ} (ha0 : a 0 ≤ c)
    (hstep : ∀ k, a (k + 1) ≤ (1 / 2 : ℝ) * a k) :
    ∑' k : ℕ, a k ≤ 2 * c := by
  have hle : ∀ k : ℕ, a k ≤ c * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simpa using ha0
    | succ k ih =>
      calc a (k + 1)
          ≤ (1 / 2 : ℝ) * a k := hstep k
        _ ≤ (1 / 2 : ℝ) * (c * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = c * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hgeom : HasSum (fun k : ℕ ↦ c * (1 / 2 : ℝ) ^ k) (2 * c) := by
    have h := summable_geometric_two.hasSum.mul_left c
    rwa [tsum_geometric_two, mul_comm] at h
  exact (ha_sum.tsum_le_tsum hle hgeom.summable).trans_eq hgeom.tsum_eq

private lemma lt_invRate_of_burdenMean_lt_one {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) (hmean : burdenMean φ₀ σ < 1) :
    φ₀ < invRate 1 σ := by
  have hφ₁ : 0 < invRate 1 σ := invRate_pos zero_lt_one hσ
  by_contra hle
  push Not at hle
  have hmono := (strictMonoOn_burdenMean hσ).monotoneOn
  have h1_le : 1 ≤ burdenMean φ₀ σ := by
    calc (1 : ℝ) = burdenMean (invRate 1 σ) σ := (burdenMean_invRate zero_lt_one hσ).symm
      _ ≤ burdenMean φ₀ σ := hmono hφ₁ hφ₀ hle
  linarith

private lemma not_convexOrder_of_measureReal_singleton_zero_lt
    {μ ν : Measure ℝ} (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y)
    (hν_pos : 0 < ∫ y, y ∂ν) (h0 : μ.real {(0 : ℝ)} < ν.real {(0 : ℝ)}) :
    μ ≠ ν ∧ ¬ ConvexOrder ν μ := by
  refine ⟨fun heq ↦ ?_, fun hrev ↦ ?_⟩
  · rw [heq] at h0
    exact lt_irrefl _ h0
  · have hlorenz : LorenzOrder ν μ := hrev.lorenzOrder hν_nn hμ_nn hν_pos
    have hle : ν.real {(0 : ℝ)} ≤ μ.real {(0 : ℝ)} := hlorenz.measureReal_singleton_zero_le
    linarith

private lemma three_lt_normConst_invRate_cmpRate_six :
    3 < normConst (invRate 1 (cmpRate 6)) (cmpRate 6) := by
  have hσ₆ : IsAdmissibleDeathRate (cmpRate 6) := isAdmissibleDeathRate_cmpRate (by norm_num)
  have h2_nn : (0 : ℝ) ≤ 2 := by norm_num
  have hbw6 : ∀ m : ℕ, burdenWeight 2 (cmpRate 6) m = (2 : ℝ) ^ m / ((m.factorial : ℝ) ^ 6) :=
    fun m ↦ by
      rw [burdenWeight_cmpRate, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hZ2_ge : (49 / 16 : ℝ) ≤ normConst 2 (cmpRate 6) := by
    have hsum := (summable_burdenWeight h2_nn hσ₆).sum_le_tsum (Finset.range 3)
      (fun m _ ↦ burdenWeight_nonneg h2_nn hσ₆ m)
    rw [← normConst_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      at hsum
    simp only [hbw6] at hsum
    linarith [show (49 / 16 : ℝ) =
      (2 : ℝ) ^ 0 / ((Nat.factorial 0 : ℝ) ^ 6) +
        (2 : ℝ) ^ 1 / ((Nat.factorial 1 : ℝ) ^ 6) +
        (2 : ℝ) ^ 2 / ((Nat.factorial 2 : ℝ) ^ 6) by norm_num]
  have hnum_le : ∑' m : ℕ, (m : ℝ) * burdenWeight 2 (cmpRate 6) m ≤ 21 / 8 := by
    let f : ℕ → ℝ := fun m ↦ (m : ℝ) * burdenWeight 2 (cmpRate 6) m
    have hf_sum : Summable f := summable_natCast_mul_burdenWeight h2_nn hσ₆
    have hsplit := hf_sum.sum_add_tsum_nat_add 3
    have hhead : ∑ m ∈ Finset.range 3, f m = 17 / 8 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [f, hbw6]
      norm_num
    have htail : ∑' k : ℕ, f (k + 3) ≤ 1 / 2 := by
      have hle_half : ∑' k : ℕ, f (k + 3) ≤ 2 * (1 / 4 : ℝ) := by
        refine tsum_le_two_mul_of_step_half
          ((summable_nat_add_iff 3).mpr hf_sum) ?_ (fun k ↦ ?_)
        · change ((0 + 3 : ℕ) : ℝ) * burdenWeight 2 (cmpRate 6) (0 + 3) ≤ 1 / 4
          simp only [zero_add, hbw6]
          norm_num
        · change ((k + 1 + 3 : ℕ) : ℝ) * burdenWeight 2 (cmpRate 6) ((k + 1) + 3) ≤
            (1 / 2 : ℝ) * (((k + 3 : ℕ) : ℝ) * burdenWeight 2 (cmpRate 6) (k + 3))
          have hk4_pos : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
          have hk4_ge : (4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 4 ≤ k + 4)
          have hk3_ge : (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ k + 3)
          have hcmp4 : cmpRate 6 (k + 4) = ((k + 4 : ℕ) : ℝ) ^ 5 := by
            rw [cmpRate_apply, show (6 : ℝ) - 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hsucc_eq :
              ((k + 4 : ℕ) : ℝ) * burdenWeight 2 (cmpRate 6) ((k + 3) + 1) =
                (2 / ((k + 4 : ℕ) : ℝ) ^ 5) * burdenWeight 2 (cmpRate 6) (k + 3) := by
            rw [burdenWeight_succ, hcmp4]
            field_simp [hk4_pos.ne']
          have hpow_ge : (4 : ℝ) ^ 5 ≤ ((k + 4 : ℕ) : ℝ) ^ 5 :=
            pow_le_pow_left₀ (by norm_num) hk4_ge 5
          have hfac_le : 2 / ((k + 4 : ℕ) : ℝ) ^ 5 ≤ 1 / 2 := by
            have h1 : 2 / ((k + 4 : ℕ) : ℝ) ^ 5 ≤ 2 / (4 : ℝ) ^ 5 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow_ge
            linarith
          have hw_le : burdenWeight 2 (cmpRate 6) (k + 3) ≤
              ((k + 3 : ℕ) : ℝ) * burdenWeight 2 (cmpRate 6) (k + 3) :=
            le_mul_of_one_le_left (burdenWeight_nonneg h2_nn hσ₆ _) hk3_ge
          rw [show (k + 1) + 3 = (k + 3) + 1 by omega, hsucc_eq]
          exact mul_le_mul hfac_le hw_le (burdenWeight_nonneg h2_nn hσ₆ _) (by norm_num)
      linarith
    change ∑' m : ℕ, f m ≤ 21 / 8
    linarith
  have hmean_lt : burdenMean 2 (cmpRate 6) < 1 := by
    rw [burdenMean_eq_tsum_div, div_lt_one (by linarith)]
    linarith
  have h2_lt : (2 : ℝ) < invRate 1 (cmpRate 6) :=
    lt_invRate_of_burdenMean_lt_one (by norm_num) hσ₆ hmean_lt
  have hZ_lt : normConst 2 (cmpRate 6) < normConst (invRate 1 (cmpRate 6)) (cmpRate 6) :=
    strictMonoOn_normConst hσ₆ (by norm_num) (invRate_pos zero_lt_one hσ₆) h2_lt
  linarith

private lemma cmpMeanRealMeasure_one_six_witness :
    cmpMeanRealMeasure 1 6 ≠ cmpMeanRealMeasure 1 1 ∧
      ConvexOrder (cmpMeanRealMeasure 1 6) (cmpMeanRealMeasure 1 1) ∧
      ¬ ConvexOrder (cmpMeanRealMeasure 1 1) (cmpMeanRealMeasure 1 6) := by
  have hσ₆ : IsAdmissibleDeathRate (cmpRate 6) := isAdmissibleDeathRate_cmpRate (by norm_num)
  have hσ₁ : IsAdmissibleDeathRate (cmpRate 1) := isAdmissibleDeathRate_cmpRate zero_lt_one
  have hZ₆ : 3 < normConst (invRate 1 (cmpRate 6)) (cmpRate 6) :=
    three_lt_normConst_invRate_cmpRate_six
  have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hZ₁ : normConst (invRate 1 (cmpRate 1)) (cmpRate 1) = Real.exp 1 := by
    rw [invRate_cmpRate_one zero_lt_one, normConst_cmpRate_one]
  have hzero_lt :
      (cmpMeanRealMeasure 1 6).real {(0 : ℝ)} < (cmpMeanRealMeasure 1 1).real {(0 : ℝ)} := by
    rw [cmpMeanRealMeasure_def, burdenMeanRealMeasure_real_singleton_zero zero_lt_one hσ₆,
      cmpMeanRealMeasure_def, burdenMeanRealMeasure_real_singleton_zero zero_lt_one hσ₁, hZ₁]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (hexp_lt.trans hZ₆)
  have hν_pos : 0 < ∫ y, y ∂(cmpMeanRealMeasure 1 1) := by
    rw [cmpMeanRealMeasure_def, integral_id_burdenMeanRealMeasure zero_lt_one hσ₁]
    exact zero_lt_one
  have hneg := not_convexOrder_of_measureReal_singleton_zero_lt
    (by rw [cmpMeanRealMeasure_def]; exact ae_nonneg_burdenMeanRealMeasure 1 (cmpRate 6))
    (by rw [cmpMeanRealMeasure_def]; exact ae_nonneg_burdenMeanRealMeasure 1 (cmpRate 1))
    hν_pos hzero_lt
  exact ⟨hneg.1, cmpMeanRealMeasure_convexOrder_of_le zero_lt_one zero_lt_one (by norm_num), hneg.2⟩

/-- Distinctness of the mean-parametrised Conway–Maxwell–Poisson laws at `μ = 1` for
dispersion parameters `6` and `1`. -/
theorem cmpMeanRealMeasure_one_six_ne_one :
    cmpMeanRealMeasure 1 6 ≠ cmpMeanRealMeasure 1 1 :=
  cmpMeanRealMeasure_one_six_witness.1

/-- Non-reversibility of the Conway–Maxwell–Poisson convex order at `μ = 1` between dispersion
parameters `1` and `6`. -/
theorem not_convexOrder_cmpMeanRealMeasure_one_one_six :
    ¬ ConvexOrder (cmpMeanRealMeasure 1 1) (cmpMeanRealMeasure 1 6) :=
  cmpMeanRealMeasure_one_six_witness.2.2

/-- **Strictness and non-reversibility witness for Conway–Maxwell–Poisson convex ordering**:
there exist `μ > 0` and `0 < ν₂ ≤ ν₁` in the intended domain such that `cmpMeanRealMeasure μ ν₁`
and `cmpMeanRealMeasure μ ν₂` are distinct, stand in `ProbabilityTheory.ConvexOrder`, and do not
stand in the reverse convex order. -/
theorem exists_ne_cmpMeanRealMeasure_convexOrder :
    ∃ μ ν₁ ν₂ : ℝ, 0 < μ ∧ 0 < ν₂ ∧ ν₂ ≤ ν₁ ∧
      cmpMeanRealMeasure μ ν₁ ≠ cmpMeanRealMeasure μ ν₂ ∧
      ConvexOrder (cmpMeanRealMeasure μ ν₁) (cmpMeanRealMeasure μ ν₂) ∧
      ¬ ConvexOrder (cmpMeanRealMeasure μ ν₂) (cmpMeanRealMeasure μ ν₁) :=
  ⟨1, 6, 1, zero_lt_one, zero_lt_one, by norm_num, cmpMeanRealMeasure_one_six_witness⟩

private lemma deathProd_besselRate_zero (m : ℕ) :
    deathProd (besselRate 0) m = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [deathProd_succ, ih, besselRate_apply, zero_add, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma burdenWeight_besselRate_zero (φ : ℝ) (m : ℕ) :
    burdenWeight φ (besselRate 0) m = φ ^ m / ((m.factorial : ℝ) ^ 2) := by
  rw [burdenWeight_apply, deathProd_besselRate_zero, sq]

private lemma three_lt_normConst_invRate_besselRate_zero :
    3 < normConst (invRate 1 (besselRate 0)) (besselRate 0) := by
  have hσ₀ : IsAdmissibleDeathRate (besselRate 0) :=
    isAdmissibleDeathRate_besselRate (by norm_num)
  have h32_nn : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have hZ_ge : (101 / 32 : ℝ) ≤ normConst (3 / 2) (besselRate 0) := by
    have hsum := (summable_burdenWeight h32_nn hσ₀).sum_le_tsum (Finset.range 4)
      (fun m _ ↦ burdenWeight_nonneg h32_nn hσ₀ m)
    rw [← normConst_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hsum
    simp only [burdenWeight_besselRate_zero] at hsum
    linarith [show (101 / 32 : ℝ) =
      (3 / 2 : ℝ) ^ 0 / ((Nat.factorial 0 : ℝ) ^ 2) +
        (3 / 2 : ℝ) ^ 1 / ((Nat.factorial 1 : ℝ) ^ 2) +
        (3 / 2 : ℝ) ^ 2 / ((Nat.factorial 2 : ℝ) ^ 2) +
        (3 / 2 : ℝ) ^ 3 / ((Nat.factorial 3 : ℝ) ^ 2) by norm_num]
  have hnum_le : ∑' m : ℕ, (m : ℝ) * burdenWeight (3 / 2) (besselRate 0) m ≤ 97 / 32 := by
    let f : ℕ → ℝ := fun m ↦ (m : ℝ) * burdenWeight (3 / 2) (besselRate 0) m
    have hf_sum : Summable f := summable_natCast_mul_burdenWeight h32_nn hσ₀
    have hsplit := hf_sum.sum_add_tsum_nat_add 4
    have hhead : ∑ m ∈ Finset.range 4, f m = 93 / 32 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [f, burdenWeight_besselRate_zero]
      norm_num
    have htail : ∑' k : ℕ, f (k + 4) ≤ 1 / 8 := by
      have hle_half : ∑' k : ℕ, f (k + 4) ≤ 2 * (1 / 16 : ℝ) := by
        refine tsum_le_two_mul_of_step_half
          ((summable_nat_add_iff 4).mpr hf_sum) ?_ (fun k ↦ ?_)
        · change ((0 + 4 : ℕ) : ℝ) * burdenWeight (3 / 2) (besselRate 0) (0 + 4) ≤ 1 / 16
          simp only [zero_add, burdenWeight_besselRate_zero]
          norm_num
        · change ((k + 1 + 4 : ℕ) : ℝ) * burdenWeight (3 / 2) (besselRate 0) ((k + 1) + 4) ≤
            (1 / 2 : ℝ) * (((k + 4 : ℕ) : ℝ) * burdenWeight (3 / 2) (besselRate 0) (k + 4))
          have hk5_pos : (0 : ℝ) < ((k + 5 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
          have hk5_ge : (5 : ℝ) ≤ ((k + 5 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 5 ≤ k + 5)
          have hk4_ge : (1 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ k + 4)
          have hbes5 : besselRate 0 (k + 5) = ((k + 5 : ℕ) : ℝ) := by
            rw [besselRate_apply, zero_add]
          have hsucc_eq :
              ((k + 5 : ℕ) : ℝ) * burdenWeight (3 / 2) (besselRate 0) ((k + 4) + 1) =
                ((3 / 2 : ℝ) / ((k + 5 : ℕ) : ℝ)) *
                  burdenWeight (3 / 2) (besselRate 0) (k + 4) := by
            rw [burdenWeight_succ, hbes5]
            field_simp [hk5_pos.ne']
          have hfac_le : (3 / 2 : ℝ) / ((k + 5 : ℕ) : ℝ) ≤ 1 / 2 := by
            have h1 : (3 / 2 : ℝ) / ((k + 5 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) / 5 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk5_ge
            linarith
          have hw_le : burdenWeight (3 / 2) (besselRate 0) (k + 4) ≤
              ((k + 4 : ℕ) : ℝ) * burdenWeight (3 / 2) (besselRate 0) (k + 4) :=
            le_mul_of_one_le_left (burdenWeight_nonneg h32_nn hσ₀ _) hk4_ge
          rw [show (k + 1) + 4 = (k + 4) + 1 by omega, hsucc_eq]
          exact mul_le_mul hfac_le hw_le
            (burdenWeight_nonneg h32_nn hσ₀ _) (by norm_num)
      linarith
    change ∑' m : ℕ, f m ≤ 97 / 32
    linarith
  have hmean_lt : burdenMean (3 / 2) (besselRate 0) < 1 := by
    rw [burdenMean_eq_tsum_div, div_lt_one (by linarith)]
    linarith
  have h32_lt : (3 / 2 : ℝ) < invRate 1 (besselRate 0) :=
    lt_invRate_of_burdenMean_lt_one (by norm_num) hσ₀ hmean_lt
  have hZ_lt :
      normConst (3 / 2) (besselRate 0) < normConst (invRate 1 (besselRate 0)) (besselRate 0) :=
    strictMonoOn_normConst hσ₀ (by norm_num) (invRate_pos zero_lt_one hσ₀) h32_lt
  linarith

/-- Concrete discrete Bessel vs Poisson convex-order witness at `μ = 1` and `ν = 0`. -/
theorem besselMeanRealMeasure_one_zero_convexOrder_poisson :
    ConvexOrder (besselMeanRealMeasure 1 0) ((poissonMeasure ⟨1, zero_le_one⟩).map Nat.cast) :=
  besselMeanRealMeasure_convexOrder_poisson zero_lt_one (by norm_num)

/-- **Joint satisfiability witness for positive density dependence**: `cmpRate 2` and
`besselRate 0` both satisfy `IsPositiveDensityDependent`, are distinct from the unit Poisson rate
`cmpRate 1`, and yield mean-parametrised distributions at `μ = 1` dominated by the unit Poisson
law in `ProbabilityTheory.ConvexOrder`. -/
theorem exists_isPositiveDensityDependent_cmp_bessel :
    ∃ σ₁ σ₂ : ℕ → ℝ,
      IsPositiveDensityDependent σ₁ ∧ IsPositiveDensityDependent σ₂ ∧
      σ₁ ≠ cmpRate 1 ∧
      ConvexOrder (burdenMeanRealMeasure 1 σ₁)
        ((poissonMeasure ⟨1, zero_le_one⟩).map Nat.cast) ∧
      ConvexOrder (burdenMeanRealMeasure 1 σ₂)
        ((poissonMeasure ⟨1, zero_le_one⟩).map Nat.cast) := by
  have hcmp2 : IsPositiveDensityDependent (cmpRate 2) :=
    isPositiveDensityDependent_cmpRate (by norm_num)
  have hbes0 : IsPositiveDensityDependent (besselRate 0) :=
    isPositiveDensityDependent_besselRate (by norm_num)
  refine ⟨cmpRate 2, besselRate 0, hcmp2, hbes0, fun heq ↦ ?_,
    burdenMeanRealMeasure_convexOrder_poisson zero_lt_one hcmp2,
    burdenMeanRealMeasure_convexOrder_poisson zero_lt_one hbes0⟩
  have h2 := congrFun heq 2
  rw [cmpRate_apply, cmpRate_one] at h2
  norm_num at h2

/-- **Strictness and non-reversibility witness for discrete Bessel vs Poisson convex ordering**:
at `μ = 1` and `ν = 0`, `besselMeanRealMeasure 1 0` is strictly preceded by the unit Poisson law
`(poissonMeasure ⟨1, zero_le_one⟩).map Nat.cast` in `ProbabilityTheory.ConvexOrder`. -/
theorem exists_ne_besselMeanRealMeasure_poisson_convexOrder :
    ∃ (μ : ℝ) (hμ : 0 < μ) (ν : ℝ), -1 < ν ∧
      besselMeanRealMeasure μ ν ≠ (poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast ∧
      ConvexOrder (besselMeanRealMeasure μ ν) ((poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast) ∧
      ¬ ConvexOrder ((poissonMeasure ⟨μ, hμ.le⟩).map Nat.cast) (besselMeanRealMeasure μ ν) := by
  have hσ₀ : IsAdmissibleDeathRate (besselRate 0) :=
    isAdmissibleDeathRate_besselRate (by norm_num)
  have hσ₁ : IsAdmissibleDeathRate (cmpRate 1) := isAdmissibleDeathRate_cmpRate zero_lt_one
  have hZ₀ : 3 < normConst (invRate 1 (besselRate 0)) (besselRate 0) :=
    three_lt_normConst_invRate_besselRate_zero
  have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hZ₁ : normConst (invRate 1 (cmpRate 1)) (cmpRate 1) = Real.exp 1 := by
    rw [invRate_cmpRate_one zero_lt_one, normConst_cmpRate_one]
  let pois1 : Measure ℝ := (poissonMeasure ⟨1, zero_le_one⟩).map Nat.cast
  have hpois1_eq : pois1 = cmpMeanRealMeasure 1 1 :=
    (cmpMeanRealMeasure_one_eq_map_poissonMeasure zero_lt_one).symm
  have hzero_lt :
      (besselMeanRealMeasure 1 0).real {(0 : ℝ)} < pois1.real {(0 : ℝ)} := by
    rw [hpois1_eq, besselMeanRealMeasure_def,
      burdenMeanRealMeasure_real_singleton_zero zero_lt_one hσ₀,
      cmpMeanRealMeasure_def, burdenMeanRealMeasure_real_singleton_zero zero_lt_one hσ₁, hZ₁]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (hexp_lt.trans hZ₀)
  have hν_pos : 0 < ∫ y, y ∂pois1 := by
    rw [hpois1_eq, cmpMeanRealMeasure_def, integral_id_burdenMeanRealMeasure zero_lt_one hσ₁]
    exact zero_lt_one
  have hν_nn : ∀ᵐ y ∂pois1, 0 ≤ y := by
    rw [hpois1_eq, cmpMeanRealMeasure_def]
    exact ae_nonneg_burdenMeanRealMeasure 1 (cmpRate 1)
  have hneg := not_convexOrder_of_measureReal_singleton_zero_lt
    (by rw [besselMeanRealMeasure_def]; exact ae_nonneg_burdenMeanRealMeasure 1 (besselRate 0))
    hν_nn hν_pos hzero_lt
  exact ⟨1, zero_lt_one, 0, by norm_num, hneg.1,
    besselMeanRealMeasure_one_zero_convexOrder_poisson, hneg.2⟩

end Witnesses

end Papers.arxiv_2607_21931
