module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.VariationalBoundaries
public import Papers.arxiv_2610_16845.FinitePrevalenceCert
import Mathlib.Analysis.Convex.Basic

/-!
# Variational Noise Regimes and Table 2 for Limiting Oracles

Appendix C.3 of `arXiv:2610.16845v1` (noise direction, lines 1465–1506) under standard Lean
axioms: monotonicity, concavity, and 1-Lipschitz continuity in observation noise `ν ≥ 0`;
large-noise limits (`L_S → v/2`, `L_U → r/2`, `L_S - L_U → s/8`); non-monotonicity and at-least-two
noise crossings via the finite-prevalence `Δ_R` certificate at `q → 0+`; and Table 2 regime
verification (`s = 1/10, r = 1, τ = 2`).

## Main declarations

* `Papers.arxiv_2610_16845.monotoneOn_limitingOracleRisk_noise` /
  `concaveOn_limitingOracleRisk_noise` / `abs_limitingOracleRisk_noise_sub_le` /
  `continuousOn_limitingOracleRisk_noise`: noise regularity.
* `Papers.arxiv_2610_16845.tendsto_optRate_standardized_noise_atTop` /
  `tendsto_limitingOracleRisk_standardized_noise_atTop` /
  `tendsto_limitingOracleRisk_unscaled_noise_atTop` /
  `tendsto_limitingOracleRisk_sub_noise_atTop`: large-noise limits.
* `Papers.arxiv_2610_16845.limitingOracleRisk_standardized_lt_unscaled_at_noise_eq_rare` /
  `exists_two_noise_crossings`: noise crossing theorem on `0 < s ≤ r/100`, `1 ≤ τ ≤ 4`.
* `Papers.arxiv_2610_16845.table2_row_zero_noise` / `table2_row_point_one_noise` /
  `table2_row_one_noise` / `table2_row_hundred_noise`: Table 2 regime verification.

## Source correspondence

* Appendix C, Subsection C.3 (`sec:oracle-noise-budget`, Table 2, `main.tex` lines 1465–1506) of
  `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open Filter
open scoped Topology

private lemma decayFactor_bounds {τ α : ℝ} (hτ : 0 ≤ τ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-τ) ≤ limitingDecayFactor τ α ∧ limitingDecayFactor τ α ≤ 1 := by
  rw [limitingDecayFactor_def, limitingDecayRate_def, neg_mul]
  have hd0 : 0 ≤ α * (2 - α) := mul_nonneg hα.1 (by linarith [hα.2])
  have hd1 : α * (2 - α) ≤ 1 := by nlinarith [sq_nonneg (α - 1)]
  exact ⟨Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hd1 hτ]),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ hd0))⟩

private lemma decayFactor_nonneg (τ α : ℝ) : 0 ≤ limitingDecayFactor τ α := by
  rw [limitingDecayFactor_def]; exact (Real.exp_pos _).le

private lemma one_sub_decayFactor_nonneg {τ α : ℝ} (hτ : 0 ≤ τ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 1 - limitingDecayFactor τ α := sub_nonneg.mpr (decayFactor_bounds hτ hα).2

/-! ### Noise Monotonicity, Concavity, and Lipschitz Continuity (`main.tex:1468-1470`) -/

private noncomputable def noiseSlope (A : FeatureScaling) (τ α : ℝ) : ℝ :=
  match A with
  | .standardized => (α / (2 - α)) * (1 - limitingDecayFactor τ α) / 2
  | .unscaled =>
      (α / (8 - α) + (α * (1 + α / (8 - α)) / (2 - α)) *
        (1 - limitingDecayFactor τ α)) / 2

private lemma noiseSlope_nonneg (A : FeatureScaling) {τ α : ℝ} (hτ : 0 ≤ τ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ noiseSlope A τ α := by
  have hz1 := one_sub_decayFactor_nonneg hτ hα
  have hα0 : 0 ≤ α := hα.1
  have h2 : 0 ≤ 2 - α := by linarith [hα.2]
  have h8 : 0 ≤ 8 - α := by linarith [hα.2]
  cases A <;> dsimp [noiseSlope] <;> positivity

private lemma noiseSlope_le_one (A : FeatureScaling) {τ α : ℝ} (hτ : 0 ≤ τ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : noiseSlope A τ α ≤ 1 := by
  have hz0 : 0 ≤ limitingDecayFactor τ α := decayFactor_nonneg τ α
  have hz1 : 1 - limitingDecayFactor τ α ≤ 1 := by linarith
  have hz1_nn := one_sub_decayFactor_nonneg hτ hα
  have hp : α / (2 - α) ≤ 1 := (div_le_one (by linarith [hα.2])).mpr (by linarith [hα.2])
  have hh : α / (8 - α) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith [hα.2]) (by norm_num)]; linarith [hα.2]
  cases A with
  | standardized =>
      dsimp [noiseSlope]
      have := mul_le_mul hp hz1 hz1_nn zero_le_one
      linarith
  | unscaled =>
      dsimp [noiseSlope]
      have hP : α * (1 + α / (8 - α)) / (2 - α) ≤ 8 / 7 := by
        have h1 : α * (1 + α / (8 - α)) / (2 - α) =
            (α / (2 - α)) * (1 + α / (8 - α)) := by ring
        rw [h1]
        have hα0 : 0 ≤ α := hα.1
        have h8 : 0 ≤ 8 - α := by linarith [hα.2]
        have := mul_le_mul hp (by linarith [hh] : 1 + α / (8 - α) ≤ 8 / 7)
          (by positivity) zero_le_one
        linarith
      have h2 := mul_le_mul hP hz1 hz1_nn (by positivity)
      linarith

private lemma limitingObjective_noise_diff (A : FeatureScaling) (s r ν₁ ν₂ τ α : ℝ) :
    limitingObjective A s r ν₂ τ α - limitingObjective A s r ν₁ τ α =
      (ν₂ - ν₁) * noiseSlope A τ α := by
  cases A with
  | standardized => simp only [limitingObjective_standardized, noiseSlope]; ring
  | unscaled => simp only [limitingObjective_unscaled, unscaledCommonNoise_def, noiseSlope]; ring

/-- For fixed `(A, s, r, τ)` with `τ ≥ 0`, `limitingOracleRisk` is nondecreasing in `ν`. -/
theorem monotoneOn_limitingOracleRisk_noise (A : FeatureScaling) (s r : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    MonotoneOn (fun ν ↦ limitingOracleRisk A s r ν τ) (Set.Ici 0) := by
  intro ν₁ _ ν₂ _ hν
  obtain ⟨α₂, hα₂, heq₂, -⟩ := exists_mem_Icc_limitingObjective_eq A s r ν₂ τ
  have hdiff := limitingObjective_noise_diff A s r ν₁ ν₂ τ α₂
  have hnn := mul_nonneg (sub_nonneg.mpr hν) (noiseSlope_nonneg A hτ hα₂)
  linarith [limitingOracleRisk_le A s r ν₁ τ hα₂, heq₂, hdiff, hnn]

/-- For fixed `(A, s, r, τ)`, `limitingOracleRisk` is concave in `ν` on `ν ≥ 0`. -/
theorem concaveOn_limitingOracleRisk_noise (A : FeatureScaling) (s r τ : ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (fun ν ↦ limitingOracleRisk A s r ν τ) := by
  refine ⟨convex_Ici 0, fun ν₁ _ ν₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨αc, hαc, heqc, -⟩ :=
    exists_mem_Icc_limitingObjective_eq A s r (a • ν₁ + b • ν₂) τ
  have hlin : limitingObjective A s r (a * ν₁ + b * ν₂) τ αc =
      a * limitingObjective A s r ν₁ τ αc + b * limitingObjective A s r ν₂ τ αc := by
    have h1 := limitingObjective_noise_diff A s r 0 ν₁ τ αc
    have h2 := limitingObjective_noise_diff A s r 0 ν₂ τ αc
    have hc := limitingObjective_noise_diff A s r 0 (a * ν₁ + b * ν₂) τ αc
    have h0 : a * limitingObjective A s r 0 τ αc + b * limitingObjective A s r 0 τ αc =
        limitingObjective A s r 0 τ αc := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hL1 := mul_le_mul_of_nonneg_left (limitingOracleRisk_le A s r ν₁ τ hαc) ha
  have hL2 := mul_le_mul_of_nonneg_left (limitingOracleRisk_le A s r ν₂ τ hαc) hb
  dsimp only
  simp only [smul_eq_mul] at heqc ⊢
  linarith [hL1, hL2, hlin, heqc]

/-- Uniform 1-Lipschitz bound in noise variance `ν` for `τ ≥ 0`. -/
theorem abs_limitingOracleRisk_noise_sub_le (A : FeatureScaling) (s r ν₁ ν₂ : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    |limitingOracleRisk A s r ν₁ τ - limitingOracleRisk A s r ν₂ τ| ≤ |ν₁ - ν₂| := by
  wlog hle : ν₁ ≤ ν₂ generalizing ν₁ ν₂ with H
  · rw [abs_sub_comm, abs_sub_comm ν₁ ν₂]; exact H ν₂ ν₁ (le_of_not_ge hle)
  have hmono : limitingOracleRisk A s r ν₁ τ ≤ limitingOracleRisk A s r ν₂ τ := by
    obtain ⟨α₂, hα₂, heq₂, -⟩ := exists_mem_Icc_limitingObjective_eq A s r ν₂ τ
    have hdiff := limitingObjective_noise_diff A s r ν₁ ν₂ τ α₂
    have hnn := mul_nonneg (sub_nonneg.mpr hle) (noiseSlope_nonneg A hτ hα₂)
    linarith [limitingOracleRisk_le A s r ν₁ τ hα₂, heq₂, hdiff, hnn]
  have hup : limitingOracleRisk A s r ν₂ τ - limitingOracleRisk A s r ν₁ τ ≤ ν₂ - ν₁ := by
    obtain ⟨α₁, hα₁, heq₁, -⟩ := exists_mem_Icc_limitingObjective_eq A s r ν₁ τ
    have hdiff := limitingObjective_noise_diff A s r ν₁ ν₂ τ α₁
    have hbd := mul_le_mul_of_nonneg_left (noiseSlope_le_one A hτ hα₁) (sub_nonneg.mpr hle)
    rw [mul_one] at hbd
    linarith [limitingOracleRisk_le A s r ν₂ τ hα₁, heq₁, hdiff, hbd]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hle)]
  exact hup

/-- For fixed `(A, s, r, τ)` with `τ ≥ 0`, `limitingOracleRisk` is continuous in `ν` on `ν ≥ 0`. -/
theorem continuousOn_limitingOracleRisk_noise (A : FeatureScaling) (s r : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ContinuousOn (fun ν ↦ limitingOracleRisk A s r ν τ) (Set.Ici 0) :=
  (Metric.continuous_iff.mpr fun ν₀ ε hε ↦ ⟨ε, hε, fun ν hν ↦ by
    rw [Real.dist_eq] at hν ⊢
    exact (abs_limitingOracleRisk_noise_sub_le A s r ν ν₀ hτ).trans_lt hν⟩).continuousOn

/-! ### Noise Endpoints, Large-Noise Limits, and Two-Crossing Theorem (`main.tex:1470-1486`) -/

/-- Exact zero-noise risk difference `L_S - L_U = s exp(-τ) / 8` (`main.tex:1471`). -/
theorem limitingOracleRisk_sub_at_zero_noise {s r τ : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hτ : 0 ≤ τ) :
    limitingOracleRisk .standardized s r 0 τ - limitingOracleRisk .unscaled s r 0 τ =
      s * Real.exp (-τ) / 8 := by
  obtain ⟨hS, hU⟩ := limitingOracleRisk_zero_noise hs hr hτ
  rw [hS, hU, initialSubgroupSignal_def]
  ring

/-- For `s > 0`, `r ≥ 0`, `τ ≥ 0`, sufficiently small positive noise strictly favors `U`. -/
theorem limitingOracleRisk_unscaled_lt_standardized_small_noise {s r τ : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (hτ : 0 ≤ τ) :
    ∃ ν₀ > 0, ∀ ν ∈ Set.Icc (0 : ℝ) ν₀,
      limitingOracleRisk .unscaled s r ν τ < limitingOracleRisk .standardized s r ν τ := by
  have hdiff0 : 0 < limitingOracleRisk .standardized s r 0 τ -
      limitingOracleRisk .unscaled s r 0 τ := by
    rw [limitingOracleRisk_sub_at_zero_noise hs.le hr hτ]; positivity
  let δ := (limitingOracleRisk .standardized s r 0 τ - limitingOracleRisk .unscaled s r 0 τ) / 4
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun ν hν ↦ ?_⟩
  have hS := (abs_sub_le_iff.mp (abs_limitingOracleRisk_noise_sub_le .standardized s r ν 0 hτ)).2
  have hU := (abs_sub_le_iff.mp (abs_limitingOracleRisk_noise_sub_le .unscaled s r ν 0 hτ)).1
  rw [sub_zero, abs_of_nonneg hν.1] at hS hU
  have hν_le : ν ≤ (limitingOracleRisk .standardized s r 0 τ -
      limitingOracleRisk .unscaled s r 0 τ) / 4 := hν.2
  linarith

/-- For `ν ≥ 16 r τ` with `r, τ ≥ 0`, `L_U(s, r, ν, τ) = r / 2` (`main.tex:1472`). -/
theorem limitingOracleRisk_unscaled_of_large_noise {s r ν τ : ℝ}
    (hr : 0 ≤ r) (hτ : 0 ≤ τ) (hν : 16 * r * τ ≤ ν) :
    limitingOracleRisk .unscaled s r ν τ = r / 2 :=
  limitingOracleRisk_unscaled_of_le_threshold hr (by nlinarith) hτ (by linarith)

/-- As `ν → ∞` with `τ > 0` and `v ≥ 0`, every optimal rate sequence for `S` tends to `0`
(`main.tex:1473`). -/
theorem tendsto_optRate_standardized_noise_atTop {s r τ : ℝ}
    (hv : 0 ≤ initialSubgroupSignal s r) (hτ : 0 < τ) {α : ℝ → ℝ}
    (hmin : ∀ᶠ ν in atTop, α ν ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        limitingObjective .standardized s r ν τ (α ν) ≤
          limitingObjective .standardized s r ν τ β) :
    Tendsto α atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min ε (1 / 2)
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
  have hp : 0 < δ / (2 - δ) := div_pos hδ0 (by linarith)
  have hd : 0 < δ * (2 - δ) := mul_pos hδ0 (by linarith)
  have hz1 : 0 < 1 - Real.exp (-τ * (δ * (2 - δ))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hτ hd]))
  let c := (δ / (2 - δ)) * (1 - Real.exp (-τ * (δ * (2 - δ)))) / 2
  have hc : 0 < c := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hmin
  let N := max N₁ ((initialSubgroupSignal s r + 1) / c)
  refine ⟨N, fun ν hν ↦ ?_⟩
  have hNc_le : (initialSubgroupSignal s r + 1) / c ≤ ν := (le_max_right _ _).trans hν
  obtain ⟨hαmem, hαmin⟩ := hN₁ ν ((le_max_left _ _).trans hν)
  have hle0 : limitingObjective .standardized s r ν τ (α ν) ≤ initialSubgroupSignal s r / 2 := by
    simpa [limitingObjective_standardized, limitingDecayFactor_def, limitingDecayRate_def] using
      hαmin 0 ⟨le_rfl, zero_le_one⟩
  have hα_lt : α ν < δ := by
    by_contra hge
    have hδα : δ ≤ α ν := le_of_not_gt hge
    have hν0 : 0 ≤ ν := (div_nonneg (by linarith) hc.le).trans hNc_le
    have hp_le : δ / (2 - δ) ≤ α ν / (2 - α ν) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith [hαmem.2])]; nlinarith
    have hd_le : δ * (2 - δ) ≤ limitingDecayRate (α ν) := by
      rw [limitingDecayRate_def]
      have : α ν * (2 - α ν) - δ * (2 - δ) = (α ν - δ) * (2 - δ - α ν) := by ring
      nlinarith [hαmem.2]
    have hz_le : 1 - Real.exp (-τ * (δ * (2 - δ))) ≤ 1 - limitingDecayFactor τ (α ν) := by
      rw [limitingDecayFactor_def]
      exact sub_le_sub_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hd_le hτ.le])) 1
    have hnoise_ge : ν * ((δ / (2 - δ)) * (1 - Real.exp (-τ * (δ * (2 - δ)))) / 2) ≤
        (ν * α ν / (2 - α ν)) * (1 - limitingDecayFactor τ (α ν)) / 2 := by
      have hm := mul_le_mul hp_le hz_le hz1.le
        (div_nonneg (hδ0.le.trans hδα) (by linarith [hαmem.2]))
      have hm2 := mul_le_mul_of_nonneg_left hm hν0
      have hm3 : ν * ((δ / (2 - δ)) * (1 - Real.exp (-τ * (δ * (2 - δ))))) / 2 ≤
          (ν * α ν / (2 - α ν)) * (1 - limitingDecayFactor τ (α ν)) / 2 := by
        rw [show (ν * α ν / (2 - α ν)) * (1 - limitingDecayFactor τ (α ν)) / 2 =
          ν * ((α ν / (2 - α ν)) * (1 - limitingDecayFactor τ (α ν))) / 2 by ring]
        exact div_le_div_of_nonneg_right hm2 zero_le_two
      linarith [hm3]
    have hvz : 0 ≤ initialSubgroupSignal s r * limitingDecayFactor τ (α ν) / 2 :=
      div_nonneg (mul_nonneg hv (decayFactor_nonneg τ (α ν))) zero_le_two
    have hobj : limitingObjective .standardized s r ν τ (α ν) =
        initialSubgroupSignal s r * limitingDecayFactor τ (α ν) / 2 +
          (ν * α ν / (2 - α ν)) * (1 - limitingDecayFactor τ (α ν)) / 2 := by
      rw [limitingObjective_standardized]; ring
    have hbig : initialSubgroupSignal s r / 2 <
        ν * ((δ / (2 - δ)) * (1 - Real.exp (-τ * (δ * (2 - δ)))) / 2) := by
      have := (div_le_iff₀ hc).mp hNc_le
      dsimp [c] at this
      linarith
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hαmem.1]
  exact hα_lt.trans_le (min_le_left _ _)

/-- As `ν → ∞` with `v ≥ 0` and `τ ≥ 0`, `L_S(s, r, ν, τ) → v / 2` (`main.tex:1477`). -/
theorem tendsto_limitingOracleRisk_standardized_noise_atTop {s r τ : ℝ}
    (hv : 0 ≤ initialSubgroupSignal s r) (hτ : 0 ≤ τ) :
    Tendsto (fun ν ↦ limitingOracleRisk .standardized s r ν τ) atTop
      (𝓝 (initialSubgroupSignal s r / 2)) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · have heq : (fun ν ↦ limitingOracleRisk .standardized s r ν 0) =
        fun _ ↦ initialSubgroupSignal s r / 2 := by
      ext ν
      refine le_antisymm ?_ (le_limitingOracleRisk .standardized s r ν 0 fun _ _ ↦ ?_)
      · simpa [limitingObjective_standardized, limitingDecayFactor_def, limitingDecayRate_def]
          using limitingOracleRisk_le .standardized s r ν 0 ⟨le_rfl, zero_le_one⟩
      · simp [limitingObjective_standardized, limitingDecayFactor_def, limitingDecayRate_def]
    rw [heq]; exact tendsto_const_nhds
  · choose α hα using fun ν ↦ exists_mem_Icc_limitingObjective_eq .standardized s r ν τ
    have hα_lim : Tendsto α atTop (𝓝 0) :=
      tendsto_optRate_standardized_noise_atTop hv hτ_pos
        (Eventually.of_forall fun ν ↦ ⟨(hα ν).1, (hα ν).2.2⟩)
    have hlow_lim : Tendsto (fun ν ↦ initialSubgroupSignal s r * limitingDecayFactor τ (α ν) / 2)
        atTop (𝓝 (initialSubgroupSignal s r / 2)) := by
      have hf : Continuous (fun a : ℝ ↦
          initialSubgroupSignal s r * limitingDecayFactor τ a / 2) := by
        simp only [limitingDecayFactor_def, limitingDecayRate_def]; fun_prop
      have hcomp := (hf.tendsto 0).comp hα_lim
      simpa [Function.comp_def, limitingDecayFactor_def, limitingDecayRate_def] using hcomp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ν hν
      rw [← (hα ν).2.1, limitingObjective_standardized]
      have hz1 := one_sub_decayFactor_nonneg hτ_pos.le (hα ν).1
      have hp : 0 ≤ ν * α ν / (2 - α ν) := div_nonneg (mul_nonneg hν (hα ν).1.1)
        (by linarith [(hα ν).1.2])
      linarith [mul_nonneg hp hz1]
    · exact Eventually.of_forall fun ν ↦ by
        simpa [limitingObjective_standardized, limitingDecayFactor_def, limitingDecayRate_def] using
          limitingOracleRisk_le .standardized s r ν τ ⟨le_rfl, zero_le_one⟩

/-- As `ν → ∞` with `r, τ ≥ 0`, `L_U(s, r, ν, τ) → r / 2` (`main.tex:1477`). -/
theorem tendsto_limitingOracleRisk_unscaled_noise_atTop {s r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) :
    Tendsto (fun ν ↦ limitingOracleRisk .unscaled s r ν τ) atTop (𝓝 (r / 2)) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (16 * r * τ)] with ν hν
    exact (limitingOracleRisk_unscaled_of_large_noise hr hτ hν).symm)

/-- As `ν → ∞` with `s, r, τ ≥ 0`, `L_S - L_U → s / 8` (`main.tex:1478`). -/
theorem tendsto_limitingOracleRisk_sub_noise_atTop {s r τ : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hτ : 0 ≤ τ) :
    Tendsto (fun ν ↦ limitingOracleRisk .standardized s r ν τ -
      limitingOracleRisk .unscaled s r ν τ) atTop (𝓝 (s / 8)) := by
  have hv : 0 ≤ initialSubgroupSignal s r := by rw [initialSubgroupSignal_def]; positivity
  have hsub := (tendsto_limitingOracleRisk_standardized_noise_atTop hv hτ).sub
    (tendsto_limitingOracleRisk_unscaled_noise_atTop (s := s) hr hτ)
  rwa [show initialSubgroupSignal s r / 2 - r / 2 = s / 8 by
    rw [initialSubgroupSignal_def]; ring] at hsub

/-! ### Non-Monotone Noise Crossing (`main.tex:1481-1486`) -/

private lemma continuousAt_finset_inf' {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (F : ι → ℝ → ℝ) (x : ℝ) (hF : ∀ i ∈ s, ContinuousAt (F i) x) :
    ContinuousAt (fun q ↦ s.inf' hs fun i ↦ F i q) x := by
  classical
  induction s using Finset.induction with
  | empty => cases Finset.not_nonempty_empty hs
  | @insert a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hF a (Finset.mem_singleton_self a)
      · have heq : (fun q ↦ (insert a t).inf' hs fun i ↦ F i q) =
            fun q ↦ min (F a q) (t.inf' ht fun i ↦ F i q) := by
          ext q; exact Finset.inf'_insert ht _
        rw [heq]
        exact (hF a (Finset.mem_insert_self a t)).min
          (ih ht fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_deltaRare_zero {τ : ℝ} (hτ1 : 1 ≤ τ) :
    ContinuousAt (fun q ↦ deltaRare q τ) 0 := by
  have hvar : ContinuousAt rareVar 0 := by
    rw [show rareVar = fun q ↦ q * (1 - q) from funext rareVar_def]; fun_prop
  have hwt : ContinuousAt rareWeight 0 := by
    rw [show rareWeight = fun q ↦ (1 - q) ^ 2 from funext rareWeight_def]; fun_prop
  have hvar0 : rareVar 0 = 0 := by simp [rareVar_def]
  have hfl : ContinuousAt rareLargeRateFloor 0 := by
    rw [show rareLargeRateFloor = fun q ↦ rareWeight q / (2 * (1 + 3 * rareVar q)) from
      funext rareLargeRateFloor_def]
    exact hwt.div (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul hvar)))
      (by norm_num [hvar0])
  have hlt : ∀ j : Fin 4096, ContinuousAt
      (fun q ↦ rareLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096)) 0 := by
    intro j
    set a0 : ℝ := (j.1 : ℝ) / 4096
    set a1 : ℝ := ((j.1 : ℝ) + 1) / 4096
    have ha00 : 0 ≤ a0 := by positivity
    have ha01 : a0 ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast j.isLt.le)
    have h2 : 2 - a0 + 3 * rareVar 0 * a0 ≠ 0 := by rw [hvar0]; linarith
    have hnc : ContinuousAt (fun q ↦ rareNoiseCoeff q a0) 0 := by
      rw [show (fun q ↦ rareNoiseCoeff q a0) = fun q ↦
          rareWeight q * a0 / (2 - a0 + 3 * rareVar q * a0) + a0 / (8 - a0) from
        funext fun q ↦ rareNoiseCoeff_def q a0]
      exact ((hwt.mul continuousAt_const).div (continuousAt_const.add
        ((continuousAt_const.mul hvar).mul continuousAt_const)) h2).add continuousAt_const
    have hcap : ContinuousAt (fun q ↦ cappedRareNoiseCoeff q a0) 0 := by
      rw [show (fun q ↦ cappedRareNoiseCoeff q a0) =
          fun q ↦ min (rareWeight q) (rareNoiseCoeff q a0)
        from funext fun q ↦ cappedRareNoiseCoeff_def q a0]
      exact hwt.min hnc
    have hexp : ContinuousAt (fun q ↦ rareExpBound q τ a1) 0 := by
      rw [show (fun q ↦ rareExpBound q τ a1) = fun q ↦
          Real.exp (-(τ * rareDecayPoly (rareVar q) a1 /
            (1 - rareVar q * rareDecayPoly (rareVar q) a1))) from
        funext fun q ↦ rareExpBound_def q τ a1]
      have hpoly : ContinuousAt (fun q ↦ rareDecayPoly (rareVar q) a1) 0 := by
        simp only [rareDecayPoly_def]
        exact continuousAt_const.mul (continuousAt_const.add ((continuousAt_const.mul hvar).mul
          continuousAt_const))
      have hden0 : 1 - rareVar 0 * rareDecayPoly (rareVar 0) a1 ≠ 0 := by simp [hvar0]
      exact Real.continuous_exp.continuousAt.comp
        ((((continuousAt_const (y := τ)).mul hpoly).div
          (continuousAt_const.sub (hvar.mul hpoly)) hden0).neg)
    rw [show (fun q ↦ rareLowerTerm q τ a0 a1) = fun q ↦ (cappedRareNoiseCoeff q a0 +
        (rareWeight q - cappedRareNoiseCoeff q a0) * rareExpBound q τ a1) / 2 from
      funext fun q ↦ rareLowerTerm_def q τ a0 a1]
    exact (hcap.add ((hwt.sub hcap).mul hexp)).div_const 2
  have hR : ContinuousAt (fun q ↦ finiteLowerR q τ) 0 := by
    rw [show (fun q ↦ finiteLowerR q τ) = fun q ↦ min (rareLargeRateFloor q)
        ((Finset.univ : Finset (Fin 4096)).inf' Finset.univ_nonempty fun j ↦
          rareLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096)) from
      funext fun q ↦ finiteLowerR_def q τ]
    exact hfl.min (continuousAt_finset_inf' Finset.univ Finset.univ_nonempty _ 0 fun j _ ↦ hlt j)
  have hS : ContinuousAt (fun q ↦ finiteUpperS q τ) 0 := by
    have hden0 : 2 - (1 - (0 : ℝ)) * alphaS τ ≠ 0 := by
      rw [alphaS_def]
      have : 2 / (τ + 4) ≤ 2 / 5 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hpl : ContinuousAt (fun q ↦ plateauS q τ) 0 := by
      rw [show (fun q ↦ plateauS q τ) = fun q ↦ alphaS τ * (1 - q) / (2 - (1 - q) * alphaS τ)
        from funext fun q ↦ plateauS_def q τ]
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).mul continuousAt_const))
        hden0
    rw [show (fun q ↦ finiteUpperS q τ) = fun q ↦ (plateauS q τ + (rareWeight q + 1 / 400 -
        plateauS q τ) * Real.exp (-τ * alphaS τ * (2 - (1 - q) * alphaS τ))) / 2 from
      funext fun q ↦ finiteUpperS_def q τ]
    refine (hpl.add (((hwt.add continuousAt_const).sub hpl).mul ?_)).div_const 2
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)))
  rw [show (fun q ↦ deltaRare q τ) = fun q ↦ finiteLowerR q τ - finiteUpperS q τ from
    funext fun q ↦ deltaRare_def q τ]
  exact hR.sub hS

private lemma exists_fin4096_mem {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin 4096, (j.1 : ℝ) / 4096 ≤ α ∧ α ≤ ((j.1 : ℝ) + 1) / 4096 := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · exact ⟨⟨4095, by decide⟩, by norm_num, by norm_num⟩
  · have hfl : Nat.floor ((4096 : ℝ) * α) < 4096 :=
      (Nat.floor_lt (mul_nonneg (by norm_num) hα.1)).mpr (by norm_num; linarith)
    refine ⟨⟨Nat.floor ((4096 : ℝ) * α), hfl⟩, ?_, ?_⟩
    · have hle := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4096) hα.1)
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4096)]
      linarith
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4096)]
      linarith [Nat.lt_floor_add_one ((4096 : ℝ) * α)]

private lemma finiteLowerR_zero_le_unscaled {s τ : ℝ} (hτ : 0 ≤ τ) :
    finiteLowerR 0 τ ≤ limitingOracleRisk .unscaled s 1 1 τ := by
  refine le_limitingOracleRisk .unscaled s 1 1 τ fun α hα ↦ ?_
  obtain ⟨j, hj0, hj1⟩ := exists_fin4096_mem hα
  set a0 : ℝ := (j.1 : ℝ) / 4096
  set a1 : ℝ := ((j.1 : ℝ) + 1) / 4096
  have ha0_nn : 0 ≤ a0 := by positivity
  have ha1_1 : a1 ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
  have hflR : finiteLowerR 0 τ ≤ rareLowerTerm 0 τ a0 a1 := by
    rw [finiteLowerR_def]
    exact min_le_of_right_le (Finset.inf'_le (f := fun j : Fin 4096 ↦
      rareLowerTerm 0 τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096)) (Finset.mem_univ j))
  refine hflR.trans ?_
  rw [rareLowerTerm_def, rareWeight_def, limitingObjective_unscaled, unscaledCommonNoise_def]
  have hwt0 : (1 - (0 : ℝ)) ^ 2 = 1 := by norm_num
  rw [hwt0]
  set n := cappedRareNoiseCoeff 0 a0
  have hn1 : n ≤ 1 := by dsimp [n]; rw [cappedRareNoiseCoeff_def, rareWeight_def]; norm_num
  have hn_le : n ≤ a0 / (2 - a0) + a0 / (8 - a0) := by
    dsimp [n]; rw [cappedRareNoiseCoeff_def, rareNoiseCoeff_def, rareWeight_def, rareVar_def]
    simp only [one_mul, sub_zero, one_pow, mul_zero, zero_mul, add_zero]
    exact min_le_right _ _
  have hmono_p : a0 / (2 - a0) ≤ α / (2 - α) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith [hα.2])]; nlinarith
  have hmono_h : a0 / (8 - a0) ≤ α / (8 - α) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith [hα.2])]; nlinarith
  have hdecay_le : rareExpBound 0 τ a1 ≤ limitingDecayFactor τ α := by
    rw [rareExpBound_def, rareDecayPoly_def, rareVar_def, limitingDecayFactor_def,
      limitingDecayRate_def]
    have hd : α * (2 - α) ≤ a1 * (2 - a1) := by
      have : a1 * (2 - a1) - α * (2 - α) = (a1 - α) * (2 - α - a1) := by ring
      nlinarith [hα.2]
    have hexp : -(τ * (a1 * (2 - a1 + 3 * (0 * (1 - 0)) * a1)) /
        (1 - 0 * (1 - 0) * (a1 * (2 - a1 + 3 * (0 * (1 - 0)) * a1)))) =
        -τ * (a1 * (2 - a1)) := by ring
    rw [hexp, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hd hτ]
  have hstep1 : n + (1 - n) * rareExpBound 0 τ a1 ≤ n + (1 - n) * limitingDecayFactor τ α := by
    nlinarith [sub_nonneg.mpr hn1]
  have hz1 := one_sub_decayFactor_nonneg hτ hα
  have hz0 : 0 ≤ limitingDecayFactor τ α := decayFactor_nonneg τ α
  have hstep2 : n + (1 - n) * limitingDecayFactor τ α ≤
      limitingDecayFactor τ α + (α / (2 - α) + α / (8 - α)) * (1 - limitingDecayFactor τ α) := by
    have : n + (1 - n) * limitingDecayFactor τ α =
        limitingDecayFactor τ α + n * (1 - limitingDecayFactor τ α) := by ring
    rw [this]; nlinarith [mul_le_mul_of_nonneg_right (hn_le.trans (add_le_add hmono_p hmono_h)) hz1]
  have hrem : 0 ≤ (1 * α / (8 - α)) * limitingDecayFactor τ α +
      (α * (1 * α / (8 - α)) / (2 - α)) * (1 - limitingDecayFactor τ α) := by
    have h8 : 0 ≤ 8 - α := by linarith [hα.2]
    have h2 : 0 ≤ 2 - α := by linarith [hα.2]
    have h0 : 0 ≤ α := hα.1
    positivity
  have hid : (1 * α / (8 - α) + 1 * limitingDecayFactor τ α +
      α * (1 + 1 * α / (8 - α)) / (2 - α) * (1 - limitingDecayFactor τ α)) -
      (limitingDecayFactor τ α + (α / (2 - α) + α / (8 - α)) * (1 - limitingDecayFactor τ α)) =
      (1 * α / (8 - α)) * limitingDecayFactor τ α +
        (α * (1 * α / (8 - α)) / (2 - α)) * (1 - limitingDecayFactor τ α) := by ring
  linarith [hstep1, hstep2, hrem, hid]

private lemma standardized_le_finiteUpperS_zero {s τ : ℝ} (hs1 : s ≤ 1 / 100) (hτ1 : 1 ≤ τ) :
    limitingOracleRisk .standardized s 1 1 τ ≤ finiteUpperS 0 τ := by
  have haS0 : 0 ≤ alphaS τ := by rw [alphaS_def]; positivity
  have haS1 : alphaS τ ≤ 1 := by rw [alphaS_def, div_le_one (by linarith)]; linarith
  refine (limitingOracleRisk_le .standardized s 1 1 τ ⟨haS0, haS1⟩).trans ?_
  rw [limitingObjective_standardized, initialSubgroupSignal_def, limitingDecayFactor_def,
    limitingDecayRate_def, finiteUpperS_def, plateauS_def, rareWeight_def]
  have hwt : (1 - (0 : ℝ)) ^ 2 = 1 := by norm_num
  rw [hwt]
  have hz_nn : 0 ≤ Real.exp (-τ * (alphaS τ * (2 - alphaS τ))) := (Real.exp_pos _).le
  have hexp_eq : Real.exp (-τ * alphaS τ * (2 - (1 - 0) * alphaS τ)) =
      Real.exp (-τ * (alphaS τ * (2 - alphaS τ))) := by congr 1; ring
  rw [hexp_eq]
  have hid1 : (s / 4 + 1) * Real.exp (-τ * (alphaS τ * (2 - alphaS τ))) +
      1 * alphaS τ / (2 - alphaS τ) * (1 - Real.exp (-τ * (alphaS τ * (2 - alphaS τ)))) =
      alphaS τ * (1 - 0) / (2 - (1 - 0) * alphaS τ) +
        (s / 4 + 1 - alphaS τ * (1 - 0) / (2 - (1 - 0) * alphaS τ)) *
          Real.exp (-τ * (alphaS τ * (2 - alphaS τ))) := by ring
  rw [hid1]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith) hz_nn)) zero_le_two

/-- At noise variance `ν = r`, for `s ≤ r / 100` and `1 ≤ τ ≤ 4`, standardized training beats
unscaled training by at least `(11 / 1000) * r` (`main.tex:1482-1483`). -/
theorem limitingOracleRisk_standardized_lt_unscaled_at_noise_eq_rare {s r τ : ℝ}
    (hr : 0 < r) (hs1 : s ≤ r / 100) (hτ1 : 1 ≤ τ) (hτ4 : τ ≤ 4) :
    11 / 1000 * r ≤
      limitingOracleRisk .unscaled s r r τ - limitingOracleRisk .standardized s r r τ := by
  have hdelta0 : 11 / 1000 ≤ deltaRare 0 τ := by
    refine ge_of_tendsto ((continuousAt_deltaRare_zero hτ1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10000)] with q hq
    exact deltaRare_ge_eleven_thousandths hq.1 hq.2 hτ1 hτ4
  have hs'1 : s / r ≤ 1 / 100 := (div_le_iff₀ hr).mpr (by linarith)
  have hgap1 : 11 / 1000 ≤ limitingOracleRisk .unscaled (s / r) 1 1 τ -
      limitingOracleRisk .standardized (s / r) 1 1 τ := by
    have := finiteLowerR_zero_le_unscaled (s := s / r) (by linarith : 0 ≤ τ)
    have := standardized_le_finiteUpperS_zero hs'1 hτ1
    rw [deltaRare_def] at hdelta0
    linarith
  have hU := limitingOracleRisk_smul .unscaled hr.le (s / r) 1 1 τ
  have hS := limitingOracleRisk_smul .standardized hr.le (s / r) 1 1 τ
  rw [mul_div_cancel₀ _ hr.ne', mul_one] at hU hS
  rw [hU, hS]
  nlinarith [mul_le_mul_of_nonneg_left hgap1 hr.le]

/-- Noise crossing theorem (`main.tex:1481-1484`): for `r > 0`, `0 < s ≤ r / 100`, and
`1 ≤ τ ≤ 4`, there exist at least two noise crossings `ν₁ ∈ (0, r)` and `ν₂ ∈ (r, ∞)`. -/
theorem exists_two_noise_crossings {s r τ : ℝ}
    (hr : 0 < r) (hs0 : 0 < s) (hs1 : s ≤ r / 100) (hτ1 : 1 ≤ τ) (hτ4 : τ ≤ 4) :
    (∃ ν₁ ∈ Set.Ioo 0 r,
      limitingOracleRisk .standardized s r ν₁ τ = limitingOracleRisk .unscaled s r ν₁ τ) ∧
      (∃ ν₂ ∈ Set.Ioi r,
        limitingOracleRisk .standardized s r ν₂ τ = limitingOracleRisk .unscaled s r ν₂ τ) := by
  have hτ0 : 0 ≤ τ := by linarith
  let d : ℝ → ℝ := fun ν ↦
    limitingOracleRisk .standardized s r ν τ - limitingOracleRisk .unscaled s r ν τ
  have hd_cont : Continuous d :=
    (Metric.continuous_iff.mpr fun ν₀ ε hε ↦ ⟨ε / 2, by positivity, fun ν hν ↦ by
      rw [Real.dist_eq] at hν ⊢
      have hS := abs_limitingOracleRisk_noise_sub_le .standardized s r ν ν₀ hτ0
      have hU := abs_limitingOracleRisk_noise_sub_le .unscaled s r ν ν₀ hτ0
      have hsub : d ν - d ν₀ =
          (limitingOracleRisk .standardized s r ν τ - limitingOracleRisk .standardized s r ν₀ τ) -
            (limitingOracleRisk .unscaled s r ν τ - limitingOracleRisk .unscaled s r ν₀ τ) := by
        dsimp [d]; ring
      rw [hsub]
      exact (abs_sub _ _).trans_lt (by linarith)⟩)
  have hd0 : 0 < d 0 := by
    dsimp [d]; rw [limitingOracleRisk_sub_at_zero_noise hs0.le hr.le hτ0]; positivity
  have hdr : d r < 0 := by
    have := limitingOracleRisk_standardized_lt_unscaled_at_noise_eq_rare hr hs1 hτ1 hτ4
    dsimp [d]; linarith
  have hlim := tendsto_limitingOracleRisk_sub_noise_atTop hs0.le hr.le hτ0
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).1 0 (by positivity))
  let νhi := max N (r + 1)
  have hνhi_gt : r < νhi := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hdhi : 0 < d νhi := hN νhi (le_max_left _ _)
  obtain ⟨ν₁, hν₁_mem, hν₁_eq⟩ :=
    intermediate_value_Icc' hr.le hd_cont.continuousOn ⟨hdr.le, hd0.le⟩
  obtain ⟨ν₂, hν₂_mem, hν₂_eq⟩ :=
    intermediate_value_Icc hνhi_gt.le hd_cont.continuousOn ⟨hdr.le, hdhi.le⟩
  have hν₁_0 : 0 < ν₁ := lt_of_le_of_ne hν₁_mem.1 (by rintro rfl; linarith)
  have hν₁_r : ν₁ < r := lt_of_le_of_ne hν₁_mem.2 (by rintro rfl; linarith)
  have hν₂_r : r < ν₂ := lt_of_le_of_ne hν₂_mem.1 (by rintro rfl; linarith)
  exact ⟨⟨ν₁, ⟨hν₁_0, hν₁_r⟩, sub_eq_zero.mp hν₁_eq⟩, ⟨ν₂, hν₂_r, sub_eq_zero.mp hν₂_eq⟩⟩

/-! ### Table 2 Regime Verification (`s = 1/10, r = 1, τ = 2`, `main.tex:1488-1506`) -/

private def table2ULoBox (j0 j1 : ℕ) (nuNum nuDen : ℤ) : Option IVal :=
  let a0 := some (IVal.rat (j0 : ℤ) 4096)
  let a1 := some (IVal.rat (j1 : ℤ) 4096)
  let nu := some (IVal.rat nuNum nuDen)
  let h0 := oDiv (oMul nu a0) (oSub (ip 8) a0)
  let P0 := oDiv (oMul a0 (oAdd nu h0)) (oSub (ip 2) a0)
  let m0 := oMinC S P0
  let z1 := oExp (oScale 2 (oMul a1 (oSub (ip 2) a1)))
  oHalf (oAdd h0 (oAdd m0 (oMul (oSub (ip 1) m0) z1)))

private def table2SCandBox (nuNum nuDen aNum aDen : ℤ) : Option IVal :=
  let v := some (IVal.rat 41 40)
  let nu := some (IVal.rat nuNum nuDen)
  let a := some (IVal.rat aNum aDen)
  let p := oDiv a (oSub (ip 2) a)
  let z := oExp (oScale 2 (oMul a (oSub (ip 2) a)))
  oHalf (oAdd (oMul v z) (oMul (oMul nu p) (oSub (ip 1) z)))

private def checkTable2Leaf (sc : Option IVal) (nuNum nuDen : ℤ)
    (j0 j1 : ℕ) (_ _ _ _ gap : ℤ) : Bool :=
  checkOptLo (oSub (table2ULoBox j0 j1 nuNum nuDen) sc) gap

private lemma table2ULoBox_mem (j0 j1 : ℕ) (nuNum nuDen : ℤ) (hd : 0 < nuDen) :
    let a0 : ℝ := (j0 : ℝ) / 4096
    let a1 : ℝ := (j1 : ℝ) / 4096
    let ν : ℝ := (nuNum : ℝ) / (nuDen : ℝ)
    let h0 := ν * a0 / (8 - a0)
    let m0 := min ((S : ℝ) / Sr) (a0 * (ν + h0) / (2 - a0))
    let z1 := Real.exp (-(2 * (a1 * (2 - a1))))
    OMem (table2ULoBox j0 j1 nuNum nuDen) ((h0 + (m0 + (1 - m0) * z1)) / 2) := by
  intro a0 a1 ν h0 m0 z1
  have ha0 : OMem (some (IVal.rat (j0 : ℤ) 4096)) a0 := by
    simpa [a0] using om_rat (num := (j0 : ℤ)) (by norm_num : (0 : ℤ) < 4096)
  have ha1 : OMem (some (IVal.rat (j1 : ℤ) 4096)) a1 := by
    simpa [a1] using om_rat (num := (j1 : ℤ)) (by norm_num : (0 : ℤ) < 4096)
  have hnu : OMem (some (IVal.rat nuNum nuDen)) ν := om_rat hd
  have hh0 := oDiv_mem (oMul_mem hnu ha0) (oSub_mem om8 ha0)
  have hP0 := oDiv_mem (oMul_mem ha0 (oAdd_mem hnu hh0)) (oSub_mem om2 ha0)
  have hm0 := oMinC_mem (c := S) hP0
  have hz1 := oExp_mem (oScale_mem 2 (oMul_mem ha1 (oSub_mem om2 ha1)))
  exact oHalf_mem (oAdd_mem hh0 (oAdd_mem hm0 (oMul_mem (oSub_mem om1 hm0) hz1)))

private lemma table2SCandBox_mem (nuNum nuDen aNum aDen : ℤ) (hnd : 0 < nuDen) (had : 0 < aDen) :
    OMem (table2SCandBox nuNum nuDen aNum aDen)
      (limitingObjective .standardized (1 / 10) 1 ((nuNum : ℝ) / (nuDen : ℝ)) 2
        ((aNum : ℝ) / (aDen : ℝ))) := by
  have hv : OMem (some (IVal.rat 41 40)) (initialSubgroupSignal (1 / 10) 1) := by
    rw [initialSubgroupSignal_def]; norm_num; exact om_rat (by norm_num)
  have hnu : OMem (some (IVal.rat nuNum nuDen)) ((nuNum : ℝ) / (nuDen : ℝ)) := om_rat hnd
  have ha : OMem (some (IVal.rat aNum aDen)) ((aNum : ℝ) / (aDen : ℝ)) := om_rat had
  have hp := oDiv_mem ha (oSub_mem om2 ha)
  have hz := oExp_mem (oScale_mem 2 (oMul_mem ha (oSub_mem om2 ha)))
  have hobj := oHalf_mem (oAdd_mem (oMul_mem hv hz) (oMul_mem (oMul_mem hnu hp) (oSub_mem om1 hz)))
  convert hobj using 1
  · rfl
  · rw [limitingObjective_standardized, limitingDecayFactor_def, limitingDecayRate_def]
    push_cast
    ring

private lemma table2_lt_of_tree (nuNum nuDen aNum aDen : ℤ) (hnd : 0 < nuDen) (had : 0 < aDen)
    (hnu0 : 0 ≤ (nuNum : ℝ) / (nuDen : ℝ)) (ha0 : 0 ≤ (aNum : ℝ) / (aDen : ℝ))
    (ha1 : (aNum : ℝ) / (aDen : ℝ) ≤ 1) (tree : CertTree)
    (htree : verifyTree (checkTable2Leaf (table2SCandBox nuNum nuDen aNum aDen) nuNum nuDen)
      0 4096 0 0 S S 1 tree = true) :
    let ν : ℝ := (nuNum : ℝ) / (nuDen : ℝ)
    limitingOracleRisk .standardized (1 / 10) 1 ν 2 <
      limitingOracleRisk .unscaled (1 / 10) 1 ν 2 := by
  intro ν
  have hsound : ∀ {q τ : ℝ} {j : Fin 4096},
      (⟨0, 0⟩ : IVal).mem q → (⟨S, S⟩ : IVal).mem τ → 0 ≤ j.1 → j.1 + 1 ≤ 4096 →
      ∀ α ∈ Set.Icc ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096),
        limitingObjective .standardized (1 / 10) 1 ν 2 ((aNum : ℝ) / (aDen : ℝ)) +
          ((1 : ℤ) : ℝ) / Sr ≤ limitingObjective .unscaled (1 / 10) 1 ν 2 α :=
    fun {q τ j} hq hτ hj0' hj1' ↦ verifyTree_sound
      (checkTable2Leaf (table2SCandBox nuNum nuDen aNum aDen) nuNum nuDen)
      (fun (gap : ℤ) (_ _ : ℝ) (j : Fin 4096) ↦
        ∀ α ∈ Set.Icc ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096),
          limitingObjective .standardized (1 / 10) 1 ν 2 ((aNum : ℝ) / (aDen : ℝ)) +
            (gap : ℝ) / Sr ≤ limitingObjective .unscaled (1 / 10) 1 ν 2 α)
      (fun {j0 j1 : ℕ} {q0 q1 t0 t1 gap : ℤ} hj01 hj1 _ _ _ _ _ hchk {q τ : ℝ} {j : Fin 4096}
          _ _ hj_lo hj_hi α hα ↦ by
        set a0 : ℝ := (j0 : ℝ) / 4096
        set a1 : ℝ := (j1 : ℝ) / 4096
        have hcert := checkOptLo_sound (oSub_mem (table2ULoBox_mem j0 j1 nuNum nuDen hnd)
          (table2SCandBox_mem nuNum nuDen aNum aDen hnd had)) hchk
        rw [div_self Sr_pos.ne'] at hcert
        have ha0_nn : 0 ≤ a0 := by positivity
        have ha0_le : a0 ≤ α :=
          (div_le_div_of_nonneg_right (by exact_mod_cast hj_lo : (j0 : ℝ) ≤ j.1)
            (by norm_num)).trans hα.1
        have hα_le : α ≤ a1 := hα.2.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hj_hi : (j.1 : ℝ) + 1 ≤ j1) (by norm_num))
        have ha1_1 : a1 ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast hj1)
        have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0_nn.trans ha0_le, hα_le.trans ha1_1⟩
        have hh_le : ν * a0 / (8 - a0) ≤ unscaledCommonNoise ν α := by
          rw [unscaledCommonNoise_def, div_le_div_iff₀ (by linarith) (by linarith [hα_mem.2])]
          nlinarith
        have hP_le : a0 * (ν + ν * a0 / (8 - a0)) / (2 - a0) ≤
            α * (ν + unscaledCommonNoise ν α) / (2 - α) := by
          have hh_nn : 0 ≤ ν + ν * a0 / (8 - a0) := by
            have : 0 ≤ ν * a0 / (8 - a0) := div_nonneg (mul_nonneg hnu0 ha0_nn) (by linarith)
            linarith
          have hr_le : a0 / (2 - a0) ≤ α / (2 - α) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith [hα_mem.2])]; nlinarith
          rw [show a0 * (ν + ν * a0 / (8 - a0)) / (2 - a0) =
              (a0 / (2 - a0)) * (ν + ν * a0 / (8 - a0)) by ring,
            show α * (ν + unscaledCommonNoise ν α) / (2 - α) =
              (α / (2 - α)) * (ν + unscaledCommonNoise ν α) by ring]
          exact mul_le_mul hr_le (by linarith) hh_nn (div_nonneg hα_mem.1 (by linarith [hα_mem.2]))
        set m0 := min 1 (a0 * (ν + ν * a0 / (8 - a0)) / (2 - a0))
        set m := min 1 (α * (ν + unscaledCommonNoise ν α) / (2 - α))
        have hm01 : m0 ≤ 1 := min_le_left _ _
        have hm0_le : m0 ≤ m := min_le_min le_rfl hP_le
        have hz_le : Real.exp (-(2 * (a1 * (2 - a1)))) ≤ limitingDecayFactor 2 α := by
          rw [limitingDecayFactor_def, limitingDecayRate_def, Real.exp_le_exp]
          have hd : α * (2 - α) ≤ a1 * (2 - a1) := by
            have : a1 * (2 - a1) - α * (2 - α) = (a1 - α) * (2 - α - a1) := by ring
            nlinarith [hα_mem.2]
          linarith
        have hz1 := one_sub_decayFactor_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα_mem
        have hlow : (ν * a0 / (8 - a0) + (m0 + (1 - m0) * Real.exp (-(2 * (a1 * (2 - a1)))))) / 2 ≤
            limitingObjective .unscaled (1 / 10) 1 ν 2 α := by
          rw [limitingObjective_unscaled]
          have h1 : m0 + (1 - m0) * Real.exp (-(2 * (a1 * (2 - a1)))) ≤
              m0 + (1 - m0) * limitingDecayFactor 2 α := by nlinarith [sub_nonneg.mpr hm01]
          have h2 : m0 + (1 - m0) * limitingDecayFactor 2 α ≤
              m + (1 - m) * limitingDecayFactor 2 α := by
            have : (m + (1 - m) * limitingDecayFactor 2 α) -
                (m0 + (1 - m0) * limitingDecayFactor 2 α) =
                (m - m0) * (1 - limitingDecayFactor 2 α) := by ring
            nlinarith [sub_nonneg.mpr hm0_le]
          have h3 : m + (1 - m) * limitingDecayFactor 2 α ≤ 1 * limitingDecayFactor 2 α +
              (α * (ν + unscaledCommonNoise ν α) / (2 - α)) * (1 - limitingDecayFactor 2 α) := by
            have hmP : m ≤ α * (ν + unscaledCommonNoise ν α) / (2 - α) := min_le_right _ _
            have : m + (1 - m) * limitingDecayFactor 2 α =
                limitingDecayFactor 2 α + m * (1 - limitingDecayFactor 2 α) := by ring
            rw [this]; nlinarith [mul_le_mul_of_nonneg_right hmP hz1]
          linarith [hh_le, h1, h2, h3]
        linarith)
      tree (by norm_num) le_rfl le_rfl le_rfl (by decide) le_rfl le_rfl htree hq hτ hj0' hj1'
  have hS_le := limitingOracleRisk_le .standardized (1 / 10) 1 ν 2 ⟨ha0, ha1⟩
  have hU_ge : limitingObjective .standardized (1 / 10) 1 ν 2 ((aNum : ℝ) / (aDen : ℝ)) +
      (1 : ℝ) / Sr ≤ limitingOracleRisk .unscaled (1 / 10) 1 ν 2 := by
    refine le_limitingOracleRisk .unscaled (1 / 10) 1 ν 2 fun α hα ↦ ?_
    obtain ⟨j, hj0, hj1⟩ := exists_fin4096_mem hα
    simpa only [Int.cast_one] using
      hsound (IVal.pt_mem 0) (IVal.pt_mem S) (Nat.zero_le j.1) j.isLt α ⟨hj0, hj1⟩
  have hsr : (0 : ℝ) < (1 : ℝ) / Sr := by positivity
  linarith

private def t2TreePointOne : CertTree :=
  .a .l (.a (.a .l (.a .l .l)) (.a (.a .l .l) .l))

private def t2TreeOne : CertTree :=
  .a (.a (.a .l (.a .l .l)) (.a (.a (.a .l .l) (.a .l .l)) (.a (.a .l .l) .l))) .l

private lemma table2_cert_point_one :
    verifyTree (checkTable2Leaf (table2SCandBox 1 10 4 5) 1 10)
      0 4096 0 0 S S 1 t2TreePointOne = true := by
  decide

private lemma table2_cert_one :
    verifyTree (checkTable2Leaf (table2SCandBox 1 1 1 2) 1 1)
      0 4096 0 0 S S 1 t2TreeOne = true := by
  decide

/-- Table 2 (`ν = 0`, `s = 1/10, r = 1, τ = 2`): `L_U < L_S`. -/
theorem table2_row_zero_noise :
    limitingOracleRisk .unscaled (1 / 10) 1 0 2 <
      limitingOracleRisk .standardized (1 / 10) 1 0 2 := by
  obtain ⟨hS, hU⟩ := limitingOracleRisk_zero_noise (s := 1 / 10) (r := 1) (τ := 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hS, hU, initialSubgroupSignal_def]
  linarith [Real.exp_pos (-2 : ℝ)]

/-- Table 2 (`ν = 0.1`, `s = 1/10, r = 1, τ = 2`): `L_S < L_U`. -/
theorem table2_row_point_one_noise :
    limitingOracleRisk .standardized (1 / 10) 1 (1 / 10) 2 <
      limitingOracleRisk .unscaled (1 / 10) 1 (1 / 10) 2 := by
  simpa using table2_lt_of_tree 1 10 4 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) t2TreePointOne table2_cert_point_one

/-- Table 2 (`ν = 1`, `s = 1/10, r = 1, τ = 2`): `L_S < L_U`. -/
theorem table2_row_one_noise :
    limitingOracleRisk .standardized (1 / 10) 1 1 2 <
      limitingOracleRisk .unscaled (1 / 10) 1 1 2 := by
  simpa using table2_lt_of_tree 1 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) t2TreeOne table2_cert_one

/-- Table 2 (`ν = 100`, `s = 1/10, r = 1, τ = 2`): `L_U = 1 / 2 < L_S`. -/
theorem table2_row_hundred_noise :
    limitingOracleRisk .unscaled (1 / 10) 1 100 2 = 1 / 2 ∧
      1 / 2 < limitingOracleRisk .standardized (1 / 10) 1 100 2 := by
  have hU : limitingOracleRisk .unscaled (1 / 10) 1 100 2 = 1 / 2 := by
    simpa using limitingOracleRisk_unscaled_of_large_noise (s := 1 / 10) (r := 1) (ν := 100)
      (τ := 2) zero_le_one (by norm_num) (by norm_num)
  refine ⟨hU, lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 1 / 2 + 1 / 1000) ?_⟩
  refine le_limitingOracleRisk .standardized (1 / 10) 1 100 2 fun α hα ↦ ?_
  rw [limitingObjective_standardized, initialSubgroupSignal_def, limitingDecayFactor_def,
    limitingDecayRate_def]
  have h2_pos : 0 < 2 - α := by linarith [hα.2]
  set z := Real.exp (-2 * (α * (2 - α)))
  have hz_ge : 1 - 2 * (α * (2 - α)) ≤ z := by
    linarith [Real.add_one_le_exp (-2 * (α * (2 - α)))]
  rcases le_total (2 / 101) α with hge | hlt
  · have hge2 : (1 : ℝ) ≤ 100 * α / (2 - α) := (one_le_div h2_pos).mpr (by linarith)
    have hz_ge_e2 : Real.exp (-2) ≤ z := by
      dsimp [z]; rw [Real.exp_le_exp]; nlinarith [sq_nonneg (α - 1)]
    have h1z : 0 ≤ 1 - z := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg hα.1 (by linarith [hα.2] : 0 ≤ 2 - α)]))
    have he2 : (1 : ℝ) / 8 ≤ Real.exp (-2) := by
      have hbd := Real.exp_bound' (x := 1) (n := 3) zero_le_one le_rfl (by decide)
      have hfac : Nat.factorial 3 = 6 := by decide
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, hfac] at hbd
      have h1 : Real.exp 1 ≤ 49 / 18 := by norm_num at hbd ⊢; linarith
      have h2 : Real.exp 2 < 8 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
      exact h2.le.trans_eq (by norm_num)
    nlinarith
  · have h1z_le : 1 - z ≤ 2 * (α * (2 - α)) := by linarith
    have hcoeff_nn : 0 ≤ (2 - 101 * α) / (2 - α) := div_nonneg (by linarith) h2_pos.le
    have hprod : ((2 - 101 * α) / (2 - α)) * (1 - z) ≤ 2 * α * (2 - 101 * α) := by
      have hm := mul_le_mul_of_nonneg_left h1z_le hcoeff_nn
      have hid : ((2 - 101 * α) / (2 - α)) * (2 * (α * (2 - α))) = 2 * α * (2 - 101 * α) := by
        field_simp [h2_pos.ne']
      linarith
    have hid2 : (1 / 10 / 4 + 1) * z + 100 * α / (2 - α) * (1 - z) - 1 =
        (1 / 40) * z - ((2 - 101 * α) / (2 - α)) * (1 - z) := by
      field_simp [h2_pos.ne']; ring
    have hz_ge4 : 1 - 4 * α ≤ z := by nlinarith [sq_nonneg α]
    have hsq : 1 / 500 ≤ (1 / 40) * (1 - 4 * α) - 2 * α * (2 - 101 * α) := by
      nlinarith [sq_nonneg (α - 41 / 4040)]
    linarith


end Papers.arxiv_2610_16845
