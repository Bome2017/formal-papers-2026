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

public import Papers.arxiv_2610_16845.LimitingOracles
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Variational Dimensionless Objectives and Unique Optimal Rates

Dimensionless limiting objectives `J_S` and `J_U`, signal-to-noise homogeneity, monotone derivative
quotients `Q_S` and `Q_U`, and complete classification of unique optimal learning rates across all
`(v, r, ν, τ)` signal and noise regimes (including zero noise and the boundary equality
`r * τ = ν / 16`) for `arXiv:2610.16845v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16845.dimObjectiveS` / `dimObjectiveU` /
  `dimOracleRiskS` / `dimOracleRiskU`: dimensionless objectives and oracle risks `J_S`, `J_U`,
  positive-noise equivalences, and positive-scaling homogeneity (`limitingOracleRisk_smul`).
* `Papers.arxiv_2610_16845.optRateQuotientS` / `optRateQuotientU`: monotone derivative
  quotients `Q_S`, `Q_U`, their exact `HasDerivAt` identities, strict monotonicity on `[0, 1)`,
  and endpoint limits.
* `Papers.arxiv_2610_16845.existsUnique_min_dimObjectiveS` /
  `existsUnique_min_limitingObjective_standardized` / `unique_min_dimObjectiveS_zero` /
  `unique_min_limitingObjective_standardized_zero`: unique positive optimal rate `Q_S = v / ν`
  for `v, ν > 0` and unique zero optimal rate for `v = 0, ν > 0`.
* `Papers.arxiv_2610_16845.existsUnique_min_dimObjectiveU_pos` /
  `existsUnique_min_limitingObjective_unscaled_pos` / `unique_min_dimObjectiveU_le` /
  `unique_min_limitingObjective_unscaled_zero`: unique positive optimal rate `Q_U = r / ν` for
  `r τ > ν / 16` and unique zero optimal rate for `r τ ≤ ν / 16`.
* `Papers.arxiv_2610_16845.limitingOracleRisk_zero_noise` /
  `limitingOracleRisk_standardized_zero_noise` / `limitingOracleRisk_unscaled_zero_noise`:
  exact zero-noise formulas `v exp(-τ) / 2` and `r exp(-τ) / 2`, uniqueness at `α = 1`, and
  zero-signal identities.

## Source correspondence

* Section 3 (`main.tex` lines 531–534) and Appendix C, Subsection C.1 (`sec:oracle-variational`,
  `main.tex` lines 1381–1427) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open Filter
open scoped Topology

/-! ### Dimensionless Objectives, Equivalences, and Homogeneity (`main.tex:1384-1402`) -/

/-- Dimensionless standardized noise coefficient `p(α) = α / (2 - α)`. -/
noncomputable def dimNoiseCoeffS (α : ℝ) : ℝ := α / (2 - α)
lemma dimNoiseCoeffS_def (α : ℝ) : dimNoiseCoeffS α = α / (2 - α) := by rfl
@[simp] lemma dimNoiseCoeffS_zero : dimNoiseCoeffS 0 = 0 := by simp [dimNoiseCoeffS]

/-- Dimensionless unscaled common-coordinate noise coefficient `h(α) = α / (8 - α)`. -/
noncomputable def dimCommonNoiseCoeff (α : ℝ) : ℝ := α / (8 - α)
lemma dimCommonNoiseCoeff_def (α : ℝ) : dimCommonNoiseCoeff α = α / (8 - α) := by rfl
@[simp] lemma dimCommonNoiseCoeff_zero : dimCommonNoiseCoeff 0 = 0 := by simp [dimCommonNoiseCoeff]

/-- Dimensionless unscaled rare-coordinate noise coefficient `P(α) = p(α)(1 + h(α))`. -/
noncomputable def dimNoiseCoeffU (α : ℝ) : ℝ := dimNoiseCoeffS α * (1 + dimCommonNoiseCoeff α)
lemma dimNoiseCoeffU_def (α : ℝ) :
    dimNoiseCoeffU α = dimNoiseCoeffS α * (1 + dimCommonNoiseCoeff α) := by rfl
@[simp] lemma dimNoiseCoeffU_zero : dimNoiseCoeffU 0 = 0 := by simp [dimNoiseCoeffU]

/-- Dimensionless standardized limiting objective `x z_τ(α) + p(α)(1 - z_τ(α))`. -/
noncomputable def dimObjectiveS (x τ α : ℝ) : ℝ :=
  x * limitingDecayFactor τ α + dimNoiseCoeffS α * (1 - limitingDecayFactor τ α)
lemma dimObjectiveS_def (x τ α : ℝ) :
    dimObjectiveS x τ α =
      x * limitingDecayFactor τ α + dimNoiseCoeffS α * (1 - limitingDecayFactor τ α) := by rfl
@[simp] lemma dimObjectiveS_zero (x τ : ℝ) : dimObjectiveS x τ 0 = x := by
  simp [dimObjectiveS, limitingDecayFactor_def, limitingDecayRate_def]

/-- Dimensionless unscaled limiting objective `ρ z_τ(α) + h(α) + P(α)(1 - z_τ(α))`. -/
noncomputable def dimObjectiveU (ρ τ α : ℝ) : ℝ :=
  ρ * limitingDecayFactor τ α + dimCommonNoiseCoeff α +
    dimNoiseCoeffU α * (1 - limitingDecayFactor τ α)
lemma dimObjectiveU_def (ρ τ α : ℝ) :
    dimObjectiveU ρ τ α = ρ * limitingDecayFactor τ α + dimCommonNoiseCoeff α +
      dimNoiseCoeffU α * (1 - limitingDecayFactor τ α) := by rfl
@[simp] lemma dimObjectiveU_zero (ρ τ : ℝ) : dimObjectiveU ρ τ 0 = ρ := by
  simp [dimObjectiveU, limitingDecayFactor_def, limitingDecayRate_def]

/-- Dimensionless standardized oracle risk `J_S(x, τ) = inf_{α ∈ [0, 1]} dimObjectiveS`. -/
noncomputable def dimOracleRiskS (x τ : ℝ) : ℝ := sInf (dimObjectiveS x τ '' Set.Icc 0 1)
lemma dimOracleRiskS_def (x τ : ℝ) :
    dimOracleRiskS x τ = sInf (dimObjectiveS x τ '' Set.Icc 0 1) := by rfl

/-- Dimensionless unscaled oracle risk `J_U(ρ, τ) = inf_{α ∈ [0, 1]} dimObjectiveU`. -/
noncomputable def dimOracleRiskU (ρ τ : ℝ) : ℝ := sInf (dimObjectiveU ρ τ '' Set.Icc 0 1)
lemma dimOracleRiskU_def (ρ τ : ℝ) :
    dimOracleRiskU ρ τ = sInf (dimObjectiveU ρ τ '' Set.Icc 0 1) := by rfl

private lemma continuousOn_limitingDecayFactor (τ : ℝ) (s : Set ℝ) :
    ContinuousOn (limitingDecayFactor τ) s := by
  have hd : ContinuousOn (fun α : ℝ ↦ -τ * (α * (2 - α))) s :=
    continuousOn_const.mul (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
  exact (Real.continuous_exp.comp_continuousOn hd).congr fun α _ ↦ by
    dsimp only [Function.comp_def]; rw [limitingDecayFactor_def, limitingDecayRate_def]

private lemma continuousOn_dimNoiseCoeffS_Icc : ContinuousOn dimNoiseCoeffS (Set.Icc 0 1) := by
  have h2 : ∀ α ∈ Set.Icc (0 : ℝ) 1, 2 - α ≠ 0 := fun α hα ↦ by linarith [hα.2]
  exact (continuousOn_id.div (continuousOn_const.sub continuousOn_id) h2).congr
    fun _ _ ↦ (dimNoiseCoeffS_def _).symm

private lemma continuousOn_dimCommonNoiseCoeff_Icc :
    ContinuousOn dimCommonNoiseCoeff (Set.Icc 0 1) := by
  have h8 : ∀ α ∈ Set.Icc (0 : ℝ) 1, 8 - α ≠ 0 := fun α hα ↦ by linarith [hα.2]
  exact (continuousOn_id.div (continuousOn_const.sub continuousOn_id) h8).congr
    fun _ _ ↦ (dimCommonNoiseCoeff_def _).symm

private lemma continuousOn_dimNoiseCoeffU_Icc : ContinuousOn dimNoiseCoeffU (Set.Icc 0 1) :=
  (continuousOn_dimNoiseCoeffS_Icc.mul
    (continuousOn_const.add continuousOn_dimCommonNoiseCoeff_Icc)).congr
    fun _ _ ↦ (dimNoiseCoeffU_def _).symm

lemma continuousOn_dimObjectiveS (x τ : ℝ) : ContinuousOn (dimObjectiveS x τ) (Set.Icc 0 1) := by
  have hz := continuousOn_limitingDecayFactor τ (Set.Icc 0 1)
  exact ((continuousOn_const.mul hz).add
    (continuousOn_dimNoiseCoeffS_Icc.mul (continuousOn_const.sub hz))).congr
    fun _ _ ↦ (dimObjectiveS_def x τ _).symm

lemma continuousOn_dimObjectiveU (ρ τ : ℝ) : ContinuousOn (dimObjectiveU ρ τ) (Set.Icc 0 1) := by
  have hz := continuousOn_limitingDecayFactor τ (Set.Icc 0 1)
  exact (((continuousOn_const.mul hz).add continuousOn_dimCommonNoiseCoeff_Icc).add
    (continuousOn_dimNoiseCoeffU_Icc.mul (continuousOn_const.sub hz))).congr
    fun _ _ ↦ (dimObjectiveU_def ρ τ _).symm

private lemma exists_mem_Icc_min_of_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, f α = sInf (f '' Set.Icc 0 1) ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, f α ≤ f β := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  obtain ⟨α, hα, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  exact ⟨α, hα, le_antisymm
    (le_csInf (hne.image _) (by rintro _ ⟨β, hβ, rfl⟩; exact hmin hβ))
    (csInf_le ⟨f α, by rintro _ ⟨β, hβ, rfl⟩; exact hmin hβ⟩ ⟨α, hα, rfl⟩), fun _ hβ ↦ hmin hβ⟩

/-- Attainment of `dimOracleRiskS` on the compact interval `[0, 1]`. -/
theorem exists_mem_Icc_dimObjectiveS_eq (x τ : ℝ) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, dimObjectiveS x τ α = dimOracleRiskS x τ ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, dimObjectiveS x τ α ≤ dimObjectiveS x τ β :=
  exists_mem_Icc_min_of_cont (continuousOn_dimObjectiveS x τ)

/-- Attainment of `dimOracleRiskU` on the compact interval `[0, 1]`. -/
theorem exists_mem_Icc_dimObjectiveU_eq (ρ τ : ℝ) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, dimObjectiveU ρ τ α = dimOracleRiskU ρ τ ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, dimObjectiveU ρ τ α ≤ dimObjectiveU ρ τ β :=
  exists_mem_Icc_min_of_cont (continuousOn_dimObjectiveU ρ τ)

lemma dimOracleRiskS_le (x τ : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    dimOracleRiskS x τ ≤ dimObjectiveS x τ α := by
  obtain ⟨_, -, heq, hle⟩ := exists_mem_Icc_dimObjectiveS_eq x τ; exact heq ▸ hle α hα

lemma le_dimOracleRiskS (x τ : ℝ) {c : ℝ}
    (hc : ∀ α ∈ Set.Icc (0 : ℝ) 1, c ≤ dimObjectiveS x τ α) : c ≤ dimOracleRiskS x τ := by
  obtain ⟨α0, hα0, heq, -⟩ := exists_mem_Icc_dimObjectiveS_eq x τ; exact heq ▸ hc α0 hα0

lemma dimOracleRiskU_le (ρ τ : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    dimOracleRiskU ρ τ ≤ dimObjectiveU ρ τ α := by
  obtain ⟨_, -, heq, hle⟩ := exists_mem_Icc_dimObjectiveU_eq ρ τ; exact heq ▸ hle α hα

lemma le_dimOracleRiskU (ρ τ : ℝ) {c : ℝ}
    (hc : ∀ α ∈ Set.Icc (0 : ℝ) 1, c ≤ dimObjectiveU ρ τ α) : c ≤ dimOracleRiskU ρ τ := by
  obtain ⟨α0, hα0, heq, -⟩ := exists_mem_Icc_dimObjectiveU_eq ρ τ; exact heq ▸ hc α0 hα0

theorem limitingObjective_standardized_eq_dimObjectiveS (s r : ℝ) {ν : ℝ} (hν : ν ≠ 0)
    (τ α : ℝ) :
    limitingObjective .standardized s r ν τ α =
      ν * dimObjectiveS (initialSubgroupSignal s r / ν) τ α / 2 := by
  rw [limitingObjective_standardized, dimObjectiveS_def, dimNoiseCoeffS_def]; field_simp [hν]

theorem limitingObjective_unscaled_eq_dimObjectiveU (s r : ℝ) {ν : ℝ} (hν : ν ≠ 0) (τ α : ℝ) :
    limitingObjective .unscaled s r ν τ α = ν * dimObjectiveU (r / ν) τ α / 2 := by
  rw [limitingObjective_unscaled, dimObjectiveU_def, dimNoiseCoeffU_def, dimNoiseCoeffS_def,
    dimCommonNoiseCoeff_def, unscaledCommonNoise_def]
  by_cases h8 : 8 - α = 0
  · have h8' : α = 8 := by linarith
    subst h8'; field_simp [hν]; ring
  · field_simp [hν, h8]; ring

theorem limitingOracleRisk_standardized_eq_dimOracleRiskS (s r : ℝ) {ν : ℝ} (hν : 0 < ν)
    (τ : ℝ) :
    limitingOracleRisk .standardized s r ν τ =
      ν * dimOracleRiskS (initialSubgroupSignal s r / ν) τ / 2 := by
  obtain ⟨α1, hα1, heq1, -⟩ := exists_mem_Icc_limitingObjective_eq .standardized s r ν τ
  obtain ⟨α2, hα2, heq2, -⟩ := exists_mem_Icc_dimObjectiveS_eq (initialSubgroupSignal s r / ν) τ
  have hL := limitingOracleRisk_le .standardized s r ν τ hα2
  rw [limitingObjective_standardized_eq_dimObjectiveS s r hν.ne' τ α2, heq2] at hL
  have hR := dimOracleRiskS_le (initialSubgroupSignal s r / ν) τ hα1
  have heq := limitingObjective_standardized_eq_dimObjectiveS s r hν.ne' τ α1
  have hmul : ν * dimOracleRiskS (initialSubgroupSignal s r / ν) τ / 2 ≤
      ν * dimObjectiveS (initialSubgroupSignal s r / ν) τ α1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left hR hν.le]
  linarith [hL, heq1, heq, hmul]

theorem limitingOracleRisk_unscaled_eq_dimOracleRiskU (s r : ℝ) {ν : ℝ} (hν : 0 < ν) (τ : ℝ) :
    limitingOracleRisk .unscaled s r ν τ = ν * dimOracleRiskU (r / ν) τ / 2 := by
  obtain ⟨α1, hα1, heq1, -⟩ := exists_mem_Icc_limitingObjective_eq .unscaled s r ν τ
  obtain ⟨α2, hα2, heq2, -⟩ := exists_mem_Icc_dimObjectiveU_eq (r / ν) τ
  have hL := limitingOracleRisk_le .unscaled s r ν τ hα2
  rw [limitingObjective_unscaled_eq_dimObjectiveU s r hν.ne' τ α2, heq2] at hL
  have hR := dimOracleRiskU_le (r / ν) τ hα1
  have heq := limitingObjective_unscaled_eq_dimObjectiveU s r hν.ne' τ α1
  have hmul : ν * dimOracleRiskU (r / ν) τ / 2 ≤ ν * dimObjectiveU (r / ν) τ α1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left hR hν.le]
  linarith [hL, heq1, heq, hmul]

/-- Positive homogeneity of `limitingObjective` under simultaneous scaling of `(s, r, ν)`. -/
theorem limitingObjective_smul (A : FeatureScaling) (c s r ν τ α : ℝ) :
    limitingObjective A (c * s) (c * r) (c * ν) τ α = c * limitingObjective A s r ν τ α := by
  cases A <;> simp [limitingObjective_standardized, limitingObjective_unscaled,
    initialSubgroupSignal_def, unscaledCommonNoise_def] <;> ring

/-- Positive homogeneity of `limitingOracleRisk` under simultaneous scaling of `(s, r, ν)`. -/
theorem limitingOracleRisk_smul (A : FeatureScaling) {c : ℝ} (hc : 0 ≤ c) (s r ν τ : ℝ) :
    limitingOracleRisk A (c * s) (c * r) (c * ν) τ = c * limitingOracleRisk A s r ν τ := by
  obtain ⟨α1, hα1, heq1, -⟩ := exists_mem_Icc_limitingObjective_eq A (c * s) (c * r) (c * ν) τ
  obtain ⟨α2, hα2, heq2, -⟩ := exists_mem_Icc_limitingObjective_eq A s r ν τ
  apply le_antisymm
  · have hle := limitingOracleRisk_le A (c * s) (c * r) (c * ν) τ hα2
    rwa [limitingObjective_smul, heq2] at hle
  · have hmul := mul_le_mul_of_nonneg_left (limitingOracleRisk_le A s r ν τ hα1) hc
    rwa [← limitingObjective_smul, heq1] at hmul

/-- Positive scaling of `(s, r, ν)` preserves the set of minimizers on `[0, 1]`. -/
theorem min_limitingObjective_smul_iff (A : FeatureScaling) {c : ℝ} (hc : 0 < c)
    (s r ν τ α : ℝ) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1,
      limitingObjective A (c * s) (c * r) (c * ν) τ α ≤
        limitingObjective A (c * s) (c * r) (c * ν) τ β) ↔
      (∀ β ∈ Set.Icc (0 : ℝ) 1,
        limitingObjective A s r ν τ α ≤ limitingObjective A s r ν τ β) := by
  refine ⟨fun h β hβ ↦ ?_, fun h β hβ ↦ ?_⟩
  · have := h β hβ; rw [limitingObjective_smul, limitingObjective_smul] at this
    exact le_of_mul_le_mul_left this hc
  · rw [limitingObjective_smul, limitingObjective_smul]
    exact mul_le_mul_of_nonneg_left (h β hβ) hc.le

/-! ### Derivative Quotients `Q_S`, `Q_U`, Monotonicity & Limits (`main.tex:1403-1416`) -/

/-- Standardized derivative quotient `Q_S(τ, α)`. -/
noncomputable def optRateQuotientS (τ α : ℝ) : ℝ :=
  dimNoiseCoeffS α +
    (2 / (2 - α) ^ 2) * (Real.exp (τ * limitingDecayRate α) - 1) / (τ * (2 * (1 - α)))

lemma optRateQuotientS_def (τ α : ℝ) :
    optRateQuotientS τ α =
      dimNoiseCoeffS α +
        (2 / (2 - α) ^ 2) * (Real.exp (τ * limitingDecayRate α) - 1) /
          (τ * (2 * (1 - α))) := by rfl

@[simp]
lemma optRateQuotientS_zero (τ : ℝ) : optRateQuotientS τ 0 = 0 := by
  simp [optRateQuotientS, limitingDecayRate_def]

/-- Unscaled derivative quotient `Q_U(τ, α)`. -/
noncomputable def optRateQuotientU (τ α : ℝ) : ℝ :=
  dimNoiseCoeffU α +
    ((8 / (8 - α) ^ 2) * Real.exp (τ * limitingDecayRate α) +
      (2 / (2 - α) ^ 2 * (1 + dimCommonNoiseCoeff α) +
        dimNoiseCoeffS α * (8 / (8 - α) ^ 2)) *
      (Real.exp (τ * limitingDecayRate α) - 1)) / (τ * (2 * (1 - α)))

lemma optRateQuotientU_def (τ α : ℝ) :
    optRateQuotientU τ α =
      dimNoiseCoeffU α +
        ((8 / (8 - α) ^ 2) * Real.exp (τ * limitingDecayRate α) +
          (2 / (2 - α) ^ 2 * (1 + dimCommonNoiseCoeff α) +
            dimNoiseCoeffS α * (8 / (8 - α) ^ 2)) *
          (Real.exp (τ * limitingDecayRate α) - 1)) / (τ * (2 * (1 - α))) := by rfl

@[simp]
lemma optRateQuotientU_zero (τ : ℝ) : optRateQuotientU τ 0 = 1 / (16 * τ) := by
  rw [optRateQuotientU_def, dimNoiseCoeffU_zero, dimNoiseCoeffS_zero, dimCommonNoiseCoeff_zero,
    limitingDecayRate_def]
  by_cases hτ : τ = 0
  · simp [hτ]
  · field_simp [hτ]
    norm_num

private lemma strictMonoOn_mul_of_nonneg {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictMonoOn f s) (hg : StrictMonoOn g s)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 ≤ g x) :
    StrictMonoOn (fun x ↦ f x * g x) s := by
  intro x hx y hy hxy
  have hfx := hf hx hy hxy
  have hgx := hg hx hy hxy
  have hgy : 0 < g y := (hg0 x hx).trans_lt hgx
  exact (mul_le_mul_of_nonneg_left hgx.le (hf0 x hx)).trans_lt (mul_lt_mul_of_pos_right hfx hgy)

private lemma strictMonoOn_dimNoiseCoeffS : StrictMonoOn dimNoiseCoeffS (Set.Ico 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt; rw [dimNoiseCoeffS_def, dimNoiseCoeffS_def]
  rw [div_lt_div_iff₀ (by linarith [hα₁.2]) (by linarith [hα₂.2])]; nlinarith [hlt]

private lemma strictMonoOn_dimCommonNoiseCoeff :
    StrictMonoOn dimCommonNoiseCoeff (Set.Ico 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt; rw [dimCommonNoiseCoeff_def, dimCommonNoiseCoeff_def]
  rw [div_lt_div_iff₀ (by linarith [hα₁.2]) (by linarith [hα₂.2])]; nlinarith [hlt]

private lemma strictMonoOn_dimNoiseCoeffU : StrictMonoOn dimNoiseCoeffU (Set.Ico 0 1) :=
  (strictMonoOn_mul_of_nonneg strictMonoOn_dimNoiseCoeffS
    (fun _ hx _ hy h ↦ by linarith [strictMonoOn_dimCommonNoiseCoeff hx hy h])
    (fun x hx ↦ by rw [dimNoiseCoeffS_def]; exact div_nonneg hx.1 (by linarith [hx.2]))
    (fun x hx ↦ by
      rw [dimCommonNoiseCoeff_def]
      exact add_nonneg zero_le_one (div_nonneg hx.1 (by linarith [hx.2])))).congr
    fun _ _ ↦ (dimNoiseCoeffU_def _).symm

private lemma strictMonoOn_limitingDecayRate : StrictMonoOn limitingDecayRate (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt; rw [limitingDecayRate_def, limitingDecayRate_def]
  have hid : α₂ * (2 - α₂) - α₁ * (2 - α₁) = (α₂ - α₁) * (2 - α₁ - α₂) := by ring
  linarith [mul_pos (sub_pos.mpr hlt) (by linarith [hα₁.2, hα₂.2, hlt] : 0 < 2 - α₁ - α₂)]

private lemma strictMonoOn_exp_tau_decay {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (fun α ↦ Real.exp (τ * limitingDecayRate α)) (Set.Ico 0 1) :=
  fun _ h₁ _ h₂ hlt ↦ Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left
      (strictMonoOn_limitingDecayRate ⟨h₁.1, h₁.2.le⟩ ⟨h₂.1, h₂.2.le⟩ hlt) hτ)

private lemma strictMonoOn_inv_two_sub_sq :
    StrictMonoOn (fun α : ℝ ↦ 2 / (2 - α) ^ 2) (Set.Ico 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have h1 : 0 < 2 - α₁ := by linarith [hα₁.2]
  have h2 : 0 < 2 - α₂ := by linarith [hα₂.2]
  rw [div_lt_div_iff₀ (sq_pos_of_pos h1) (sq_pos_of_pos h2)]; nlinarith [h1, h2, hlt]

private lemma strictMonoOn_inv_eight_sub_sq :
    StrictMonoOn (fun α : ℝ ↦ 8 / (8 - α) ^ 2) (Set.Ico 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have h1 : 0 < 8 - α₁ := by linarith [hα₁.2]
  have h2 : 0 < 8 - α₂ := by linarith [hα₂.2]
  rw [div_lt_div_iff₀ (sq_pos_of_pos h1) (sq_pos_of_pos h2)]; nlinarith [h1, h2, hlt]

private lemma strictMonoOn_inv_tau_deriv {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (fun α : ℝ ↦ (τ * (2 * (1 - α)))⁻¹) (Set.Ico 0 1) := fun _ h₁ _ h₂ hlt ↦
  inv_strictAnti₀ (mul_pos hτ (by linarith [h₂.2])) (by nlinarith [hτ, hlt])

private lemma exp_tau_decay_sub_one_nonneg {τ x : ℝ} (hτ : 0 ≤ τ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ Real.exp (τ * limitingDecayRate x) - 1 :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hτ
    (by rw [limitingDecayRate_def]; exact mul_nonneg hx.1 (by linarith [hx.2]))))

/-- Strict monotonicity of `optRateQuotientS τ` on `[0, 1)` for `τ > 0`. -/
theorem strictMonoOn_optRateQuotientS {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (optRateQuotientS τ) (Set.Ico 0 1) := by
  have hexp : StrictMonoOn (fun α ↦ Real.exp (τ * limitingDecayRate α) - 1) (Set.Ico 0 1) :=
    fun x hx y hy h ↦ sub_lt_sub_right (strictMonoOn_exp_tau_decay hτ hx hy h) 1
  have hnum := strictMonoOn_mul_of_nonneg strictMonoOn_inv_two_sub_sq hexp
    (fun _ _ ↦ by positivity) (fun x hx ↦ exp_tau_decay_sub_one_nonneg hτ.le hx)
  have hquot := strictMonoOn_mul_of_nonneg hnum (strictMonoOn_inv_tau_deriv hτ)
    (fun x hx ↦ mul_nonneg (by positivity) (exp_tau_decay_sub_one_nonneg hτ.le hx))
    (fun x hx ↦ inv_nonneg.mpr (mul_nonneg hτ.le (by linarith [hx.2])))
  intro α₁ hα₁ α₂ hα₂ hlt
  rw [optRateQuotientS_def, optRateQuotientS_def, div_eq_mul_inv, div_eq_mul_inv]
  exact add_lt_add (strictMonoOn_dimNoiseCoeffS hα₁ hα₂ hlt) (hquot hα₁ hα₂ hlt)

/-- Strict monotonicity of `optRateQuotientU τ` on `[0, 1)` for `τ > 0`. -/
theorem strictMonoOn_optRateQuotientU {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (optRateQuotientU τ) (Set.Ico 0 1) := by
  have hexp := strictMonoOn_exp_tau_decay hτ
  have hexp1 : StrictMonoOn (fun α ↦ Real.exp (τ * limitingDecayRate α) - 1) (Set.Ico 0 1) :=
    fun x hx y hy h ↦ sub_lt_sub_right (hexp hx hy h) 1
  have ht1 := strictMonoOn_mul_of_nonneg strictMonoOn_inv_eight_sub_sq hexp
    (fun _ _ ↦ by positivity) (fun _ _ ↦ (Real.exp_pos _).le)
  have h0_1h : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ 1 + dimCommonNoiseCoeff x := fun x hx ↦ by
    rw [dimCommonNoiseCoeff_def]
    exact add_nonneg zero_le_one (div_nonneg hx.1 (by linarith [hx.2]))
  have h0_p : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ dimNoiseCoeffS x := fun x hx ↦ by
    rw [dimNoiseCoeffS_def]; exact div_nonneg hx.1 (by linarith [hx.2])
  have hP1 := strictMonoOn_mul_of_nonneg strictMonoOn_inv_two_sub_sq
    (fun _ hx _ hy h ↦ by linarith [strictMonoOn_dimCommonNoiseCoeff hx hy h])
    (fun _ _ ↦ by positivity) h0_1h
  have hP2 := strictMonoOn_mul_of_nonneg strictMonoOn_dimNoiseCoeffS
    strictMonoOn_inv_eight_sub_sq h0_p (fun _ _ ↦ by positivity)
  have h0_P' : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ 2 / (2 - x) ^ 2 * (1 + dimCommonNoiseCoeff x) +
      dimNoiseCoeffS x * (8 / (8 - x) ^ 2) := fun x hx ↦
    add_nonneg (mul_nonneg (by positivity) (h0_1h x hx)) (mul_nonneg (h0_p x hx) (by positivity))
  have ht2 := strictMonoOn_mul_of_nonneg (fun x hx y hy h ↦ add_lt_add (hP1 hx hy h) (hP2 hx hy h))
    hexp1 h0_P' (fun x hx ↦ exp_tau_decay_sub_one_nonneg hτ.le hx)
  have hquot := strictMonoOn_mul_of_nonneg
    (fun x hx y hy h ↦ add_lt_add (ht1 hx hy h) (ht2 hx hy h)) (strictMonoOn_inv_tau_deriv hτ)
    (fun x hx ↦ add_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (mul_nonneg (h0_P' x hx) (exp_tau_decay_sub_one_nonneg hτ.le hx)))
    (fun x hx ↦ inv_nonneg.mpr (mul_nonneg hτ.le (by linarith [hx.2])))
  intro α₁ hα₁ α₂ hα₂ hlt
  rw [optRateQuotientU_def, optRateQuotientU_def, div_eq_mul_inv, div_eq_mul_inv]
  exact add_lt_add (strictMonoOn_dimNoiseCoeffU hα₁ hα₂ hlt) (hquot hα₁ hα₂ hlt)

private lemma continuousAt_limitingDecayRate (α : ℝ) : ContinuousAt limitingDecayRate α :=
  (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).congr
    (Filter.Eventually.of_forall fun x ↦ (limitingDecayRate_def x).symm)

private lemma continuousAt_dimNoiseCoeffS {α : ℝ} (h2 : 2 - α ≠ 0) :
    ContinuousAt dimNoiseCoeffS α :=
  (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h2).congr
    (Filter.Eventually.of_forall fun x ↦ (dimNoiseCoeffS_def x).symm)

theorem continuousAt_optRateQuotientS {τ : ℝ} (α : ℝ) (hτ : τ ≠ 0) (hα1 : α ≠ 1) (hα2 : α ≠ 2) :
    ContinuousAt (optRateQuotientS τ) α := by
  have h2 : 2 - α ≠ 0 := sub_ne_zero.mpr hα2.symm
  have hden : τ * (2 * (1 - α)) ≠ 0 :=
    mul_ne_zero hτ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hα1.symm))
  have hexp : ContinuousAt (fun x ↦ Real.exp (τ * limitingDecayRate x)) α :=
    Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (continuousAt_limitingDecayRate α))
  have hnum : ContinuousAt (fun x ↦ (2 / (2 - x) ^ 2) *
      (Real.exp (τ * limitingDecayRate x) - 1)) α :=
    (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
      (pow_ne_zero 2 h2)).mul (hexp.sub continuousAt_const)
  exact ((continuousAt_dimNoiseCoeffS h2).add (hnum.div (continuousAt_const.mul
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))) hden)).congr
    (Filter.Eventually.of_forall fun x ↦ (optRateQuotientS_def τ x).symm)

theorem continuousAt_optRateQuotientU {τ : ℝ} (α : ℝ) (hτ : τ ≠ 0) (hα1 : α ≠ 1)
    (hα2 : α ≠ 2) (hα8 : α ≠ 8) :
    ContinuousAt (optRateQuotientU τ) α := by
  have h2 : 2 - α ≠ 0 := sub_ne_zero.mpr hα2.symm
  have h8 : 8 - α ≠ 0 := sub_ne_zero.mpr hα8.symm
  have hden : τ * (2 * (1 - α)) ≠ 0 :=
    mul_ne_zero hτ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hα1.symm))
  have hp := continuousAt_dimNoiseCoeffS h2
  have hh : ContinuousAt dimCommonNoiseCoeff α :=
    (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h8).congr
      (Filter.Eventually.of_forall fun x ↦ (dimCommonNoiseCoeff_def x).symm)
  have hP : ContinuousAt dimNoiseCoeffU α := (hp.mul (continuousAt_const.add hh)).congr
    (Filter.Eventually.of_forall fun x ↦ (dimNoiseCoeffU_def x).symm)
  have hexp : ContinuousAt (fun x ↦ Real.exp (τ * limitingDecayRate x)) α :=
    Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (continuousAt_limitingDecayRate α))
  have hc2 : ContinuousAt (fun x : ℝ ↦ 2 / (2 - x) ^ 2) α :=
    continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) (pow_ne_zero 2 h2)
  have hc8 : ContinuousAt (fun x : ℝ ↦ 8 / (8 - x) ^ 2) α :=
    continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) (pow_ne_zero 2 h8)
  have hnum : ContinuousAt (fun x ↦ (8 / (8 - x) ^ 2) * Real.exp (τ * limitingDecayRate x) +
      (2 / (2 - x) ^ 2 * (1 + dimCommonNoiseCoeff x) +
        dimNoiseCoeffS x * (8 / (8 - x) ^ 2)) *
      (Real.exp (τ * limitingDecayRate x) - 1)) α :=
    (hc8.mul hexp).add (((hc2.mul (continuousAt_const.add hh)).add (hp.mul hc8)).mul
      (hexp.sub continuousAt_const))
  exact (hP.add (hnum.div (continuousAt_const.mul (continuousAt_const.mul
    (continuousAt_const.sub continuousAt_id))) hden)).congr
    (Filter.Eventually.of_forall fun x ↦ (optRateQuotientU_def τ x).symm)

theorem tendsto_optRateQuotientS_nhdsGT_zero {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (optRateQuotientS τ) (𝓝[>] 0) (𝓝 0) := by
  simpa only [optRateQuotientS_zero] using
    (continuousAt_optRateQuotientS 0 hτ (by norm_num) (by norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds

theorem tendsto_optRateQuotientU_nhdsGT_zero {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (optRateQuotientU τ) (𝓝[>] 0) (𝓝 (1 / (16 * τ))) := by
  simpa only [optRateQuotientU_zero] using
    (continuousAt_optRateQuotientU 0 hτ (by norm_num) (by norm_num) (by norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds

private lemma tendsto_inv_one_sub_nhdsLT_one :
    Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx⟩
    have hcont : Continuous (fun α : ℝ ↦ 1 - α) := continuous_const.sub continuous_id
    simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  exact tendsto_inv_nhdsGT_zero.comp hsub

theorem tendsto_optRateQuotientS_nhdsLT_one {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (optRateQuotientS τ) (𝓝[<] 1) atTop := by
  let c : ℝ := (2 / (2 - (1 / 2 : ℝ)) ^ 2) *
    (Real.exp (τ * limitingDecayRate (1 / 2)) - 1) / (2 * τ)
  have hc : 0 < c := by
    have hd : 0 < limitingDecayRate (1 / 2) := by rw [limitingDecayRate_def]; norm_num
    have he : 0 < Real.exp (τ * limitingDecayRate (1 / 2)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hτ hd))
    dsimp [c]
    positivity
  have hlim : Tendsto (fun α : ℝ ↦ c * (1 - α)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_one_sub_nhdsLT_one.const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with α hα
  rw [optRateQuotientS_def]
  have hp0 : 0 ≤ dimNoiseCoeffS α := by
    rw [dimNoiseCoeffS_def]; exact div_nonneg (by linarith [hα.1]) (by linarith [hα.2])
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hd_le : limitingDecayRate (1 / 2) ≤ limitingDecayRate α :=
    (strictMonoOn_limitingDecayRate ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hα.1], hα.2.le⟩ hα.1).le
  have hexp_le : Real.exp (τ * limitingDecayRate (1 / 2)) - 1 ≤
      Real.exp (τ * limitingDecayRate α) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd_le hτ.le)) 1
  have hden_le : 2 / (2 - (1 / 2 : ℝ)) ^ 2 ≤ 2 / (2 - α) ^ 2 :=
    (strictMonoOn_inv_two_sub_sq ⟨by norm_num, by norm_num⟩ ⟨by linarith [hα.1], hα.2⟩ hα.1).le
  have hnum_le : (2 / (2 - (1 / 2 : ℝ)) ^ 2) * (Real.exp (τ * limitingDecayRate (1 / 2)) - 1) ≤
      (2 / (2 - α) ^ 2) * (Real.exp (τ * limitingDecayRate α) - 1) :=
    mul_le_mul hden_le hexp_le (by
      have hd : 0 < limitingDecayRate (1 / 2) := by rw [limitingDecayRate_def]; norm_num
      exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hτ.le hd.le))) (by positivity)
  have hc_le : c * (1 - α)⁻¹ ≤ (2 / (2 - α) ^ 2) * (Real.exp (τ * limitingDecayRate α) - 1) /
      (τ * (2 * (1 - α))) := by
    rw [show c * (1 - α)⁻¹ = ((2 / (2 - (1 / 2 : ℝ)) ^ 2) *
        (Real.exp (τ * limitingDecayRate (1 / 2)) - 1)) / (τ * (2 * (1 - α))) by
      dsimp [c]; field_simp [hτ.ne', h1α.ne']]
    exact div_le_div_of_nonneg_right hnum_le (mul_pos hτ (by linarith)).le
  linarith [hp0, hc_le]

theorem tendsto_optRateQuotientU_nhdsLT_one {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (optRateQuotientU τ) (𝓝[<] 1) atTop := by
  have hc : (0 : ℝ) < 1 / (16 * τ) := by positivity
  have hlim : Tendsto (fun α : ℝ ↦ (1 / (16 * τ)) * (1 - α)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_one_sub_nhdsLT_one.const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with α hα
  rw [optRateQuotientU_def]
  have hP0 : 0 ≤ dimNoiseCoeffU α := by
    rw [dimNoiseCoeffU_def, dimNoiseCoeffS_def, dimCommonNoiseCoeff_def]
    exact mul_nonneg (div_nonneg hα.1.le (by linarith [hα.2]))
      (add_nonneg zero_le_one (div_nonneg hα.1.le (by linarith [hα.2])))
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hd0 : 0 ≤ limitingDecayRate α := by
    rw [limitingDecayRate_def]; exact mul_nonneg hα.1.le (by linarith [hα.2])
  have hexp1 : 1 ≤ Real.exp (τ * limitingDecayRate α) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hτ.le hd0)
  have hP'_nonneg : 0 ≤ (2 / (2 - α) ^ 2 * (1 + dimCommonNoiseCoeff α) +
      dimNoiseCoeffS α * (8 / (8 - α) ^ 2)) * (Real.exp (τ * limitingDecayRate α) - 1) := by
    rw [dimCommonNoiseCoeff_def, dimNoiseCoeffS_def]
    have hα0 : 0 ≤ α := hα.1.le
    have h2 : 0 ≤ 2 - α := by linarith [hα.2]
    have h8 : 0 ≤ 8 - α := by linarith [hα.2]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hexp1)
  have hh' : 1 / 8 ≤ (8 / (8 - α) ^ 2) * Real.exp (τ * limitingDecayRate α) := by
    have h8_le : 1 / 8 ≤ 8 / (8 - α) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos (by linarith [hα.2]))]
      nlinarith [hα.1, hα.2]
    exact h8_le.trans (le_mul_of_one_le_right (by positivity) hexp1)
  have hquot : (1 / (16 * τ)) * (1 - α)⁻¹ ≤
      ((8 / (8 - α) ^ 2) * Real.exp (τ * limitingDecayRate α) +
        (2 / (2 - α) ^ 2 * (1 + dimCommonNoiseCoeff α) +
          dimNoiseCoeffS α * (8 / (8 - α) ^ 2)) *
        (Real.exp (τ * limitingDecayRate α) - 1)) / (τ * (2 * (1 - α))) := by
    rw [show (1 / (16 * τ)) * (1 - α)⁻¹ = (1 / 8) / (τ * (2 * (1 - α))) by
      field_simp [hτ.ne', h1α.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith [hh', hP'_nonneg]) (mul_pos hτ (by linarith)).le
  linarith [hP0, hquot]

private lemma hasDerivAt_limitingDecayRate (α : ℝ) :
    HasDerivAt limitingDecayRate (2 * (1 - α)) α := by
  have heq : limitingDecayRate = (fun a : ℝ ↦ a * (2 - a)) := funext limitingDecayRate_def
  rw [heq]
  exact ((hasDerivAt_id α).mul ((hasDerivAt_id α).const_sub 2)).congr_deriv (by simp; ring)

private lemma hasDerivAt_limitingDecayFactor (τ α : ℝ) :
    HasDerivAt (limitingDecayFactor τ) (-τ * (2 * (1 - α)) * limitingDecayFactor τ α) α := by
  have heq : limitingDecayFactor τ = (fun a : ℝ ↦ Real.exp (-τ * limitingDecayRate a)) :=
    funext (limitingDecayFactor_def τ)
  rw [heq]
  exact (((hasDerivAt_limitingDecayRate α).const_mul (-τ)).exp).congr_deriv (by
    dsimp only; ring)

private lemma hasDerivAt_dimNoiseCoeffS {α : ℝ} (h2 : 2 - α ≠ 0) :
    HasDerivAt dimNoiseCoeffS (2 / (2 - α) ^ 2) α := by
  have heq : dimNoiseCoeffS = (fun a : ℝ ↦ a / (2 - a)) := funext dimNoiseCoeffS_def
  rw [heq]
  exact ((hasDerivAt_id α).div ((hasDerivAt_id α).const_sub 2) h2).congr_deriv (by simp)

private lemma hasDerivAt_dimCommonNoiseCoeff {α : ℝ} (h8 : 8 - α ≠ 0) :
    HasDerivAt dimCommonNoiseCoeff (8 / (8 - α) ^ 2) α := by
  have heq : dimCommonNoiseCoeff = (fun a : ℝ ↦ a / (8 - a)) := funext dimCommonNoiseCoeff_def
  rw [heq]
  exact ((hasDerivAt_id α).div ((hasDerivAt_id α).const_sub 8) h8).congr_deriv (by simp)

private lemma hasDerivAt_dimNoiseCoeffU {α : ℝ} (h2 : 2 - α ≠ 0) (h8 : 8 - α ≠ 0) :
    HasDerivAt dimNoiseCoeffU
      (2 / (2 - α) ^ 2 * (1 + dimCommonNoiseCoeff α) +
        dimNoiseCoeffS α * (8 / (8 - α) ^ 2)) α := by
  have heq : dimNoiseCoeffU = fun a ↦ dimNoiseCoeffS a * (1 + dimCommonNoiseCoeff a) :=
    funext dimNoiseCoeffU_def
  rw [heq]
  exact (hasDerivAt_dimNoiseCoeffS h2).mul ((hasDerivAt_dimCommonNoiseCoeff h8).const_add 1)

theorem hasDerivAt_dimObjectiveS {x τ α : ℝ} (hτ : τ ≠ 0) (hα : α < 1) :
    HasDerivAt (dimObjectiveS x τ)
      (τ * (2 * (1 - α)) * limitingDecayFactor τ α * (optRateQuotientS τ α - x)) α := by
  have h1 : 1 - α ≠ 0 := by linarith
  have h2 : 2 - α ≠ 0 := by linarith
  have hz := hasDerivAt_limitingDecayFactor τ α
  have hp := hasDerivAt_dimNoiseCoeffS h2
  have heq : dimObjectiveS x τ =
      fun a ↦ x * limitingDecayFactor τ a + dimNoiseCoeffS a * (1 - limitingDecayFactor τ a) :=
    funext (dimObjectiveS_def x τ)
  rw [heq]
  refine ((hz.const_mul x).add (hp.mul (hz.const_sub 1))).congr_deriv ?_
  have hzne : limitingDecayFactor τ α ≠ 0 := by
    rw [limitingDecayFactor_def]; exact Real.exp_ne_zero _
  have hexp_inv : Real.exp (τ * limitingDecayRate α) = (limitingDecayFactor τ α)⁻¹ := by
    rw [limitingDecayFactor_def, neg_mul, Real.exp_neg, inv_inv]
  rw [optRateQuotientS_def, hexp_inv]
  field_simp [hτ, h1, h2, hzne]
  ring

theorem hasDerivAt_dimObjectiveU {ρ τ α : ℝ} (hτ : τ ≠ 0) (hα : α < 1) :
    HasDerivAt (dimObjectiveU ρ τ)
      (τ * (2 * (1 - α)) * limitingDecayFactor τ α * (optRateQuotientU τ α - ρ)) α := by
  have h1 : 1 - α ≠ 0 := by linarith
  have h2 : 2 - α ≠ 0 := by linarith
  have h8 : 8 - α ≠ 0 := by linarith
  have hz := hasDerivAt_limitingDecayFactor τ α
  have hh := hasDerivAt_dimCommonNoiseCoeff h8
  have hP := hasDerivAt_dimNoiseCoeffU h2 h8
  have heq : dimObjectiveU ρ τ = fun a ↦
      ρ * limitingDecayFactor τ a + dimCommonNoiseCoeff a +
        dimNoiseCoeffU a * (1 - limitingDecayFactor τ a) :=
    funext (dimObjectiveU_def ρ τ)
  rw [heq]
  refine (((hz.const_mul ρ).add hh).add (hP.mul (hz.const_sub 1))).congr_deriv ?_
  have hzne : limitingDecayFactor τ α ≠ 0 := by
    rw [limitingDecayFactor_def]; exact Real.exp_ne_zero _
  have hexp_inv : Real.exp (τ * limitingDecayRate α) = (limitingDecayFactor τ α)⁻¹ := by
    rw [limitingDecayFactor_def, neg_mul, Real.exp_neg, inv_inv]
  rw [optRateQuotientU_def, hexp_inv]
  field_simp [hτ, h1, h2, h8, hzne]
  ring

/-! ### Complete Unique-Minimizer Classification (`main.tex:531-534`, `1416-1422`) -/

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, ∃ df : ℝ, HasDerivAt f df x ∧ 0 < df) :
    StrictMonoOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Icc a b := fun z hz ↦ ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy (hcont.mono hsub)
    fun z hz ↦ by
      obtain ⟨df, hdf, _⟩ := hderiv z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
      rwa [hdf.deriv]
  obtain ⟨df, hdf, hpos⟩ := hderiv ξ ⟨hx.1.trans_lt hξ.1, hξ.2.trans_le hy.2⟩
  rw [hdf.deriv, eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hslope
  linarith [mul_pos hpos (sub_pos.mpr hxy)]

private lemma strictAntiOn_Icc_of_hasDerivAt_neg {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, ∃ df : ℝ, HasDerivAt f df x ∧ df < 0) :
    StrictAntiOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Icc a b := fun z hz ↦ ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy (hcont.mono hsub)
    fun z hz ↦ by
      obtain ⟨df, hdf, _⟩ := hderiv z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
      rwa [hdf.deriv]
  obtain ⟨df, hdf, hneg⟩ := hderiv ξ ⟨hx.1.trans_lt hξ.1, hξ.2.trans_le hy.2⟩
  rw [hdf.deriv, eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hslope
  linarith [mul_neg_of_neg_of_pos hneg (sub_pos.mpr hxy)]

private lemma exists_unique_interior_min_of_quotient {f Q : ℝ → ℝ} {c : ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1)) (hQ_mono : StrictMonoOn Q (Set.Ico 0 1))
    (hQ_cont : ContinuousOn Q (Set.Ico 0 1)) (hQ0 : Q 0 < c) (hQ1 : Tendsto Q (𝓝[<] 1) atTop)
    (hderiv : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ w > 0, HasDerivAt f (w * (Q α - c)) α) :
    ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
      Q αStar = c ∧ ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ αStar → f αStar < f β := by
  have hmem : ∀ᶠ β in 𝓝[<] (1 : ℝ), c < Q β ∧ β ∈ Set.Ioo (0 : ℝ) 1 :=
    (hQ1.eventually_gt_atTop c).and (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
  obtain ⟨β, hβc, hβ0, hβ1⟩ := hmem.exists
  obtain ⟨αStar, hαmem, hQα⟩ :=
    intermediate_value_Icc hβ0.le (hQ_cont.mono (Set.Icc_subset_Ico_right hβ1)) ⟨hQ0.le, hβc.le⟩
  have hα0 : 0 < αStar := lt_of_le_of_ne hαmem.1 (by rintro rfl; linarith [hQ0, hQα])
  have hα1 : αStar < 1 :=
    (lt_of_le_of_ne hαmem.2 (by rintro rfl; linarith [hβc, hQα])).trans hβ1
  have hanti : StrictAntiOn f (Set.Icc 0 αStar) := by
    refine strictAntiOn_Icc_of_hasDerivAt_neg
      (hcont.mono (Set.Icc_subset_Icc_right hα1.le)) fun x hx ↦ ?_
    obtain ⟨w, hw, hd⟩ := hderiv x ⟨hx.1, hx.2.trans hα1⟩
    have hQx : Q x < c := hQα ▸ hQ_mono ⟨hx.1.le, hx.2.trans hα1⟩ ⟨hα0.le, hα1⟩ hx.2
    exact ⟨_, hd, mul_neg_of_pos_of_neg hw (sub_neg.mpr hQx)⟩
  have hmono : StrictMonoOn f (Set.Icc αStar 1) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos
      (hcont.mono (Set.Icc_subset_Icc_left hα0.le)) fun x hx ↦ ?_
    obtain ⟨w, hw, hd⟩ := hderiv x ⟨hα0.trans hx.1, hx.2⟩
    have hQx : c < Q x := hQα ▸ hQ_mono ⟨hα0.le, hα1⟩ ⟨(hα0.trans hx.1).le, hx.2⟩ hx.1
    exact ⟨_, hd, mul_pos hw (sub_pos.mpr hQx)⟩
  refine ⟨αStar, ⟨hα0, hα1⟩, hQα, fun γ hγ hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hanti ⟨hγ.1, hlt.le⟩ ⟨hα0.le, le_rfl⟩ hlt
  · exact hmono ⟨le_rfl, hα1.le⟩ ⟨hlt.le, hγ.2⟩ hlt

private lemma min_iff_quotient_of_unique {f Q : ℝ → ℝ} {c : ℝ}
    (hQ_mono : StrictMonoOn Q (Set.Ico 0 1))
    (hex : ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
      Q αStar = c ∧ ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ αStar → f αStar < f β)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1, f α ≤ f β) ↔ α ∈ Set.Ioo (0 : ℝ) 1 ∧ Q α = c := by
  obtain ⟨αStar, hα01, hQ, hstrict⟩ := hex
  refine ⟨fun hmin ↦ ?_, fun ⟨hα_mem, hQα⟩ ↦ ?_⟩
  · have heq : α = αStar := by
      by_contra hne; exact (hstrict α hα hne).not_ge (hmin αStar ⟨hα01.1.le, hα01.2.le⟩)
    exact heq ▸ ⟨hα01, hQ⟩
  · have heq : α = αStar := by
      rcases lt_trichotomy α αStar with hlt | rfl | hlt
      · linarith [hQ_mono ⟨hα_mem.1.le, hα_mem.2⟩ ⟨hα01.1.le, hα01.2⟩ hlt]
      · rfl
      · linarith [hQ_mono ⟨hα01.1.le, hα01.2⟩ ⟨hα_mem.1.le, hα_mem.2⟩ hlt]
    intro β hβ; subst heq
    by_cases hne : β = α
    · subst hne; rfl
    · exact (hstrict β hβ hne).le

private lemma existsUnique_min_of_strict {f : ℝ → ℝ}
    (hex : ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
      ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ αStar → f αStar < f β) :
    ∃! α, α ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ β ∈ Set.Icc (0 : ℝ) 1, f α ≤ f β := by
  obtain ⟨αStar, hα01, hstrict⟩ := hex
  refine ⟨αStar, ⟨⟨hα01.1.le, hα01.2.le⟩, fun β hβ ↦ ?_⟩, fun α ⟨hα, hmin⟩ ↦ ?_⟩
  · by_cases hne : β = αStar
    · subst hne; rfl
    · exact (hstrict β hβ hne).le
  · by_contra hne; exact (hstrict α hα hne).not_ge (hmin αStar ⟨hα01.1.le, hα01.2.le⟩)

private lemma unique_min_zero_of_strictMonoOn {f : ℝ → ℝ} (hmono : StrictMonoOn f (Set.Icc 0 1)) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, (∀ β ∈ Set.Icc (0 : ℝ) 1, f α ≤ f β) ↔ α = 0 := by
  intro α hα
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · by_contra hne
    exact (hmono ⟨le_rfl, zero_le_one⟩ hα (lt_of_le_of_ne hα.1 (Ne.symm hne))).not_ge
      (hmin 0 ⟨le_rfl, zero_le_one⟩)
  · rintro rfl β hβ
    rcases eq_or_lt_of_le hβ.1 with rfl | hpos
    · rfl
    · exact (hmono ⟨le_rfl, zero_le_one⟩ hβ hpos).le

private lemma limitingDecayFactor_pos (τ α : ℝ) : 0 < limitingDecayFactor τ α := by
  rw [limitingDecayFactor_def]; exact Real.exp_pos _

private lemma one_sub_limitingDecayFactor_nonneg {τ α : ℝ} (hτ : 0 ≤ τ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ 1 - limitingDecayFactor τ α := by
  rw [limitingDecayFactor_def, limitingDecayRate_def, neg_mul]
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hτ (mul_nonneg hα.1 (by linarith [hα.2])))))

private lemma exists_interior_min_dimObjectiveS {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    ∃ αStar ∈ Set.Ioo (0 : ℝ) 1, optRateQuotientS τ αStar = x ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ αStar → dimObjectiveS x τ αStar < dimObjectiveS x τ β :=
  exists_unique_interior_min_of_quotient (continuousOn_dimObjectiveS x τ)
    (strictMonoOn_optRateQuotientS hτ)
    (fun α hα ↦
      (continuousAt_optRateQuotientS α hτ.ne' hα.2.ne (by linarith [hα.2])).continuousWithinAt)
    (by simpa [optRateQuotientS_zero] using hx) (tendsto_optRateQuotientS_nhdsLT_one hτ)
    fun α hα ↦ ⟨τ * (2 * (1 - α)) * limitingDecayFactor τ α,
      mul_pos (mul_pos hτ (by linarith [hα.2])) (limitingDecayFactor_pos τ α),
      hasDerivAt_dimObjectiveS hτ.ne' hα.2⟩

/-- Characterization of the unique interior minimizer of `dimObjectiveS x τ` for `x, τ > 0`. -/
theorem min_dimObjectiveS_iff_optRateQuotientS {x τ α : ℝ} (hx : 0 < x) (hτ : 0 < τ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1, dimObjectiveS x τ α ≤ dimObjectiveS x τ β) ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ optRateQuotientS τ α = x :=
  min_iff_quotient_of_unique (strictMonoOn_optRateQuotientS hτ)
    (exists_interior_min_dimObjectiveS hx hτ) hα

/-- Existence and uniqueness of the minimizer of `dimObjectiveS x τ` on `[0, 1]` for `x, τ > 0`. -/
theorem existsUnique_min_dimObjectiveS {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    ∃! α, α ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, dimObjectiveS x τ α ≤ dimObjectiveS x τ β := by
  obtain ⟨αStar, hα01, -, hstrict⟩ := exists_interior_min_dimObjectiveS hx hτ
  exact existsUnique_min_of_strict ⟨αStar, hα01, hstrict⟩

/-- For `x, τ > 0`, `dimOracleRiskS x τ < x` because the unique optimal rate is positive. -/
theorem dimOracleRiskS_lt_self_of_pos {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    dimOracleRiskS x τ < x := by
  obtain ⟨αStar, hα01, -, hstrict⟩ := exists_interior_min_dimObjectiveS hx hτ
  exact (dimOracleRiskS_le x τ ⟨hα01.1.le, hα01.2.le⟩).trans_lt
    (by simpa [dimObjectiveS_zero] using hstrict 0 ⟨le_rfl, zero_le_one⟩ hα01.1.ne)

private lemma min_limitingObjective_standardized_iff_dimObjectiveS {s r ν τ α : ℝ}
    (hν : 0 < ν) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1,
      limitingObjective .standardized s r ν τ α ≤ limitingObjective .standardized s r ν τ β) ↔
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        dimObjectiveS (initialSubgroupSignal s r / ν) τ α ≤
          dimObjectiveS (initialSubgroupSignal s r / ν) τ β := by
  refine ⟨fun h β hβ ↦ ?_, fun h β hβ ↦ ?_⟩
  · have hle := h β hβ
    rw [limitingObjective_standardized_eq_dimObjectiveS s r hν.ne',
      limitingObjective_standardized_eq_dimObjectiveS s r hν.ne'] at hle
    exact le_of_mul_le_mul_left (by linarith : (ν / 2) * _ ≤ (ν / 2) * _) (by positivity)
  · rw [limitingObjective_standardized_eq_dimObjectiveS s r hν.ne',
      limitingObjective_standardized_eq_dimObjectiveS s r hν.ne']
    linarith [mul_le_mul_of_nonneg_left (h β hβ) hν.le]

/-- Characterization of the unique interior minimizer of `limitingObjective .standardized` via
`optRateQuotientS τ α = v / ν` when `v, ν, τ > 0`. -/
theorem min_limitingObjective_standardized_iff_optRateQuotientS {s r ν τ α : ℝ}
    (hv : 0 < initialSubgroupSignal s r) (hν : 0 < ν) (hτ : 0 < τ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1,
      limitingObjective .standardized s r ν τ α ≤ limitingObjective .standardized s r ν τ β) ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ optRateQuotientS τ α = initialSubgroupSignal s r / ν :=
  (min_limitingObjective_standardized_iff_dimObjectiveS hν).trans
    (min_dimObjectiveS_iff_optRateQuotientS (div_pos hv hν) hτ hα)

/-- Existence and uniqueness of the optimal rate for `limitingObjective .standardized` when
`v, ν, τ > 0`. -/
theorem existsUnique_min_limitingObjective_standardized {s r ν τ : ℝ}
    (hv : 0 < initialSubgroupSignal s r) (hν : 0 < ν) (hτ : 0 < τ) :
    ∃! α, α ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ β ∈ Set.Icc (0 : ℝ) 1,
      limitingObjective .standardized s r ν τ α ≤ limitingObjective .standardized s r ν τ β := by
  obtain ⟨αStar, ⟨hα01, hmin⟩, huniq⟩ := existsUnique_min_dimObjectiveS (div_pos hv hν) hτ
  exact ⟨αStar, ⟨hα01, (min_limitingObjective_standardized_iff_dimObjectiveS hν).mpr hmin⟩,
    fun α ⟨hα, hminα⟩ ↦
      huniq α ⟨hα, (min_limitingObjective_standardized_iff_dimObjectiveS hν).mp hminα⟩⟩

/-- For `v, ν, τ > 0`, `limitingOracleRisk .standardized s r ν τ < initialSubgroupSignal s r / 2`.
-/
theorem limitingOracleRisk_standardized_lt_init {s r ν τ : ℝ}
    (hv : 0 < initialSubgroupSignal s r) (hν : 0 < ν) (hτ : 0 < τ) :
    limitingOracleRisk .standardized s r ν τ < initialSubgroupSignal s r / 2 := by
  rw [limitingOracleRisk_standardized_eq_dimOracleRiskS s r hν τ]
  have hmul := mul_lt_mul_of_pos_left (dimOracleRiskS_lt_self_of_pos (div_pos hv hν) hτ) hν
  rw [mul_div_cancel₀ _ hν.ne'] at hmul; linarith

/-- For `x = 0` and `τ > 0`, `dimObjectiveS 0 τ` attains its unique minimum on `[0, 1]` at `0`. -/
theorem unique_min_dimObjectiveS_zero {τ : ℝ} (hτ : 0 < τ) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ β ∈ Set.Icc (0 : ℝ) 1, dimObjectiveS 0 τ α ≤ dimObjectiveS 0 τ β) ↔ α = 0 := by
  refine unique_min_zero_of_strictMonoOn (strictMonoOn_Icc_of_hasDerivAt_pos
    (continuousOn_dimObjectiveS 0 τ) fun x hx ↦ ?_)
  have hQx : 0 < optRateQuotientS τ x - 0 := by
    simpa only [sub_zero, optRateQuotientS_zero] using
      strictMonoOn_optRateQuotientS hτ ⟨le_rfl, zero_lt_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  exact ⟨_, hasDerivAt_dimObjectiveS hτ.ne' hx.2,
    mul_pos (mul_pos (mul_pos hτ (by linarith [hx.2])) (limitingDecayFactor_pos τ x)) hQx⟩

/-- `dimOracleRiskS 0 τ = 0` for `τ ≥ 0`. -/
theorem dimOracleRiskS_zero {τ : ℝ} (hτ : 0 ≤ τ) : dimOracleRiskS 0 τ = 0 := by
  refine le_antisymm (by simpa using dimOracleRiskS_le 0 τ ⟨le_rfl, zero_le_one⟩)
    (le_dimOracleRiskS 0 τ fun α hα ↦ ?_)
  rw [dimObjectiveS_def, dimNoiseCoeffS_def, zero_mul, zero_add]
  exact mul_nonneg (div_nonneg hα.1 (by linarith [hα.2])) (one_sub_limitingDecayFactor_nonneg hτ hα)

/-- For `v = 0` and `ν, τ > 0`, `limitingObjective .standardized` attains its unique minimum on
`[0, 1]` at `0`. -/
theorem unique_min_limitingObjective_standardized_zero {s r ν τ : ℝ}
    (hv : initialSubgroupSignal s r = 0) (hν : 0 < ν) (hτ : 0 < τ) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ β ∈ Set.Icc (0 : ℝ) 1,
        limitingObjective .standardized s r ν τ α ≤ limitingObjective .standardized s r ν τ β) ↔
        α = 0 := by
  intro α hα; rw [min_limitingObjective_standardized_iff_dimObjectiveS hν, hv, zero_div]
  exact unique_min_dimObjectiveS_zero hτ α hα

/-- For `v = 0`, `ν ≥ 0`, `τ ≥ 0`, `limitingOracleRisk .standardized s r ν τ = 0`. -/
theorem limitingOracleRisk_standardized_zero_signal {s r ν τ : ℝ}
    (hv : initialSubgroupSignal s r = 0) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    limitingOracleRisk .standardized s r ν τ = 0 := by
  refine le_antisymm (by simpa [limitingObjective_standardized, hv] using
    limitingOracleRisk_le .standardized s r ν τ ⟨le_rfl, zero_le_one⟩)
    (le_limitingOracleRisk .standardized s r ν τ fun α hα ↦ ?_)
  rw [limitingObjective_standardized, hv, zero_mul, zero_add]
  exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hν hα.1) (by linarith [hα.2]))
    (one_sub_limitingDecayFactor_nonneg hτ hα)) zero_le_two

private lemma exists_interior_min_dimObjectiveU_pos {ρ τ : ℝ} (hρ : 1 / 16 < ρ * τ)
    (hτ : 0 < τ) :
    ∃ αStar ∈ Set.Ioo (0 : ℝ) 1, optRateQuotientU τ αStar = ρ ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ αStar → dimObjectiveU ρ τ αStar < dimObjectiveU ρ τ β :=
  exists_unique_interior_min_of_quotient (continuousOn_dimObjectiveU ρ τ)
    (strictMonoOn_optRateQuotientU hτ)
    (fun α hα ↦ (continuousAt_optRateQuotientU α hτ.ne' hα.2.ne (by linarith [hα.2])
      (by linarith [hα.2])).continuousWithinAt)
    (by rw [optRateQuotientU_zero, div_lt_iff₀ (by positivity)]; linarith)
    (tendsto_optRateQuotientU_nhdsLT_one hτ)
    fun α hα ↦ ⟨τ * (2 * (1 - α)) * limitingDecayFactor τ α,
      mul_pos (mul_pos hτ (by linarith [hα.2])) (limitingDecayFactor_pos τ α),
      hasDerivAt_dimObjectiveU hτ.ne' hα.2⟩

/-- Characterization of the unique interior minimizer of `dimObjectiveU ρ τ` for `ρ τ > 1 / 16`
and `τ > 0`. -/
theorem min_dimObjectiveU_iff_optRateQuotientU {ρ τ α : ℝ} (hρ : 1 / 16 < ρ * τ) (hτ : 0 < τ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1, dimObjectiveU ρ τ α ≤ dimObjectiveU ρ τ β) ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ optRateQuotientU τ α = ρ :=
  min_iff_quotient_of_unique (strictMonoOn_optRateQuotientU hτ)
    (exists_interior_min_dimObjectiveU_pos hρ hτ) hα

/-- Existence and uniqueness of the interior minimizer of `dimObjectiveU ρ τ` on `[0, 1]` when
`ρ τ > 1 / 16` and `τ > 0`. -/
theorem existsUnique_min_dimObjectiveU_pos {ρ τ : ℝ} (hρ : 1 / 16 < ρ * τ) (hτ : 0 < τ) :
    ∃! α, α ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, dimObjectiveU ρ τ α ≤ dimObjectiveU ρ τ β := by
  obtain ⟨αStar, hα01, -, hstrict⟩ := exists_interior_min_dimObjectiveU_pos hρ hτ
  exact existsUnique_min_of_strict ⟨αStar, hα01, hstrict⟩

private lemma min_limitingObjective_unscaled_iff_dimObjectiveU {s r ν τ α : ℝ} (hν : 0 < ν) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1,
      limitingObjective .unscaled s r ν τ α ≤ limitingObjective .unscaled s r ν τ β) ↔
      ∀ β ∈ Set.Icc (0 : ℝ) 1, dimObjectiveU (r / ν) τ α ≤ dimObjectiveU (r / ν) τ β := by
  refine ⟨fun h β hβ ↦ ?_, fun h β hβ ↦ ?_⟩
  · have hle := h β hβ
    rw [limitingObjective_unscaled_eq_dimObjectiveU s r hν.ne',
      limitingObjective_unscaled_eq_dimObjectiveU s r hν.ne'] at hle
    exact le_of_mul_le_mul_left (by linarith : (ν / 2) * _ ≤ (ν / 2) * _) (by positivity)
  · rw [limitingObjective_unscaled_eq_dimObjectiveU s r hν.ne',
      limitingObjective_unscaled_eq_dimObjectiveU s r hν.ne']
    linarith [mul_le_mul_of_nonneg_left (h β hβ) hν.le]

/-- Characterization of the unique interior minimizer of `limitingObjective .unscaled` via
`optRateQuotientU τ α = r / ν` when `r τ > ν / 16` and `ν, τ > 0`. -/
theorem min_limitingObjective_unscaled_iff_optRateQuotientU {s r ν τ α : ℝ}
    (hcrit : ν / 16 < r * τ) (hν : 0 < ν) (hτ : 0 < τ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1,
      limitingObjective .unscaled s r ν τ α ≤ limitingObjective .unscaled s r ν τ β) ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ optRateQuotientU τ α = r / ν :=
  (min_limitingObjective_unscaled_iff_dimObjectiveU hν).trans
    (min_dimObjectiveU_iff_optRateQuotientU
      (by rw [div_mul_eq_mul_div, lt_div_iff₀ hν]; linarith) hτ hα)

/-- Existence and uniqueness of the positive optimal rate for `limitingObjective .unscaled` when
`r τ > ν / 16` and `ν, τ > 0`. -/
theorem existsUnique_min_limitingObjective_unscaled_pos {s r ν τ : ℝ}
    (hcrit : ν / 16 < r * τ) (hν : 0 < ν) (hτ : 0 < τ) :
    ∃! α, α ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ β ∈ Set.Icc (0 : ℝ) 1,
      limitingObjective .unscaled s r ν τ α ≤ limitingObjective .unscaled s r ν τ β := by
  have hρ : 1 / 16 < (r / ν) * τ := by rw [div_mul_eq_mul_div, lt_div_iff₀ hν]; linarith
  obtain ⟨αStar, ⟨hα01, hmin⟩, huniq⟩ := existsUnique_min_dimObjectiveU_pos hρ hτ
  exact ⟨αStar, ⟨hα01, (min_limitingObjective_unscaled_iff_dimObjectiveU hν).mpr hmin⟩,
    fun α ⟨hα, hminα⟩ ↦
      huniq α ⟨hα, (min_limitingObjective_unscaled_iff_dimObjectiveU hν).mp hminα⟩⟩

/-- When `ρ τ ≤ 1 / 16` (including equality) and `τ > 0`, `dimObjectiveU ρ τ` is strictly
increasing on `[0, 1]` and attains its unique minimum at `0`. -/
theorem unique_min_dimObjectiveU_le {ρ τ : ℝ} (hρ : ρ * τ ≤ 1 / 16) (hτ : 0 < τ) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ β ∈ Set.Icc (0 : ℝ) 1, dimObjectiveU ρ τ α ≤ dimObjectiveU ρ τ β) ↔ α = 0 := by
  refine unique_min_zero_of_strictMonoOn (strictMonoOn_Icc_of_hasDerivAt_pos
    (continuousOn_dimObjectiveU ρ τ) fun x hx ↦ ?_)
  have hQ0 : ρ ≤ optRateQuotientU τ 0 := by
    rw [optRateQuotientU_zero, le_div_iff₀ (by positivity)]; linarith
  have hQx := strictMonoOn_optRateQuotientU hτ ⟨le_rfl, zero_lt_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  exact ⟨_, hasDerivAt_dimObjectiveU hτ.ne' hx.2,
    mul_pos (mul_pos (mul_pos hτ (by linarith [hx.2])) (limitingDecayFactor_pos τ x))
      (sub_pos.mpr (hQ0.trans_lt hQx))⟩

/-- When `ρ τ ≤ 1 / 16` and `τ ≥ 0`, `dimOracleRiskU ρ τ = ρ`. -/
theorem dimOracleRiskU_of_le {ρ τ : ℝ} (hρ : ρ * τ ≤ 1 / 16) (hτ : 0 ≤ τ) :
    dimOracleRiskU ρ τ = ρ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · refine le_antisymm (by simpa using dimOracleRiskU_le ρ 0 ⟨le_rfl, zero_le_one⟩)
      (le_dimOracleRiskU ρ 0 fun α hα ↦ ?_)
    simp only [dimObjectiveU_def, limitingDecayFactor_def, zero_mul, neg_zero, Real.exp_zero,
      sub_self, mul_zero, add_zero, mul_one, dimCommonNoiseCoeff_def]
    linarith [div_nonneg hα.1 (by linarith [hα.2] : 0 ≤ 8 - α)]
  · refine le_antisymm (by simpa using dimOracleRiskU_le ρ τ ⟨le_rfl, zero_le_one⟩)
      (le_dimOracleRiskU ρ τ fun α hα ↦ ?_)
    simpa using ((unique_min_dimObjectiveU_le hρ hτ_pos 0 ⟨le_rfl, zero_le_one⟩).mpr rfl) α hα

/-- When `r τ ≤ ν / 16` (including equality `r τ = ν / 16`) and `ν, τ > 0`,
`limitingObjective .unscaled` attains its unique minimum on `[0, 1]` at `0`. -/
theorem unique_min_limitingObjective_unscaled_zero {s r ν τ : ℝ}
    (hcrit : r * τ ≤ ν / 16) (hν : 0 < ν) (hτ : 0 < τ) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ β ∈ Set.Icc (0 : ℝ) 1,
        limitingObjective .unscaled s r ν τ α ≤ limitingObjective .unscaled s r ν τ β) ↔ α = 0 := by
  have hρ : (r / ν) * τ ≤ 1 / 16 := by rw [div_mul_eq_mul_div, div_le_iff₀ hν]; linarith
  intro α hα; rw [min_limitingObjective_unscaled_iff_dimObjectiveU hν]
  exact unique_min_dimObjectiveU_le hρ hτ α hα

/-- When `r τ ≤ ν / 16` with `r, ν, τ ≥ 0`, `limitingOracleRisk .unscaled s r ν τ = r / 2`. -/
theorem limitingOracleRisk_unscaled_of_le_threshold {s r ν τ : ℝ}
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hcrit : r * τ ≤ ν / 16) :
    limitingOracleRisk .unscaled s r ν τ = r / 2 := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · refine le_antisymm
        (by simpa [limitingObjective_unscaled, unscaledCommonNoise_def, limitingDecayFactor_def]
          using limitingOracleRisk_le .unscaled s r 0 0 ⟨le_rfl, zero_le_one⟩)
        (le_limitingOracleRisk .unscaled s r 0 0 fun _ _ ↦ by
          simp [limitingObjective_unscaled, unscaledCommonNoise_def, limitingDecayFactor_def])
    · have hr0 : r = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by linarith) hτ_pos) hr
      subst hr0
      refine le_antisymm
        (by simpa [limitingObjective_unscaled, unscaledCommonNoise_def] using
          limitingOracleRisk_le .unscaled s 0 0 τ ⟨le_rfl, zero_le_one⟩)
        (le_limitingOracleRisk .unscaled s 0 0 τ fun _ _ ↦ by
          simp [limitingObjective_unscaled, unscaledCommonNoise_def])
  · have hρ : (r / ν) * τ ≤ 1 / 16 := by rw [div_mul_eq_mul_div, div_le_iff₀ hν_pos]; linarith
    rw [limitingOracleRisk_unscaled_eq_dimOracleRiskU s r hν_pos τ,
      dimOracleRiskU_of_le hρ hτ, mul_div_cancel₀ _ hν_pos.ne']

/-! ### Zero-Noise Regimes (`main.tex:1420-1422`) -/

private lemma limitingDecayFactor_one (τ : ℝ) : limitingDecayFactor τ 1 = Real.exp (-τ) := by
  rw [limitingDecayFactor_def, limitingDecayRate_def]; ring_nf

private lemma limitingDecayFactor_ge_exp_neg {τ α : ℝ} (hτ : 0 ≤ τ) :
    Real.exp (-τ) ≤ limitingDecayFactor τ α := by
  rw [limitingDecayFactor_def, Real.exp_le_exp, limitingDecayRate_def]
  nlinarith [mul_le_mul_of_nonneg_left (show α * (2 - α) ≤ 1 by nlinarith [sq_nonneg (α - 1)]) hτ]

private lemma limitingDecayFactor_gt_exp_neg {τ α : ℝ} (hτ : 0 < τ) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Real.exp (-τ) < limitingDecayFactor τ α := by
  rw [limitingDecayFactor_def, Real.exp_lt_exp, limitingDecayRate_def]
  have hd : α * (2 - α) < 1 := by
    linarith [sq_pos_of_pos (sub_pos.mpr hα.2), show α * (2 - α) = 1 - (1 - α) ^ 2 by ring]
  nlinarith [mul_lt_mul_of_pos_left hd hτ]

private lemma unique_min_mul_decayFactor {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ β ∈ Set.Icc (0 : ℝ) 1, c * limitingDecayFactor τ α ≤ c * limitingDecayFactor τ β) ↔
        α = 1 := by
  refine fun α hα ↦ ⟨fun hmin ↦ ?_, ?_⟩
  · by_contra hne
    have hlt := mul_lt_mul_of_pos_left
      (limitingDecayFactor_gt_exp_neg hτ ⟨hα.1, lt_of_le_of_ne hα.2 hne⟩) hc
    rw [← limitingDecayFactor_one τ] at hlt
    exact hlt.not_ge (hmin 1 ⟨zero_le_one, le_rfl⟩)
  · rintro rfl _ _; rw [limitingDecayFactor_one τ]
    exact mul_le_mul_of_nonneg_left (limitingDecayFactor_ge_exp_neg hτ.le) hc.le

/-- Exact zero-noise standardized oracle risk: `L_S = v exp(-τ) / 2` for `v ≥ 0, τ ≥ 0`. -/
theorem limitingOracleRisk_standardized_zero_noise {s r τ : ℝ}
    (hv : 0 ≤ initialSubgroupSignal s r) (hτ : 0 ≤ τ) :
    limitingOracleRisk .standardized s r 0 τ = initialSubgroupSignal s r * Real.exp (-τ) / 2 := by
  refine le_antisymm ?_ (le_limitingOracleRisk .standardized s r 0 τ fun α _ ↦ ?_)
  · simpa [limitingObjective_standardized, limitingDecayFactor_one] using
      limitingOracleRisk_le .standardized s r 0 τ ⟨zero_le_one, le_rfl⟩
  · rw [limitingObjective_standardized, zero_mul, zero_div, zero_mul, add_zero]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (limitingDecayFactor_ge_exp_neg hτ) hv) zero_le_two

/-- Exact zero-noise unscaled oracle risk: `L_U = r exp(-τ) / 2` for `r ≥ 0, τ ≥ 0`. -/
theorem limitingOracleRisk_unscaled_zero_noise {s r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) :
    limitingOracleRisk .unscaled s r 0 τ = r * Real.exp (-τ) / 2 := by
  refine le_antisymm ?_ (le_limitingOracleRisk .unscaled s r 0 τ fun α _ ↦ ?_)
  · simpa [limitingObjective_unscaled, unscaledCommonNoise_def, limitingDecayFactor_one] using
      limitingOracleRisk_le .unscaled s r 0 τ ⟨zero_le_one, le_rfl⟩
  · simp only [limitingObjective_unscaled, unscaledCommonNoise_def, zero_mul, mul_zero, zero_div,
      zero_add, add_zero]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (limitingDecayFactor_ge_exp_neg hτ) hr) zero_le_two

/-- Combined zero-noise formulas `L_S = v exp(-τ) / 2` and `L_U = r exp(-τ) / 2`. -/
theorem limitingOracleRisk_zero_noise {s r τ : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hτ : 0 ≤ τ) :
    limitingOracleRisk .standardized s r 0 τ = initialSubgroupSignal s r * Real.exp (-τ) / 2 ∧
      limitingOracleRisk .unscaled s r 0 τ = r * Real.exp (-τ) / 2 :=
  ⟨limitingOracleRisk_standardized_zero_noise
      (by rw [initialSubgroupSignal_def]; positivity) hτ,
    limitingOracleRisk_unscaled_zero_noise hr hτ⟩

/-- At zero noise with positive `v` and `τ`, standardized training minimizes uniquely at `α = 1`.
-/
theorem unique_min_limitingObjective_standardized_zero_noise {s r τ : ℝ}
    (hv : 0 < initialSubgroupSignal s r) (hτ : 0 < τ) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ β ∈ Set.Icc (0 : ℝ) 1,
        limitingObjective .standardized s r 0 τ α ≤ limitingObjective .standardized s r 0 τ β) ↔
        α = 1 := by
  have heq : ∀ α, limitingObjective .standardized s r 0 τ α =
      (initialSubgroupSignal s r / 2) * limitingDecayFactor τ α := fun α ↦ by
    simp only [limitingObjective_standardized, zero_mul, zero_div, add_zero]; ring
  simpa only [heq] using unique_min_mul_decayFactor (div_pos hv zero_lt_two) hτ

/-- At zero noise with positive `r` and `τ`, unscaled training minimizes uniquely at `α = 1`. -/
theorem unique_min_limitingObjective_unscaled_zero_noise {s r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ β ∈ Set.Icc (0 : ℝ) 1,
        limitingObjective .unscaled s r 0 τ α ≤ limitingObjective .unscaled s r 0 τ β) ↔ α = 1 := by
  have heq : ∀ α, limitingObjective .unscaled s r 0 τ α = (r / 2) * limitingDecayFactor τ α :=
    fun α ↦ by
      simp only [limitingObjective_unscaled, unscaledCommonNoise_def, zero_mul, mul_zero,
        zero_div, zero_add, add_zero]; ring
  simpa only [heq] using unique_min_mul_decayFactor (div_pos hr zero_lt_two) hτ

/-- At zero noise and `v = 0`, the standardized limiting objective vanishes identically. -/
theorem limitingObjective_standardized_zero_noise_zero_signal {s r τ α : ℝ}
    (hv : initialSubgroupSignal s r = 0) : limitingObjective .standardized s r 0 τ α = 0 := by
  simp [limitingObjective_standardized, hv]

/-- At zero noise and `r = 0`, the unscaled limiting objective vanishes identically. -/
theorem limitingObjective_unscaled_zero_noise_zero_signal (s τ α : ℝ) :
    limitingObjective .unscaled s 0 0 τ α = 0 := by
  simp [limitingObjective_unscaled, unscaledCommonNoise_def]

end Papers.arxiv_2610_16845
