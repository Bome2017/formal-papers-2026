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

public import Papers.arxiv_2610_16845.VariationalRegimes
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Variational Budget Regimes for Limiting Oracles

Appendix C.3 of `arXiv:2610.16845v1` (budget direction, lines 1508–1561) under standard Lean
axioms: budget monotonicity and continuity (`τ ≥ 0`), small-budget quadratic expansion (`τ ↓ 0`,
`α_S → v / (v + ν)`), large-budget log-asymptotics (`eq:large-budget-oracles`, `L_S / L_U → 4/5`),
budget crossing theorem, and `ν = 0`, `r = 0`, `s = 0` boundary cases.

## Main declarations

* `Papers.arxiv_2610_16845.antitoneOn_limitingOracleRisk_budget` /
  `continuousOn_limitingOracleRisk_budget`: budget monotonicity and continuity.
* `Papers.arxiv_2610_16845.abs_limitingOracleRisk_standardized_small_budget` /
  `tendsto_optRate_standardized_small_budget` /
  `limitingOracleRisk_unscaled_lt_standardized_small_budget`: small-budget `O(τ^2)` regime.
* `Papers.arxiv_2610_16845.tendsto_limitingOracleRisk_standardized_large_budget` /
  `tendsto_limitingOracleRisk_unscaled_large_budget` /
  `tendsto_limitingOracleRisk_ratio_large_budget`: large-budget asymptotics and `4/5` ratio.
* `Papers.arxiv_2610_16845.exists_budget_crossing` / `limitingOracleRisk_edge_cases`: budget
  crossing and boundary cases.

## Source correspondence

* Appendix C, Subsection C.3 (`sec:oracle-noise-budget`, `eq:large-budget-oracles`,
  `main.tex` lines 1508–1561) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open Filter
open scoped Topology

private lemma decayFactor_bounds' {τ α : ℝ} (hτ : 0 ≤ τ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-τ) ≤ limitingDecayFactor τ α ∧ limitingDecayFactor τ α ≤ 1 := by
  rw [limitingDecayFactor_def, limitingDecayRate_def, neg_mul]
  have hd0 : 0 ≤ α * (2 - α) := mul_nonneg hα.1 (by linarith [hα.2])
  have hd1 : α * (2 - α) ≤ 1 := by nlinarith [sq_nonneg (α - 1)]
  exact ⟨Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hd1 hτ]),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ hd0))⟩

private lemma decayFactor_nonneg' (τ α : ℝ) : 0 ≤ limitingDecayFactor τ α := by
  rw [limitingDecayFactor_def]; exact (Real.exp_pos _).le

private lemma one_sub_decayFactor_nonneg' {τ α : ℝ} (hτ : 0 ≤ τ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 1 - limitingDecayFactor τ α := sub_nonneg.mpr (decayFactor_bounds' hτ hα).2

/-! ### Budget Monotonicity, Continuity, and Small-Budget Expansion (`main.tex:1508-1522`) -/

/-- For fixed `(A, s, r, ν)` with `ν ≥ 0`, `limitingOracleRisk` is nonincreasing in budget `τ ≥ 0`
(`main.tex:1508-1509`). -/
theorem antitoneOn_limitingOracleRisk_budget (A : FeatureScaling) {s r ν : ℝ} (hν : 0 ≤ ν) :
    AntitoneOn (fun τ ↦ limitingOracleRisk A s r ν τ) (Set.Ici 0) := by
  intro t ht T _ htT
  obtain ⟨αt, hαt, heqt, -⟩ := exists_mem_Icc_limitingObjective_eq A s r ν t
  exact (limit_trajectory_reduction A hν hαt.1 (hαt.2.trans_lt one_lt_two) ht htT).trans_eq heqt

/-- For fixed `(A, s, r, ν)` with `ν ≥ 0`, `limitingOracleRisk` is continuous in budget `τ ≥ 0`. -/
theorem continuousOn_limitingOracleRisk_budget (A : FeatureScaling) (s r : ℝ) {ν : ℝ}
    (hν : 0 ≤ ν) :
    ContinuousOn (fun τ ↦ limitingOracleRisk A s r ν τ) (Set.Ici 0) := by
  let K : ℝ := match A with
    | .standardized => (|initialSubgroupSignal s r| + ν) / 2
    | .unscaled => (|r| + 8 / 7 * ν) / 2
  have hK : 0 ≤ K := by cases A <;> dsimp [K] <;> positivity
  have hlip : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      |limitingOracleRisk A s r ν t₁ - limitingOracleRisk A s r ν t₂| ≤ K * (t₂ - t₁) := by
    intro t₁ t₂ ht₁ ht₁₂
    have hanti := antitoneOn_limitingOracleRisk_budget (s := s) (r := r) A hν ht₁
      (ht₁.trans ht₁₂) ht₁₂
    obtain ⟨α₂, hα₂, heq₂, -⟩ := exists_mem_Icc_limitingObjective_eq A s r ν t₂
    have hz_diff : |limitingDecayFactor t₁ α₂ - limitingDecayFactor t₂ α₂| ≤ t₂ - t₁ := by
      have hd0 : 0 ≤ limitingDecayRate α₂ := by
        rw [limitingDecayRate_def]; exact mul_nonneg hα₂.1 (by linarith [hα₂.2])
      have hd1 : limitingDecayRate α₂ ≤ 1 := by
        rw [limitingDecayRate_def]; nlinarith [sq_nonneg (α₂ - 1)]
      have hfac : limitingDecayFactor t₁ α₂ - limitingDecayFactor t₂ α₂ =
          limitingDecayFactor t₁ α₂ * (1 - Real.exp (-(t₂ - t₁) * limitingDecayRate α₂)) := by
        rw [limitingDecayFactor_def, limitingDecayFactor_def, mul_sub, ← Real.exp_add]
        ring_nf
      have hz1 : 0 ≤ limitingDecayFactor t₁ α₂ := decayFactor_nonneg' t₁ α₂
      have hz2 : limitingDecayFactor t₁ α₂ ≤ 1 := (decayFactor_bounds' ht₁ hα₂).2
      have hexp1 : Real.exp (-(t₂ - t₁) * limitingDecayRate α₂) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp2 : 1 - (t₂ - t₁) * limitingDecayRate α₂ ≤
          Real.exp (-(t₂ - t₁) * limitingDecayRate α₂) := by
        linarith [Real.add_one_le_exp (-(t₂ - t₁) * limitingDecayRate α₂)]
      have h0 : 0 ≤ 1 - Real.exp (-(t₂ - t₁) * limitingDecayRate α₂) := by linarith
      have h1 : 1 - Real.exp (-(t₂ - t₁) * limitingDecayRate α₂) ≤ t₂ - t₁ := by nlinarith
      rw [abs_of_nonneg (by rw [hfac]; exact mul_nonneg hz1 h0), hfac]
      nlinarith
    have hdiff_obj : |limitingObjective A s r ν t₁ α₂ - limitingObjective A s r ν t₂ α₂| ≤
        K * (t₂ - t₁) := by
      have hp : α₂ / (2 - α₂) ≤ 1 := (div_le_one (by linarith [hα₂.2])).mpr (by linarith [hα₂.2])
      have hp0 : 0 ≤ α₂ / (2 - α₂) := div_nonneg hα₂.1 (by linarith [hα₂.2])
      cases A with
      | standardized =>
          have hid : limitingObjective .standardized s r ν t₁ α₂ -
              limitingObjective .standardized s r ν t₂ α₂ =
              ((initialSubgroupSignal s r - ν * (α₂ / (2 - α₂))) / 2) *
                (limitingDecayFactor t₁ α₂ - limitingDecayFactor t₂ α₂) := by
            simp only [limitingObjective_standardized]; ring
          have hterm : |ν * (α₂ / (2 - α₂))| ≤ ν := by
            rw [abs_of_nonneg (mul_nonneg hν hp0)]; nlinarith
          have hcoeff : |initialSubgroupSignal s r - ν * (α₂ / (2 - α₂))| ≤
              |initialSubgroupSignal s r| + ν :=
            (abs_sub _ _).trans (add_le_add le_rfl hterm)
          rw [hid, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
          exact mul_le_mul (div_le_div_of_nonneg_right hcoeff zero_le_two) hz_diff
            (abs_nonneg _) (by positivity)
      | unscaled =>
          have h8 : α₂ / (8 - α₂) ≤ 1 / 7 := by
            rw [div_le_div_iff₀ (by linarith [hα₂.2]) (by norm_num)]; linarith [hα₂.2]
          have hP0 : 0 ≤ α₂ * (1 + α₂ / (8 - α₂)) / (2 - α₂) := by
            have h0a : 0 ≤ α₂ := hα₂.1
            have h2a : 0 ≤ 2 - α₂ := by linarith [hα₂.2]
            have h8a : 0 ≤ 8 - α₂ := by linarith [hα₂.2]
            positivity
          have hP1 : α₂ * (1 + α₂ / (8 - α₂)) / (2 - α₂) ≤ 8 / 7 := by
            rw [show α₂ * (1 + α₂ / (8 - α₂)) / (2 - α₂) = (α₂ / (2 - α₂)) * (1 + α₂ / (8 - α₂))
              by ring]
            nlinarith
          have hid : limitingObjective .unscaled s r ν t₁ α₂ -
              limitingObjective .unscaled s r ν t₂ α₂ =
              ((r - ν * (α₂ * (1 + α₂ / (8 - α₂)) / (2 - α₂))) / 2) *
                (limitingDecayFactor t₁ α₂ - limitingDecayFactor t₂ α₂) := by
            simp only [limitingObjective_unscaled, unscaledCommonNoise_def]; ring
          have hterm : |ν * (α₂ * (1 + α₂ / (8 - α₂)) / (2 - α₂))| ≤ 8 / 7 * ν := by
            rw [abs_of_nonneg (mul_nonneg hν hP0)]; nlinarith
          have hcoeff : |r - ν * (α₂ * (1 + α₂ / (8 - α₂)) / (2 - α₂))| ≤ |r| + 8 / 7 * ν :=
            (abs_sub _ _).trans (add_le_add le_rfl hterm)
          rw [hid, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
          exact mul_le_mul (div_le_div_of_nonneg_right hcoeff zero_le_two) hz_diff
            (abs_nonneg _) (by positivity)
    have h1 := limitingOracleRisk_le A s r ν t₁ hα₂
    have h2 : limitingOracleRisk A s r ν t₁ - limitingOracleRisk A s r ν t₂ ≤
        limitingObjective A s r ν t₁ α₂ - limitingObjective A s r ν t₂ α₂ := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hanti)]
    exact h2.trans ((le_abs_self _).trans hdiff_obj)
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / (K + 1), by positivity, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total t₀ t with hle | hle
  · rw [abs_sub_comm (limitingOracleRisk A s r ν t) (limitingOracleRisk A s r ν t₀)]
    exact (hlip t₀ t ht₀ hle).trans_lt (by
      have hle' : t - t₀ < ε / (K + 1) := (le_abs_self _).trans_lt hdist
      have := mul_le_mul_of_nonneg_left hle'.le hK
      have : K * (ε / (K + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      linarith)
  · exact (hlip t t₀ ht hle).trans_lt (by
      rw [abs_sub_comm] at hdist
      have hle' : t₀ - t < ε / (K + 1) := (le_abs_self _).trans_lt hdist
      have := mul_le_mul_of_nonneg_left hle'.le hK
      have : K * (ε / (K + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      linarith)

private lemma abs_standardized_sub_quad {s r ν τ β : ℝ}
    (hv : 0 ≤ initialSubgroupSignal s r) (hν : 0 < ν) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    |limitingObjective .standardized s r ν τ β -
      (initialSubgroupSignal s r / 2 -
        τ * (2 * initialSubgroupSignal s r * β -
          (initialSubgroupSignal s r + ν) * β ^ 2) / 2)| ≤
      (initialSubgroupSignal s r + ν) * τ ^ 2 / 2 := by
  set v := initialSubgroupSignal s r
  have hd0 : 0 ≤ limitingDecayRate β := by
    rw [limitingDecayRate_def]; exact mul_nonneg hβ.1 (by linarith [hβ.2])
  have hd1 : limitingDecayRate β ≤ 1 := by
    rw [limitingDecayRate_def]; nlinarith [sq_nonneg (β - 1)]
  have htd : |-τ * limitingDecayRate β| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hτ0, abs_of_nonneg hd0]; nlinarith
  have h2 : 2 - β ≠ 0 := by linarith [hβ.2]
  have hid : limitingObjective .standardized s r ν τ β -
      (v / 2 - τ * (2 * v * β - (v + ν) * β ^ 2) / 2) =
      ((v - ν * (β / (2 - β))) / 2) *
        (limitingDecayFactor τ β - 1 - (-τ * limitingDecayRate β)) := by
    rw [limitingObjective_standardized, limitingDecayFactor_def]
    have hd_eq : limitingDecayRate β = β * (2 - β) := limitingDecayRate_def β
    field_simp [h2]; rw [hd_eq]; ring
  have hp0 : 0 ≤ β / (2 - β) := div_nonneg hβ.1 (by linarith [hβ.2])
  have hp1 : β / (2 - β) ≤ 1 := (div_le_one (by linarith [hβ.2])).mpr (by linarith [hβ.2])
  have hcoeff : |v - ν * (β / (2 - β))| ≤ v + ν := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hE : |limitingDecayFactor τ β - 1 - (-τ * limitingDecayRate β)| ≤ τ ^ 2 := by
    rw [limitingDecayFactor_def]
    have hsq : (-τ * limitingDecayRate β) ^ 2 ≤ τ ^ 2 := by
      have hd_sq : (-τ * limitingDecayRate β) ^ 2 = τ ^ 2 * (limitingDecayRate β) ^ 2 := by ring
      have hd1_sq : (limitingDecayRate β) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg τ]
    exact (Real.abs_exp_sub_one_sub_id_le htd).trans hsq
  rw [hid, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith [mul_le_mul hcoeff hE (abs_nonneg _) (by positivity)]

/-- Uniform `O(τ^2)` small-budget expansion for `L_S` (`main.tex:1512-1516`):
`|L_S(τ) - (v/2 - τ v^2 / (2(v + ν)))| ≤ (v + ν) τ^2 / 2` for `0 ≤ τ ≤ 1`. -/
theorem abs_limitingOracleRisk_standardized_small_budget {s r ν τ : ℝ}
    (hv : 0 ≤ initialSubgroupSignal s r) (hν : 0 < ν) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    |limitingOracleRisk .standardized s r ν τ -
      (initialSubgroupSignal s r / 2 -
        τ * (initialSubgroupSignal s r) ^ 2 / (2 * (initialSubgroupSignal s r + ν)))| ≤
      (initialSubgroupSignal s r + ν) * τ ^ 2 / 2 := by
  set v := initialSubgroupSignal s r
  have hvn_pos : 0 < v + ν := by linarith
  let Q : ℝ → ℝ := fun α ↦ v / 2 - τ * (2 * v * α - (v + ν) * α ^ 2) / 2
  have hQ_min : ∀ α, Q (v / (v + ν)) ≤ Q α := fun α ↦ by
    dsimp [Q]
    have hsq : 0 ≤ τ * (v + ν) * (α - v / (v + ν)) ^ 2 / 2 := by positivity
    have hid : (v / 2 - τ * (2 * v * α - (v + ν) * α ^ 2) / 2) -
        (v / 2 - τ * (2 * v * (v / (v + ν)) - (v + ν) * (v / (v + ν)) ^ 2) / 2) =
        τ * (v + ν) * (α - v / (v + ν)) ^ 2 / 2 := by field_simp [hvn_pos.ne']; ring
    linarith
  have hQ_val : Q (v / (v + ν)) = v / 2 - τ * v ^ 2 / (2 * (v + ν)) := by
    dsimp [Q]; field_simp [hvn_pos.ne']; ring
  have hα0_mem : v / (v + ν) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hv hvn_pos.le, (div_le_one hvn_pos).mpr (by linarith)⟩
  rw [← hQ_val, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := limitingOracleRisk_le .standardized s r ν τ hα0_mem
    have h2 := (abs_sub_le_iff.mp (abs_standardized_sub_quad hv hν hτ0 hτ1 hα0_mem)).1
    dsimp only [Q, v] at h2 ⊢
    linarith
  · have h3 : Q (v / (v + ν)) - (v + ν) * τ ^ 2 / 2 ≤ limitingOracleRisk .standardized s r ν τ :=
      le_limitingOracleRisk .standardized s r ν τ fun α hα ↦ by
        have h2 := (abs_sub_le_iff.mp (abs_standardized_sub_quad hv hν hτ0 hτ1 hα)).2
        have hm := hQ_min α
        dsimp only [Q, v] at h2 hm ⊢
        linarith
    linarith

/-- As `τ ↓ 0` with `v ≥ 0, ν > 0`, optimal standardized rates converge to `v / (v + ν)`
(`main.tex:1515`). -/
theorem tendsto_optRate_standardized_small_budget {s r ν : ℝ}
    (hv : 0 ≤ initialSubgroupSignal s r) (hν : 0 < ν) {α : ℝ → ℝ}
    (hmin : ∀ᶠ τ in 𝓝[>] 0, α τ ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        limitingObjective .standardized s r ν τ (α τ) ≤
          limitingObjective .standardized s r ν τ β) :
    Tendsto α (𝓝[>] 0) (𝓝 (initialSubgroupSignal s r / (initialSubgroupSignal s r + ν))) := by
  set v := initialSubgroupSignal s r
  have hvn_pos : 0 < v + ν := by linarith
  have hα0_mem : v / (v + ν) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hv hvn_pos.le, (div_le_one hvn_pos).mpr (by linarith)⟩
  have hbd : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (α τ - v / (v + ν)) ^ 2 ≤ 2 * τ := by
    filter_upwards [hmin, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ ⟨hα, hαmin⟩ ⟨hτ0, hτ1⟩
    have h1 := (abs_sub_le_iff.mp (abs_standardized_sub_quad hv hν hτ0.le hτ1.le hα)).2
    have h2 := (abs_sub_le_iff.mp (abs_standardized_sub_quad hv hν hτ0.le hτ1.le hα0_mem)).1
    have h3 := hαmin (v / (v + ν)) hα0_mem
    have hid_q : (v / 2 - τ * (2 * v * α τ - (v + ν) * (α τ) ^ 2) / 2) -
        (v / 2 - τ * (2 * v * (v / (v + ν)) - (v + ν) * (v / (v + ν)) ^ 2) / 2) =
        τ * (v + ν) * (α τ - v / (v + ν)) ^ 2 / 2 := by field_simp [hvn_pos.ne']; ring
    have hmul : τ * (v + ν) * (α τ - v / (v + ν)) ^ 2 / 2 ≤ (v + ν) * τ ^ 2 := by linarith
    have hpos : 0 < τ * (v + ν) / 2 := by positivity
    rw [show τ * (v + ν) * (α τ - v / (v + ν)) ^ 2 / 2 =
        (τ * (v + ν) / 2) * (α τ - v / (v + ν)) ^ 2 by ring,
      show (v + ν) * τ ^ 2 = (τ * (v + ν) / 2) * (2 * τ) by field_simp [hτ0.ne', hvn_pos.ne']]
      at hmul
    exact le_of_mul_le_mul_left hmul hpos
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbd, Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ε ^ 2 / 2)] with τ hsq hτ
  have hlt : (α τ - v / (v + ν)) ^ 2 < ε ^ 2 := hsq.trans_lt (by linarith [hτ.2])
  rw [Real.dist_eq]
  have h := sq_lt_sq.mp hlt
  rwa [abs_of_pos hε] at h

private lemma limitingOracleRisk_standardized_ge_init_exp' {s r ν τ : ℝ}
    (hv : 0 ≤ initialSubgroupSignal s r) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    initialSubgroupSignal s r * Real.exp (-τ) / 2 ≤ limitingOracleRisk .standardized s r ν τ := by
  refine le_limitingOracleRisk .standardized s r ν τ fun α hα ↦ ?_
  rw [limitingObjective_standardized]
  have hz := (decayFactor_bounds' hτ hα).1
  have hz1 := one_sub_decayFactor_nonneg' hτ hα
  have hp : 0 ≤ ν * α / (2 - α) := div_nonneg (mul_nonneg hν hα.1) (by linarith [hα.2])
  linarith [mul_le_mul_of_nonneg_left hz hv, mul_nonneg hp hz1]

/-- For `s > 0`, `r ≥ 0`, `ν > 0`, sufficiently small positive budgets strictly favor `U`
(`main.tex:1519-1521`). -/
theorem limitingOracleRisk_unscaled_lt_standardized_small_budget {s r ν : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (hν : 0 < ν) :
    ∃ τ₀ > 0, ∀ τ ∈ Set.Ioc (0 : ℝ) τ₀,
      limitingOracleRisk .unscaled s r ν τ < limitingOracleRisk .standardized s r ν τ := by
  set v := initialSubgroupSignal s r
  have hv : 0 < v := by dsimp [v]; rw [initialSubgroupSignal_def]; linarith
  let τ₀ := min (ν / (16 * r + 1)) (s / (8 * v))
  have hτ₀ : 0 < τ₀ := by positivity
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  have hτU : 16 * r * τ ≤ ν := by
    have h1 : τ ≤ ν / (16 * r + 1) := hτ.2.trans (min_le_left _ _)
    have h2 : 16 * r * τ ≤ 16 * r * (ν / (16 * r + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 16 * r * (ν / (16 * r + 1)) ≤ ν := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    exact h2.trans h3
  have hU := limitingOracleRisk_unscaled_of_large_noise (s := s) hr hτ.1.le hτU
  have hS := limitingOracleRisk_standardized_ge_init_exp' (s := s) (r := r) (ν := ν)
    hv.le hν.le hτ.1.le
  have hexp : 1 - τ ≤ Real.exp (-τ) := by linarith [Real.add_one_le_exp (-τ)]
  have hτS : τ ≤ s / (8 * v) := hτ.2.trans (min_le_right _ _)
  have hv_tau : v * τ ≤ s / 8 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * v)).mp hτS |>
    fun h ↦ by linarith
  have hv_eq : v - r = s / 4 := by dsimp [v]; rw [initialSubgroupSignal_def]; ring
  nlinarith [mul_le_mul_of_nonneg_left hexp hv.le]

/-! ### Large-Budget Log-Asymptotics (`eq:large-budget-oracles`, `main.tex:1523-1556`) -/

private lemma exp_neg2_add_lin_ge {B c τ α : ℝ} (hB : 0 < B) (hc : 0 < c) (hτ : 0 < τ) :
    (c / (2 * τ)) * (1 + Real.log (2 * τ * B / c)) ≤ B * Real.exp (-2 * τ * α) + c * α := by
  set αStar := Real.log (2 * τ * B / c) / (2 * τ)
  have harg : 0 < 2 * τ * B / c := by positivity
  have hexpStar : Real.exp (2 * τ * αStar) = 2 * τ * B / c := by
    rw [show 2 * τ * αStar = Real.log (2 * τ * B / c) by dsimp [αStar]; field_simp [hτ.ne']]
    exact Real.exp_log harg
  have hsplit : B * Real.exp (-2 * τ * α) =
      (c / (2 * τ)) * Real.exp (-2 * τ * (α - αStar)) := by
    have hmul : Real.exp (-2 * τ * α) =
        (Real.exp (2 * τ * αStar))⁻¹ * Real.exp (-2 * τ * (α - αStar)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hmul, hexpStar]
    field_simp [hB.ne', hτ.ne']
  have hexp_le : 1 - 2 * τ * (α - αStar) ≤ Real.exp (-2 * τ * (α - αStar)) := by
    linarith [Real.add_one_le_exp (-2 * τ * (α - αStar))]
  have h1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ c / (2 * τ))
  have hid1 : (c / (2 * τ)) * (1 - 2 * τ * (α - αStar)) = c / (2 * τ) - c * (α - αStar) := by
    field_simp [hτ.ne']
  have hid2 : c / (2 * τ) - c * (α - αStar) + c * α =
      (c / (2 * τ)) * (1 + Real.log (2 * τ * B / c)) := by
    dsimp [αStar]; field_simp [hτ.ne']; ring
  linarith [hsplit, h1, hid1, hid2]

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hx1' : 0 < 1 - x := by linarith
  have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hinv : Real.exp x ≤ (1 - x)⁻¹ :=
    calc Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 - x)⁻¹ := inv_anti₀ hx1' hexp
  have hpoly : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ hx1']
    nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - 2 * x)]
  exact hinv.trans hpoly

private lemma tendsto_tau_mul_log_add_sq_div {a b k : ℝ} (hk : 0 < k) :
    Tendsto (fun τ : ℝ ↦ (a + b * Real.log (k * τ)) ^ 2 / τ) atTop (𝓝 0) := by
  have hlog2 : Tendsto (fun τ : ℝ ↦ Real.log τ ^ 2 / τ) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hconst : Tendsto (fun τ : ℝ ↦ 2 * (a + b * Real.log k) ^ 2 * τ⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * (a + b * Real.log k) ^ 2)).mul
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hsum : Tendsto (fun τ : ℝ ↦
      2 * (a + b * Real.log k) ^ 2 * τ⁻¹ + 2 * b ^ 2 * (Real.log τ ^ 2 / τ)) atTop (𝓝 0) := by
    simpa using hconst.add ((tendsto_const_nhds (x := 2 * b ^ 2)).mul hlog2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact div_nonneg (sq_nonneg _) hτ.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hlog : Real.log (k * τ) = Real.log k + Real.log τ := Real.log_mul hk.ne' hτ.ne'
    have hsq : (a + b * Real.log (k * τ)) ^ 2 ≤
        2 * (a + b * Real.log k) ^ 2 + 2 * b ^ 2 * Real.log τ ^ 2 := by
      rw [hlog]
      nlinarith [sq_nonneg ((a + b * Real.log k) - b * Real.log τ)]
    rw [div_le_iff₀ hτ]
    have h1 : (2 * (a + b * Real.log k) ^ 2 * τ⁻¹ + 2 * b ^ 2 * (Real.log τ ^ 2 / τ)) * τ =
        2 * (a + b * Real.log k) ^ 2 + 2 * b ^ 2 * Real.log τ ^ 2 := by
      field_simp [hτ.ne']
    linarith

private lemma large_budget_tendsto {B c ν K C₁ : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν)
    (hK : 0 < K) (hC₁ : 0 ≤ C₁) {L : ℝ → ℝ}
    (hup : ∀ τ : ℝ, 1 ≤ τ →
      let αStar := Real.log (2 * τ * B / c) / (2 * τ)
      αStar ∈ Set.Icc (0 : ℝ) 1 → τ * αStar ^ 2 ≤ 1 / 2 →
      2 * L τ ≤ (c / (2 * τ)) * (1 + Real.log (2 * τ * B / c)) + C₁ * αStar ^ 2)
    (hlo : ∀ τ : ℝ, 1 ≤ τ → ∃ α ∈ Set.Icc (0 : ℝ) 1,
      let z := limitingDecayFactor τ α
      B * z ≤ 2 * L τ ∧ (z ≤ 1 / 2 → (ν / K) * α ≤ 2 * L τ) ∧
        B * Real.exp (-2 * τ * α) + c * α - (ν / 2) * α * z ≤ 2 * L τ) :
    Tendsto (fun τ ↦ τ * (L τ - (c / (4 * τ)) * (1 + Real.log (2 * τ * B / c))))
      atTop (𝓝 0) := by
  let k := 2 * B / c
  have hk : 0 < k := by positivity
  have hlog1 : Tendsto (fun τ : ℝ ↦ Real.log (k * τ) / (2 * τ)) atTop (𝓝 0) := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 2 0 1 (by norm_num)
    have hcon : Tendsto (fun τ : ℝ ↦ Real.log k / (2 * τ) + Real.log τ ^ 1 / (2 * τ + 0))
        atTop (𝓝 0) := by
      have hc1 : Tendsto (fun τ : ℝ ↦ Real.log k / (2 * τ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_assoc] using
          ((tendsto_const_nhds (x := Real.log k)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).div_const 2
      simpa using hc1.add ht
    refine hcon.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [Real.log_mul hk.ne' hτ.ne', pow_one, add_zero, add_div]
  have hquad : Tendsto (fun τ : ℝ ↦ τ * (Real.log (k * τ) / (2 * τ)) ^ 2) atTop (𝓝 0) := by
    have ht := tendsto_tau_mul_log_add_sq_div (a := 0) (b := 1) hk
    have ht4 : Tendsto (fun τ : ℝ ↦ (0 + 1 * Real.log (k * τ)) ^ 2 / τ / 4) atTop (𝓝 0) := by
      simpa using ht.div_const 4
    refine ht4.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    field_simp [hτ.ne']
    ring
  have hU_ev : ∀ᶠ τ in atTop,
      let αStar := Real.log (k * τ) / (2 * τ)
      let M := (c / (2 * τ)) * (1 + Real.log (k * τ))
      let U := M + C₁ * αStar ^ 2
      1 ≤ τ ∧ 1 ≤ k * τ ∧ αStar ≤ 1 ∧ τ * αStar ^ 2 ≤ 1 / 2 ∧ U ≤ B / 2 := by
    have hM : Tendsto (fun τ : ℝ ↦ (c / (2 * τ)) * (1 + Real.log (k * τ))) atTop (𝓝 0) := by
      have hc1 : Tendsto (fun τ : ℝ ↦ c / (2 * τ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_assoc] using
          ((tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).div_const 2
      have h1 : Tendsto (fun τ : ℝ ↦ c / (2 * τ) + c * (Real.log (k * τ) / (2 * τ)))
          atTop (𝓝 0) := by
        simpa using hc1.add ((tendsto_const_nhds (x := c)).mul hlog1)
      exact h1.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ; ring)
    have hU : Tendsto (fun τ : ℝ ↦ (c / (2 * τ)) * (1 + Real.log (k * τ)) +
        C₁ * (Real.log (k * τ) / (2 * τ)) ^ 2) atTop (𝓝 0) := by
      simpa using hM.add ((tendsto_const_nhds (x := C₁)).mul (hlog1.pow 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / k),
      (tendsto_order.1 hlog1).2 1 one_pos, (tendsto_order.1 hquad).2 (1 / 2) (by norm_num),
      (tendsto_order.1 hU).2 (B / 2) (by positivity)] with τ hτ1 hτk hα1 hq hU2
    exact ⟨hτ1, (div_le_iff₀' hk).mp hτk, hα1.le, hq.le, hU2.le⟩
  have hbd : ∀ᶠ τ in atTop,
      |τ * (L τ - (c / (4 * τ)) * (1 + Real.log (k * τ)))| ≤
        (C₁ / 2) * (τ * (Real.log (k * τ) / (2 * τ)) ^ 2) +
          (K / (4 * B)) * ((c / 2 + C₁ + (c / 2) * Real.log (k * τ)) ^ 2 / τ) := by
    filter_upwards [hU_ev] with τ ⟨hτ1, hkτ, hα1, hq, hUB⟩
    have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
    set αStar := Real.log (k * τ) / (2 * τ)
    set M := (c / (2 * τ)) * (1 + Real.log (k * τ))
    set U := M + C₁ * αStar ^ 2
    have hα0 : 0 ≤ αStar := div_nonneg (Real.log_nonneg hkτ) (by linarith)
    have hk_eq : k * τ = 2 * τ * B / c := by dsimp [k]; ring
    have hupper : 2 * L τ ≤ U := by
      have hup' := hup τ hτ1
      dsimp only at hup'
      rw [← hk_eq] at hup'
      exact hup' ⟨hα0, hα1⟩ hq
    obtain ⟨α, _, hBz, hαK, hsub⟩ := hlo τ hτ1
    have hz12 : limitingDecayFactor τ α ≤ 1 / 2 :=
      ((le_div_iff₀' hB).mpr (hBz.trans (hupper.trans hUB))).trans_eq
        (by field_simp [hB.ne'])
    have hzU : limitingDecayFactor τ α ≤ U / B := (le_div_iff₀' hB).mpr (hBz.trans hupper)
    have hα_le : α ≤ K * U / ν := by
      have h1 := (hαK hz12).trans hupper
      rw [le_div_iff₀ hν]; rw [div_mul_eq_mul_div, div_le_iff₀ hK] at h1; linarith
    have hz0 : 0 ≤ limitingDecayFactor τ α := decayFactor_nonneg' τ α
    have hU0 : 0 ≤ U :=
      add_nonneg (mul_nonneg (by positivity) (by linarith [Real.log_nonneg hkτ]))
        (mul_nonneg hC₁ (sq_nonneg _))
    have hprod : (ν / 2) * α * limitingDecayFactor τ α ≤ (K / (2 * B)) * U ^ 2 := by
      have hm := mul_le_mul hα_le hzU hz0 (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ν / 2)
      have hid : (ν / 2) * (K * U / ν * (U / B)) = (K / (2 * B)) * U ^ 2 := by
        field_simp [hν.ne', hB.ne']
      linarith
    have hM_le : M ≤ B * Real.exp (-2 * τ * α) + c * α := by
      dsimp only [M]; rw [hk_eq]
      exact exp_neg2_add_lin_ge hB hc hτ0 (α := α)
    have hlow : M - (K / (2 * B)) * U ^ 2 ≤ 2 * L τ := by linarith
    have habs : |2 * L τ - M| ≤ max (C₁ * αStar ^ 2) ((K / (2 * B)) * U ^ 2) :=
      abs_le.mpr ⟨by linarith [le_max_right (C₁ * αStar ^ 2) ((K / (2 * B)) * U ^ 2)],
        by linarith [le_max_left (C₁ * αStar ^ 2) ((K / (2 * B)) * U ^ 2)]⟩
    have hU_le_lin : U ≤ (c / 2 + C₁ + (c / 2) * Real.log (k * τ)) / τ := by
      have hαq : αStar ^ 2 ≤ 1 / τ := (le_div_iff₀' hτ0).mpr (hq.trans (by norm_num))
      have h1 : C₁ * αStar ^ 2 ≤ C₁ / τ := (mul_le_mul_of_nonneg_left hαq hC₁).trans_eq (by ring)
      have h2 : M = (c / 2 + (c / 2) * Real.log (k * τ)) / τ := by dsimp [M]; ring
      dsimp [U]
      have hle_sum : M + C₁ * αStar ^ 2 ≤
          (c / 2 + (c / 2) * Real.log (k * τ)) / τ + C₁ / τ := add_le_add h2.le h1
      rw [← add_div] at hle_sum
      exact hle_sum.trans_eq (by ring)
    have hU2 : U ^ 2 ≤ ((c / 2 + C₁ + (c / 2) * Real.log (k * τ)) / τ) ^ 2 :=
      pow_le_pow_left₀ hU0 hU_le_lin 2
    have hU2_tau : τ * U ^ 2 ≤ (c / 2 + C₁ + (c / 2) * Real.log (k * τ)) ^ 2 / τ := by
      have hm := mul_le_mul_of_nonneg_left hU2 hτ0.le
      rwa [show τ * ((c / 2 + C₁ + (c / 2) * Real.log (k * τ)) / τ) ^ 2 =
          (c / 2 + C₁ + (c / 2) * Real.log (k * τ)) ^ 2 / τ by field_simp [hτ0.ne']] at hm
    have htau_abs : |τ * (L τ - (c / (4 * τ)) * (1 + Real.log (k * τ)))| =
        (τ / 2) * |2 * L τ - M| := by
      rw [abs_mul, abs_of_pos hτ0]
      have hid : L τ - (c / (4 * τ)) * (1 + Real.log (k * τ)) = (2 * L τ - M) / 2 := by
        dsimp [M]; ring
      rw [hid, abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring
    rw [htau_abs]
    have hmax_le : max (C₁ * αStar ^ 2) ((K / (2 * B)) * U ^ 2) ≤
        C₁ * αStar ^ 2 + (K / (2 * B)) * U ^ 2 :=
      max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    have hm := mul_le_mul_of_nonneg_left (habs.trans hmax_le) (by positivity : 0 ≤ τ / 2)
    have hm2 : (τ / 2) * (C₁ * αStar ^ 2 + (K / (2 * B)) * U ^ 2) =
        (C₁ / 2) * (τ * αStar ^ 2) + (K / (4 * B)) * (τ * U ^ 2) := by ring
    linarith [mul_le_mul_of_nonneg_left hU2_tau (by positivity : 0 ≤ K / (4 * B))]
  have hlim_rhs : Tendsto (fun τ : ℝ ↦ (C₁ / 2) * (τ * (Real.log (k * τ) / (2 * τ)) ^ 2) +
      (K / (4 * B)) * ((c / 2 + C₁ + (c / 2) * Real.log (k * τ)) ^ 2 / τ)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C₁ / 2)).mul hquad).add
      ((tendsto_const_nhds (x := K / (4 * B))).mul (tendsto_tau_mul_log_add_sq_div hk))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  simpa only [Function.comp_def, show ∀ τ : ℝ, k * τ = 2 * τ * B / c by intro τ; dsimp [k]; ring]
    using hbd

/-- Large-budget asymptotic for standardized training (`eq:large-budget-oracles`, `main.tex:1526`):
`L_S = (ν / (8τ)) (1 + log(4τv / ν)) + o(τ⁻¹)` as `τ → ∞` for `r, ν > 0`, `s ≥ 0`. -/
theorem tendsto_limitingOracleRisk_standardized_large_budget {s r ν : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hν : 0 < ν) :
    Tendsto (fun τ ↦ τ * (limitingOracleRisk .standardized s r ν τ -
      (ν / (8 * τ)) * (1 + Real.log (4 * τ * initialSubgroupSignal s r / ν)))) atTop (𝓝 0) := by
  set v := initialSubgroupSignal s r
  have hv : 0 < v := by dsimp [v]; rw [initialSubgroupSignal_def]; linarith
  have hmain := large_budget_tendsto (B := v) (c := ν / 2) (ν := ν) (K := 4) (C₁ := ν)
    hv (by positivity) hν (by norm_num) hν.le
    (L := fun τ ↦ limitingOracleRisk .standardized s r ν τ) ?_ ?_
  · refine hmain.congr fun τ ↦ ?_
    congr 2; ring_nf
  · intro τ hτ αStar hα hq
    have hτ0 : 0 ≤ τ := by linarith
    have hL := mul_le_mul_of_nonneg_left
      (limitingOracleRisk_le .standardized s r ν τ hα) zero_le_two
    rw [show 2 * limitingObjective .standardized s r ν τ αStar =
        v * limitingDecayFactor τ αStar +
          ν * (αStar / (2 - αStar)) * (1 - limitingDecayFactor τ αStar) by
      rw [limitingObjective_standardized]; ring] at hL
    have hz_le : limitingDecayFactor τ αStar ≤
        Real.exp (-2 * τ * αStar) * (1 + 2 * τ * αStar ^ 2) := by
      have heq : limitingDecayFactor τ αStar =
          Real.exp (-2 * τ * αStar) * Real.exp (τ * αStar ^ 2) := by
        rw [limitingDecayFactor_def, limitingDecayRate_def, ← Real.exp_add]; congr 1; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        ((exp_le_one_add_two_mul (mul_nonneg hτ0 (sq_nonneg αStar)) hq).trans_eq (by ring))
        (Real.exp_pos _).le
    have harg : 0 < 2 * τ * v / (ν / 2) := by positivity
    have hexp_star : v * Real.exp (-2 * τ * αStar) = (ν / 2) / (2 * τ) := by
      rw [show -2 * τ * αStar = -Real.log (2 * τ * v / (ν / 2)) by
        dsimp [αStar]; field_simp [hτ], Real.exp_neg, Real.exp_log harg]
      field_simp [hv.ne', hτ]
    have hvz : v * limitingDecayFactor τ αStar ≤
        ((ν / 2) / (2 * τ)) * (1 + Real.log (2 * τ * v / (ν / 2))) -
          (ν / 2) * αStar + (ν / 2) * αStar ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hz_le hv.le
      rw [show v * (Real.exp (-2 * τ * αStar) * (1 + 2 * τ * αStar ^ 2)) =
          (v * Real.exp (-2 * τ * αStar)) * (1 + 2 * τ * αStar ^ 2) by ring, hexp_star] at hm
      have hid : ((ν / 2) / (2 * τ)) * (1 + 2 * τ * αStar ^ 2) =
          (ν / 2) / (2 * τ) + (ν / 2) * αStar ^ 2 := by field_simp [hτ]
      have hid2 : ((ν / 2) / (2 * τ)) * (1 + Real.log (2 * τ * v / (ν / 2))) - (ν / 2) * αStar =
          (ν / 2) / (2 * τ) := by dsimp [αStar]; field_simp [hτ]; ring
      linarith
    have hz1 : 0 ≤ 1 - limitingDecayFactor τ αStar := one_sub_decayFactor_nonneg' hτ0 hα
    have hz1_le : 1 - limitingDecayFactor τ αStar ≤ 1 := by linarith [decayFactor_nonneg' τ αStar]
    have hp_le : αStar / (2 - αStar) ≤ αStar / 2 + αStar ^ 2 / 2 := by
      have h2ne : 2 - αStar ≠ 0 := by linarith [hα.2]
      have hid : αStar / (2 - αStar) - αStar / 2 = αStar ^ 2 / (2 * (2 - αStar)) := by
        field_simp [h2ne]; ring
      have hbd : αStar ^ 2 / (2 * (2 - αStar)) ≤ αStar ^ 2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by linarith [hα.2])
      linarith
    have hnoise : ν * (αStar / (2 - αStar)) * (1 - limitingDecayFactor τ αStar) ≤
        (ν / 2) * αStar + (ν / 2) * αStar ^ 2 := by
      have h1 : αStar / (2 - αStar) * (1 - limitingDecayFactor τ αStar) ≤ αStar / (2 - αStar) :=
        mul_le_of_le_one_right (div_nonneg hα.1 (by linarith [hα.2])) hz1_le
      nlinarith
    linarith
  · intro τ hτ
    have hτ0 : 0 ≤ τ := by linarith
    obtain ⟨α, hα, heq, -⟩ := exists_mem_Icc_limitingObjective_eq .standardized s r ν τ
    refine ⟨α, hα, ?_, ?_, ?_⟩
    · rw [← heq, limitingObjective_standardized]
      have hz1 := one_sub_decayFactor_nonneg' hτ0 hα
      have hp : 0 ≤ ν * α / (2 - α) := div_nonneg (mul_nonneg hν.le hα.1) (by linarith [hα.2])
      linarith [mul_nonneg hp hz1]
    · intro hz12
      rw [← heq, limitingObjective_standardized]
      have hvz : 0 ≤ v * limitingDecayFactor τ α := mul_nonneg hv.le (decayFactor_nonneg' τ α)
      have hp : α / 2 ≤ α / (2 - α) := div_le_div_of_nonneg_left hα.1 (by linarith [hα.2])
        (by linarith [hα.1])
      have hnorm : ν * α / (2 - α) = ν * (α / (2 - α)) := mul_div_assoc _ _ _
      have hz_ge : (1 : ℝ) / 2 ≤ 1 - limitingDecayFactor τ α := by linarith
      have h1 : (ν / 4) * α ≤ ν * (α / 2) * (1 - limitingDecayFactor τ α) := by
        have h0 : 0 ≤ ν * (α / 2) := mul_nonneg hν.le (div_nonneg hα.1 zero_le_two)
        have hmul := mul_le_mul_of_nonneg_left hz_ge h0
        linarith
      have h2 : ν * (α / 2) * (1 - limitingDecayFactor τ α) ≤
          ν * (α / (2 - α)) * (1 - limitingDecayFactor τ α) := by
        have hz1 := one_sub_decayFactor_nonneg' hτ0 hα
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hν.le) hz1
      rw [hnorm]
      linarith
    · rw [← heq, limitingObjective_standardized]
      have hz_exp : Real.exp (-2 * τ * α) ≤ limitingDecayFactor τ α := by
        rw [limitingDecayFactor_def, limitingDecayRate_def, Real.exp_le_exp]
        nlinarith [sq_nonneg α]
      have hp : α / 2 ≤ α / (2 - α) := div_le_div_of_nonneg_left hα.1 (by linarith [hα.2])
        (by linarith [hα.1])
      have hnorm : ν * α / (2 - α) = ν * (α / (2 - α)) := mul_div_assoc _ _ _
      have h1 : (ν / 2) * α * (1 - limitingDecayFactor τ α) ≤
          ν * (α / (2 - α)) * (1 - limitingDecayFactor τ α) := by
        have hz1 := one_sub_decayFactor_nonneg' hτ0 hα
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hν.le) hz1).trans_eq'
          (by ring)
      rw [hnorm]
      nlinarith [mul_le_mul_of_nonneg_left hz_exp hv.le]

/-- Large-budget asymptotic for unscaled training (`eq:large-budget-oracles`, `main.tex:1527`):
`L_U = (5ν / (32τ)) (1 + log(16τr / (5ν))) + o(τ⁻¹)` as `τ → ∞` for `r, ν > 0`. -/
theorem tendsto_limitingOracleRisk_unscaled_large_budget {s r ν : ℝ} (hr : 0 < r) (hν : 0 < ν) :
    Tendsto (fun τ ↦ τ * (limitingOracleRisk .unscaled s r ν τ -
      (5 * ν / (32 * τ)) * (1 + Real.log (16 * τ * r / (5 * ν))))) atTop (𝓝 0) := by
  have hmain := large_budget_tendsto (B := r) (c := 5 * ν / 8) (ν := ν) (K := 8) (C₁ := 2 * ν)
    hr (by positivity) hν (by norm_num) (by positivity)
    (L := fun τ ↦ limitingOracleRisk .unscaled s r ν τ) ?_ ?_
  · refine hmain.congr fun τ ↦ ?_
    congr 2; ring_nf
  · intro τ hτ αStar hα hq
    have hτ0 : 0 ≤ τ := by linarith
    have h2ne : 2 - αStar ≠ 0 := by linarith [hα.2]
    have h8ne : 8 - αStar ≠ 0 := by linarith [hα.2]
    have hL := mul_le_mul_of_nonneg_left (limitingOracleRisk_le .unscaled s r ν τ hα) zero_le_two
    rw [show 2 * limitingObjective .unscaled s r ν τ αStar =
        r * limitingDecayFactor τ αStar + unscaledCommonNoise ν αStar +
          (αStar * (ν + unscaledCommonNoise ν αStar) / (2 - αStar)) *
            (1 - limitingDecayFactor τ αStar) by
      rw [limitingObjective_unscaled]; ring] at hL
    have hz_le : limitingDecayFactor τ αStar ≤
        Real.exp (-2 * τ * αStar) * (1 + 2 * τ * αStar ^ 2) := by
      have heq : limitingDecayFactor τ αStar =
          Real.exp (-2 * τ * αStar) * Real.exp (τ * αStar ^ 2) := by
        rw [limitingDecayFactor_def, limitingDecayRate_def, ← Real.exp_add]; congr 1; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        ((exp_le_one_add_two_mul (mul_nonneg hτ0 (sq_nonneg αStar)) hq).trans_eq (by ring))
        (Real.exp_pos _).le
    have harg : 0 < 2 * τ * r / (5 * ν / 8) := by positivity
    have hexp_star : r * Real.exp (-2 * τ * αStar) = (5 * ν / 8) / (2 * τ) := by
      rw [show -2 * τ * αStar = -Real.log (2 * τ * r / (5 * ν / 8)) by
        dsimp [αStar]; field_simp [hτ], Real.exp_neg, Real.exp_log harg]
      field_simp [hr.ne', hτ]
    have hrz : r * limitingDecayFactor τ αStar ≤
        ((5 * ν / 8) / (2 * τ)) * (1 + Real.log (2 * τ * r / (5 * ν / 8))) -
          (5 * ν / 8) * αStar + (5 * ν / 8) * αStar ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hz_le hr.le
      rw [show r * (Real.exp (-2 * τ * αStar) * (1 + 2 * τ * αStar ^ 2)) =
          (r * Real.exp (-2 * τ * αStar)) * (1 + 2 * τ * αStar ^ 2) by ring, hexp_star] at hm
      have hid : ((5 * ν / 8) / (2 * τ)) * (1 + 2 * τ * αStar ^ 2) =
          (5 * ν / 8) / (2 * τ) + (5 * ν / 8) * αStar ^ 2 := by field_simp [hτ]
      have hid2 : ((5 * ν / 8) / (2 * τ)) * (1 + Real.log (2 * τ * r / (5 * ν / 8))) -
          (5 * ν / 8) * αStar = (5 * ν / 8) / (2 * τ) := by
        dsimp [αStar]; field_simp [hτ]; ring
      linarith
    have hh_le : unscaledCommonNoise ν αStar ≤ ν * (αStar / 8 + αStar ^ 2 / 56) := by
      rw [unscaledCommonNoise_def]
      have hid : ν * αStar / (8 - αStar) - ν * αStar / 8 =
          ν * αStar ^ 2 / (8 * (8 - αStar)) := by field_simp [h8ne]; ring
      have hbd : ν * αStar ^ 2 / (8 * (8 - αStar)) ≤ ν * αStar ^ 2 / 56 :=
        div_le_div_of_nonneg_left (mul_nonneg hν.le (sq_nonneg _)) (by norm_num)
          (by linarith [hα.2])
      linarith
    have hP_le : αStar * (ν + unscaledCommonNoise ν αStar) / (2 - αStar) ≤
        ν * (αStar / 2 + αStar ^ 2) := by
      rw [unscaledCommonNoise_def]
      have h1 : αStar / (2 - αStar) ≤ αStar / 2 + αStar ^ 2 / 2 := by
        have hid : αStar / (2 - αStar) - αStar / 2 = αStar ^ 2 / (2 * (2 - αStar)) := by
          field_simp [h2ne]; ring
        have hbd : αStar ^ 2 / (2 * (2 - αStar)) ≤ αStar ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by linarith [hα.2])
        linarith
      have h2 : αStar * (ν * αStar / (8 - αStar)) / (2 - αStar) ≤ ν * αStar ^ 2 / 7 := by
        rw [show αStar * (ν * αStar / (8 - αStar)) / (2 - αStar) =
            ν * αStar ^ 2 / ((2 - αStar) * (8 - αStar)) by field_simp [h2ne, h8ne]]
        exact div_le_div_of_nonneg_left (mul_nonneg hν.le (sq_nonneg _)) (by norm_num)
          (by nlinarith [hα.2])
      have hid : αStar * (ν + ν * αStar / (8 - αStar)) / (2 - αStar) =
          ν * (αStar / (2 - αStar)) + αStar * (ν * αStar / (8 - αStar)) / (2 - αStar) := by
        field_simp [h2ne, h8ne]
      rw [hid]; nlinarith [sq_nonneg αStar]
    have hz1_le : 1 - limitingDecayFactor τ αStar ≤ 1 := by linarith [decayFactor_nonneg' τ αStar]
    have hP_nn : 0 ≤ αStar * (ν + unscaledCommonNoise ν αStar) / (2 - αStar) := by
      rw [unscaledCommonNoise_def]
      exact div_nonneg (mul_nonneg hα.1 (add_nonneg hν.le
        (div_nonneg (mul_nonneg hν.le hα.1) (by linarith [hα.2])))) (by linarith [hα.2])
    have hP_term : (αStar * (ν + unscaledCommonNoise ν αStar) / (2 - αStar)) *
        (1 - limitingDecayFactor τ αStar) ≤ ν * (αStar / 2 + αStar ^ 2) :=
      (mul_le_of_le_one_right hP_nn hz1_le).trans hP_le
    linarith [mul_nonneg hν.le (sq_nonneg αStar)]
  · intro τ hτ
    have hτ0 : 0 ≤ τ := by linarith
    obtain ⟨α, hα, heq, -⟩ := exists_mem_Icc_limitingObjective_eq .unscaled s r ν τ
    have h8le : 8 - α ≤ 8 := by linarith [hα.1]
    have h8pos : 0 < 8 - α := by linarith [hα.2]
    have h2pos : 0 < 2 - α := by linarith [hα.2]
    have hh0 : 0 ≤ unscaledCommonNoise ν α := by
      rw [unscaledCommonNoise_def]; exact div_nonneg (mul_nonneg hν.le hα.1) h8pos.le
    have hp0 : 0 ≤ α * (ν + unscaledCommonNoise ν α) / (2 - α) :=
      div_nonneg (mul_nonneg hα.1 (add_nonneg hν.le hh0)) h2pos.le
    have hcomm : (ν / 8) * α ≤ unscaledCommonNoise ν α := by
      rw [unscaledCommonNoise_def]
      exact (div_le_div_of_nonneg_left (mul_nonneg hν.le hα.1) h8pos h8le).trans_eq' (by ring)
    refine ⟨α, hα, ?_, ?_, ?_⟩
    · rw [← heq, limitingObjective_unscaled]
      have hz1 := one_sub_decayFactor_nonneg' hτ0 hα
      linarith [mul_nonneg hp0 hz1]
    · intro _
      rw [← heq, limitingObjective_unscaled]
      have hrz : 0 ≤ r * limitingDecayFactor τ α := mul_nonneg hr.le (decayFactor_nonneg' τ α)
      have hz1 := one_sub_decayFactor_nonneg' hτ0 hα
      linarith [mul_nonneg hp0 hz1]
    · rw [← heq, limitingObjective_unscaled]
      have hz_exp : Real.exp (-2 * τ * α) ≤ limitingDecayFactor τ α := by
        rw [limitingDecayFactor_def, limitingDecayRate_def, Real.exp_le_exp]
        nlinarith [sq_nonneg α]
      have hP_ge : (ν / 2) * α ≤ α * (ν + unscaledCommonNoise ν α) / (2 - α) := by
        have h1 : ν * α / 2 ≤ ν * α / (2 - α) :=
          div_le_div_of_nonneg_left (mul_nonneg hν.le hα.1) h2pos (by linarith [hα.1])
        have h2 : ν * α / (2 - α) ≤ α * (ν + unscaledCommonNoise ν α) / (2 - α) :=
          div_le_div_of_nonneg_right (by nlinarith [hα.1]) h2pos.le
        linarith
      have h1 : (ν / 2) * α * (1 - limitingDecayFactor τ α) ≤
          (α * (ν + unscaledCommonNoise ν α) / (2 - α)) * (1 - limitingDecayFactor τ α) :=
        mul_le_mul_of_nonneg_right hP_ge (one_sub_decayFactor_nonneg' hτ0 hα)
      nlinarith [mul_le_mul_of_nonneg_left hz_exp hr.le]

/-- Ratio asymptotic (`main.tex:1547`): `L_S(s, r, ν, τ) / L_U(s, r, ν, τ) → 4 / 5` as
`τ → ∞` for `r, ν > 0` and `s ≥ 0`. -/
theorem tendsto_limitingOracleRisk_ratio_large_budget {s r ν : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hν : 0 < ν) :
    Tendsto (fun τ ↦ limitingOracleRisk .standardized s r ν τ /
      limitingOracleRisk .unscaled s r ν τ) atTop (𝓝 (4 / 5)) := by
  have hlog_inv : Tendsto (fun τ : ℝ ↦ (Real.log τ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have helper : ∀ {L : ℝ → ℝ} {C B : ℝ}, C ≠ 0 → 0 < B →
      Tendsto (fun τ ↦ τ * (L τ - (C / τ) * (1 + Real.log (B * τ)))) atTop (𝓝 0) →
      Tendsto (fun τ ↦ (τ / Real.log τ) * L τ) atTop (𝓝 C) := by
    intro L C B _ hB hrem
    have hrem_div : Tendsto (fun τ ↦ (Real.log τ)⁻¹ *
        (τ * (L τ - (C / τ) * (1 + Real.log (B * τ))))) atTop (𝓝 0) := by
      simpa using hlog_inv.mul hrem
    have hlead : Tendsto (fun τ ↦ C * ((Real.log τ)⁻¹ + 1 + Real.log B * (Real.log τ)⁻¹))
        atTop (𝓝 C) := by
      have h1 : Tendsto (fun τ : ℝ ↦ (Real.log τ)⁻¹ + 1 + Real.log B * (Real.log τ)⁻¹)
          atTop (𝓝 (0 + 1 + Real.log B * 0)) :=
        (hlog_inv.add tendsto_const_nhds).add ((tendsto_const_nhds (x := Real.log B)).mul hlog_inv)
      simpa using (tendsto_const_nhds (x := C)).mul h1
    have hsum : Tendsto (fun τ ↦ (Real.log τ)⁻¹ *
        (τ * (L τ - (C / τ) * (1 + Real.log (B * τ)))) +
          C * ((Real.log τ)⁻¹ + 1 + Real.log B * (Real.log τ)⁻¹)) atTop (𝓝 C) := by
      simpa only [zero_add] using hrem_div.add hlead
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ
    have hl0 : Real.log τ ≠ 0 := (Real.log_pos hτ).ne'
    have hτ0 : τ ≠ 0 := (zero_lt_one.trans hτ).ne'
    rw [Real.log_mul hB.ne' hτ0]
    field_simp [hl0, hτ0]
    ring
  have hS : Tendsto (fun τ ↦ (τ / Real.log τ) * limitingOracleRisk .standardized s r ν τ)
      atTop (𝓝 (ν / 8)) := by
    refine helper (by positivity) (by
      have := initialSubgroupSignal_def s r
      have hv : 0 < initialSubgroupSignal s r := by linarith
      positivity : 0 < 4 * initialSubgroupSignal s r / ν) ?_
    simpa only [show ∀ τ : ℝ, 4 * τ * initialSubgroupSignal s r / ν =
        (4 * initialSubgroupSignal s r / ν) * τ by intro τ; ring,
      show ∀ τ : ℝ, ν / (8 * τ) = (ν / 8) / τ by intro τ; ring] using
      tendsto_limitingOracleRisk_standardized_large_budget hs hr hν
  have hU : Tendsto (fun τ ↦ (τ / Real.log τ) * limitingOracleRisk .unscaled s r ν τ)
      atTop (𝓝 (5 * ν / 32)) := by
    refine helper (by positivity) (by positivity : 0 < 16 * r / (5 * ν)) ?_
    simpa only [show ∀ τ : ℝ, 16 * τ * r / (5 * ν) = (16 * r / (5 * ν)) * τ by intro τ; ring,
      show ∀ τ : ℝ, 5 * ν / (32 * τ) = (5 * ν / 32) / τ by intro τ; ring] using
      tendsto_limitingOracleRisk_unscaled_large_budget hr hν
  have hdiv : Tendsto (fun τ ↦ ((τ / Real.log τ) * limitingOracleRisk .standardized s r ν τ) /
      ((τ / Real.log τ) * limitingOracleRisk .unscaled s r ν τ))
      atTop (𝓝 ((ν / 8) / (5 * ν / 32))) := hS.div hU (by positivity)
  rw [show (ν / 8) / (5 * ν / 32) = 4 / 5 by
    rw [show 5 * ν / 32 = (5 / 32) * ν by ring, show ν / 8 = (1 / 8) * ν by ring,
      mul_div_mul_right _ _ hν.ne']; norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ
  have hfac : τ / Real.log τ ≠ 0 := div_ne_zero (zero_lt_one.trans hτ).ne' (Real.log_pos hτ).ne'
  rw [mul_div_mul_left _ _ hfac]

/-- Budget crossing theorem (`main.tex:1549-1551`): for `s, r, ν > 0`, there exists at least one
positive crossing budget `τ_* > 0` where `L_S(s, r, ν, τ_*) = L_U(s, r, ν, τ_*)`. -/
theorem exists_budget_crossing {s r ν : ℝ} (hs : 0 < s) (hr : 0 < r) (hν : 0 < ν) :
    ∃ τStar > 0,
      limitingOracleRisk .standardized s r ν τStar = limitingOracleRisk .unscaled s r ν τStar := by
  obtain ⟨τ₀, hτ₀, hsmall⟩ := limitingOracleRisk_unscaled_lt_standardized_small_budget hs hr.le hν
  have hratio := tendsto_limitingOracleRisk_ratio_large_budget hs.le hr hν
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hratio).2 1 (by norm_num))
  let τhi := max N (τ₀ + 1)
  have hτ₀_lt_hi : τ₀ < τhi := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hτhi_pos : 0 ≤ τhi := by linarith
  have hU_pos : 0 < limitingOracleRisk .unscaled s r ν τhi := by
    have hslope := (limitingOracleRisk_unscaled_slope_bounds (s := s) (ν := ν) hr.le hτhi_pos).1
    rw [limitingOracleRisk_unscaled_zero_signal hν.le hτhi_pos] at hslope
    have : 0 < Real.exp (-τhi) / 2 * r := mul_pos (div_pos (Real.exp_pos _) zero_lt_two) hr
    linarith
  have hlarge : limitingOracleRisk .standardized s r ν τhi <
      limitingOracleRisk .unscaled s r ν τhi := by
    have hlt := hN τhi (le_max_left _ _)
    exact (div_lt_one hU_pos).mp hlt
  have hlow : limitingOracleRisk .unscaled s r ν τ₀ <
      limitingOracleRisk .standardized s r ν τ₀ := hsmall τ₀ ⟨hτ₀, le_rfl⟩
  let d : ℝ → ℝ := fun τ ↦
    limitingOracleRisk .standardized s r ν τ - limitingOracleRisk .unscaled s r ν τ
  have hd_cont : ContinuousOn d (Set.Icc τ₀ τhi) :=
    ((continuousOn_limitingOracleRisk_budget .standardized s r hν.le).sub
      (continuousOn_limitingOracleRisk_budget .unscaled s r hν.le)).mono
      (fun τ hτ ↦ hτ₀.le.trans hτ.1)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (d τhi) (d τ₀) := ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  obtain ⟨τStar, hτmem, hτeq⟩ := intermediate_value_Icc' hτ₀_lt_hi.le hd_cont hmem0
  exact ⟨τStar, hτ₀.trans_le hτmem.1, sub_eq_zero.mp (by dsimp [d] at hτeq; exact hτeq)⟩

/-- Boundary edge cases for limiting oracle dominance (`main.tex:1553-1556`):
1. at `ν = 0`, `L_U ≤ L_S` (strict when `s > 0`);
2. at `r = 0`, `L_U = 0`;
3. at `s = 0` with `r, ν, τ > 0`, `L_S < L_U`. -/
theorem limitingOracleRisk_edge_cases :
    (∀ {s r τ : ℝ}, 0 ≤ s → 0 ≤ r → 0 ≤ τ →
      limitingOracleRisk .unscaled s r 0 τ ≤ limitingOracleRisk .standardized s r 0 τ) ∧
    (∀ {s r τ : ℝ}, 0 < s → 0 ≤ r → 0 ≤ τ →
      limitingOracleRisk .unscaled s r 0 τ < limitingOracleRisk .standardized s r 0 τ) ∧
    (∀ {s ν τ : ℝ}, 0 ≤ ν → 0 ≤ τ → limitingOracleRisk .unscaled s 0 ν τ = 0) ∧
    (∀ {r ν τ : ℝ}, 0 < r → 0 < ν → 0 < τ →
      limitingOracleRisk .standardized 0 r ν τ < limitingOracleRisk .unscaled 0 r ν τ) :=
  ⟨fun {s r τ} hs hr hτ ↦ by
      have := limitingOracleRisk_sub_at_zero_noise hs hr hτ
      have : 0 ≤ s * Real.exp (-τ) / 8 := by positivity
      linarith,
    fun {s r τ} hs hr hτ ↦ by
      have := limitingOracleRisk_sub_at_zero_noise hs.le hr hτ
      have : 0 < s * Real.exp (-τ) / 8 := by positivity
      linarith,
    fun hν hτ ↦ limitingOracleRisk_unscaled_zero_signal hν hτ,
    fun hr hν hτ ↦ limitingOracleRisk_standardized_lt_unscaled_of_common_zero hr hν hτ⟩

end Papers.arxiv_2610_16845
