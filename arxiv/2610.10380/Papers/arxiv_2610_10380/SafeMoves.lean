module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksa Milojević, Benny Sudakov, "Perfect
   matchings in hypergraphs and Feige's inequality", arXiv:2610.10380,
   https://arxiv.org/abs/2610.10380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10380.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Positivity

/-!
# Safe Moves and Lower-Bound Inequalities for `arxiv-2610.10380`

Formalization of the two key probabilistic lemmas in Section 2 of Aleksa Milojević and Benny
Sudakov, *Perfect matchings in hypergraphs and Feige's inequality* (`arXiv:2610.10380`), under
standard Lean axioms:

1. **Move lower bound (`lemma:lower_bound`)**: `lemma_lower_bound`,
   `lemma_lower_bound_gap_nonneg`, and `lemma_lower_bound_gap_le_one`.
2. **$L^2$ helpers for two-point and constant variables under conditional measures**:
   `memLp_two_of_ae_two_values`, `memLp_two_of_ae_eq_const`, `memLp_cond`, and `memLp_two_cond`.
3. **Conditional covariance identity and safe move (`lemma:safe_move`)**: `cond_covariance_eq` and
   `lemma_safe_move`.

## Main declarations

- `Papers.arxiv_2610_10380.memLp_two_of_ae_two_values`, `memLp_two_of_ae_eq_const`,
  `memLp_cond`, `memLp_two_cond`.
- `Papers.arxiv_2610_10380.lemma_lower_bound`, `lemma_lower_bound_gap_nonneg`,
  `lemma_lower_bound_gap_le_one`.
- `Papers.arxiv_2610_10380.cond_covariance_eq`, `lemma_safe_move`.

## Source correspondence

- `Feige-short-with-applications.tex` (`arXiv:2610.10380`):
  - Section 2, Lemma 1 (`lemma:lower_bound`, L106–113 & L139–168): `lemma_lower_bound`,
    `lemma_lower_bound_gap_nonneg`, `lemma_lower_bound_gap_le_one`.
  - Section 2, Lemma 2 (`lemma:safe_move`, L117–119 & L170–187): `cond_covariance_eq`,
    `lemma_safe_move`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2610_10380

/-! ### $L^2$ (`MemLp ... 2`) helpers for two-point, constant, and conditioned variables -/

section L2Helpers

/-- A real-valued a.e. measurable random variable taking at most two values `a` and `b` a.e.
belongs to `L^2(μ)` on any finite measure space. -/
lemma memLp_two_of_ae_two_values {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {a b : ℝ} (hX : AEMeasurable X μ)
    (hab : ∀ᵐ ω ∂μ, X ω = a ∨ X ω = b) :
    MemLp X 2 μ := by
  refine MemLp.of_bound hX.aestronglyMeasurable (max |a| |b|) ?_
  filter_upwards [hab] with ω hω
  rw [Real.norm_eq_abs]
  rcases hω with h | h
  · rw [h]
    exact le_max_left |a| |b|
  · rw [h]
    exact le_max_right |a| |b|

/-- A real-valued random variable equal a.e. to a constant belongs to `L^2(μ)` on any finite
measure space. -/
lemma memLp_two_of_ae_eq_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {c : ℝ} (h_ae : X =ᵐ[μ] fun _ ↦ c) :
    MemLp X 2 μ :=
  (memLp_const c).ae_eq h_ae.symm

/-- Conditioning preserves `MemLp f p` for any exponent `p : ℝ≥0∞` and any set `s`. -/
lemma memLp_cond {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (s : Set Ω) :
    MemLp f p μ[|s] := by
  by_cases h0 : μ s = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]
    exact hf.mono_measure (Measure.zero_le _)
  · rw [ProbabilityTheory.cond]
    exact (hf.restrict s).smul_measure (ENNReal.inv_ne_top.mpr h0)

/-- Specialization of `memLp_cond` to `p = 2`. -/
lemma memLp_two_cond {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 2 μ) (s : Set Ω) :
    MemLp f 2 μ[|s] :=
  memLp_cond hf s

private lemma covariance_congr_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y₁ Y₂ : Ω → ℝ} (h : Y₁ =ᵐ[μ] Y₂) :
    cov[X, Y₁; μ] = cov[X, Y₂; μ] := by
  simp only [ProbabilityTheory.covariance, integral_congr_ae h]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

end L2Helpers

/-! ### Move lower bound (`lemma:lower_bound`) -/

section LowerBound

private lemma setIntegral_lt_mul_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S X : Ω → ℝ} {lam : ℝ} (h_indep : IndepFun S X μ)
    (hS : AEMeasurable S μ) (hX : AEStronglyMeasurable X μ) :
    ∫ ω in {ω | S ω < lam}, X ω ∂μ =
      μ.real {ω | S ω < lam} * ∫ ω, X ω ∂μ := by
  let E : Set Ω := {ω | S ω < lam}
  let φ : ℝ → ℝ := (Set.Iio lam).indicator (fun _ ↦ (1 : ℝ))
  have hφ_meas : Measurable φ := measurable_const.indicator measurableSet_Iio
  have h_ind : IndepFun (φ ∘ S) X μ := h_indep.comp hφ_meas measurable_id
  have hφS_ae : AEStronglyMeasurable (φ ∘ S) μ :=
    hφ_meas.aestronglyMeasurable.comp_aemeasurable hS
  have hmul := h_ind.integral_fun_mul_eq_mul_integral hφS_ae hX
  have hE_null : NullMeasurableSet E μ := hS.nullMeasurable measurableSet_Iio
  have h_ind_eq : (fun ω ↦ φ (S ω)) = E.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : S ω < lam
    · have hmem : ω ∈ E := hω
      simp [φ, E, hω, hmem]
    · have hnmem : ω ∉ E := hω
      simp [φ, E, hω, hnmem]
  have h_prod_eq : (fun ω ↦ φ (S ω) * X ω) = E.indicator X := by
    ext ω
    by_cases hω : S ω < lam
    · have hmem : ω ∈ E := hω
      simp [φ, E, hω, hmem]
    · have hnmem : ω ∉ E := hω
      simp [φ, E, hω, hnmem]
  change ∫ ω, φ (S ω) * X ω ∂μ = (∫ ω, φ (S ω) ∂μ) * ∫ ω, X ω ∂μ at hmul
  rw [h_prod_eq, h_ind_eq, integral_indicator₀ hE_null, integral_indicator₀ hE_null,
    setIntegral_one_eq_measureReal] at hmul
  exact hmul

/-- **Move lower bound**: replacing `X_i` by `u_i` in `S = S_rest + X_i` when `S_rest ⟂ᵢ X_i` and
`u_i ≤ X_i` a.e. gives `ℙ[S_i < λ] * (1 - (b(S) - b(S_i)) / r(S)) ≤ ℙ[S < λ]`. -/
theorem lemma_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S_rest X_i : Ω → ℝ} {u_i lam : ℝ}
    (h_indep : IndepFun S_rest X_i μ)
    (hS_rest : Integrable S_rest μ) (hX_i : Integrable X_i μ)
    (hu_le : ∀ᵐ ω ∂μ, u_i ≤ X_i ω)
    (h_pos : μ {ω | S_rest ω + X_i ω < lam} ≠ 0) :
    μ.real {ω | S_rest ω + u_i < lam} *
      (1 - (condGap μ (fun ω ↦ S_rest ω + X_i ω) lam -
            condGap μ (fun ω ↦ S_rest ω + u_i) lam) /
          slackRadius μ (fun ω ↦ S_rest ω + X_i ω) lam) ≤
      μ.real {ω | S_rest ω + X_i ω < lam} := by
  let S : Ω → ℝ := fun ω ↦ S_rest ω + X_i ω
  let S_i : Ω → ℝ := fun ω ↦ S_rest ω + u_i
  let E : Set Ω := {ω | S ω < lam}
  let E_i : Set Ω := {ω | S_i ω < lam}
  have hS_int : Integrable S μ := hS_rest.add hX_i
  have hS_i_int : Integrable S_i μ := hS_rest.add (integrable_const u_i)
  have hE_null : NullMeasurableSet E μ :=
    hS_int.aemeasurable.nullMeasurable measurableSet_Iio
  have hEi_null : NullMeasurableSet E_i μ :=
    hS_i_int.aemeasurable.nullMeasurable measurableSet_Iio
  have hS_i_le : S_i ≤ᵐ[μ] S := by
    filter_upwards [hu_le] with ω hω
    exact add_le_add_right hω (S_rest ω)
  have h_diff_null : μ (E \ E_i) = 0 := by
    have hae : ∀ᵐ ω ∂μ, ω ∉ E \ E_i := by
      filter_upwards [hS_i_le] with ω hω hmem
      exact hmem.2 (hω.trans_lt hmem.1)
    have hset : E \ E_i = {ω | ¬ (ω ∉ E \ E_i)} := by
      ext ω
      simp
    rw [hset]
    exact ae_iff.mp hae
  have hE_ae_eq : E =ᵐ[μ] E_i ∩ E := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : E \ (E_i ∩ E) = E \ E_i := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_inter_iff]
        tauto
      rwa [hsub]
    · have hempty : (E_i ∩ E) \ E = ∅ := by
        ext ω
        simp
      rw [hempty, measure_empty]
  have hE_le_Ei : μ E ≤ μ E_i := by
    calc μ E = μ (E_i ∩ E) := measure_congr hE_ae_eq
      _ ≤ μ E_i := measure_mono Set.inter_subset_left
  have hEi_ne_zero : μ E_i ≠ 0 := by
    intro h0
    apply h_pos
    exact le_antisymm (h0 ▸ hE_le_Ei) zero_le
  have hE_pos : 0 < μ.real E := ENNReal.toReal_pos h_pos (measure_ne_top μ E)
  have hEi_pos : 0 < μ.real E_i := ENNReal.toReal_pos hEi_ne_zero (measure_ne_top μ E_i)
  have hmeas_split : μ.real (E_i \ E) = μ.real E_i - μ.real E := by
    have h1 := integral_inter_add_sdiff₀ hE_null (f := fun _ : Ω ↦ (1 : ℝ))
      (integrableOn_const (hs := measure_ne_top μ E_i))
    simp only [setIntegral_one_eq_measureReal] at h1
    rw [← measureReal_congr hE_ae_eq] at h1
    linarith
  have hint_split : ∫ ω in E, S ω ∂μ + ∫ ω in E_i \ E, S ω ∂μ = ∫ ω in E_i, S ω ∂μ := by
    have h1 := integral_inter_add_sdiff₀ (s := E_i) hE_null hS_int.integrableOn
    rwa [← setIntegral_congr_set hE_ae_eq] at h1
  have hlam_le : μ.real (E_i \ E) * lam ≤ ∫ ω in E_i \ E, S ω ∂μ := by
    have hconst_int : IntegrableOn (fun _ : Ω ↦ lam) (E_i \ E) μ :=
      integrableOn_const (hs := measure_ne_top μ (E_i \ E))
    have hae_ge : ∀ᵐ ω ∂(μ.restrict (E_i \ E)), lam ≤ S ω := by
      filter_upwards [ae_restrict_mem₀ (hEi_null.diff hE_null)] with ω hω
      exact not_lt.mp hω.2
    simpa [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_ae_restrict hconst_int hS_int.integrableOn hae_ge
  rw [hmeas_split] at hlam_le
  have hS_i_indep : IndepFun S_i X_i μ :=
    h_indep.comp (measurable_id.add_const u_i) measurable_id
  have hX_cond_int : ∫ ω in E_i, X_i ω ∂μ = μ.real E_i * ∫ ω, X_i ω ∂μ :=
    setIntegral_lt_mul_indepFun hS_i_indep hS_i_int.aemeasurable hX_i.aestronglyMeasurable
  have hS_split_Ei :
      ∫ ω in E_i, S ω ∂μ =
        ∫ ω in E_i, S_i ω ∂μ + μ.real E_i * (∫ ω, X_i ω ∂μ - u_i) := by
    have h_eq : S = fun ω ↦ S_i ω + (X_i ω - u_i) := by
      ext ω
      dsimp only [S, S_i]
      ring
    have h1 : ∫ ω in E_i, S ω ∂μ =
        ∫ ω in E_i, S_i ω ∂μ + ∫ ω in E_i, (X_i ω - u_i) ∂μ := by
      rw [h_eq]
      exact integral_add hS_i_int.integrableOn
        (hX_i.sub (integrable_const u_i)).integrableOn
    have h2 : ∫ ω in E_i, (X_i ω - u_i) ∂μ =
        ∫ ω in E_i, X_i ω ∂μ - ∫ _ in E_i, u_i ∂μ :=
      integral_sub hX_i.integrableOn
        (integrableOn_const (hs := measure_ne_top μ E_i))
    rw [h1, h2, hX_cond_int, setIntegral_const, smul_eq_mul]
    ring
  have h_mean_diff : ∫ ω, S ω ∂μ - ∫ ω, S_i ω ∂μ = ∫ ω, X_i ω ∂μ - u_i := by
    have h1 : ∫ ω, S ω ∂μ = ∫ ω, S_rest ω ∂μ + ∫ ω, X_i ω ∂μ :=
      integral_add hS_rest hX_i
    have h2 : ∫ ω, S_i ω ∂μ = ∫ ω, S_rest ω ∂μ + u_i := by
      rw [integral_add hS_rest (integrable_const u_i), integral_const, probReal_univ, one_smul]
    linarith
  rw [← h_mean_diff] at hS_split_Ei
  have hE_set : ∫ ω in E, S ω ∂μ = μ.real E * condExpBelow μ S lam := by
    rw [condExpBelow_eq_inv_mul_setIntegral, ← mul_assoc, mul_inv_cancel₀ hE_pos.ne', one_mul]
  have hEi_set : ∫ ω in E_i, S_i ω ∂μ = μ.real E_i * condExpBelow μ S_i lam := by
    rw [condExpBelow_eq_inv_mul_setIntegral, ← mul_assoc, mul_inv_cancel₀ hEi_pos.ne', one_mul]
  have h_core :
      μ.real E * condExpBelow μ S lam + (μ.real E_i - μ.real E) * lam ≤
        μ.real E_i * condExpBelow μ S_i lam +
          μ.real E_i * (∫ ω, S ω ∂μ - ∫ ω, S_i ω ∂μ) := by
    linarith
  have hr_pos : 0 < slackRadius μ S lam := slackRadius_pos hS_int h_pos
  have hmul_le :
      μ.real E_i * (slackRadius μ S lam - (condGap μ S lam - condGap μ S_i lam)) ≤
        μ.real E * slackRadius μ S lam := by
    rw [slackRadius_def, condGap_def, condGap_def]
    linarith
  have hdiv_le :
      μ.real E_i * (slackRadius μ S lam - (condGap μ S lam - condGap μ S_i lam)) /
          slackRadius μ S lam ≤
        μ.real E := by
    calc μ.real E_i * (slackRadius μ S lam - (condGap μ S lam - condGap μ S_i lam)) /
            slackRadius μ S lam
        ≤ (μ.real E * slackRadius μ S lam) / slackRadius μ S lam :=
          div_le_div_of_nonneg_right hmul_le hr_pos.le
      _ = μ.real E := mul_div_cancel_right₀ _ hr_pos.ne'
  have heq_lhs :
      μ.real E_i * (1 - (condGap μ S lam - condGap μ S_i lam) / slackRadius μ S lam) =
        μ.real E_i * (slackRadius μ S lam - (condGap μ S lam - condGap μ S_i lam)) /
          slackRadius μ S lam := by
    field_simp [hr_pos.ne']
  change μ.real E_i * (1 - (condGap μ S lam - condGap μ S_i lam) / slackRadius μ S lam) ≤
    μ.real E
  rw [heq_lhs]
  exact hdiv_le

/-- Nonnegativity of `b(S) - b(S_i)` for any move `S ↦ S_i` with `S_rest ⟂ᵢ X_i` and
`u_i ≤ X_i` a.e. -/
theorem lemma_lower_bound_gap_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S_rest X_i : Ω → ℝ} {u_i lam : ℝ}
    (h_indep : IndepFun S_rest X_i μ)
    (hS_rest : Integrable S_rest μ) (hX_i : Integrable X_i μ)
    (hu_le : ∀ᵐ ω ∂μ, u_i ≤ X_i ω)
    (h_pos : μ {ω | S_rest ω + X_i ω < lam} ≠ 0) :
    0 ≤ condGap μ (fun ω ↦ S_rest ω + X_i ω) lam -
      condGap μ (fun ω ↦ S_rest ω + u_i) lam := by
  let S : Ω → ℝ := fun ω ↦ S_rest ω + X_i ω
  let S_i : Ω → ℝ := fun ω ↦ S_rest ω + u_i
  have hS_int : Integrable S μ := hS_rest.add hX_i
  have hr_pos : 0 < slackRadius μ S lam := slackRadius_pos hS_int h_pos
  have hlb := lemma_lower_bound h_indep hS_rest hX_i hu_le h_pos
  have hS_i_le : S_i ≤ᵐ[μ] S := by
    filter_upwards [hu_le] with ω hω
    exact add_le_add_right hω (S_rest ω)
  have hsub_ae : {ω | S ω < lam} ≤ᵐ[μ] {ω | S_i ω < lam} := by
    filter_upwards [hS_i_le] with ω hω hlt
    exact hω.trans_lt hlt
  have hmeas_le : μ {ω | S ω < lam} ≤ μ {ω | S_i ω < lam} := measure_mono_ae hsub_ae
  have hEi_ne_zero : μ {ω | S_i ω < lam} ≠ 0 := by
    intro h0
    apply h_pos
    exact le_antisymm (h0 ▸ hmeas_le) zero_le
  have hEi_pos : 0 < μ.real {ω | S_i ω < lam} :=
    ENNReal.toReal_pos hEi_ne_zero (measure_ne_top μ _)
  have hreal_le : μ.real {ω | S ω < lam} ≤ μ.real {ω | S_i ω < lam} :=
    ENNReal.toReal_mono (measure_ne_top μ _) hmeas_le
  have hmul_le :
      μ.real {ω | S_i ω < lam} *
          (1 - (condGap μ S lam - condGap μ S_i lam) / slackRadius μ S lam) ≤
        μ.real {ω | S_i ω < lam} * 1 := by
    linarith
  have h1_le : 1 - (condGap μ S lam - condGap μ S_i lam) / slackRadius μ S lam ≤ 1 :=
    (mul_le_mul_iff_of_pos_left hEi_pos).mp hmul_le
  have hdiv_nn : 0 ≤ (condGap μ S lam - condGap μ S_i lam) / slackRadius μ S lam := by
    linarith
  exact (div_nonneg_iff.mp hdiv_nn).elim (fun h ↦ h.1) (fun h ↦ absurd hr_pos (not_lt.mpr h.2))

/-- Upper bound `b(S) - b(S_i) ≤ 1` for a safe move (`r(S) ≤ r(S_i)`) when `0 ≤ u_i` and
`𝔼[X_i] ≤ 1`. -/
theorem lemma_lower_bound_gap_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S_rest X_i : Ω → ℝ} {u_i lam : ℝ}
    (hS_rest : Integrable S_rest μ) (hX_i : Integrable X_i μ)
    (hu0 : 0 ≤ u_i) (hX_le : ∫ ω, X_i ω ∂μ ≤ 1)
    (hsafe : slackRadius μ (fun ω ↦ S_rest ω + X_i ω) lam ≤
      slackRadius μ (fun ω ↦ S_rest ω + u_i) lam) :
    condGap μ (fun ω ↦ S_rest ω + X_i ω) lam -
      condGap μ (fun ω ↦ S_rest ω + u_i) lam ≤ 1 := by
  let S : Ω → ℝ := fun ω ↦ S_rest ω + X_i ω
  let S_i : Ω → ℝ := fun ω ↦ S_rest ω + u_i
  have h1 := slackRadius_sub_condGap μ S lam
  have h2 := slackRadius_sub_condGap μ S_i lam
  have hS_mean : ∫ ω, S ω ∂μ = ∫ ω, S_rest ω ∂μ + ∫ ω, X_i ω ∂μ :=
    integral_add hS_rest hX_i
  have hSi_mean : ∫ ω, S_i ω ∂μ = ∫ ω, S_rest ω ∂μ + u_i := by
    rw [integral_add hS_rest (integrable_const u_i), integral_const, probReal_univ, one_smul]
  linarith

end LowerBound

/-! ### Conditional covariance identity and safe move existence (`lemma:safe_move`) -/

section SafeMove

private lemma cond_measure_lt_and_real_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Fin n → Ω → ℝ} {u v : Fin n → ℝ} {lam : ℝ}
    (h_indep : iIndepFun Y μ) (h_meas : ∀ j, AEMeasurable (Y j) μ)
    (h_pos : μ {ω | ∑ j, Y j ω < lam} ≠ 0)
    {i : Fin n} (huv : u i < v i) (htwo : ∀ᵐ ω ∂μ, Y i ω = u i ∨ Y i ω = v i)
    (hu_pos : 0 < μ.real {ω | Y i ω = u i}) :
    μ {ω | (∑ j ∈ Finset.univ.erase i, Y j ω) + u i < lam} ≠ 0 ∧
      (μ[|{ω | ∑ j, Y j ω < lam}]).real {ω | Y i ω = u i} =
        (μ.real {ω | ∑ j, Y j ω < lam})⁻¹ *
          (μ.real {ω | (∑ j ∈ Finset.univ.erase i, Y j ω) + u i < lam} *
            μ.real {ω | Y i ω = u i}) ∧
      0 < (μ[|{ω | ∑ j, Y j ω < lam}]).real {ω | Y i ω = u i} := by
  let S : Ω → ℝ := fun ω ↦ ∑ j, Y j ω
  let S_rest : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase i, Y j ω
  let S_move : Ω → ℝ := fun ω ↦ S_rest ω + u i
  let E : Set Ω := {ω | S ω < lam}
  let E_move : Set Ω := {ω | S_move ω < lam}
  let U : Set Ω := {ω | Y i ω = u i}
  have hS_meas : AEMeasurable S μ := Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ h_meas j
  have hS_rest_meas : AEMeasurable S_rest μ :=
    Finset.aemeasurable_fun_sum (Finset.univ.erase i) fun j _ ↦ h_meas j
  have hS_move_meas : AEMeasurable S_move μ := hS_rest_meas.add_const (u i)
  have hE_null : NullMeasurableSet E μ := hS_meas.nullMeasurable measurableSet_Iio
  have hu_le : ∀ᵐ ω ∂μ, u i ≤ Y i ω := by
    filter_upwards [htwo] with ω hω
    rcases hω with h | h
    · exact le_of_eq h.symm
    · exact h ▸ huv.le
  have hS_eq : ∀ ω, S ω = S_rest ω + Y i ω := by
    intro ω
    dsimp only [S, S_rest]
    rw [add_comm, Finset.add_sum_erase Finset.univ (fun j ↦ Y j ω) (Finset.mem_univ i)]
  have hsub_ae : E ≤ᵐ[μ] E_move := by
    filter_upwards [hu_le] with ω hω hlt
    change S_move ω < lam
    change S ω < lam at hlt
    rw [hS_eq] at hlt
    exact (add_le_add_right hω (S_rest ω)).trans_lt hlt
  have hE_le_Emove : μ E ≤ μ E_move := measure_mono_ae hsub_ae
  have hEmove_ne_zero : μ E_move ≠ 0 := by
    intro h0
    apply h_pos
    exact le_antisymm (h0 ▸ hE_le_Emove) zero_le
  have h_sum_indep : IndepFun (∑ j ∈ Finset.univ.erase i, Y j) (Y i) μ :=
    h_indep.indepFun_finsetSum_of_notMem₀ h_meas (Finset.notMem_erase i Finset.univ)
  have hS_rest_eq : (∑ j ∈ Finset.univ.erase i, Y j) = S_rest := by
    ext ω
    exact Finset.sum_apply ω (Finset.univ.erase i) Y
  rw [hS_rest_eq] at h_sum_indep
  have h_move_indep : IndepFun S_move (Y i) μ :=
    h_sum_indep.comp (measurable_id.add_const (u i)) measurable_id
  have h_inter_eq : U ∩ E = E_move ∩ U := by
    ext ω
    simp only [Set.mem_inter_iff, U, E, E_move, S_move, hS_eq]
    constructor
    · rintro ⟨h1, h2⟩
      change Y i ω = u i at h1
      change S_rest ω + Y i ω < lam at h2
      rw [h1] at h2
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      change S_rest ω + u i < lam at h1
      change Y i ω = u i at h2
      refine ⟨h2, ?_⟩
      change S_rest ω + Y i ω < lam
      rwa [h2]
  have h_meas_inter : μ (E_move ∩ U) = μ E_move * μ U :=
    h_move_indep.measure_inter_preimage_eq_mul (Set.Iio lam) {u i}
      measurableSet_Iio (measurableSet_singleton (u i))
  have h_cond_real :
      (μ[|E]).real U = (μ.real E)⁻¹ * (μ.real E_move * μ.real U) := by
    rw [ProbabilityTheory.cond, Measure.real_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' hE_null, h_inter_eq, h_meas_inter, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def,
      ← Measure.real_def]
  have hE_pos_real : 0 < μ.real E := ENNReal.toReal_pos h_pos (measure_ne_top μ E)
  have hEmove_pos_real : 0 < μ.real E_move :=
    ENNReal.toReal_pos hEmove_ne_zero (measure_ne_top μ E_move)
  have hνU_pos : 0 < (μ[|E]).real U := by
    rw [h_cond_real]
    positivity
  exact ⟨hEmove_ne_zero, h_cond_real, hνU_pos⟩

/-- **Conditional covariance identity**: for `i ∈ A` where `Y i ∈ {u i, v i}` a.e. with
`u i < v i` and `0 < ℙ[Y i = u i]`, under `ν := μ[|{S < λ}]`,
`cov[S, Y i; ν] = (v i - u i) * ν.real {Y i = u i} * (r(S_move i) - r(S))`. -/
theorem cond_covariance_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Fin n → Ω → ℝ} {A : Finset (Fin n)}
    {u v : Fin n → ℝ} {lam : ℝ}
    (h_indep : iIndepFun Y μ) (h_meas : ∀ j, AEMeasurable (Y j) μ)
    (h_two : ∀ j ∈ A,
      u j < v j ∧ (∀ᵐ ω ∂μ, Y j ω = u j ∨ Y j ω = v j) ∧ 0 < μ.real {ω | Y j ω = u j})
    (h_const : ∀ j ∉ A, ∃ c : ℝ, Y j =ᵐ[μ] fun _ ↦ c)
    (h_pos : μ {ω | ∑ j, Y j ω < lam} ≠ 0)
    {i : Fin n} (hi : i ∈ A) :
    cov[fun ω ↦ ∑ j, Y j ω, Y i; μ[|{ω | ∑ j, Y j ω < lam}]] =
      (v i - u i) * (μ[|{ω | ∑ j, Y j ω < lam}]).real {ω | Y i ω = u i} *
        (slackRadius μ (fun ω ↦ (∑ j ∈ Finset.univ.erase i, Y j ω) + u i) lam -
          slackRadius μ (fun ω ↦ ∑ j, Y j ω) lam) := by
  classical
  let S : Ω → ℝ := fun ω ↦ ∑ j, Y j ω
  let S_rest : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase i, Y j ω
  let S_move : Ω → ℝ := fun ω ↦ S_rest ω + u i
  let E : Set Ω := {ω | S ω < lam}
  let E_move : Set Ω := {ω | S_move ω < lam}
  let U : Set Ω := {ω | Y i ω = u i}
  let ν : Measure Ω := μ[|E]
  have hν_prob : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure h_pos
  have hY_mem_μ : ∀ j, MemLp (Y j) 2 μ := by
    intro j
    by_cases hj : j ∈ A
    · exact memLp_two_of_ae_two_values (h_meas j) (h_two j hj).2.1
    · obtain ⟨c, hc⟩ := h_const j hj
      exact memLp_two_of_ae_eq_const hc
  have hY_mem_ν : ∀ j, MemLp (Y j) 2 ν := fun j ↦ memLp_cond (hY_mem_μ j) E
  have hS_mem_μ : MemLp S 2 μ := memLp_finsetSum Finset.univ fun j _ ↦ hY_mem_μ j
  have hS_mem_ν : MemLp S 2 ν := memLp_finsetSum Finset.univ fun j _ ↦ hY_mem_ν j
  have hS_rest_mem_μ : MemLp S_rest 2 μ :=
    memLp_finsetSum (Finset.univ.erase i) fun j _ ↦ hY_mem_μ j
  have hS_move_mem_μ : MemLp S_move 2 μ := hS_rest_mem_μ.add (memLp_const (u i))
  have hS_int_μ : Integrable S μ := hS_mem_μ.integrable (by norm_num)
  have hS_move_int_μ : Integrable S_move μ := hS_move_mem_μ.integrable (by norm_num)
  have hS_meas_μ : AEMeasurable S μ := hS_int_μ.aemeasurable
  have hS_move_meas_μ : AEMeasurable S_move μ := hS_move_int_μ.aemeasurable
  have hE_null : NullMeasurableSet E μ := hS_meas_μ.nullMeasurable measurableSet_Iio
  have hEmove_null : NullMeasurableSet E_move μ := hS_move_meas_μ.nullMeasurable measurableSet_Iio
  have hU_null : NullMeasurableSet U μ :=
    (h_meas i).nullMeasurable (measurableSet_singleton (u i))
  have hU_null_ν : NullMeasurableSet U ν :=
    ((h_meas i).mono_ac ProbabilityTheory.cond_absolutelyContinuous).nullMeasurable
      (measurableSet_singleton (u i))
  have h_pos_info := cond_measure_lt_and_real_eq h_indep h_meas h_pos
    (h_two i hi).1 (h_two i hi).2.1 (h_two i hi).2.2
  have hEmove_ne_zero : μ E_move ≠ 0 := h_pos_info.1
  have h_νU_eq : ν.real U = (μ.real E)⁻¹ * (μ.real E_move * μ.real U) := h_pos_info.2.1
  let B : Ω → ℝ := fun ω ↦ ({u i}ᶜ : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y i ω)
  have hB_meas_μ : AEMeasurable B μ := by
    have hφ : Measurable (({u i}ᶜ : Set ℝ).indicator fun _ ↦ (1 : ℝ)) :=
      measurable_const.indicator (measurableSet_singleton (u i)).compl
    exact hφ.aemeasurable.comp_aemeasurable (h_meas i)
  have hB_meas_ν : AEMeasurable B ν :=
    hB_meas_μ.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have hB_two : ∀ ω, B ω = 0 ∨ B ω = 1 := by
    intro ω
    by_cases hω : Y i ω = u i
    · left
      simp [B, hω]
    · right
      simp [B, hω]
  have hB_mem_ν : MemLp B 2 ν := memLp_two_of_ae_two_values hB_meas_ν (.of_forall hB_two)
  have hB_int_ν : Integrable B ν := hB_mem_ν.integrable (by norm_num)
  have h1B_mem_ν : MemLp (fun ω ↦ 1 - B ω) 2 ν := (memLp_const 1).sub hB_mem_ν
  have hYi_ae : Y i =ᵐ[ν] fun ω ↦ u i + (v i - u i) * B ω := by
    have hae : ∀ᵐ ω ∂ν, Y i ω = u i ∨ Y i ω = v i :=
      ProbabilityTheory.cond_absolutelyContinuous (h_two i hi).2.1
    filter_upwards [hae] with ω hω
    by_cases hEq : Y i ω = u i
    · simp [B, hEq]
    · rcases hω with h | h
      · exact absurd h hEq
      · have hne : v i ≠ u i := h ▸ hEq
        simp [B, h, hne]
  have hcov_B : cov[S, Y i; ν] = -(v i - u i) * cov[S, fun ω ↦ 1 - B ω; ν] := by
    rw [covariance_congr_right hYi_ae,
      covariance_const_add_right (hB_int_ν.const_mul (v i - u i)) (u i),
      covariance_const_mul_right, covariance_const_sub_right hB_int_ν 1]
    ring
  have hcov_sub :
      cov[S, fun ω ↦ 1 - B ω; ν] =
        (∫ ω, S ω * (1 - B ω) ∂ν) - (∫ ω, S ω ∂ν) * (∫ ω, (1 - B ω) ∂ν) :=
    covariance_eq_sub hS_mem_ν h1B_mem_ν
  have h1B_eq : (fun ω ↦ 1 - B ω) = U.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : Y i ω = u i
    · have hmem : ω ∈ U := hω
      simp [B, U, hω, hmem]
    · have hnmem : ω ∉ U := hω
      simp [B, U, hω, hnmem]
  have hint_1B : ∫ ω, (1 - B ω) ∂ν = ν.real U := by
    rw [h1B_eq, integral_indicator₀ hU_null_ν, setIntegral_one_eq_measureReal]
  have hS1B_eq : (fun ω ↦ S ω * (1 - B ω)) = U.indicator S := by
    ext ω
    by_cases hω : Y i ω = u i
    · have hmem : ω ∈ U := hω
      simp [B, U, hω, hmem]
    · have hnmem : ω ∉ U := hω
      simp [B, U, hω, hnmem]
  have hS_eq : ∀ ω, S ω = S_rest ω + Y i ω := by
    intro ω
    dsimp only [S, S_rest]
    rw [add_comm, Finset.add_sum_erase Finset.univ (fun j ↦ Y j ω) (Finset.mem_univ i)]
  have h_inter_eq : U ∩ E = U ∩ E_move := by
    ext ω
    simp only [Set.mem_inter_iff, U, E, E_move, S_move, hS_eq]
    constructor
    · rintro ⟨h1, h2⟩
      change Y i ω = u i at h1
      change S_rest ω + Y i ω < lam at h2
      refine ⟨h1, ?_⟩
      change S_rest ω + u i < lam
      rwa [← h1]
    · rintro ⟨h1, h2⟩
      change Y i ω = u i at h1
      change S_rest ω + u i < lam at h2
      refine ⟨h1, ?_⟩
      change S_rest ω + Y i ω < lam
      rwa [h1]
  have h_sum_indep : IndepFun (∑ j ∈ Finset.univ.erase i, Y j) (Y i) μ :=
    h_indep.indepFun_finsetSum_of_notMem₀ h_meas (Finset.notMem_erase i Finset.univ)
  have hS_rest_eq : (∑ j ∈ Finset.univ.erase i, Y j) = S_rest := by
    ext ω
    exact Finset.sum_apply ω (Finset.univ.erase i) Y
  rw [hS_rest_eq] at h_sum_indep
  have h_move_indep : IndepFun S_move (Y i) μ :=
    h_sum_indep.comp (measurable_id.add_const (u i)) measurable_id
  have hint_prod_indep :
      ∫ ω in U ∩ E_move, S_move ω ∂μ = (∫ ω in E_move, S_move ω ∂μ) * μ.real U := by
    let φ : ℝ → ℝ := (Set.Iio lam).indicator id
    let ψ : ℝ → ℝ := ({u i} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
    have hφ_meas : Measurable φ := measurable_id.indicator measurableSet_Iio
    have hψ_meas : Measurable ψ := measurable_const.indicator (measurableSet_singleton (u i))
    have h_comp_indep : IndepFun (φ ∘ S_move) (ψ ∘ Y i) μ :=
      h_move_indep.comp hφ_meas hψ_meas
    have hφS_ae : AEStronglyMeasurable (φ ∘ S_move) μ :=
      hφ_meas.aestronglyMeasurable.comp_aemeasurable hS_move_meas_μ
    have hψY_ae : AEStronglyMeasurable (ψ ∘ Y i) μ :=
      hψ_meas.aestronglyMeasurable.comp_aemeasurable (h_meas i)
    have hmul := h_comp_indep.integral_fun_mul_eq_mul_integral hφS_ae hψY_ae
    have h_lhs_eq : (fun ω ↦ φ (S_move ω) * ψ (Y i ω)) = (U ∩ E_move).indicator S_move := by
      ext ω
      by_cases h1 : Y i ω = u i <;> by_cases h2 : S_move ω < lam
      · have hmem : ω ∈ U ∩ E_move := ⟨h1, h2⟩
        simp [φ, ψ, U, E_move, h1, h2, hmem]
      · have hnmem : ω ∉ U ∩ E_move := fun h ↦ h2 h.2
        simp [φ, ψ, U, E_move, h1, h2, hnmem]
      · have hnmem : ω ∉ U ∩ E_move := fun h ↦ h1 h.1
        simp [φ, ψ, U, E_move, h1, h2, hnmem]
      · have hnmem : ω ∉ U ∩ E_move := fun h ↦ h1 h.1
        simp [φ, ψ, U, E_move, h1, h2, hnmem]
    have h_φ_eq : (fun ω ↦ φ (S_move ω)) = E_move.indicator S_move := by
      ext ω
      by_cases h2 : S_move ω < lam
      · have hmem : ω ∈ E_move := h2
        simp [φ, E_move, h2, hmem]
      · have hnmem : ω ∉ E_move := h2
        simp [φ, E_move, h2, hnmem]
    have h_ψ_eq : (fun ω ↦ ψ (Y i ω)) = U.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h1 : Y i ω = u i
      · have hmem : ω ∈ U := h1
        simp [ψ, U, h1, hmem]
      · have hnmem : ω ∉ U := h1
        simp [ψ, U, h1, hnmem]
    change ∫ ω, φ (S_move ω) * ψ (Y i ω) ∂μ =
      (∫ ω, φ (S_move ω) ∂μ) * ∫ ω, ψ (Y i ω) ∂μ at hmul
    rw [h_lhs_eq, h_φ_eq, h_ψ_eq, integral_indicator₀ (hU_null.inter hEmove_null),
      integral_indicator₀ hEmove_null, integral_indicator₀ hU_null,
      setIntegral_one_eq_measureReal] at hmul
    exact hmul
  have hEmove_pos : 0 < μ.real E_move :=
    ENNReal.toReal_pos hEmove_ne_zero (measure_ne_top μ E_move)
  have h_Emove_set : ∫ ω in E_move, S_move ω ∂μ = μ.real E_move * condExpBelow μ S_move lam := by
    rw [condExpBelow_eq_inv_mul_setIntegral, ← mul_assoc, mul_inv_cancel₀ hEmove_pos.ne', one_mul]
  have hint_S_fun : ∀ ω ∈ U ∩ E_move, S ω = S_move ω := by
    intro ω hω
    have hYi : Y i ω = u i := hω.1
    rw [hS_eq ω, hYi]
  have hint_S1B : ∫ ω, S ω * (1 - B ω) ∂ν = ν.real U * condExpBelow μ S_move lam := by
    calc ∫ ω, S ω * (1 - B ω) ∂ν
        = ∫ ω in U, S ω ∂ν := by rw [hS1B_eq, integral_indicator₀ hU_null_ν]
      _ = (μ.real E)⁻¹ * ∫ ω in U ∩ E, S ω ∂μ := by
          dsimp only [ν]
          rw [ProbabilityTheory.cond, Measure.restrict_smul,
            Measure.restrict_restrict₀' hE_null, integral_smul_measure, smul_eq_mul,
            Measure.real_def, ENNReal.toReal_inv]
      _ = (μ.real E)⁻¹ * ∫ ω in U ∩ E_move, S ω ∂μ := by rw [h_inter_eq]
      _ = (μ.real E)⁻¹ * ∫ ω in U ∩ E_move, S_move ω ∂μ := by
          rw [setIntegral_congr_fun₀ (hU_null.inter hEmove_null) hint_S_fun]
      _ = (μ.real E)⁻¹ * ((μ.real E_move * condExpBelow μ S_move lam) * μ.real U) := by
          rw [hint_prod_indep, h_Emove_set]
      _ = ((μ.real E)⁻¹ * (μ.real E_move * μ.real U)) * condExpBelow μ S_move lam := by ring
      _ = ν.real U * condExpBelow μ S_move lam := by rw [h_νU_eq]
  have hS_cond_eq : ∫ ω, S ω ∂ν = condExpBelow μ S lam := by
    rw [condExpBelow_def]
  rw [hcov_B, hcov_sub, hint_1B, hint_S1B, hS_cond_eq, slackRadius_def, slackRadius_def]
  ring

/-- **Safe move existence**: if `S = ∑ j, Y j` has independent coordinates such that every
`j ∈ A` is two-valued on `{u j, v j}` with `u j < v j` and `0 < ℙ[Y j = u j]`, every `j ∉ A` is
a.s. constant, `μ {S < λ} ≠ 0`, and `A` is nonempty, then there exists `i ∈ A` such that replacing
`Y i` by `u i` does not decrease `slackRadius`. -/
theorem lemma_safe_move {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Fin n → Ω → ℝ} {A : Finset (Fin n)}
    {u v : Fin n → ℝ} {lam : ℝ}
    (h_indep : iIndepFun Y μ) (h_meas : ∀ j, AEMeasurable (Y j) μ)
    (h_two : ∀ j ∈ A,
      u j < v j ∧ (∀ᵐ ω ∂μ, Y j ω = u j ∨ Y j ω = v j) ∧ 0 < μ.real {ω | Y j ω = u j})
    (h_const : ∀ j ∉ A, ∃ c : ℝ, Y j =ᵐ[μ] fun _ ↦ c)
    (h_pos : μ {ω | ∑ j, Y j ω < lam} ≠ 0)
    (hA : A.Nonempty) :
    ∃ i ∈ A,
      slackRadius μ (fun ω ↦ ∑ j, Y j ω) lam ≤
        slackRadius μ (fun ω ↦ (∑ j ∈ Finset.univ.erase i, Y j ω) + u i) lam := by
  classical
  let S : Ω → ℝ := fun ω ↦ ∑ j, Y j ω
  let ν : Measure Ω := μ[|{ω | S ω < lam}]
  have hν_prob : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure h_pos
  have hY_mem_μ : ∀ j, MemLp (Y j) 2 μ := by
    intro j
    by_cases hj : j ∈ A
    · exact memLp_two_of_ae_two_values (h_meas j) (h_two j hj).2.1
    · obtain ⟨c, hc⟩ := h_const j hj
      exact memLp_two_of_ae_eq_const hc
  have hY_mem_ν : ∀ j, MemLp (Y j) 2 ν := fun j ↦ memLp_cond (hY_mem_μ j) _
  have hS_mem_ν : MemLp S 2 ν := memLp_finsetSum Finset.univ fun j _ ↦ hY_mem_ν j
  have hS_meas_ν : AEMeasurable S ν := hS_mem_ν.aestronglyMeasurable.aemeasurable
  have hvar_nn : 0 ≤ Var[S; ν] := ProbabilityTheory.variance_nonneg S ν
  rw [← ProbabilityTheory.covariance_self hS_meas_ν] at hvar_nn
  have hcov_sum : cov[S, S; ν] = ∑ j : Fin n, cov[S, Y j; ν] :=
    ProbabilityTheory.covariance_fun_sum_right hY_mem_ν hS_mem_ν
  have hcov_nonA : ∀ j ∈ Finset.univ, j ∉ A → cov[S, Y j; ν] = 0 := by
    intro j _ hj
    obtain ⟨c, hc⟩ := h_const j hj
    have hc_ν : Y j =ᵐ[ν] fun _ ↦ c := ProbabilityTheory.cond_absolutelyContinuous hc
    rw [covariance_congr_right hc_ν, ProbabilityTheory.covariance_const_right]
  have hsum_eq_A : ∑ j : Fin n, cov[S, Y j; ν] = ∑ i ∈ A, cov[S, Y i; ν] :=
    (Finset.sum_subset (Finset.subset_univ A) hcov_nonA).symm
  have hA_nn :
      0 ≤ ∑ i ∈ A,
        (v i - u i) * ν.real {ω | Y i ω = u i} *
          (slackRadius μ (fun ω ↦ (∑ j ∈ Finset.univ.erase i, Y j ω) + u i) lam -
            slackRadius μ S lam) := by
    have hcongr :
        ∑ i ∈ A, cov[S, Y i; ν] =
          ∑ i ∈ A,
            (v i - u i) * ν.real {ω | Y i ω = u i} *
              (slackRadius μ (fun ω ↦ (∑ j ∈ Finset.univ.erase i, Y j ω) + u i) lam -
                slackRadius μ S lam) :=
      Finset.sum_congr rfl fun i hi ↦
        cond_covariance_eq h_indep h_meas h_two h_const h_pos hi
    linarith
  by_contra hnone
  push Not at hnone
  have hterm_lt :
      ∀ i ∈ A,
        (v i - u i) * ν.real {ω | Y i ω = u i} *
          (slackRadius μ (fun ω ↦ (∑ j ∈ Finset.univ.erase i, Y j ω) + u i) lam -
            slackRadius μ S lam) < 0 := by
    intro i hi
    have huv : 0 < v i - u i := sub_pos.mpr (h_two i hi).1
    have hνu_pos : 0 < ν.real {ω | Y i ω = u i} :=
      (cond_measure_lt_and_real_eq h_indep h_meas h_pos
        (h_two i hi).1 (h_two i hi).2.1 (h_two i hi).2.2).2.2
    have hdiff_neg :
        slackRadius μ (fun ω ↦ (∑ j ∈ Finset.univ.erase i, Y j ω) + u i) lam -
          slackRadius μ S lam < 0 :=
      sub_neg.mpr (hnone i hi)
    exact mul_neg_of_pos_of_neg (mul_pos huv hνu_pos) hdiff_neg
  have hsum_lt :
      ∑ i ∈ A,
        (v i - u i) * ν.real {ω | Y i ω = u i} *
          (slackRadius μ (fun ω ↦ (∑ j ∈ Finset.univ.erase i, Y j ω) + u i) lam -
            slackRadius μ S lam) < 0 := by
    obtain ⟨i₀, hi₀⟩ := hA
    have hle : ∑ i ∈ A,
        (v i - u i) * ν.real {ω | Y i ω = u i} *
          (slackRadius μ (fun ω ↦ (∑ j ∈ Finset.univ.erase i, Y j ω) + u i) lam -
            slackRadius μ S lam) <
        ∑ _i ∈ A, (0 : ℝ) :=
      Finset.sum_lt_sum (fun i hi ↦ (hterm_lt i hi).le) ⟨i₀, hi₀, hterm_lt i₀ hi₀⟩
    simpa using hle
  linarith

end SafeMove

end Papers.arxiv_2610_10380
