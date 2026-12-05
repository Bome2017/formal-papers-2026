module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongju Park, Zhenyao Ye, Shuo Chen, "A Fast
   Screening Approach for High-dimensional Outcomes and High-dimensional Predictors",
   arXiv:2606.03018 (v1), https://arxiv.org/abs/2606.03018. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03018.BipartiteDensity
public import Papers.arxiv_2606_03018.ErdosRenyiConcentration
public import Papers.arxiv_2606_03018.GreedyAlgorithm
public import Papers.arxiv_2606_03018.GreedyLambdaBounds
public import PaperLib.Statistics.Sequential.EProcess
public import PaperLib.Statistics.Sequential.ConfidenceSequence

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-!
# Noise-Difference and Correlation Concentration for GIDS

Formalizes the Section 5.2 and Section 6.10 concentration bounds of Park, Ye, and Chen
(`arXiv:2606.03018v1`) in standard Lean axioms: Lemma 6.1, Lemma 6.2, Assumption 2, and Lemma
6.3 proved via
Ville's inequality and exponential e-processes.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Papers.arxiv_2606_03018
noncomputable section

/-! ### Section 6.10: Lemmas 6.1 and 6.2 -/

/-- Measurability of the uniform correlation error ball event. -/
theorem measurableSet_uniform_corr_ball {Ω : Type*} [MeasurableSpace Ω]
    {p q : ℕ} (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ) (a : ℝ)
    (hR_meas : ∀ i j, Measurable (R i j)) :
    MeasurableSet {ω | ∀ i : Fin p, ∀ j : Fin q, |R i j ω - ρ i j| < a} := by
  have heq : {ω | ∀ i : Fin p, ∀ j : Fin q, |R i j ω - ρ i j| < a} =
      ⋂ ij : Fin p × Fin q, {ω | |R ij.1 ij.2 ω - ρ ij.1 ij.2| < a} := by
    ext ω; simp [Prod.forall]
  rw [heq]
  exact MeasurableSet.iInter fun ij ↦
    measurableSet_lt (_root_.continuous_abs.measurable.comp
      ((hR_meas ij.1 ij.2).sub measurable_const)) measurable_const

/-- Uniform concentration of all $p q$ sample correlation coefficients. -/
theorem lemma_two_uniform_correlation_concentration
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p q n : ℕ} {s₁ a : ℝ} (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (ha : 0 < a) (hR_meas : ∀ i j, Measurable (R i j))
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁) :
    1 - 2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * a ^ 2 / (2 * s₁ ^ 2)) ≤
      P.real {ω | ∀ i : Fin p, ∀ j : Fin q, |R i j ω - ρ i j| < a} := by
  let A : Set Ω := {ω | ∀ i : Fin p, ∀ j : Fin q, |R i j ω - ρ i j| < a}
  have hA_meas : MeasurableSet A := measurableSet_uniform_corr_ball R ρ a hR_meas
  have hAc_eq : Aᶜ = ⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin q)),
      {ω | a ≤ |R ij.1 ij.2 ω - ρ ij.1 ij.2|} := by
    ext ω; simp [A]
  have hAc_le : P.real Aᶜ ≤
      2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * a ^ 2 / (2 * s₁ ^ 2)) := by
    rw [hAc_eq]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hsum : ∑ ij : Fin p × Fin q, P.real {ω | a ≤ |R ij.1 ij.2 ω - ρ ij.1 ij.2|} ≤
        ∑ _ij : Fin p × Fin q, 2 * Real.exp (-(n : ℝ) * a ^ 2 / (2 * s₁ ^ 2)) :=
      Finset.sum_le_sum fun ij _ ↦ hSub.tail_bound_le ij.1 ij.2 a ha
    refine hsum.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]; ring
  rw [measureReal_compl hA_meas, probReal_univ] at hAc_le
  linarith

/-- Anti-concentration of signal versus noise row and column correlation sums. -/
theorem lemma_three_signal_row_col_anticoncentration
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ n : ℕ} {ρ₀ η ε s₁ : ℝ} (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (hp₀ : I_X.card = p₀) (hp₀_pos : 0 < p₀) (hq₀ : I_Y.card = q₀) (hq₀_pos : 0 < q₀)
    (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hε : ε ≤ (η - 1) / η * ρ₀)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) :
    1 - 2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) ≤
      P.real {ω |
        (∀ i₁ ∈ I_X, ∀ i₂ ∉ I_X, (q₀ : ℝ) * ((η - 2) / η * ρ₀) <
          ∑ j ∈ I_Y, (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))) ∧
        (∀ j₁ ∈ I_Y, ∀ j₂ ∉ I_Y, (p₀ : ℝ) * ((η - 2) / η * ρ₀) <
          ∑ i ∈ I_X, (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω)))} := by
  have hη_pos : 0 < η := by linarith
  have h_lem2 := lemma_two_uniform_correlation_concentration P R ρ (div_pos hρ₀ hη_pos)
    hR_meas hSub
  have hexp : -(n : ℝ) * (ρ₀ / η) ^ 2 / (2 * s₁ ^ 2) =
      -(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) := by ring
  rw [hexp] at h_lem2
  refine h_lem2.trans (measureReal_mono
    (fun ω hω ↦ ⟨fun i₁ hi₁ i₂ hi₂ ↦ ?_, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩) (measure_ne_top P _))
  · exact signal_row_sum_sub_gt hq₀ hq₀_pos hη_pos hε h_sig h_noise hω hi₁ hi₂
  · exact signal_col_sum_sub_gt hp₀ hp₀_pos hη_pos hε h_sig h_noise hω hj₁ hj₂

/-! ### Section 5.2 & 6.10: Assumption 2 and Lemma 6.3 -/

/-- Noise-row correlation difference along the $r$-th excluded noise row (or $0$ once exhausted). -/
def rowNoiseDiff {Ω : Type*} {p q p_target q_target T : ℕ}
    (W : Ω → Fin p → Fin q → ℝ)
    (traj : ∀ ω, GreedyExclusionTrajectory (W ω) Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (j₁ j₂ : Fin q) (r : ℕ) (ω : Ω) : ℝ :=
  match (excludedNoiseRows (traj ω) I_X)[r]? with
  | some i => W ω i j₁ - W ω i j₂
  | none => 0

theorem rowNoiseDiff_def {Ω : Type*} {p q p_target q_target T : ℕ}
    (W : Ω → Fin p → Fin q → ℝ)
    (traj : ∀ ω, GreedyExclusionTrajectory (W ω) Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (j₁ j₂ : Fin q) (r : ℕ) (ω : Ω) :
    rowNoiseDiff W traj I_X j₁ j₂ r ω =
      match (excludedNoiseRows (traj ω) I_X)[r]? with
      | some i => W ω i j₁ - W ω i j₂
      | none => 0 := by unfold rowNoiseDiff; rfl

/-- Noise-column correlation difference along the $r$-th excluded noise column (or $0$ once
exhausted). -/
def colNoiseDiff {Ω : Type*} {p q p_target q_target T : ℕ}
    (W : Ω → Fin p → Fin q → ℝ)
    (traj : ∀ ω, GreedyExclusionTrajectory (W ω) Finset.univ Finset.univ p_target q_target T)
    (I_Y : Finset (Fin q)) (i₁ i₂ : Fin p) (r : ℕ) (ω : Ω) : ℝ :=
  match (excludedNoiseCols (traj ω) I_Y)[r]? with
  | some j => W ω i₁ j - W ω i₂ j
  | none => 0

theorem colNoiseDiff_def {Ω : Type*} {p q p_target q_target T : ℕ}
    (W : Ω → Fin p → Fin q → ℝ)
    (traj : ∀ ω, GreedyExclusionTrajectory (W ω) Finset.univ Finset.univ p_target q_target T)
    (I_Y : Finset (Fin q)) (i₁ i₂ : Fin p) (r : ℕ) (ω : Ω) :
    colNoiseDiff W traj I_Y i₁ i₂ r ω =
      match (excludedNoiseCols (traj ω) I_Y)[r]? with
      | some j => W ω i₁ j - W ω i₂ j
      | none => 0 := by unfold colNoiseDiff; rfl

/-- Conditional moment generating function bound for excluded noise row and column differences
along a greedy trajectory (`\label{ass:ass2}`, `main.tex:854-865`). -/
structure HasGreedyNoiseCondMGF {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {p q p_target q_target T : ℕ} (R : Fin p → Fin q → Ω → ℝ)
    (n : ℕ) (ε s₁ s₂ : ℝ) (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ) : Prop where
  s₂_nonneg : 0 ≤ s₂
  row_adapted : ∀ (j₁ j₂ : Fin q) (r : ℕ),
    StronglyMeasurable[ℱ_row (r + 1)]
      (rowNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_X j₁ j₂ r)
  row_cond_mgf : ∀ (j₁ j₂ : Fin q) (r : ℕ) (a : ℝ), 0 < a →
    P[fun ω ↦ Real.exp (a *
      rowNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_X j₁ j₂ r ω) | ℱ_row r] ≤ᵐ[P]
      fun _ ↦ 1 + 4 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)) + |a|)
  col_adapted : ∀ (i₁ i₂ : Fin p) (r : ℕ),
    StronglyMeasurable[ℱ_col (r + 1)]
      (colNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_Y i₁ i₂ r)
  col_cond_mgf : ∀ (i₁ i₂ : Fin p) (r : ℕ) (a : ℝ), 0 < a →
    P[fun ω ↦ Real.exp (a *
      colNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_Y i₁ i₂ r ω) | ℱ_col r] ≤ᵐ[P]
      fun _ ↦ 1 + 4 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)) + |a|)

private theorem integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ ω, (∑ i ∈ insert a s, f i ω) = f a ω + ∑ i ∈ s, f i ω :=
      fun ω ↦ Finset.sum_insert ha
    simp_rw [hf']
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_exp_abs_corr_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q n : ℕ} {R : Fin p → Fin q → Ω → ℝ} {ρ : Fin p → Fin q → ℝ}
    {s₁ : ℝ} (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hR_meas : ∀ i j, Measurable (R i j)) (i : Fin p) (j : Fin q) (a : ℝ) :
    Integrable (fun ω ↦ Real.exp (a * (|R i j ω - ρ i j| + 1))) P := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := hSub.three_lt_n; omega)
  have hs₁_pos : 0 < s₁ := hSub.s₁_pos
  have hsqrt_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hden_pos : 0 < Real.sqrt 2 * s₁ := mul_pos hsqrt_2 hs₁_pos
  let X : Ω → ℝ := fun ω ↦ Real.sqrt (n : ℝ) * (R i j ω - ρ i j) / (Real.sqrt 2 * s₁)
  have hX_meas : Measurable X := ((hR_meas i j).sub measurable_const).const_mul _ |>.div_const _
  have htail : ∀ t : ℝ, 0 < t → P.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2) := fun t ht ↦ by
    let b : ℝ := t * (Real.sqrt 2 * s₁) / Real.sqrt (n : ℝ)
    have hset : {ω | t ≤ |X ω|} = {ω | b ≤ |R i j ω - ρ i j|} := by
      ext ω; simp only [Set.mem_ofPred_eq, X, abs_div, abs_mul, abs_of_pos hsqrt_n,
        abs_of_pos hden_pos, b]
      rw [le_div_iff₀ hden_pos, div_le_iff₀ hsqrt_n]; ring_nf
    have hexp : -(n : ℝ) * b ^ 2 / (2 * s₁ ^ 2) = -t ^ 2 := by
      dsimp [b]; simp only [div_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne', hs₁_pos.ne']
    rw [hset, ← hexp]; exact hSub.tail_bound_le i j b (by positivity)
  obtain ⟨hint_q, _⟩ := quad_mgf_le_of_exp_tail hX_meas zero_le_two htail (by norm_num)
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  let μ : ℝ := a * (Real.sqrt 2 * s₁) / Real.sqrt (n : ℝ)
  have hpt : ∀ ω, Real.exp (a * (|R i j ω - ρ i j| + 1)) ≤
      Real.exp (a + μ ^ 2) * Real.exp ((1 / 4 : ℝ) * X ω ^ 2) := fun ω ↦ by
    have hax : a * |R i j ω - ρ i j| = μ * |X ω| := by
      dsimp [μ, X]; rw [abs_div, abs_mul, abs_of_pos hsqrt_n, abs_of_pos hden_pos]
      field_simp [hsqrt_n.ne', hden_pos.ne']
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hsq := sq_nonneg (μ - |X ω| / 2)
    have : μ * |X ω| ≤ μ ^ 2 + (1 / 4 : ℝ) * X ω ^ 2 := by nlinarith [sq_abs (X ω)]
    linarith
  have hm : Measurable (fun ω ↦ Real.exp (a * (|R i j ω - ρ i j| + 1))) :=
    (((_root_.continuous_abs.measurable.comp ((hR_meas i j).sub measurable_const)).add
      measurable_const).const_mul a).exp
  refine Integrable.mono' (hint_q.const_mul (Real.exp (a + μ ^ 2))) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω

private theorem integrable_exp_rowNoiseDiff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {p q p_target q_target T n : ℕ}
    {R : Fin p → Fin q → Ω → ℝ} {ρ : Fin p → Fin q → ℝ} {ε s₁ s₂ : ℝ}
    {I_X : Finset (Fin p)} {I_Y : Finset (Fin q)}
    {traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T}
    {ℱ_row ℱ_col : Filtration ℕ mΩ}
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (j₁ j₂ : Fin q) (r : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun ω ↦ Real.exp (a *
      rowNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_X j₁ j₂ r ω)) P := by
  let W : Ω → Fin p → Fin q → ℝ := fun ω i j ↦ truncCorr ε (R i j ω)
  have hm : StronglyMeasurable[mΩ] (fun ω ↦ Real.exp (a * rowNoiseDiff W traj I_X j₁ j₂ r ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (((hMGF.row_adapted j₁ j₂ r).mono (ℱ_row.le (r + 1))).const_mul a)
  let M : Ω → ℝ := fun ω ↦ 1 + ∑ i : Fin p, Real.exp (a * (|R i j₁ ω - ρ i j₁| + 1))
  have hM_int : Integrable M P :=
    (integrable_const 1).add (integrable_finset_sum_aux Finset.univ _ fun i _ ↦
      integrable_exp_abs_corr_diff hSub hR_meas i j₁ a)
  refine hM_int.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [M, rowNoiseDiff]
  cases h : (excludedNoiseRows (traj ω) I_X)[r]? with
  | none =>
    simp only [mul_zero, Real.exp_zero, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  | some i =>
    have hdiff : W ω i j₁ - W ω i j₂ ≤ |R i j₁ ω - ρ i j₁| + 1 := by
      have h1 : W ω i j₁ ≤ |R i j₁ ω| := truncCorr_le_abs ε (R i j₁ ω)
      have h2 : 0 ≤ W ω i j₂ := truncCorr_nonneg ε (R i j₂ ω)
      have h3 : |R i j₁ ω| ≤ |R i j₁ ω - ρ i j₁| + |ρ i j₁| := by
        simpa [sub_add_cancel] using abs_add_le (R i j₁ ω - ρ i j₁) (ρ i j₁)
      have h4 : |ρ i j₁| ≤ 1 := (hSub.rho_abs_lt_one i j₁).le
      linarith
    have hexp_le : Real.exp (a * (W ω i j₁ - W ω i j₂)) ≤
        Real.exp (a * (|R i j₁ ω - ρ i j₁| + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff ha)
    have hsum_le := Finset.single_le_sum
      (fun k _ ↦ (Real.exp_pos (a * (|R k j₁ ω - ρ k j₁| + 1))).le) (Finset.mem_univ i)
    linarith

private theorem integrable_exp_colNoiseDiff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {p q p_target q_target T n : ℕ}
    {R : Fin p → Fin q → Ω → ℝ} {ρ : Fin p → Fin q → ℝ} {ε s₁ s₂ : ℝ}
    {I_X : Finset (Fin p)} {I_Y : Finset (Fin q)}
    {traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T}
    {ℱ_row ℱ_col : Filtration ℕ mΩ}
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (i₁ i₂ : Fin p) (r : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun ω ↦ Real.exp (a *
      colNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_Y i₁ i₂ r ω)) P := by
  let W : Ω → Fin p → Fin q → ℝ := fun ω i j ↦ truncCorr ε (R i j ω)
  have hm : StronglyMeasurable[mΩ] (fun ω ↦ Real.exp (a * colNoiseDiff W traj I_Y i₁ i₂ r ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (((hMGF.col_adapted i₁ i₂ r).mono (ℱ_col.le (r + 1))).const_mul a)
  let M : Ω → ℝ := fun ω ↦ 1 + ∑ j : Fin q, Real.exp (a * (|R i₁ j ω - ρ i₁ j| + 1))
  have hM_int : Integrable M P :=
    (integrable_const 1).add (integrable_finset_sum_aux Finset.univ _ fun j _ ↦
      integrable_exp_abs_corr_diff hSub hR_meas i₁ j a)
  refine hM_int.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [M, colNoiseDiff]
  cases h : (excludedNoiseCols (traj ω) I_Y)[r]? with
  | none =>
    simp only [mul_zero, Real.exp_zero, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  | some j =>
    have hdiff : W ω i₁ j - W ω i₂ j ≤ |R i₁ j ω - ρ i₁ j| + 1 := by
      have h1 : W ω i₁ j ≤ |R i₁ j ω| := truncCorr_le_abs ε (R i₁ j ω)
      have h2 : 0 ≤ W ω i₂ j := truncCorr_nonneg ε (R i₂ j ω)
      have h3 : |R i₁ j ω| ≤ |R i₁ j ω - ρ i₁ j| + |ρ i₁ j| := by
        simpa [sub_add_cancel] using abs_add_le (R i₁ j ω - ρ i₁ j) (ρ i₁ j)
      have h4 : |ρ i₁ j| ≤ 1 := (hSub.rho_abs_lt_one i₁ j).le
      linarith
    have hexp_le : Real.exp (a * (W ω i₁ j - W ω i₂ j)) ≤
        Real.exp (a * (|R i₁ j ω - ρ i₁ j| + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff ha)
    have hsum_le := Finset.single_le_sum
      (fun k _ ↦ (Real.exp_pos (a * (|R i₁ k ω - ρ i₁ k| + 1))).le) (Finset.mem_univ j)
    linarith

private theorem prefix_tail_le_of_cond_mgf {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (d : ℕ → Ω → ℝ)
    {n N M : ℕ} {ε s₁ s₂ c : ℝ} (hε : 0 < ε) (hn : 3 < n) (hs₁ : 0 < s₁)
    (hMN : M ≤ N)
    (h_adp : ∀ r, StronglyMeasurable[ℱ (r + 1)] (d r))
    (h_int : ∀ r, Integrable (fun ω ↦
      Real.exp (((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) * d r ω)) P)
    (h_mgf : ∀ r, P[fun ω ↦
      Real.exp (((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) * d r ω) | ℱ r] ≤ᵐ[P]
      fun _ ↦ 1 + 4 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)) +
        |(n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))|)) :
    P.real {ω | ∃ k ≤ M, c ≤ ∑ r ∈ Finset.range k, d r ω} ≤
      Real.exp (-((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) * c + (N : ℝ) * Real.log 5) := by
  let a : ℝ := (n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s₁ ^ 2 + s₂ ^ 2 := by nlinarith
  have ha_pos : 0 < a := by positivity
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ r ∈ Finset.range k, d r ω
  let Y : ℕ → Ω → ℝ := fun r ω ↦ (5 : ℝ)⁻¹ * Real.exp (a * d r ω)
  have h_eq : (fun k ω ↦ Real.exp (a * S k ω - Real.log 5 * (k : ℝ))) =
      bettingWealthProcess Y 1 1 := by
    ext k ω
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [bettingWealthProcess_succ, ← ih]
      simp only [Y, Pi.one_apply, one_mul, add_sub_cancel]
      have hexp5 : (5 : ℝ)⁻¹ = Real.exp (-Real.log 5) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
      rw [hexp5, ← Real.exp_add, ← Real.exp_add]
      congr 1; simp only [S, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; ring
  have hY_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (Y r) := fun r ↦
    (Real.continuous_exp.comp_stronglyMeasurable ((h_adp r).const_mul a)).const_mul _
  have hY_int : ∀ r, Integrable (Y r) P := fun r ↦ (h_int r).const_mul _
  have hY_cond : ∀ r, P[Y r | ℱ r] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := fun r ↦ by
    have hfun : Y r = (5 : ℝ)⁻¹ • fun ω ↦ Real.exp (a * d r ω) := rfl
    rw [hfun]
    have hsmul := condExp_smul (μ := P) (m₀ := mΩ) (5 : ℝ)⁻¹ (fun ω ↦ Real.exp (a * d r ω)) (ℱ r)
    have hmgf := h_mgf r
    have h5 : 1 + 4 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)) + |a|) = 5 := by
      have : -(n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)) + |a| = 0 := by
        dsimp [a]; rw [abs_of_pos ha_pos]; ring
      rw [this, Real.exp_zero]; norm_num
    filter_upwards [hsmul, hmgf] with ω h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    rw [h5] at h2
    nlinarith
  have hEP : IsEProcess (fun k ω ↦ Real.exp (a * S k ω - Real.log 5 * (k : ℝ))) ℱ P :=
    h_eq ▸ isEProcess_bettingWealthProcess hY_meas hY_int (fun _ ↦ stronglyMeasurable_const)
      (fun r ↦ Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.one_apply, one_mul, add_sub_cancel]
        exact mul_nonneg (by norm_num : (0 : ℝ) ≤ (5 : ℝ)⁻¹) (Real.exp_pos (a * d r ω)).le)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ zero_le_one) hY_cond
  let thresh : ℝ := Real.exp (a * c - (N : ℝ) * Real.log 5)
  have hville := hEP.measureReal_exists_ge_le (Real.exp_pos (a * c - (N : ℝ) * Real.log 5))
  have hsub : {ω | ∃ k ≤ M, c ≤ S k ω} ⊆
      {ω | ∃ k : ℕ, thresh ≤ Real.exp (a * S k ω - Real.log 5 * (k : ℝ))} := by
    rintro ω ⟨k, hk, hSk⟩
    refine ⟨k, Real.exp_le_exp.mpr ?_⟩
    have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hk.trans hMN)
    have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    change a * c - (N : ℝ) * Real.log 5 ≤ a * S k ω - Real.log 5 * (k : ℝ)
    nlinarith
  have h1div : 1 / thresh = Real.exp (-a * c + (N : ℝ) * Real.log 5) := by
    dsimp [thresh]; rw [one_div, ← Real.exp_neg]; congr 1; ring
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (hville.trans_eq h1div)

/-- Tight prefix maximal tail inequality for excluded noise-row differences with exponent
`(p - I_X.card) * log 5`, proved directly from `HasGreedyNoiseCondMGF` via
`isEProcess_bettingWealthProcess` and Ville's inequality. -/
theorem row_noise_prefix_tail_le_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {p q p_target q_target T n : ℕ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (ε s₁ s₂ : ℝ) (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hε : 0 < ε) (hR_meas : ∀ i j, Measurable (R i j))
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (j₁ j₂ : Fin q) (c : ℝ) :
    P.real {ω | ∃ k ≤ p - I_X.card,
      c ≤ ∑ r ∈ Finset.range k,
        rowNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_X j₁ j₂ r ω} ≤
      Real.exp (-((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) * c +
        ((p - I_X.card : ℕ) : ℝ) * Real.log 5) := by
  have ha_nn : 0 ≤ (n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)) := by positivity
  have ha_pos : 0 < (n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)) := by
    have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := hSub.three_lt_n; omega)
    have : 0 < s₁ ^ 2 + s₂ ^ 2 := by nlinarith [hSub.s₁_pos, hMGF.s₂_nonneg]
    positivity
  exact prefix_tail_le_of_cond_mgf ℱ_row
    (rowNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_X j₁ j₂)
    hε hSub.three_lt_n hSub.s₁_pos le_rfl
    (hMGF.row_adapted j₁ j₂)
    (fun r ↦ integrable_exp_rowNoiseDiff hSub hR_meas hMGF j₁ j₂ r ha_nn)
    (fun r ↦ hMGF.row_cond_mgf j₁ j₂ r _ ha_pos)

/-- Prefix maximal tail inequality for excluded noise-row differences, proved directly from
`HasGreedyNoiseCondMGF` via `isEProcess_bettingWealthProcess` and Ville's inequality. -/
theorem row_noise_prefix_tail_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {p q p_target q_target T n : ℕ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (ε s₁ s₂ : ℝ) (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hε : 0 < ε) (hR_meas : ∀ i j, Measurable (R i j))
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (j₁ j₂ : Fin q) (c : ℝ) :
    P.real {ω | ∃ k ≤ p - I_X.card,
      c ≤ ∑ r ∈ Finset.range k,
        rowNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_X j₁ j₂ r ω} ≤
      Real.exp (-((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) * c + (p : ℝ) * Real.log 5) :=
  (row_noise_prefix_tail_le_sub P R ρ ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col hε hR_meas hSub hMGF
    j₁ j₂ c).trans (Real.exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le p _))
        (Real.log_nonneg (by norm_num)))))

/-- Tight prefix maximal tail inequality for excluded noise-column differences with exponent
`(q - I_Y.card) * log 5`, proved directly from `HasGreedyNoiseCondMGF` via
`isEProcess_bettingWealthProcess` and Ville's inequality. -/
theorem col_noise_prefix_tail_le_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {p q p_target q_target T n : ℕ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (ε s₁ s₂ : ℝ) (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hε : 0 < ε) (hR_meas : ∀ i j, Measurable (R i j))
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (i₁ i₂ : Fin p) (c : ℝ) :
    P.real {ω | ∃ k ≤ q - I_Y.card,
      c ≤ ∑ r ∈ Finset.range k,
        colNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_Y i₁ i₂ r ω} ≤
      Real.exp (-((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) * c +
        ((q - I_Y.card : ℕ) : ℝ) * Real.log 5) := by
  have ha_nn : 0 ≤ (n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)) := by positivity
  have ha_pos : 0 < (n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)) := by
    have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := hSub.three_lt_n; omega)
    have : 0 < s₁ ^ 2 + s₂ ^ 2 := by nlinarith [hSub.s₁_pos, hMGF.s₂_nonneg]
    positivity
  exact prefix_tail_le_of_cond_mgf ℱ_col
    (colNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_Y i₁ i₂)
    hε hSub.three_lt_n hSub.s₁_pos le_rfl
    (hMGF.col_adapted i₁ i₂)
    (fun r ↦ integrable_exp_colNoiseDiff hSub hR_meas hMGF i₁ i₂ r ha_nn)
    (fun r ↦ hMGF.col_cond_mgf i₁ i₂ r _ ha_pos)

/-- Prefix maximal tail inequality for excluded noise-column differences, proved directly from
`HasGreedyNoiseCondMGF` via `isEProcess_bettingWealthProcess` and Ville's inequality. -/
theorem col_noise_prefix_tail_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {p q p_target q_target T n : ℕ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (ε s₁ s₂ : ℝ) (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hε : 0 < ε) (hR_meas : ∀ i j, Measurable (R i j))
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (i₁ i₂ : Fin p) (c : ℝ) :
    P.real {ω | ∃ k ≤ q - I_Y.card,
      c ≤ ∑ r ∈ Finset.range k,
        colNoiseDiff (fun ω i j ↦ truncCorr ε (R i j ω)) traj I_Y i₁ i₂ r ω} ≤
      Real.exp (-((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) * c + (q : ℝ) * Real.log 5) :=
  (col_noise_prefix_tail_le_sub P R ρ ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col hε hR_meas hSub hMGF
    i₁ i₂ c).trans (Real.exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le q _))
        (Real.log_nonneg (by norm_num)))))

/-- Prefix-to-suffix triangle inequality: if every prefix sum up to $N$ is bounded in absolute value
by $B / 2$, then every suffix sum $\sum_{r = r'}^{N - 1} d_r$ for $r' \le N$ is bounded in absolute
value by $B$. -/
theorem suffix_sum_abs_le_of_prefix_sum_abs_le
    {N r' : ℕ} {B : ℝ} (d : ℕ → ℝ) (hr' : r' ≤ N)
    (h_pref : ∀ k ≤ N, |∑ r ∈ Finset.range k, d r| ≤ B / 2) :
    |∑ r ∈ Finset.Ico r' N, d r| ≤ B := by
  rw [Finset.sum_Ico_eq_sub _ hr']
  linarith [add_le_add (h_pref N le_rfl) (h_pref r' hr'),
    abs_sub (∑ r ∈ Finset.range N, d r) (∑ r ∈ Finset.range r', d r)]

private theorem noise_error_bound_exp_log_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (A B : ℝ) :
    (q : ℝ) ^ 2 * Real.exp A + (p : ℝ) ^ 2 * Real.exp B =
      Real.exp (A + 2 * Real.log (q : ℝ)) + Real.exp (B + 2 * Real.log (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Real.exp_add, mul_comm (Real.exp A),
    show 2 * Real.log (q : ℝ) = Real.log ((q : ℝ) ^ 2) by rw [Real.log_pow, Nat.cast_ofNat],
    Real.exp_log (sq_pos_of_pos hq_pos), Real.exp_add, mul_comm (Real.exp B),
    show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow, Nat.cast_ofNat],
    Real.exp_log (sq_pos_of_pos hp_pos)]

/-- Measurability of the uniform active noise row and column difference bound event. -/
theorem measurableSet_noise_diff_good_event {Ω : Type*} [MeasurableSpace Ω]
    {p q p_target q_target T : ℕ} (R : Fin p → Fin q → Ω → ℝ) (ε : ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (B_X B_Y : ℝ) :
    MeasurableSet {ω |
      (∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
        |∑ i ∈ (traj ω).U t \ I_X,
          (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤ B_X) ∧
      (∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
        |∑ j ∈ (traj ω).V t \ I_Y,
          (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤ B_Y)} := by
  have hW_meas : ∀ i j, Measurable (fun ω ↦ truncCorr ε (R i j ω)) :=
    fun i j ↦ measurable_truncCorr ε (hR_meas i j)
  have h1 : MeasurableSet {ω | ∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
      |∑ i ∈ (traj ω).U t \ I_X,
        (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤ B_X} := by
    have heq : {ω | ∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
        |∑ i ∈ (traj ω).U t \ I_X,
          (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤ B_X} =
        ⋂ t : Fin (T + 1), ⋂ j₁ : Fin q, ⋂ j₂ : Fin q,
          ⋃ S : Finset (Fin p), {ω | (traj ω).U t = S} ∩
            {ω | |∑ i ∈ S \ I_X,
              (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤ B_X} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h t j₁ j₂ ↦ ⟨(traj ω).U t, rfl, h t j₁ j₂⟩,
        fun h t j₁ j₂ ↦ by obtain ⟨S, rfl, hS⟩ := h t j₁ j₂; exact hS⟩
    rw [heq]
    refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun j₁ ↦
      MeasurableSet.iInter fun j₂ ↦ MeasurableSet.iUnion fun S ↦ (hU_meas t S).inter ?_
    have hm : Measurable (fun ω ↦ ∑ i ∈ S \ I_X,
        (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))) :=
      Finset.measurable_sum (S \ I_X) fun i _ ↦ (hW_meas i j₁).sub (hW_meas i j₂)
    exact measurableSet_le (_root_.continuous_abs.measurable.comp hm) measurable_const
  have h2 : MeasurableSet {ω | ∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
      |∑ j ∈ (traj ω).V t \ I_Y,
        (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤ B_Y} := by
    have heq : {ω | ∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
        |∑ j ∈ (traj ω).V t \ I_Y,
          (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤ B_Y} =
        ⋂ t : Fin (T + 1), ⋂ i₁ : Fin p, ⋂ i₂ : Fin p,
          ⋃ T' : Finset (Fin q), {ω | (traj ω).V t = T'} ∩
            {ω | |∑ j ∈ T' \ I_Y,
              (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤ B_Y} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h t i₁ i₂ ↦ ⟨(traj ω).V t, rfl, h t i₁ i₂⟩,
        fun h t i₁ i₂ ↦ by obtain ⟨T', rfl, hT'⟩ := h t i₁ i₂; exact hT'⟩
    rw [heq]
    refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun i₁ ↦
      MeasurableSet.iInter fun i₂ ↦ MeasurableSet.iUnion fun T' ↦ (hV_meas t T').inter ?_
    have hm : Measurable (fun ω ↦ ∑ j ∈ T' \ I_Y,
        (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))) :=
      Finset.measurable_sum (T' \ I_Y) fun j _ ↦ (hW_meas i₁ j).sub (hW_meas i₂ j)
    exact measurableSet_le (_root_.continuous_abs.measurable.comp hm) measurable_const
  exact h1.inter h2

private theorem suffix_rowNoiseDiff_eq {Ω : Type*} {p q p_target q_target T : ℕ}
    (W : Ω → Fin p → Fin q → ℝ)
    (traj : ∀ ω, GreedyExclusionTrajectory (W ω) Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (hp : 0 < p) (t : Fin (T + 1)) (j₁ j₂ : Fin q) (ω : Ω) :
    ∑ i ∈ (traj ω).U t \ I_X, (W ω i j₁ - W ω i j₂) =
      ∑ r ∈ Finset.Ico (excludedNoiseRowCount (traj ω) I_X t) (p - I_X.card),
        rowNoiseDiff W traj I_X j₁ j₂ r ω := by
  rw [traj_sdiff_eq_suffix_excludedNoiseRows (traj ω) I_X hp t (fun i ↦ W ω i j₁ - W ω i j₂)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Ico] at hr
  have hlt : r < (excludedNoiseRows (traj ω) I_X).length := by
    rw [excludedNoiseRows_length]; exact hr.2
  rw [List.getElem?_eq_getElem hlt, rowNoiseDiff_def, List.getElem?_eq_getElem hlt]
  simp

private theorem suffix_colNoiseDiff_eq {Ω : Type*} {p q p_target q_target T : ℕ}
    (W : Ω → Fin p → Fin q → ℝ)
    (traj : ∀ ω, GreedyExclusionTrajectory (W ω) Finset.univ Finset.univ p_target q_target T)
    (I_Y : Finset (Fin q)) (hq : 0 < q) (t : Fin (T + 1)) (i₁ i₂ : Fin p) (ω : Ω) :
    ∑ j ∈ (traj ω).V t \ I_Y, (W ω i₁ j - W ω i₂ j) =
      ∑ r ∈ Finset.Ico (excludedNoiseColCount (traj ω) I_Y t) (q - I_Y.card),
        colNoiseDiff W traj I_Y i₁ i₂ r ω := by
  rw [traj_sdiff_col_eq_suffix_excludedNoiseCols (traj ω) I_Y hq t (fun j ↦ W ω i₁ j - W ω i₂ j)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Ico] at hr
  have hlt : r < (excludedNoiseCols (traj ω) I_Y).length := by
    rw [excludedNoiseCols_length]; exact hr.2
  rw [List.getElem?_eq_getElem hlt, colNoiseDiff_def, List.getElem?_eq_getElem hlt]
  simp

private theorem noise_diff_compl_subset {Ω : Type*} {p q p_target q_target T : ℕ}
    (W : Ω → Fin p → Fin q → ℝ)
    (traj : ∀ ω, GreedyExclusionTrajectory (W ω) Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (hp : 0 < p) (hq : 0 < q) {B_X B_Y : ℝ} (hBX : 0 ≤ B_X) (hBY : 0 ≤ B_Y) :
    ({ω |
      (∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
        |∑ i ∈ (traj ω).U t \ I_X, (W ω i j₁ - W ω i j₂)| ≤ B_X) ∧
      (∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
        |∑ j ∈ (traj ω).V t \ I_Y, (W ω i₁ j - W ω i₂ j)| ≤ B_Y)})ᶜ ⊆
      (⋃ jj : Fin q × Fin q,
        {ω | ∃ k ≤ p - I_X.card,
          B_X / 2 < ∑ r ∈ Finset.range k, rowNoiseDiff W traj I_X jj.1 jj.2 r ω}) ∪
      (⋃ ii : Fin p × Fin p,
        {ω | ∃ k ≤ q - I_Y.card,
          B_Y / 2 < ∑ r ∈ Finset.range k, colNoiseDiff W traj I_Y ii.1 ii.2 r ω}) := by
  intro ω hωGc
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_ofPred_eq, not_and,
    not_lt] at hnot
  refine hωGc ⟨fun t j₁ j₂ ↦ ?_, fun t i₁ i₂ ↦ ?_⟩
  · rw [suffix_rowNoiseDiff_eq W traj I_X hp t j₁ j₂ ω]
    by_cases hle : excludedNoiseRowCount (traj ω) I_X t ≤ p - I_X.card
    · refine suffix_sum_abs_le_of_prefix_sum_abs_le
        (fun r ↦ rowNoiseDiff W traj I_X j₁ j₂ r ω) hle fun k hk ↦ ?_
      refine abs_le.mpr ⟨?_, hnot.1 (j₁, j₂) k hk⟩
      have hswap : ∑ r ∈ Finset.range k, rowNoiseDiff W traj I_X j₂ j₁ r ω =
          -(∑ r ∈ Finset.range k, rowNoiseDiff W traj I_X j₁ j₂ r ω) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [rowNoiseDiff]; cases (excludedNoiseRows (traj ω) I_X)[r]? <;> ring
      linarith [hnot.1 (j₂, j₁) k hk]
    · rw [Finset.Ico_eq_empty (by omega)]; simpa using hBX
  · rw [suffix_colNoiseDiff_eq W traj I_Y hq t i₁ i₂ ω]
    by_cases hle : excludedNoiseColCount (traj ω) I_Y t ≤ q - I_Y.card
    · refine suffix_sum_abs_le_of_prefix_sum_abs_le
        (fun r ↦ colNoiseDiff W traj I_Y i₁ i₂ r ω) hle fun k hk ↦ ?_
      refine abs_le.mpr ⟨?_, hnot.2 (i₁, i₂) k hk⟩
      have hswap : ∑ r ∈ Finset.range k, colNoiseDiff W traj I_Y i₂ i₁ r ω =
          -(∑ r ∈ Finset.range k, colNoiseDiff W traj I_Y i₁ i₂ r ω) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [colNoiseDiff]; cases (excludedNoiseCols (traj ω) I_Y)[r]? <;> ring
      linarith [hnot.2 (i₂, i₁) k hk]
    · rw [Finset.Ico_eq_empty (by omega)]; simpa using hBY

private theorem lemma_four_noise_difference_concentration_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ p_target q_target T n : ℕ} {ρ₀ ε η s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp : 0 < p) (hq : 0 < q) (hρ₀ : 0 < ρ₀) (hη : 2 ≤ η) (hε : 0 < ε)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col) :
    1 - (Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
          ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
          ((p - I_X.card : ℕ) : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) +
        Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
          ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
          ((q - I_Y.card : ℕ) : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ))) ≤
      P.real {ω |
        (∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
          |∑ i ∈ (traj ω).U t \ I_X,
            (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤
            (p₀ : ℝ) * ((η - 2) / η * ρ₀)) ∧
        (∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
          |∑ j ∈ (traj ω).V t \ I_Y,
            (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤
            (q₀ : ℝ) * ((η - 2) / η * ρ₀))} := by
  let W : Ω → Fin p → Fin q → ℝ := fun ω i j ↦ truncCorr ε (R i j ω)
  let B_X : ℝ := (p₀ : ℝ) * ((η - 2) / η * ρ₀)
  let B_Y : ℝ := (q₀ : ℝ) * ((η - 2) / η * ρ₀)
  have hBX : 0 ≤ B_X := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (div_nonneg (by linarith) (by linarith)) hρ₀.le)
  have hBY : 0 ≤ B_Y := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (div_nonneg (by linarith) (by linarith)) hρ₀.le)
  let G : Set Ω := {ω |
    (∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
      |∑ i ∈ (traj ω).U t \ I_X, (W ω i j₁ - W ω i j₂)| ≤ B_X) ∧
    (∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
      |∑ j ∈ (traj ω).V t \ I_Y, (W ω i₁ j - W ω i₂ j)| ≤ B_Y)}
  have hG_meas : MeasurableSet G :=
    measurableSet_noise_diff_good_event R ε I_X I_Y traj hR_meas hU_meas hV_meas B_X B_Y
  let E_row : Fin q × Fin q → Set Ω := fun jj ↦
    {ω | ∃ k ≤ p - I_X.card, B_X / 2 < ∑ r ∈ Finset.range k, rowNoiseDiff W traj I_X jj.1 jj.2 r ω}
  let E_col : Fin p × Fin p → Set Ω := fun ii ↦
    {ω | ∃ k ≤ q - I_Y.card, B_Y / 2 < ∑ r ∈ Finset.range k, colNoiseDiff W traj I_Y ii.1 ii.2 r ω}
  have hGc_sub : Gᶜ ⊆ (⋃ jj : Fin q × Fin q, E_row jj) ∪ (⋃ ii : Fin p × Fin p, E_col ii) :=
    noise_diff_compl_subset W traj I_X I_Y hp hq hBX hBY
  let A_X : ℝ := -((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) * (B_X / 2) +
    ((p - I_X.card : ℕ) : ℝ) * Real.log 5
  let A_Y : ℝ := -((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) * (B_Y / 2) +
    ((q - I_Y.card : ℕ) : ℝ) * Real.log 5
  have hRow_le : ∀ jj : Fin q × Fin q, P.real (E_row jj) ≤ Real.exp A_X := fun jj ↦
    (measureReal_mono (fun ω hω ↦ by obtain ⟨k, hk, hgt⟩ := hω; exact ⟨k, hk, hgt.le⟩)
      (measure_ne_top P _)).trans
      (row_noise_prefix_tail_le_sub P R ρ ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col hε hR_meas hSub hMGF
        jj.1 jj.2 (B_X / 2))
  have hCol_le : ∀ ii : Fin p × Fin p, P.real (E_col ii) ≤ Real.exp A_Y := fun ii ↦
    (measureReal_mono (fun ω hω ↦ by obtain ⟨k, hk, hgt⟩ := hω; exact ⟨k, hk, hgt.le⟩)
      (measure_ne_top P _)).trans
      (col_noise_prefix_tail_le_sub P R ρ ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col hε hR_meas hSub hMGF
        ii.1 ii.2 (B_Y / 2))
  have hGc_le : P.real Gᶜ ≤ (q : ℝ) ^ 2 * Real.exp A_X + (p : ℝ) ^ 2 * Real.exp A_Y := by
    refine (measureReal_mono hGc_sub (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
    · refine (measureReal_iUnion_fintype_le E_row).trans
        ((Finset.sum_le_sum fun jj _ ↦ hRow_le jj).trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]; ring
    · refine (measureReal_iUnion_fintype_le E_col).trans
        ((Finset.sum_le_sum fun ii _ ↦ hCol_le ii).trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]; ring
  rw [noise_error_bound_exp_log_eq hp hq] at hGc_le
  have hAX_eq : A_X + 2 * Real.log (q : ℝ) = -(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
      ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
      ((p - I_X.card : ℕ) : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ) := by
    dsimp [A_X, B_X]; ring
  have hAY_eq : A_Y + 2 * Real.log (p : ℝ) = -(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
      ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
      ((q - I_Y.card : ℕ) : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ) := by
    dsimp [A_Y, B_Y]; ring
  rw [hAX_eq, hAY_eq] at hGc_le
  rw [measureReal_compl hG_meas, probReal_univ] at hGc_le
  linarith

/-- Uniform concentration of active noise row and column difference sums, proved
directly from `HasGreedyNoiseCondMGF` and `HasSubgaussianCorrelationConcentration`. -/
theorem lemma_four_noise_difference_concentration
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ p_target q_target T n : ℕ} {ρ₀ ε η s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp : 0 < p) (hq : 0 < q) (hρ₀ : 0 < ρ₀) (hη : 2 ≤ η) (hε : 0 < ε)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col) :
    1 - (Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
          ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
          (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) +
        Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
          ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
          (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ))) ≤
      P.real {ω |
        (∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
          |∑ i ∈ (traj ω).U t \ I_X,
            (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤
            (p₀ : ℝ) * ((η - 2) / η * ρ₀)) ∧
        (∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
          |∑ j ∈ (traj ω).V t \ I_Y,
            (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤
            (q₀ : ℝ) * ((η - 2) / η * ρ₀))} := by
  have hsub := lemma_four_noise_difference_concentration_sub (p₀ := p₀) (q₀ := q₀) (ρ₀ := ρ₀)
    (η := η) P R ρ I_X I_Y traj ℱ_row ℱ_col hp hq hρ₀ hη hε hR_meas hU_meas hV_meas hSub hMGF
  have h1 : Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        ((p - I_X.card : ℕ) : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) ≤
      Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) := by
    gcongr; exact Nat.sub_le p _
  have h2 : Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        ((q - I_Y.card : ℕ) : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ)) ≤
      Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ)) := by
    gcongr; exact Nat.sub_le q _
  linarith

/-- Strict uniform concentration of active noise row and column difference sums when $I_X$ is
nonempty, using `p - I_X.card < p` in `row_noise_prefix_tail_le_sub`. -/
theorem lemma_four_noise_difference_concentration_lt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ p_target q_target T n : ℕ} {ρ₀ ε η s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp : 0 < p) (hq : 0 < q) (hρ₀ : 0 < ρ₀) (hη : 2 ≤ η) (hε : 0 < ε)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (hIX : I_X.Nonempty) :
    1 - (Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
          ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
          (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) +
        Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
          ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
          (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ))) <
      P.real {ω |
        (∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
          |∑ i ∈ (traj ω).U t \ I_X,
            (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤
            (p₀ : ℝ) * ((η - 2) / η * ρ₀)) ∧
        (∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
          |∑ j ∈ (traj ω).V t \ I_Y,
            (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤
            (q₀ : ℝ) * ((η - 2) / η * ρ₀))} := by
  have hsub := lemma_four_noise_difference_concentration_sub (p₀ := p₀) (q₀ := q₀) (ρ₀ := ρ₀)
    (η := η) P R ρ I_X I_Y traj ℱ_row ℱ_col hp hq hρ₀ hη hε hR_meas hU_meas hV_meas hSub hMGF
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hsub_lt : ((p - I_X.card : ℕ) : ℝ) < (p : ℝ) :=
    Nat.cast_lt.mpr (Nat.sub_lt hp hIX.card_pos)
  have h1 : Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        ((p - I_X.card : ℕ) : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) <
      Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) := by
    refine Real.exp_lt_exp.mpr ?_
    nlinarith
  have h2 : Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        ((q - I_Y.card : ℕ) : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ)) ≤
      Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ)) := by
    gcongr; exact Nat.sub_le q _
  linarith

end
end Papers.arxiv_2606_03018
