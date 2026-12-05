module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang, "Stability of Differential Stochastic
Variational Inequalities with History-Dependent Responses and Transfer Learning",
arXiv:2608.06923v1 (2026-08-07), https://arxiv.org/abs/2608.06923v1.
Original paper copyright (c) 2026 Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_06923.Defs
public import Papers.arxiv_2608_06923.NumericalModel
public import Papers.arxiv_2608_06923.SAA
public import Papers.arxiv_2608_06923.TransferStability
public import Papers.arxiv_2608_06923.WellPosedness

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Section 5: Probability Realization and Joint Non-Vacuity Witnesses

Formalizes the non-atomic continuous probability space `([0, 1], P_num)`, countable i.i.d. sampling
space `(ℕ → [0, 1], μS_num)`, smooth bounded exogenous processes `ξ_num` and `ξ_num_beta`, and the
five joint non-vacuity witnesses proving that every theorem in Sections 2–4 is simultaneously
inhabited on the Section 5 (`sec:numerical_analysis`) three-dimensional moving-box system of
Chen, Guo, Guo, and Wang (`arXiv:2608.06923`):

- Probability space and sampling: `Ω_num`, `P_num` (`P_num_def`), `ℱ_num` (`ℱ_num_def`),
  `isProbabilityMeasure_P_num`, `nullSingletonClass_P_num`, `ΩS_num`, `μS_num`
  (`isProbabilityMeasure_μS_num`), `Z_num` (`Z_num_def`, `measurable_Z_num`, `map_Z_num`,
  `pairwise_indep_Z_num`).
- Smooth exogenous processes and Assumption 1(A3): `ξ_num` (`ξ_num_def`), `ξ_num_beta`
  (`ξ_num_beta_def`), `continuous_ξ_num_sample`, `continuous_ξ_num_beta_sample`,
  `isProgressive_ξ_num`, `isProgressive_ξ_num_beta`, `ξ_num_mem_box`, `ξ_num_beta_mem_box`,
  `ξ_num_ne_ξ_num_beta`, `ξ_num_nonconstant_omega`, `ξ_num_beta_nonconstant_omega`,
  `hasAssumptionA3_ξ_num`, `hasAssumptionA3_ξ_num_box`, `hasAssumptionA3_ξ_num_beta_box`,
  `measurableSet_graph_ξ_num`, `measurableSet_graph_ξ_num_beta`.
- Initial states and five joint non-vacuity witnesses: `x0_α` (`x0_α_def`), `x0_β` (`x0_β_def`),
  `x0_α_mem_X_num`, `x0_β_mem_X_num`, `x0_α_ne_x0_β`, `witness_well_posedness`,
  `witness_lem_SAA_drift`, `witness_thm_SAA`, `witness_lem_second_stage_holder`,
  `wassersteinEDist_ξ_num_ne_top`, and `witness_thm_transfer_stability`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2608_06923

/-! ### Non-Atomic Probability Space, I.I.D. Sampling, and Exogenous Processes -/

/-- Continuous sample space $\Omega = [0, 1] \subset \mathbb{R}$. -/
abbrev Ω_num : Type := Set.Icc (0 : ℝ) 1
/-- Normalized Lebesgue probability measure on $\Omega_{\mathrm{num}} = [0, 1]$. -/
noncomputable def P_num : Measure Ω_num := volume.comap Subtype.val
/-- Definitional unfolding of `P_num`. -/
lemma P_num_def : P_num = volume.comap Subtype.val := by rfl
/-- Trivial filtration $\mathcal{F}_t = \mathcal{B}([0, 1])$ on `Ω_num`. -/
def ℱ_num : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω_num) := ⊤
/-- Definitional unfolding of `ℱ_num`. -/
lemma ℱ_num_def : ℱ_num = (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω_num)) := by rfl
/-- `P_num` is a probability measure on `[0, 1]`. -/
theorem isProbabilityMeasure_P_num : IsProbabilityMeasure P_num := ⟨by
  rw [P_num_def, comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe,
    Real.volume_Icc]; norm_num⟩
local instance instIsProbabilityMeasurePNum : IsProbabilityMeasure P_num :=
  isProbabilityMeasure_P_num
/-- `P_num` is non-atomic (`NullSingletonClass`). -/
theorem nullSingletonClass_P_num : NullSingletonClass P_num := ⟨fun ω ↦ by
  rw [P_num_def, comap_subtype_coe_apply measurableSet_Icc, Set.image_singleton,
    Real.volume_singleton]⟩
local instance instNullSingletonClassPNum : NullSingletonClass P_num := nullSingletonClass_P_num

/-- Countable i.i.d. sampling space $\Omega_S = \mathbb{N} \to \Omega_{\mathrm{num}}$. -/
abbrev ΩS_num : Type := ℕ → Ω_num
/-- Countable product probability measure $\mu_S = \bigotimes_{i=0}^\infty P_{\mathrm{num}}$. -/
noncomputable def μS_num : Measure ΩS_num := Measure.infinitePi (fun _ ↦ P_num)
private lemma μS_num_def : μS_num = Measure.infinitePi (fun _ ↦ P_num) := by rfl
/-- `μS_num` is a probability measure. -/
theorem isProbabilityMeasure_μS_num : IsProbabilityMeasure μS_num := by
  rw [μS_num_def]; infer_instance
local instance instIsProbabilityMeasureMuSNum : IsProbabilityMeasure μS_num :=
  isProbabilityMeasure_μS_num

/-- Coordinate sampling random variable $Z_i(\omega_s) = \omega_s(i)$. -/
def Z_num (i : ℕ) (ωs : ΩS_num) : Ω_num := ωs i
/-- Definitional unfolding of `Z_num`. -/
lemma Z_num_def (i : ℕ) (ωs : ΩS_num) : Z_num i ωs = ωs i := by rfl
@[simp, grind =] lemma Z_num_apply (i : ℕ) (ωs : ΩS_num) : Z_num i ωs = ωs i := by rfl
/-- Each coordinate sample `Z_num i` is measurable. -/
theorem measurable_Z_num (i : ℕ) : Measurable (Z_num i) := by
  simpa only [funext (Z_num_def i)] using measurable_pi_apply i
/-- Each coordinate sample `Z_num i` has distribution `P_num`. -/
theorem map_Z_num (i : ℕ) : μS_num.map (Z_num i) = P_num := by
  rw [μS_num_def]; simpa only [funext (Z_num_def i)] using
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ P_num) i
/-- The coordinate samples `(Z_num i)` are pairwise independent under `μS_num`. -/
theorem pairwise_indep_Z_num : Pairwise fun i j ↦ Z_num i ⟂ᵢ[μS_num] Z_num j := by
  have hind : ProbabilityTheory.iIndepFun Z_num μS_num := by
    rw [μS_num_def, show Z_num = fun i ωs ↦ ωs i from funext₂ Z_num_def]
    exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_num)
      (X := fun _ (ω : Ω_num) ↦ ω) (fun _ ↦ measurable_id)
  exact fun _ _ hij ↦ hind.indepFun hij

/-- Primary Section 5 smooth exogenous process $\bm{\xi}_t(\omega)$ on `Ω_num`. -/
noncomputable def ξ_num (t : ℝ≥0) (ω : Ω_num) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2.45 * Real.sin (0.70 * t + 2 * Real.pi * ω.1),
    2.35 * Real.cos (0.65 * t + 4 * Real.pi * ω.1)]
/-- Definitional unfolding of `ξ_num`. -/
lemma ξ_num_def (t : ℝ≥0) (ω : Ω_num) : ξ_num t ω = WithLp.toLp 2
    ![2.45 * Real.sin (0.70 * t + 2 * Real.pi * ω.1),
      2.35 * Real.cos (0.65 * t + 4 * Real.pi * ω.1)] := by rfl
@[simp, grind =] lemma ξ_num_apply_zero (t : ℝ≥0) (ω : Ω_num) :
    ξ_num t ω 0 = 2.45 * Real.sin (0.70 * t + 2 * Real.pi * ω.1) := by rfl
@[simp, grind =] lemma ξ_num_apply_one (t : ℝ≥0) (ω : Ω_num) :
    ξ_num t ω 1 = 2.35 * Real.cos (0.65 * t + 4 * Real.pi * ω.1) := by rfl

/-- Perturbed transfer-learning exogenous process $\bm{\xi}^\beta_t(\omega)$ with
deterministic perturbation amplitude $\Delta = 0.05$. -/
noncomputable def ξ_num_beta (t : ℝ≥0) (ω : Ω_num) : EuclideanSpace ℝ (Fin 2) :=
  ξ_num t ω + (0.05 : ℝ) • WithLp.toLp 2 ![Real.sin (0.40 * t), Real.cos (0.40 * t)]
/-- Definitional unfolding of `ξ_num_beta`. -/
lemma ξ_num_beta_def (t : ℝ≥0) (ω : Ω_num) : ξ_num_beta t ω =
    ξ_num t ω + (0.05 : ℝ) • WithLp.toLp 2 ![Real.sin (0.40 * t), Real.cos (0.40 * t)] := by rfl
@[simp, grind =] lemma ξ_num_beta_apply_zero (t : ℝ≥0) (ω : Ω_num) :
    ξ_num_beta t ω 0 = ξ_num t ω 0 + 0.05 * Real.sin (0.40 * t) := by rfl
@[simp, grind =] lemma ξ_num_beta_apply_one (t : ℝ≥0) (ω : Ω_num) :
    ξ_num_beta t ω 1 = ξ_num t ω 1 + 0.05 * Real.cos (0.40 * t) := by rfl

private lemma continuous_ξ_num_prod : Continuous (fun p : ℝ≥0 × Ω_num ↦ ξ_num p.1 p.2) := by
  rw [show (fun p : ℝ≥0 × Ω_num ↦ ξ_num p.1 p.2) = fun p ↦ WithLp.toLp 2
      ![ξ_num p.1 p.2 0, ξ_num p.1 p.2 1] from by ext p i; fin_cases i <;> rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have ht : Continuous (fun p : ℝ≥0 × Ω_num ↦ (p.1 : ℝ)) :=
    NNReal.continuous_coe.comp continuous_fst
  have hω : Continuous (fun p : ℝ≥0 × Ω_num ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  fin_cases i
  · simp only [ξ_num_apply_zero]; exact continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul ht).add (continuous_const.mul hω)))
  · simp only [ξ_num_apply_one]; exact continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul ht).add (continuous_const.mul hω)))

private lemma continuous_ξ_num_beta_prod :
    Continuous (fun p : ℝ≥0 × Ω_num ↦ ξ_num_beta p.1 p.2) := by
  rw [show (fun p : ℝ≥0 × Ω_num ↦ ξ_num_beta p.1 p.2) = fun p ↦ WithLp.toLp 2
      ![ξ_num_beta p.1 p.2 0, ξ_num_beta p.1 p.2 1] from by ext p i; fin_cases i <;> rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have ht : Continuous (fun p : ℝ≥0 × Ω_num ↦ (p.1 : ℝ)) :=
    NNReal.continuous_coe.comp continuous_fst
  have hξ (j : Fin 2) : Continuous (fun p : ℝ≥0 × Ω_num ↦ ξ_num p.1 p.2 j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_ξ_num_prod
  fin_cases i
  · simp only [ξ_num_beta_apply_zero]
    exact (hξ 0).add (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul ht)))
  · simp only [ξ_num_beta_apply_one]
    exact (hξ 1).add (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul ht)))

/-- Sample paths of `ξ_num` are continuous on `[0, 12]`. -/
theorem continuous_ξ_num_sample (ω : Ω_num) :
    Continuous (fun t : Set.Icc (0 : ℝ) 12 ↦ ξ_num t.1.toNNReal ω) := by
  have heq : (fun t : Set.Icc (0 : ℝ) 12 ↦ ξ_num t.1.toNNReal ω) = fun t ↦ WithLp.toLp 2
      ![2.45 * Real.sin (0.70 * t.1 + 2 * Real.pi * ω.1),
        2.35 * Real.cos (0.65 * t.1 + 4 * Real.pi * ω.1)] := by
    ext t i; fin_cases i <;>
      simp [ξ_num_apply_zero, ξ_num_apply_one, Real.coe_toNNReal t.1 (Set.mem_Icc.mp t.2).1]
  rw [heq]; refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_subtype_val).add continuous_const))
  · exact continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_subtype_val).add continuous_const))

/-- Sample paths of `ξ_num_beta` are continuous on `[0, 12]`. -/
theorem continuous_ξ_num_beta_sample (ω : Ω_num) :
    Continuous (fun t : Set.Icc (0 : ℝ) 12 ↦ ξ_num_beta t.1.toNNReal ω) := by
  have heq : (fun t : Set.Icc (0 : ℝ) 12 ↦ ξ_num_beta t.1.toNNReal ω) = fun t ↦ WithLp.toLp 2
      ![ξ_num_beta t.1.toNNReal ω 0, ξ_num_beta t.1.toNNReal ω 1] := by
    ext t i; fin_cases i <;> rfl
  rw [heq]; refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hξ (j : Fin 2) : Continuous (fun t : Set.Icc (0 : ℝ) 12 ↦ ξ_num t.1.toNNReal ω j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_ξ_num_sample ω)
  fin_cases i
  · simp only [ξ_num_beta_apply_zero]
    exact (hξ 0).add (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_subtype_val.comp (continuous_real_toNNReal.comp continuous_subtype_val)))))
  · simp only [ξ_num_beta_apply_one]
    exact (hξ 1).add (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
      (continuous_subtype_val.comp (continuous_real_toNNReal.comp continuous_subtype_val)))))

/-- `ξ_num` is progressively measurable with respect to `ℱ_num`. -/
theorem isProgressive_ξ_num : IsProgressive ℱ_num ξ_num := fun t ↦ by
  rw [ℱ_num_def]; exact (continuous_ξ_num_prod.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable

/-- `ξ_num_beta` is progressively measurable with respect to `ℱ_num`. -/
theorem isProgressive_ξ_num_beta : IsProgressive ℱ_num ξ_num_beta := fun t ↦ by
  rw [ℱ_num_def]; exact (continuous_ξ_num_beta_prod.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable

/-- Every realization of `ξ_num` lies inside `Ξ_box_num = [-3, 3]^2`. -/
theorem ξ_num_mem_box (t : ℝ≥0) (ω : Ω_num) : ξ_num t ω ∈ Ξ_box_num :=
  mem_Ξ_box_num_iff.mpr fun i ↦ by
  fin_cases i
  · have := abs_le.mp (Real.abs_sin_le_one (0.70 * t + 2 * Real.pi * ω.1))
    change 2.45 * Real.sin (0.70 * t + 2 * Real.pi * ω.1) ∈ Set.Icc (-3) 3
    exact ⟨by linarith, by linarith⟩
  · have := abs_le.mp (Real.abs_cos_le_one (0.65 * t + 4 * Real.pi * ω.1))
    change 2.35 * Real.cos (0.65 * t + 4 * Real.pi * ω.1) ∈ Set.Icc (-3) 3
    exact ⟨by linarith, by linarith⟩

/-- Every realization of `ξ_num_beta` lies inside `Ξ_box_num = [-3, 3]^2`. -/
theorem ξ_num_beta_mem_box (t : ℝ≥0) (ω : Ω_num) : ξ_num_beta t ω ∈ Ξ_box_num :=
  mem_Ξ_box_num_iff.mpr fun i ↦ by
  fin_cases i
  · have := abs_le.mp (Real.abs_sin_le_one (0.70 * t + 2 * Real.pi * ω.1))
    have := abs_le.mp (Real.abs_sin_le_one (0.40 * t))
    change 2.45 * Real.sin (0.70 * t + 2 * Real.pi * ω.1) + 0.05 * Real.sin (0.40 * t) ∈
      Set.Icc (-3) 3; exact ⟨by linarith, by linarith⟩
  · have := abs_le.mp (Real.abs_cos_le_one (0.65 * t + 4 * Real.pi * ω.1))
    have := abs_le.mp (Real.abs_cos_le_one (0.40 * t))
    change 2.35 * Real.cos (0.65 * t + 4 * Real.pi * ω.1) + 0.05 * Real.cos (0.40 * t) ∈
      Set.Icc (-3) 3; exact ⟨by linarith, by linarith⟩

/-- The two processes `ξ_num` and `ξ_num_beta` are distinct. -/
theorem ξ_num_ne_ξ_num_beta : ξ_num ≠ ξ_num_beta := fun h ↦ by
  have hv := congrArg (fun f : ℝ≥0 → Ω_num → EuclideanSpace ℝ (Fin 2) ↦
    (f 0 ⟨0, le_rfl, zero_le_one⟩) 1) h
  simp only [ξ_num_beta_apply_one, NNReal.coe_zero, mul_zero, Real.cos_zero] at hv; norm_num at hv

/-- `ξ_num` is genuinely `ω`-dependent, taking distinct values at `ω = 0` and `ω = 1/4`. -/
theorem ξ_num_nonconstant_omega :
    ξ_num 0 ⟨0, le_rfl, zero_le_one⟩ ≠ ξ_num 0 ⟨1 / 4, by norm_num, by norm_num⟩ := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp only [ξ_num_apply_zero, NNReal.coe_zero, mul_zero, zero_add, Real.sin_zero] at h0
  rw [show 2 * Real.pi * ((1 : ℝ) / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h0
  norm_num at h0

/-- `ξ_num_beta` is genuinely `ω`-dependent, taking distinct values at `ω = 0` and `ω = 1/4`. -/
theorem ξ_num_beta_nonconstant_omega :
    ξ_num_beta 0 ⟨0, le_rfl, zero_le_one⟩ ≠
      ξ_num_beta 0 ⟨1 / 4, by norm_num, by norm_num⟩ := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp only [ξ_num_beta_apply_zero, ξ_num_apply_zero, NNReal.coe_zero, mul_zero,
    zero_add, Real.sin_zero] at h0
  rw [show 2 * Real.pi * ((1 : ℝ) / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h0
  norm_num at h0

/-- `HasAssumptionA3` for `Φ_num` and `ξ_num` globally on `Set.univ`. -/
theorem hasAssumptionA3_ξ_num :
    HasAssumptionA3 P_num 12 Set.univ Φ_num (fun _ ↦ 3) (fun _ _ ↦ 3) ξ_num := by
  refine hasAssumptionA3_iff.mpr ⟨continuous_Φ_num.continuousOn,
    integrableOn_const (hs := measure_Icc_lt_top.ne), fun _ _ ↦ by norm_num,
    fun t _ ξ₁ _ ξ₂ _ x₁ x₂ y₁ y₂ ↦ norm_Φ_num_sub_le t ξ₁ ξ₂ x₁ x₂ y₁ y₂,
    fun t _ v _ ↦ ⟨by norm_num, norm_Φ_num_zero_le t v⟩,
    Eventually.of_forall fun _ ↦ integrable_const (3 : ℝ), ?_⟩
  simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul]
  exact integrableOn_const (hs := measure_Icc_lt_top.ne)

/-- `HasAssumptionA3` for `Φ_num` and `ξ_num` on `Ξ_box_num`. -/
theorem hasAssumptionA3_ξ_num_box :
    HasAssumptionA3 P_num 12 Ξ_box_num Φ_num (fun _ ↦ 3) (fun _ _ ↦ 3) ξ_num := by
  obtain ⟨hc, hli, hln, hlip, hb, hbi, hbe⟩ := hasAssumptionA3_iff.mp hasAssumptionA3_ξ_num
  exact hasAssumptionA3_iff.mpr ⟨hc.mono (Set.prod_mono le_rfl (Set.prod_mono
    (Set.subset_univ _) le_rfl)), hli, hln,
    fun t ht ξ₁ _ ξ₂ _ x₁ x₂ y₁ y₂ ↦ hlip t ht ξ₁ trivial ξ₂ trivial x₁ x₂ y₁ y₂,
    fun t ht v _ ↦ hb t ht v trivial, hbi, hbe⟩

/-- `HasAssumptionA3` for `Φ_num` and `ξ_num_beta` on `Ξ_box_num`. -/
theorem hasAssumptionA3_ξ_num_beta_box :
    HasAssumptionA3 P_num 12 Ξ_box_num Φ_num (fun _ ↦ 3) (fun _ _ ↦ 3) ξ_num_beta := by
  obtain ⟨hc, hli, hln, hlip, hb, _, _⟩ := hasAssumptionA3_iff.mp hasAssumptionA3_ξ_num_box
  refine hasAssumptionA3_iff.mpr ⟨hc, hli, hln, hlip, hb,
    Eventually.of_forall fun _ ↦ integrable_const (3 : ℝ), ?_⟩
  simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul]
  exact integrableOn_const (hs := measure_Icc_lt_top.ne)

private lemma measurableSet_graph_of_continuous {ξ : ℝ≥0 → Ω_num → EuclideanSpace ℝ (Fin 2)}
    (hξc : Continuous (fun p : ℝ≥0 × Ω_num ↦ ξ p.1 p.2)) :
    MeasurableSet {p : (Set.Icc (0 : ℝ) 12 × Ω_num) × EuclideanSpace ℝ (Fin 3) |
      p.2 ∈ Y_num p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)} := by
  let S := (Set.Icc (0 : ℝ) 12 × Ω_num) × EuclideanSpace ℝ (Fin 3)
  have hξ_map : Continuous (fun p : S ↦ ξ p.1.1.1.toNNReal p.1.2) := hξc.comp
    ((continuous_real_toNNReal.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst))).prodMk (continuous_snd.comp continuous_fst))
  have hc_map : Continuous (fun p : S ↦ center_num p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)) :=
    continuous_center_num_prod.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk hξ_map)
  rw [show {p : S | p.2 ∈ Y_num p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)} = ⋂ i : Fin 3,
      ({p : S | center_num p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2) i - radius_num i ≤ p.2 i} ∩
        {p : S | p.2 i ≤ center_num p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2) i + radius_num i}) from by
    ext p; simp only [Set.mem_ofPred_eq, mem_Y_num_iff, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_Icc]]
  refine (isClosed_iInter fun i ↦ (isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).measurableSet
  · exact ((PiLp.continuous_apply 2 _ i).comp hc_map).sub continuous_const
  · exact (PiLp.continuous_apply 2 _ i).comp continuous_snd
  · exact (PiLp.continuous_apply 2 _ i).comp continuous_snd
  · exact ((PiLp.continuous_apply 2 _ i).comp hc_map).add continuous_const

/-- Measurable graph of `(t, ω) ↦ Y_num t (ξ_num t ω)`. -/
theorem measurableSet_graph_ξ_num :
    MeasurableSet {p : (Set.Icc (0 : ℝ) 12 × Ω_num) × EuclideanSpace ℝ (Fin 3) |
      p.2 ∈ Y_num p.1.1.1 (ξ_num p.1.1.1.toNNReal p.1.2)} :=
  measurableSet_graph_of_continuous continuous_ξ_num_prod

/-- Measurable graph of `(t, ω) ↦ Y_num t (ξ_num_beta t ω)`. -/
theorem measurableSet_graph_ξ_num_beta :
    MeasurableSet {p : (Set.Icc (0 : ℝ) 12 × Ω_num) × EuclideanSpace ℝ (Fin 3) |
      p.2 ∈ Y_num p.1.1.1 (ξ_num_beta p.1.1.1.toNNReal p.1.2)} :=
  measurableSet_graph_of_continuous continuous_ξ_num_beta_prod

private lemma integrableOn_betaModulus_num :
    IntegrableOn (betaModulus (fun _ ↦ 3) (fun _ ↦ 6) (fun _ ↦ 3) 2) (Set.Icc 0 12) := by
  rw [show betaModulus (fun _ ↦ 3) (fun _ ↦ 6) (fun _ ↦ 3) 2 =
      fun t : ℝ ↦ 3 * ((6 + (t - 0) * 3) / 2) from funext fun t ↦ by
    rw [betaModulus_def, kappaY_def, intervalIntegral.integral_const, smul_eq_mul]]
  exact (((continuous_const.add ((continuous_id.sub continuous_const).mul
    continuous_const)).div_const 2).const_mul 3).integrableOn_Icc

/-! ### Initial States and Joint Non-Vacuity Witnesses -/

section JointWitnesses

/-- Source initial state $\mathbf{x}_0^\alpha = (0, 0, 0)^\top \in \mathcal{X}$. -/
noncomputable def x0_α : EuclideanSpace ℝ (Fin 3) := 0
/-- Definitional unfolding of `x0_α`. -/
lemma x0_α_def : x0_α = (0 : EuclideanSpace ℝ (Fin 3)) := by rfl
/-- Target initial state $\mathbf{x}_0^\beta = (0.5, -0.3, 0.2)^\top \in \mathcal{X}$. -/
noncomputable def x0_β : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.5, -0.3, 0.2]
/-- Definitional unfolding of `x0_β`. -/
lemma x0_β_def : x0_β = WithLp.toLp 2 ![0.5, -0.3, 0.2] := by rfl
lemma x0_α_mem_X_num : x0_α ∈ X_num := mem_X_num_iff.mpr fun _ ↦ by
  rw [x0_α_def]; simp only [PiLp.zero_apply, Set.mem_Icc]; exact ⟨by norm_num, by norm_num⟩
lemma x0_β_mem_X_num : x0_β ∈ X_num := mem_X_num_iff.mpr fun i ↦ by
  rw [x0_β_def]; fin_cases i <;> simp only [Set.mem_Icc] <;> norm_num
lemma x0_α_ne_x0_β : x0_α ≠ x0_β := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  rw [x0_α_def, x0_β_def] at h0; change (0 : ℝ) = 0.5 at h0; norm_num at h0

/-- **Joint witness 1 (`thm:first_stage_existence`)**: Section 5 closed-loop system admits a unique
solution on `[0, 12]` over the non-atomic continuous probability space `(Ω_num, P_num)`. -/
theorem witness_well_posedness :
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
        IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
          ξ_num x0_α x (fun t γ ↦ secondStageSol R_num F_num Y_num t γ (x t))) ∧
      ∀ ⦃x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 3)⦄
        ⦃y₁ y₂ : ℝ → (ℝ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 3)⦄,
        IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
          ξ_num x0_α x₁ y₁ →
        IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
          ξ_num x0_α x₂ y₂ →
        Set.EqOn x₁ x₂ (Set.Icc 0 12) ∧ ∀ t ∈ Set.Icc 0 12, ∀ᵐ ω ∂P_num,
          y₁ t (historyPath ξ_num t ω) =
            secondStageSol R_num F_num Y_num t (historyPath ξ_num t ω) (x₁ t) ∧
          y₂ t (historyPath ξ_num t ω) =
            secondStageSol R_num F_num Y_num t (historyPath ξ_num t ω) (x₂ t) :=
  exists_unique_isClosedLoopDSVISol P_num (by norm_num) isAdmissibleStateSet_X_num
    isProgressive_ξ_num (fun t _ ω ↦ ξ_num_mem_box t.toNNReal ω) isAdmissibleResponseSet_Y_num_box
    hasAssumptionA1_R_num_box hasAssumptionA2_F_num_box hasAssumptionA3_ξ_num_box
    measurableSet_graph_ξ_num integrableOn_betaModulus_num x0_α_mem_X_num

/-- **Joint witness 2 (`lem:SAA_drift_as_convergence`)**: almost-sure $L^1([0, 12])$ uniform
convergence of the Section 5 SAA drift over `X_num` under the i.i.d. sampling law `μS_num`. -/
theorem witness_lem_SAA_drift :
    ∀ᵐ ωs ∂μS_num, Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..12,
      saaDriftSupError R_num F_num Φ_num Y_num ξ_num P_num X_num Z_num (N + 1) ωs t)
      atTop (𝓝 0) :=
  lem_SAA_drift_as_convergence P_num μS_num (by norm_num) isAdmissibleStateSet_X_num isCompact_X_num
    isProgressive_ξ_num (fun t _ ω ↦ ξ_num_mem_box t.toNNReal ω) isAdmissibleResponseSet_Y_num_box
    hasAssumptionA1_R_num_box hasAssumptionA2_F_num_box hasAssumptionA3_ξ_num_box
    measurableSet_graph_ξ_num measurable_Z_num map_Z_num pairwise_indep_Z_num

/-- **Joint witness 3 (`thm:SAA_convergence`)**: almost-sure existence, uniqueness, and uniform
convergence on `[0, 12]` of the Section 5 finite-sample SAA trajectories. -/
theorem witness_thm_SAA :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 3)) (xN : ℕ → ΩS_num → ℝ → EuclideanSpace ℝ (Fin 3)),
      IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
        ξ_num x0_α x (fun t γ ↦ secondStageSol R_num F_num Y_num t γ (x t)) ∧
      (∀ᵐ ωs ∂μS_num, (∀ N : ℕ, let PN := empiricalMeasure Z_num (N + 1) ωs;
        IsClosedLoopDSVISol PN 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
          ξ_num x0_α (xN N ωs) (fun t γ ↦ secondStageSol R_num F_num Y_num t γ (xN N ωs t)) ∧
        ∀ ⦃x' : ℝ → EuclideanSpace ℝ (Fin 3)⦄
          ⦃y' : ℝ → (ℝ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 3)⦄,
          IsClosedLoopDSVISol PN 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
            ξ_num x0_α x' y' →
          Set.EqOn x' (xN N ωs) (Set.Icc 0 12) ∧ ∀ t ∈ Set.Icc 0 12, ∀ᵐ ω ∂PN,
            y' t (historyPath ξ_num t ω) =
              secondStageSol R_num F_num Y_num t (historyPath ξ_num t ω) (x' t)) ∧
        Tendsto (fun N : ℕ ↦ ⨆ t : Set.Icc (0 : ℝ) 12, ‖xN N ωs t.1 - x t.1‖) atTop (𝓝 0)) :=
  thm_SAA_convergence P_num μS_num (by norm_num) isAdmissibleStateSet_X_num isProgressive_ξ_num
    (fun t _ ω ↦ ξ_num_mem_box t.toNNReal ω) isAdmissibleResponseSet_Y_num_box
    hasAssumptionA1_R_num_box hasAssumptionA2_F_num_box hasAssumptionA3_ξ_num_box
    measurableSet_graph_ξ_num integrableOn_betaModulus_num measurable_Z_num map_Z_num
    pairwise_indep_Z_num x0_α_mem_X_num

/-- **Joint witness 4 (`lem:second_stage_holder_history`)**: jointly inhabits both the explicit
`MPsi = 100` bound (`norm_pathSpaceSol_sub_le`) and the compact-domain existence corollary
(`norm_pathSpaceSol_sub_le_of_isCompact`) on `PathSpace 12 Ξ_box_num`. -/
theorem witness_lem_second_stage_holder :
    (∀ t ∈ Set.Icc (0 : ℝ) 12, ∀ x : EuclideanSpace ℝ (Fin 3),
        ∀ γ₁ γ₂ : PathSpace 12 Ξ_box_num,
          ‖pathSpaceSol (by norm_num) R_num F_num Y_num t γ₁ x -
              pathSpaceSol (by norm_num) R_num F_num Y_num t γ₂ x‖ ≤
            holderConstY (fun _ ↦ 3) (fun _ ↦ 6) 2 100 2 t *
              (dist γ₁ γ₂ + Real.sqrt (dist γ₁ γ₂))) ∧
      (∃ MPsi ≥ (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 12, ∀ x ∈ X_num,
        ∀ γ₁ γ₂ : PathSpace 12 Ξ_box_num,
          ‖pathSpaceSol (by norm_num) R_num F_num Y_num t γ₁ x -
              pathSpaceSol (by norm_num) R_num F_num Y_num t γ₂ x‖ ≤
            holderConstY (fun _ ↦ 3) (fun _ ↦ 6) 2 MPsi 2 t *
              (dist γ₁ γ₂ + Real.sqrt (dist γ₁ γ₂))) :=
  ⟨fun t ht x γ₁ γ₂ ↦ norm_pathSpaceSol_sub_le (by norm_num) ht
      isAdmissibleResponseSet_Y_num_box hasAssumptionA1_R_num_box hasAssumptionA2_F_num_box
      hasHausdorffLipschitz_Y_num_box x (by norm_num)
      (fun γ _ hy ↦ norm_secondStageOp_num_le_hundred t ht γ x hy) γ₁ γ₂,
    norm_pathSpaceSol_sub_le_of_isCompact (by norm_num) isCompact_X_num isCompact_Ξ_box_num
      isAdmissibleResponseSet_Y_num_box hasAssumptionA1_R_num_box hasAssumptionA2_F_num_box
      hasHausdorffLipschitz_Y_num_box⟩

private lemma norm_eucl2_le_sum (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [← Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _)), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_; rw [Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  rw [← sq_abs (v 0), ← sq_abs (v 1)]; nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]

/-- Finite `1`-Wasserstein distance between the source and target path laws on
`PathSpace 12 Ξ_box_num`, proved from boundedness of `PathSpace 12 Ξ_box_num` using the
product coupling `μ_α.prod μ_β`. -/
theorem wassersteinEDist_ξ_num_ne_top :
    let μ_α := P_num.map (pathOfContinuous ξ_num continuous_ξ_num_sample
      (fun t _ ω ↦ ξ_num_mem_box t.toNNReal ω))
    let μ_β := P_num.map (pathOfContinuous ξ_num_beta continuous_ξ_num_beta_sample
      (fun t _ ω ↦ ξ_num_beta_mem_box t.toNNReal ω))
    TauCeti.wassersteinEDist 1 μ_α μ_β ≠ ⊤ := by
  intro μ_α μ_β
  have hdist_le : ∀ γ₁ γ₂ : PathSpace 12 Ξ_box_num, dist γ₁ γ₂ ≤ 12 := fun γ₁ γ₂ ↦ by
    rw [PathSpace.dist_eq, ContinuousMap.dist_le (by norm_num)]; intro t
    have b (γ : PathSpace 12 Ξ_box_num) : ‖γ.1 t‖ ≤ 6 := (norm_eucl2_le_sum _).trans
      (by linarith [abs_le.mpr (mem_Ξ_box_num_iff.mp (γ.2 t) 0),
        abs_le.mpr (mem_Ξ_box_num_iff.mp (γ.2 t) 1)])
    rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [b γ₁, b γ₂])
  have hφ_α : Measurable (pathOfContinuous ξ_num continuous_ξ_num_sample
      (fun t _ ω ↦ ξ_num_mem_box t.toNNReal ω)) :=
    measurable_pathOfContinuous isProgressive_ξ_num _ _
  have hφ_β : Measurable (pathOfContinuous ξ_num_beta continuous_ξ_num_beta_sample
      (fun t _ ω ↦ ξ_num_beta_mem_box t.toNNReal ω)) :=
    measurable_pathOfContinuous isProgressive_ξ_num_beta _ _
  have hμ_α : IsProbabilityMeasure μ_α :=
    (Measure.isProbabilityMeasure_map_iff hφ_α.aemeasurable).mpr inferInstance
  have hμ_β : IsProbabilityMeasure μ_β :=
    (Measure.isProbabilityMeasure_map_iff hφ_β.aemeasurable).mpr inferInstance
  let π := μ_α.prod μ_β
  have h1 : TauCeti.wassersteinEDist 1 μ_α μ_β ≤
      eLpNorm (fun z : PathSpace 12 Ξ_box_num × PathSpace 12 Ξ_box_num ↦ edist z.1 z.2) 1 π :=
    TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ_α μ_β) 1
  have h2 : eLpNorm (fun z : PathSpace 12 Ξ_box_num × PathSpace 12 Ξ_box_num ↦ edist z.1 z.2)
      1 π = ∫⁻ z, edist z.1 z.2 ∂π := by
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist_pathSpace.aestronglyMeasurable]
    simp only [eNorm_eq_self]
  have h3 : (∫⁻ z, edist z.1 z.2 ∂π) ≤ ENNReal.ofReal 12 :=
    (lintegral_mono fun z ↦ (edist_dist z.1 z.2).symm ▸
      ENNReal.ofReal_le_ofReal (hdist_le z.1 z.2)).trans (by simp [π])
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h1.trans (h2 ▸ h3))

/-- **Joint witness 5 (`thm:transfer_stability_x` and `thm_transfer_stability_x_of_isCompact`)**:
jointly inhabits both the explicit-constant transfer stability theorem and its compact-domain
corollary for `(ξ_num, x0_α)` and `(ξ_num_beta, x0_β)`. -/
theorem witness_thm_transfer_stability :
    let μ_α := P_num.map (pathOfContinuous ξ_num continuous_ξ_num_sample
      (fun t _ ω ↦ ξ_num_mem_box t.toNNReal ω))
    let μ_β := P_num.map (pathOfContinuous ξ_num_beta continuous_ξ_num_beta_sample
      (fun t _ ω ↦ ξ_num_beta_mem_box t.toNNReal ω))
    let w := (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal
    let C_T := transferStabilityConst 12 (fun _ ↦ 3) (fun _ ↦ 6) (fun _ ↦ 3) 2 (fun _ ↦ 100) 2
    ((∃ x_α, IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
        ξ_num x0_α x_α (fun t γ ↦ secondStageSol R_num F_num Y_num t γ (x_α t))) ∧
      ∀ ⦃x₁ x₂ y₁ y₂⦄,
        IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
          ξ_num x0_α x₁ y₁ →
        IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
          ξ_num x0_α x₂ y₂ →
        Set.EqOn x₁ x₂ (Set.Icc 0 12) ∧ ∀ t ∈ Set.Icc 0 12, ∀ᵐ ω ∂P_num,
          y₁ t (historyPath ξ_num t ω) =
            secondStageSol R_num F_num Y_num t (historyPath ξ_num t ω) (x₁ t) ∧
          y₂ t (historyPath ξ_num t ω) =
            secondStageSol R_num F_num Y_num t (historyPath ξ_num t ω) (x₂ t)) ∧
    ((∃ x_β, IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
        ξ_num_beta x0_β x_β (fun t γ ↦ secondStageSol R_num F_num Y_num t γ (x_β t))) ∧
      ∀ ⦃x₁ x₂ y₁ y₂⦄,
        IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
          ξ_num_beta x0_β x₁ y₁ →
        IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
          ξ_num_beta x0_β x₂ y₂ →
        Set.EqOn x₁ x₂ (Set.Icc 0 12) ∧ ∀ t ∈ Set.Icc 0 12, ∀ᵐ ω ∂P_num,
          y₁ t (historyPath ξ_num_beta t ω) =
            secondStageSol R_num F_num Y_num t (historyPath ξ_num_beta t ω) (x₁ t) ∧
          y₂ t (historyPath ξ_num_beta t ω) =
            secondStageSol R_num F_num Y_num t (historyPath ξ_num_beta t ω) (x₂ t)) ∧
    (∀ ⦃x_α x_β y_α y_β⦄,
      IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
        ξ_num x0_α x_α y_α →
      IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
        ξ_num_beta x0_β x_β y_β →
      (∀ t ∈ Set.Icc 0 12, ‖x_α t - x_β t‖ ≤ C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w)) ∧
        (⨆ t : Set.Icc (0 : ℝ) 12, ‖x_α t.1 - x_β t.1‖) ≤
          C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w)) ∧
    (∃ C_T' > (0 : ℝ), ∀ ⦃x_α x_β y_α y_β⦄,
      IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
        ξ_num x0_α x_α y_α →
      IsClosedLoopDSVISol P_num 12 X_num isAdmissibleStateSet_X_num R_num F_num Φ_num Y_num
        ξ_num_beta x0_β x_β y_β →
      (∀ t ∈ Set.Icc 0 12, ‖x_α t - x_β t‖ ≤ C_T' * (‖x0_α - x0_β‖ + w + Real.sqrt w)) ∧
        (⨆ t : Set.Icc (0 : ℝ) 12, ‖x_α t.1 - x_β t.1‖) ≤
          C_T' * (‖x0_α - x0_β‖ + w + Real.sqrt w)) := by
  have h1 := thm_transfer_stability_x P_num P_num (by norm_num) isAdmissibleStateSet_X_num
    isProgressive_ξ_num (fun t _ ω ↦ ξ_num_mem_box t.toNNReal ω) continuous_ξ_num_sample
    isProgressive_ξ_num_beta (fun t _ ω ↦ ξ_num_beta_mem_box t.toNNReal ω)
    continuous_ξ_num_beta_sample isAdmissibleResponseSet_Y_num_box hasAssumptionA1_R_num_box
    hasAssumptionA2_F_num_box hasAssumptionA3_ξ_num_box hasAssumptionA3_ξ_num_beta_box
    measurableSet_graph_ξ_num measurableSet_graph_ξ_num_beta integrableOn_betaModulus_num
    hasHausdorffLipschitz_Y_num_box (MPsi := fun _ ↦ 100) (fun _ _ ↦ by norm_num)
    (fun t ht γ _ _ _ hy ↦ norm_secondStageOp_num_le_hundred t ht γ _ hy)
    ((hasAssumptionA3_iff.mp hasAssumptionA3_ξ_num_box).2.1.mul_const (Real.sqrt 100))
    x0_α_mem_X_num x0_β_mem_X_num wassersteinEDist_ξ_num_ne_top
  obtain ⟨C_T', hC_T'_pos, h2⟩ := thm_transfer_stability_x_of_isCompact P_num P_num (by norm_num)
    isAdmissibleStateSet_X_num isCompact_X_num isCompact_Ξ_box_num isProgressive_ξ_num
    (fun t _ ω ↦ ξ_num_mem_box t.toNNReal ω) continuous_ξ_num_sample isProgressive_ξ_num_beta
    (fun t _ ω ↦ ξ_num_beta_mem_box t.toNNReal ω) continuous_ξ_num_beta_sample
    isAdmissibleResponseSet_Y_num_box hasAssumptionA1_R_num_box hasAssumptionA2_F_num_box
    hasAssumptionA3_ξ_num_box hasAssumptionA3_ξ_num_beta_box measurableSet_graph_ξ_num
    measurableSet_graph_ξ_num_beta integrableOn_betaModulus_num hasHausdorffLipschitz_Y_num_box
    x0_α_mem_X_num x0_β_mem_X_num
  exact ⟨h1.1, h1.2.1, h1.2.2, C_T', hC_T'_pos, h2.2.2⟩

end JointWitnesses

end Papers.arxiv_2608_06923
