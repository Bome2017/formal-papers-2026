module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "Smoothness of the
   survival probability in models with a random environment: the annuity and mixed cases",
   arXiv:2608.06565, https://arxiv.org/abs/2608.06565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06565.Representation
public import Papers.arxiv_2608_06565.OrderReduction

import PaperLib.Probability.Diffusion.AffineResolvent.Asymptotics
import Papers.arxiv_2608_06565.NonTriviality

/-!
# Smoothness of Survival Probabilities in the Annuity and Mixed Models (§5–§6)

This module formalizes Sections 5 and 6 of Platon Promyslov's paper on smoothness of survival
probabilities in regime-switching affine jump-diffusion risk models under standard Lean axioms:

1. **Coupling continuity and Condition `(B)` for negative drift**: `continuousAt_couplingOperator`
   (and its specializations for positive support, no atom at `-u`, and `Φ_i(0+) = 0`) together
   with `survZeroLimit_eq_zero_of_neg_drift` showing `c_i < 0 → Φ_i(0+) = 0`.
2. **Main $C^2(0, \infty)$ smoothness theorems**: `thm_annuity_case` (§5) and `thm_mixed_case`
   (§6), plus the negative-drift corollary `thm_mixed_case_of_no_neg_atom_or_neg_drift`.
3. **Integro-differential equation system and order reduction**: `survivalProb_satisfies_ide_at`,
   `survivalProb_satisfies_ide`, the `[Subsingleton E]` reduction to `scalarIDELHS = 0`, and
   higher-order ODE reductions for exponential and mixed-exponential jump laws.
4. **Non-vacuity witnesses**: coupled two-regime (`Bool`) smooth survival models in both the
   annuity and mixed-drift settings.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Coupling Continuity and Condition (B) for Negative Drift -/

section CouplingAndConditionB

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- Combined continuity criterion for the coupling operator `H_i(Φ)`: for `u > 0`,
`couplingOperator m.env m.survivalProb i` is continuous at `u` whenever `F_i((-∞, 0]) = 0`,
`F_i({-u}) = 0`, or `Φ_i(0+) = 0`. -/
theorem continuousAt_couplingOperator (m : RandomEnvModel E Ω) (i : E) {u : ℝ}
    (hcond : m.env.jumpDist i (Iic 0) = 0 ∨ m.env.jumpDist i {-u} = 0 ∨
      m.survZeroLimit i = 0)
    (hu : 0 < u) :
    ContinuousAt (couplingOperator m.env m.survivalProb i) u := by
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  rw [couplingOperator_def]
  have hsum : ContinuousAt (fun x ↦ ∑ j ∈ Finset.univ.erase i,
      m.env.qMatrix i j * m.survivalProb j x) u := by
    induction Finset.univ.erase i using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ((continuousAt_survivalProb m j hu).const_mul _).add ih
  refine hsum.add (continuousAt_const.mul ?_)
  have hbdd : ∃ M, ∀ x ∈ Ioi (0 : ℝ), |m.survivalProb i x| ≤ M :=
    ⟨1, fun x _ ↦ by
      rw [abs_of_nonneg (m.bounds_survivalProb i x).1]; exact (m.bounds_survivalProb i x).2⟩
  refine continuousAt_jumpConvolutionTerm (continuousOn_survivalProb m i) hbdd hu ?_
  rcases hcond with hsupp | hatom | hzero
  · exact Or.inl hsupp
  · exact Or.inr (Or.inl hatom)
  · exact Or.inr (Or.inr (hzero ▸ m.tendsto_survivalProb_zero i))

/-- Continuity of `couplingOperator m.env m.survivalProb i` at `u > 0` when the jump distribution
`F_i` is supported on `(0, ∞)`. -/
theorem continuousAt_couplingOperator_of_support_pos (m : RandomEnvModel E Ω) (i : E)
    (hsupp : m.env.jumpDist i (Iic 0) = 0) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (couplingOperator m.env m.survivalProb i) u :=
  continuousAt_couplingOperator m i (Or.inl hsupp) hu

/-- Continuity of `couplingOperator m.env m.survivalProb i` at `u > 0` when `F_i({-u}) = 0`. -/
theorem continuousAt_couplingOperator_of_no_atom (m : RandomEnvModel E Ω) (i : E) {u : ℝ}
    (hatom : m.env.jumpDist i {-u} = 0) (hu : 0 < u) :
    ContinuousAt (couplingOperator m.env m.survivalProb i) u :=
  continuousAt_couplingOperator m i (Or.inr (Or.inl hatom)) hu

/-- Continuity of `couplingOperator m.env m.survivalProb i` at `u > 0` when `Φ_i(0+) = 0`. -/
theorem continuousAt_couplingOperator_of_survZeroLimit_zero (m : RandomEnvModel E Ω) (i : E)
    (hzero : m.survZeroLimit i = 0) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (couplingOperator m.env m.survivalProb i) u :=
  continuousAt_couplingOperator m i (Or.inr (Or.inr hzero)) hu

/-- Condition `(B)` for negative drift (§6): if `c_i < 0`, then `Φ_i(0+) = 0`. -/
theorem survZeroLimit_eq_zero_of_neg_drift (m : RandomEnvModel E Ω) (i : E)
    (hc : m.env.c i < 0) :
    m.survZeroLimit i = 0 := by
  have : IsProbabilityMeasure m.P := m.isProb
  let a := m.env.a i; let c := m.env.c i; let σ := m.env.sigma i
  let lam := totalEventRate m.env i
  have hσ : 0 < σ := m.env.sigma_pos i
  have hlam : 0 < lam := totalEventRate_pos m.env i
  have hW_meas : ∀ t : ℝ≥0, Measurable (m.W t) := fun t ↦ (m.hW.adapted t).mono (m.ℱ.le t) le_rfl
  have h_ub : ∀ u ∈ Ioi (0 : ℝ),
      m.survivalProb i u ≤
        1 - affineEigenDown a c σ lam u / affineZeroLimitConst a c σ lam := fun u hu ↦ by
    have hu_pos : 0 < u := hu
    let S₁ : Set Ω := {ω |
      ((m.firstEventTime_nn i ω : WithTop ℝ≥0) < affineKillingTime a c σ u m.W ω)}
    let S : Set Ω := {ω | 0 < m.firstEventTime i ω ∧
      (((m.firstEventTime i ω).toNNReal : WithTop ℝ≥0) < affineKillingTime a c σ u m.W ω)}
    let f : Ω → ℝ := fun ω ↦ couplingOperator m.env m.survivalProb i
      (affineDiffusionPath a c σ u (m.W · ω) (m.firstEventTime_nn i ω))
    have hζ_meas : Measurable (affineKillingTime a c σ u m.W) :=
      measurable_affineKillingTime a c σ u hW_meas m.W_cont
    have hS_meas : MeasurableSet S :=
      (measurableSet_lt measurable_const (m.measurable_firstEventTime i)).inter
        (measurableSet_lt (WithTop.measurable_coe.comp
          (continuous_real_toNNReal.measurable.comp (m.measurable_firstEventTime i))) hζ_meas)
    have hS_eval : ∫ ω, S.indicator (fun _ ↦ lam) ω ∂m.P = lam * m.P.real S := by
      rw [integral_indicator_const lam hS_meas, smul_eq_mul, mul_comm]
    have hint_le : ∫ ω, S₁.indicator f ω ∂m.P ≤ lam * m.P.real S := by
      by_cases hint : Integrable (S₁.indicator f) m.P
      · have hae : S₁.indicator f ≤ᵐ[m.P] S.indicator (fun _ ↦ lam) := by
          filter_upwards [m.ae_pos_firstEventTime i] with ω hpos
          by_cases h1 : ω ∈ S₁
          · have hS_mem : ω ∈ S := ⟨hpos, by
              rw [m.firstEventTime_apply, ← m.firstEventTime_nn_apply i ω]; exact h1⟩
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem hS_mem]
            exact (bounds_couplingOperator m.env (fun j x _ ↦ m.bounds_survivalProb j x) i
              (affineDiffusionPath_pos_of_lt_affineKillingTime h1)).2
          · rw [Set.indicator_of_notMem h1]
            exact Set.indicator_nonneg (fun _ _ ↦ hlam.le) ω
        exact (integral_mono_ae hint ((integrable_const lam).indicator hS_meas) hae).trans_eq
          hS_eval
      · rw [integral_undef hint]
        exact mul_nonneg hlam.le measureReal_nonneg
    have hprob_eq : m.P.real S =
        1 - affineEigenDown a c σ lam u / affineZeroLimitConst a c σ lam :=
      probReal_lt_affineKillingTime_eq m.hW m.W_cont m.W_zero hσ hlam hc hu_pos
        (m.hasLaw_firstEventTime i) (m.indepFun_W_firstEventTime i).symm
    have hle_real : m.survivalProb i u ≤ m.P.real S := by
      rw [survivalProb_eq_integral_firstEvent m i hu_pos]
      calc lam⁻¹ * ∫ ω, S₁.indicator f ω ∂m.P
          ≤ lam⁻¹ * (lam * m.P.real S) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hlam.le)
        _ = m.P.real S := by rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    exact hle_real.trans_eq hprob_eq
  let C := affineZeroLimitConst a c σ lam
  have hC_pos : 0 < C := (affineConsts_pos a c σ lam hσ hlam).2.2 hc.ne
  have htend_down : Tendsto (affineEigenDown a c σ lam) (𝓝[>] 0) (𝓝 C) :=
    tendsto_affineEigenDown_zero_of_neg a c σ lam hσ hlam hc
  have htend_rhs : Tendsto (fun u ↦ 1 - affineEigenDown a c σ lam u / C) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (htend_down.div_const C)
    simpa [div_self hC_pos.ne'] using h
  have hle0 : m.survZeroLimit i ≤ 0 :=
    le_of_tendsto_of_tendsto (m.tendsto_survivalProb_zero i) htend_rhs
      (eventually_mem_nhdsWithin.mono h_ub)
  exact le_antisymm hle0 (m.survZeroLimit_mem_Icc i).1

end CouplingAndConditionB

/-! ### 2. Main Second-Order Smoothness Theorems (§5 and §6) -/

section SmoothnessTheorems

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- Conditional `C^2(0, ∞)` regularity of `m.survivalProb i` from continuity of
`couplingOperator m.env m.survivalProb i` on `(0, ∞)`. -/
theorem contDiffOn_two_survivalProb_of_continuousOn_couplingOperator
    (m : RandomEnvModel E Ω) (i : E)
    (hH_cont : ContinuousOn (couplingOperator m.env m.survivalProb i) (Ioi 0)) :
    ContDiffOn ℝ 2 (m.survivalProb i) (Ioi 0) :=
  contDiffOn_two_survivalProb_of_continuousOn m i hH_cont

/-- Section 5 (`thm:annuity_case`): in the annuity model (`c_j < 0` and jump distributions
supported on `(0, ∞)` for every regime `j`), the survival probability `Φ_i` belongs to `C^2(0, ∞)`
for every `i ∈ E`. -/
theorem thm_annuity_case (m : RandomEnvModel E Ω)
    (_hc : ∀ j, m.env.c j < 0) (hsupp : ∀ j, m.env.jumpDist j (Iic 0) = 0) :
    ∀ i, ContDiffOn ℝ 2 (m.survivalProb i) (Ioi 0) := fun i ↦
  contDiffOn_two_survivalProb_of_continuousOn_couplingOperator m i fun _ hu ↦
    (continuousAt_couplingOperator_of_support_pos m i (hsupp i) hu).continuousWithinAt

/-- Single-regime mixed-model smoothness: if `F_i` has no atoms on `(-∞, 0)` or `Φ_i(0+) = 0`,
then `Φ_i ∈ C^2(0, ∞)`. -/
theorem contDiffOn_two_survivalProb_of_no_neg_atom_or_zero_limit
    (m : RandomEnvModel E Ω) (i : E)
    (hcond : (∀ z < 0, m.env.jumpDist i {z} = 0) ∨ m.survZeroLimit i = 0) :
    ContDiffOn ℝ 2 (m.survivalProb i) (Ioi 0) := by
  refine contDiffOn_two_survivalProb_of_continuousOn_couplingOperator m i fun u hu ↦ ?_
  have hcond_u : m.env.jumpDist i (Iic 0) = 0 ∨ m.env.jumpDist i {-u} = 0 ∨
      m.survZeroLimit i = 0 := by
    rcases hcond with hatom | hzero
    · exact Or.inr (Or.inl (hatom (-u) (neg_lt_zero.mpr hu)))
    · exact Or.inr (Or.inr hzero)
  exact (continuousAt_couplingOperator m i hcond_u hu).continuousWithinAt

/-- Section 6 (`thm:mixed_case`): if every regime `j ∈ E` satisfies either `(A)` (`F_j` has no
atoms on `(-∞, 0)`) or `(B)` (`Φ_j(0+) = 0`), then `Φ_i ∈ C^2(0, ∞)` for all `i ∈ E`. -/
theorem thm_mixed_case (m : RandomEnvModel E Ω)
    (hcond : ∀ j, (∀ z < 0, m.env.jumpDist j {z} = 0) ∨ m.survZeroLimit j = 0) :
    ∀ i, ContDiffOn ℝ 2 (m.survivalProb i) (Ioi 0) := fun i ↦
  contDiffOn_two_survivalProb_of_no_neg_atom_or_zero_limit m i (hcond i)

/-- Corollary of `thm_mixed_case` replacing Condition `(B)` with negative drift `c_j < 0`. -/
theorem thm_mixed_case_of_no_neg_atom_or_neg_drift (m : RandomEnvModel E Ω)
    (hcond : ∀ j, (∀ z < 0, m.env.jumpDist j {z} = 0) ∨ m.env.c j < 0) :
    ∀ i, ContDiffOn ℝ 2 (m.survivalProb i) (Ioi 0) :=
  thm_mixed_case m fun j ↦
    (hcond j).imp id (survZeroLimit_eq_zero_of_neg_drift m j)

end SmoothnessTheorems

/-! ### 3. Multi-Regime Integro-Differential Equation System and Order Reduction -/

section IntegroDifferentialEquations

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

private lemma integral_jumpSub_survivalProb (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    ∫ z, (Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ m.survivalProb i (u + z)) z -
        m.survivalProb i u) ∂(m.env.jumpDist i) =
      jumpConvolutionTerm (m.survivalProb i) (m.env.jumpDist i) u - m.survivalProb i u := by
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  rw [integral_sub (integrable_jumpIntegrand_survivalProb m i u)
      (integrable_const (m.survivalProb i u)),
    integral_const, probReal_univ, one_smul, jumpConvolutionTerm_apply]

/-- Pointwise integro-differential equation (§6) satisfied by `m.survivalProb` at `u > 0`
whenever `couplingOperator m.env m.survivalProb i` is continuous at `u`. -/
theorem survivalProb_satisfies_ide_at (m : RandomEnvModel E Ω) (i : E) {u : ℝ} (hu : 0 < u)
    (hH_cont : ContinuousAt (couplingOperator m.env m.survivalProb i) u) :
    (1 / 2 : ℝ) * m.env.sigma i ^ 2 * u ^ 2 * deriv (deriv (m.survivalProb i)) u +
      (m.env.a i * u + m.env.c i) * deriv (m.survivalProb i) u +
      (∑ j : E, m.env.qMatrix i j * m.survivalProb j u) +
      m.env.alpha i * ∫ z,
        (Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ m.survivalProb i (u + z)) z -
          m.survivalProb i u) ∂(m.env.jumpDist i) = 0 := by
  have hode := affineDiffOp_survivalProb_eq_of_continuousAt m i hu hH_cont
  rw [affineDiffOp_apply, totalEventRate_apply,
    m.env.isMarkovGenerator.departureRate_eq_neg_diag i, couplingOperator_apply] at hode
  have hsum_split : ∑ j : E, m.env.qMatrix i j * m.survivalProb j u =
      m.env.qMatrix i i * m.survivalProb i u +
        ∑ j ∈ Finset.univ.erase i, m.env.qMatrix i j * m.survivalProb j u :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ m.env.qMatrix i j * m.survivalProb j u)
      (Finset.mem_univ i)).symm
  rw [hsum_split, integral_jumpSub_survivalProb m i u]
  linarith

/-- Pointwise integro-differential equation at `u > 0` under `(i)` `F_i((-∞, 0]) = 0`,
`(A)` `F_i({-u}) = 0`, or `(B)` `Φ_i(0+) = 0`. -/
theorem survivalProb_satisfies_ide_at_of_cond (m : RandomEnvModel E Ω) (i : E) {u : ℝ}
    (hcond : m.env.jumpDist i (Iic 0) = 0 ∨ m.env.jumpDist i {-u} = 0 ∨
      m.survZeroLimit i = 0)
    (hu : 0 < u) :
    (1 / 2 : ℝ) * m.env.sigma i ^ 2 * u ^ 2 * deriv (deriv (m.survivalProb i)) u +
      (m.env.a i * u + m.env.c i) * deriv (m.survivalProb i) u +
      (∑ j : E, m.env.qMatrix i j * m.survivalProb j u) +
      m.env.alpha i * ∫ z,
        (Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ m.survivalProb i (u + z)) z -
          m.survivalProb i u) ∂(m.env.jumpDist i) = 0 :=
  survivalProb_satisfies_ide_at m i hu (continuousAt_couplingOperator m i hcond hu)

/-- Multi-regime system of integro-differential equations (§6) on `(0, ∞)` under the mixed
theorem hypotheses `(A)` or `(B)`. -/
theorem survivalProb_satisfies_ide (m : RandomEnvModel E Ω)
    (hcond : ∀ j, (∀ z < 0, m.env.jumpDist j {z} = 0) ∨ m.survZeroLimit j = 0) :
    ∀ i : E, ∀ u ∈ Ioi (0 : ℝ),
      (1 / 2 : ℝ) * m.env.sigma i ^ 2 * u ^ 2 * deriv (deriv (m.survivalProb i)) u +
        (m.env.a i * u + m.env.c i) * deriv (m.survivalProb i) u +
        (∑ j : E, m.env.qMatrix i j * m.survivalProb j u) +
        m.env.alpha i * ∫ z,
          (Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ m.survivalProb i (u + z)) z -
            m.survivalProb i u) ∂(m.env.jumpDist i) = 0 := by
  intro i u hu
  have hcond_u : m.env.jumpDist i (Iic 0) = 0 ∨ m.env.jumpDist i {-u} = 0 ∨
      m.survZeroLimit i = 0 := by
    rcases hcond i with hatom | hzero
    · exact Or.inr (Or.inl (hatom (-u) (neg_lt_zero.mpr hu)))
    · exact Or.inr (Or.inr hzero)
  exact survivalProb_satisfies_ide_at_of_cond m i hcond_u hu

/-- Multi-regime system of integro-differential equations on `(0, ∞)` under the annuity
theorem hypotheses (`thm_annuity_case`). -/
theorem survivalProb_satisfies_ide_of_annuity (m : RandomEnvModel E Ω)
    (_hc : ∀ j, m.env.c j < 0) (hsupp : ∀ j, m.env.jumpDist j (Iic 0) = 0) :
    ∀ i : E, ∀ u ∈ Ioi (0 : ℝ),
      (1 / 2 : ℝ) * m.env.sigma i ^ 2 * u ^ 2 * deriv (deriv (m.survivalProb i)) u +
        (m.env.a i * u + m.env.c i) * deriv (m.survivalProb i) u +
        (∑ j : E, m.env.qMatrix i j * m.survivalProb j u) +
        m.env.alpha i * ∫ z,
          (Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ m.survivalProb i (u + z)) z -
            m.survivalProb i u) ∂(m.env.jumpDist i) = 0 := fun i _ hu ↦
  survivalProb_satisfies_ide_at_of_cond m i (Or.inl (hsupp i)) hu

/-- Multi-regime system of integro-differential equations on `(0, ∞)` under no negative atoms or
negative drift in every regime. -/
theorem survivalProb_satisfies_ide_of_no_neg_atom_or_neg_drift (m : RandomEnvModel E Ω)
    (hcond : ∀ j, (∀ z < 0, m.env.jumpDist j {z} = 0) ∨ m.env.c j < 0) :
    ∀ i : E, ∀ u ∈ Ioi (0 : ℝ),
      (1 / 2 : ℝ) * m.env.sigma i ^ 2 * u ^ 2 * deriv (deriv (m.survivalProb i)) u +
        (m.env.a i * u + m.env.c i) * deriv (m.survivalProb i) u +
        (∑ j : E, m.env.qMatrix i j * m.survivalProb j u) +
        m.env.alpha i * ∫ z,
          (Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ m.survivalProb i (u + z)) z -
            m.survivalProb i u) ∂(m.env.jumpDist i) = 0 :=
  survivalProb_satisfies_ide m fun j ↦
    (hcond j).imp id (survZeroLimit_eq_zero_of_neg_drift m j)

/-- In the single-regime (`[Subsingleton E]`) case, `m.survivalProb i` satisfies
`OrderReduction.scalarIDELHS = 0` at every `u > 0` where `couplingOperator` is continuous. -/
theorem survivalProb_satisfies_scalarIDELHS [Subsingleton E] (m : RandomEnvModel E Ω) (i : E)
    {u : ℝ} (hu : 0 < u) (hH_cont : ContinuousAt (couplingOperator m.env m.survivalProb i) u) :
    scalarIDELHS (m.env.a i) (m.env.c i) (m.env.sigma i) (m.env.alpha i) (m.env.jumpDist i)
      (m.survivalProb i) u = 0 := by
  have hrow : m.env.qMatrix i i = 0 := by
    have hsum := m.env.isMarkovGenerator.row_sum i
    simpa [Fintype.sum_subsingleton _ i] using hsum
  have hide := survivalProb_satisfies_ide_at m i hu hH_cont
  have hsum_q : (∑ j : E, m.env.qMatrix i j * m.survivalProb j u) = 0 := by
    rw [Fintype.sum_subsingleton _ i, hrow, zero_mul]
  rw [hsum_q, integral_jumpSub_survivalProb m i u, add_zero, jumpConvolutionTerm_apply] at hide
  rw [scalarIDELHS_apply, scalarJumpIntegral_apply]
  linarith

/-- Scalar order-reduction corollary in the exponential annuity model
(`jumpDist i = expMeasure μ`): `m.survivalProb i` belongs to `C^3(0, ∞)` and satisfies
`annuityThirdOrderLHS = 0` on `(0, ∞)`. -/
theorem survivalProb_orderReduction_annuity [Subsingleton E] (m : RandomEnvModel E Ω) (i : E)
    {μ : ℝ} (hμ : 0 < μ) (hF : m.env.jumpDist i = expMeasure μ) :
    ContDiffOn ℝ 3 (m.survivalProb i) (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ),
        annuityThirdOrderLHS (m.env.a i) (m.env.c i) (m.env.sigma i) (m.env.alpha i) μ
          (m.survivalProb i) u = 0 := by
  have hno_atom : ∀ z : ℝ, m.env.jumpDist i {z} = 0 := fun z ↦ by
    rw [hF]; exact measure_singleton z
  have hΦ2 := contDiffOn_two_survivalProb_of_no_neg_atom_or_zero_limit m i
    (Or.inl fun z _ ↦ hno_atom z)
  have hbdd : ∀ x ∈ Ioi (0 : ℝ), |m.survivalProb i x| ≤ 1 := fun x _ ↦ by
    rw [abs_of_nonneg (m.bounds_survivalProb i x).1]; exact (m.bounds_survivalProb i x).2
  have hIDE : ∀ u ∈ Ioi (0 : ℝ),
      scalarIDELHS (m.env.a i) (m.env.c i) (m.env.sigma i) (m.env.alpha i) (expMeasure μ)
        (m.survivalProb i) u = 0 := fun u hu ↦ by
    rw [← hF]
    exact survivalProb_satisfies_scalarIDELHS m i hu
      (continuousAt_couplingOperator_of_no_atom m i (hno_atom (-u)) hu)
  exact orderReduction_annuity (m.env.sigma_pos i) hμ hΦ2 hbdd hIDE

/-- Scalar order-reduction corollary in the mixed two-sided exponential model
(`jumpDist i = mixedExpMeasure p₁ p₂ μ₁ μ₂`): `m.survivalProb i` belongs to `C^4(0, ∞)` and
satisfies `mixedFourthOrderLHS = 0` on `(0, ∞)`. -/
theorem survivalProb_orderReduction_mixed [Subsingleton E] (m : RandomEnvModel E Ω) (i : E)
    {p₁ p₂ μ₁ μ₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hF : m.env.jumpDist i = mixedExpMeasure p₁ p₂ μ₁ μ₂) :
    ContDiffOn ℝ 4 (m.survivalProb i) (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ),
        mixedFourthOrderLHS (m.env.a i) (m.env.c i) (m.env.sigma i) (m.env.alpha i)
          p₁ p₂ μ₁ μ₂ (m.survivalProb i) u = 0 := by
  have hno_atom : ∀ z : ℝ, m.env.jumpDist i {z} = 0 := fun z ↦ by
    have hneg : negExpMeasure μ₁ {z} = 0 := by
      rw [negExpMeasure_def, Measure.map_apply measurable_neg (measurableSet_singleton z),
        show (Neg.neg : ℝ → ℝ) ⁻¹' {z} = {-z} by ext x; simp, measure_singleton]
    rw [hF, mixedExpMeasure_def, add_apply, smul_apply, smul_apply, hneg, measure_singleton z,
      smul_zero, smul_zero, add_zero]
  have hΦ2 := contDiffOn_two_survivalProb_of_no_neg_atom_or_zero_limit m i
    (Or.inl fun z _ ↦ hno_atom z)
  have hbdd : ∀ x ∈ Ioi (0 : ℝ), |m.survivalProb i x| ≤ 1 := fun x _ ↦ by
    rw [abs_of_nonneg (m.bounds_survivalProb i x).1]; exact (m.bounds_survivalProb i x).2
  have hIDE : ∀ u ∈ Ioi (0 : ℝ),
      scalarIDELHS (m.env.a i) (m.env.c i) (m.env.sigma i) (m.env.alpha i)
        (mixedExpMeasure p₁ p₂ μ₁ μ₂) (m.survivalProb i) u = 0 := fun u hu ↦ by
    rw [← hF]
    exact survivalProb_satisfies_scalarIDELHS m i hu
      (continuousAt_couplingOperator_of_no_atom m i (hno_atom (-u)) hu)
  exact orderReduction_mixed (m.env.sigma_pos i) hp₁ hp₂ hμ₁ hμ₂ hΦ2 hbdd hIDE

end IntegroDifferentialEquations

/-! ### 4. Two-Regime Smooth Survival Witnesses -/

section Witnesses

private lemma isFilteredPreBrownianReal_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) :
    TauCeti.Probability.IsFilteredPreBrownianReal ℱ (-W) P where
  toIsPreBrownianReal := hW.toIsPreBrownianReal.neg
  adapted t := (hW.adapted t).neg
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    have heq : (-W) t - (-W) s = Neg.neg ∘ (W t - W s) := by ext ω; simp; ring
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_neg.comap_le

private lemma affineDiffusionPath_mono_c_u {a c₁ c₂ σ u₁ u₂ : ℝ} (hc : c₁ ≤ c₂)
    (hu : u₁ ≤ u₂) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    affineDiffusionPath a c₁ σ u₁ w t ≤ affineDiffusionPath a c₂ σ u₂ w t := by
  have hI : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), (affineExpFactorPath a σ w s.toNNReal)⁻¹ :=
    intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦
      inv_nonneg.mpr (affineExpFactorPath_pos a σ w s.toNNReal).le
  have hE : 0 ≤ affineExpFactorPath a σ w t := (affineExpFactorPath_pos a σ w t).le
  rw [affineDiffusionPath_apply, affineDiffusionPath_apply]
  exact mul_le_mul_of_nonneg_left (add_le_add hu (mul_le_mul_of_nonneg_right hc hI)) hE

private lemma affineDiffusionPath_le_capitalPath (env : RegimeEnv Bool) (i : Bool) (u₀ : ℝ)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) (waits : ℕ → Bool → ℝ)
    (marks : ℕ → Bool → Bool ⊕ ℝ) (ha : ∀ j, env.a j = 2) (hσ : ∀ j, env.sigma j = 1)
    (hc : ∀ j, -1 ≤ env.c j)
    (hnonexp : Tendsto (fun n ↦ (clockRec i waits marks n).2) atTop atTop)
    (hjmp : ∀ k j z, marks k j = Sum.inr z → 0 ≤ z) (t : ℝ≥0) :
    affineDiffusionPath 2 (-1) 1 u₀ w t ≤ capitalPath env i u₀ w waits marks t := by
  let τ : ℕ → ℝ≥0 := fun n ↦ (stepRec env i u₀ w waits marks n).2.1
  let U : ℕ → ℝ := fun n ↦ (stepRec env i u₀ w waits marks n).2.2.2
  let reg : ℕ → Bool := fun n ↦ (stepRec env i u₀ w waits marks n).1
  have hτ_clk : ∀ n, τ n = (clockRec i waits marks n).2 := fun n ↦
    congrArg Prod.snd (stepRec_fst_snd_eq_clockRec env i u₀ w waits marks n)
  have hU_ind : ∀ n : ℕ, affineDiffusionPath 2 (-1) 1 u₀ w (τ n) ≤ U n := fun n ↦ by
    induction n with
    | zero =>
      simp only [τ, U, stepRec_zero, affineDiffusionPath_zero 2 (-1) 1 u₀ hw0, le_refl]
    | succ n ih =>
      have hτ_succ : τ (n + 1) = τ n + (waits n (reg n)).toNNReal := by
        dsimp only [τ, reg]; rw [stepRec_succ, stepNext_def]
      rw [hτ_succ, affineDiffusionPath_add_shift 2 (-1) 1 u₀ hw (τ n) _]
      have hstep := affineDiffusionPath_mono_c_u (a := 2) (σ := 1) (hc (reg n)) ih
        (shiftW (τ n) w) (waits n (reg n)).toNNReal
      dsimp only [U, reg]; rw [stepRec_succ, stepNext_def]; dsimp only; rw [ha, hσ]
      cases hmk : marks n (reg n) with
      | inl _ => exact hstep
      | inr z => have hz : 0 ≤ z := hjmp n (reg n) z hmk; linarith
  classical
  have hex : ∃ n : ℕ, t < τ (n + 1) := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hnonexp (t + 1)
    exact ⟨N, by rw [hτ_clk]; exact lt_of_lt_of_le (lt_add_one t) (hN (N + 1) (Nat.le_succ N))⟩
  let k := Nat.find hex
  have hle_t : τ k ≤ t := by
    cases hk0 : k with
    | zero => simp [τ, stepRec_zero]
    | succ m => exact not_lt.mp (Nat.find_min hex (m := m) (by omega))
  have hk : stepIdx env i w waits marks t = some k :=
    (stepIdx_eq_some_iff env i u₀ w waits marks t k).mpr ⟨hle_t, Nat.find_spec hex⟩
  rw [capitalPath_def, hk]; dsimp only
  rw [ha, hσ, ← add_tsub_cancel_of_le hle_t,
    affineDiffusionPath_add_shift 2 (-1) 1 u₀ hw (τ k) (t - τ k)]
  simpa only [add_tsub_cancel_of_le hle_t] using
    affineDiffusionPath_mono_c_u (a := 2) (σ := 1) (hc (reg k)) (hU_ind k)
      (shiftW (τ k) w) (t - τ k)

private lemma twoRegime_survivalProb_pos (env : RegimeEnv Bool) (ha : ∀ j, env.a j = 2)
    (hσ : ∀ j, env.sigma j = 1) (hc : ∀ j, -1 ≤ env.c j)
    (hdirac : ∀ j, env.jumpDist j = Measure.dirac 1) :
    ∀ i : Bool, ∃ u₀ > 0,
      0 < (canonicalRandomEnvModel env).survivalProb i u₀ := fun i ↦ by
  let m := canonicalRandomEnvModel env
  have : IsProbabilityMeasure m.P := m.isProb
  let Wneg := -m.W
  have hWneg := isFilteredPreBrownianReal_neg m.hW
  have hW_lt1 := hWneg.probReal_levelPassageTime_driftedBrownian_lt_top_lt_one_of_neg
    (fun p ↦ (m.W_cont p).neg) (fun p ↦ neg_eq_zero.mpr (m.W_zero p))
    (by norm_num : (-(3 / 4 : ℝ)) < 0) zero_lt_one
  let A_W : Set (PathSpace Bool) :=
    {p | levelPassageTime (driftedBrownian (-(3 / 4 : ℝ)) 1 Wneg) 1 p = ⊤}
  have hlt_meas : MeasurableSet
      {p | levelPassageTime (driftedBrownian (-(3 / 4 : ℝ)) 1 Wneg) 1 p < ⊤} :=
    measurableSet_lt (measurable_levelPassageTime (fun s ↦ measurable_driftedBrownian
      (-(3 / 4 : ℝ)) 1 (fun r ↦ ((m.hW.adapted r).mono (m.ℱ.le r) le_rfl).neg) s)
      (fun p ↦ continuous_driftedBrownian (-(3 / 4 : ℝ)) 1 (m.W_cont p).neg) 1) measurable_const
  have hA_W_pos : 0 < m.P.real A_W := by
    have hcompl : A_W =
        {p | levelPassageTime (driftedBrownian (-(3 / 4 : ℝ)) 1 Wneg) 1 p < ⊤}ᶜ := by
      ext p; simp [A_W, lt_top_iff_ne_top]
    rw [hcompl, measureReal_compl hlt_meas, probReal_univ]; linarith
  have hae_jmp : ∀ᵐ p ∂m.P,
      ∀ k : ℕ, ∀ j : Bool, ∀ z : ℝ, m.stepMark k j p = Sum.inr z → 0 ≤ z := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ ?_
    have hm_set : MeasurableSet (Sum.inr '' Iio (0 : ℝ) : Set (Bool ⊕ ℝ)) :=
      measurableSet_inr_image.mpr measurableSet_Iio
    have hsum0 : (∑ r ∈ Finset.univ.erase j,
        ENNReal.ofReal (m.env.qMatrix j r / totalEventRate m.env j) •
          Measure.dirac (Sum.inl r)) (Sum.inr '' Iio (0 : ℝ)) = 0 := by
      induction Finset.univ.erase j using Finset.induction_on with
      | empty => simp
      | @insert r s hr ih =>
        rw [Finset.sum_insert hr, add_apply, ih, add_zero, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hm_set, Set.indicator_of_notMem (by simp), mul_zero]
    have hnull_dir : env.jumpDist j (Iio 0) = 0 := by
      rw [hdirac j, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_notMem (not_lt.mpr zero_le_one)]
    have hset_null : m.P ((m.stepMark k j) ⁻¹' (Sum.inr '' Iio (0 : ℝ))) = 0 := by
      rw [← Measure.map_apply (m.measurable_stepMark k j) hm_set, (m.hasLaw_stepMark k j).map_eq,
        markMeasure_def, add_apply, hsum0, zero_add, smul_apply, smul_eq_mul,
        Measure.map_apply measurable_inr hm_set, show (Sum.inr : ℝ → Bool ⊕ ℝ) ⁻¹'
          (Sum.inr '' Iio (0 : ℝ)) = Iio 0 by ext z; simp,
        canonicalRandomEnvModel_env, hnull_dir, mul_zero]
    exact Filter.Eventually.mono (compl_mem_ae_iff.mpr hset_null) fun p hp z hz ↦ by
      by_contra hlt; push Not at hlt; exact hp ⟨z, hlt, hz.symm⟩
  let A_full : Set (PathSpace Bool) :=
    {p | Tendsto (fun n ↦ m.arrivalTime i n p) atTop atTop ∧
      ∀ k : ℕ, ∀ j : Bool, ∀ z : ℝ, m.stepMark k j p = Sum.inr z → 0 ≤ z}
  have hfull_ae : ∀ᵐ p ∂m.P, p ∈ A_full := (m.ae_tendsto_arrivalTime_atTop i).and hae_jmp
  let u₀ : ℝ := (4 / 3 : ℝ) * Real.exp 1 + 1
  refine ⟨u₀, by positivity, ?_⟩
  have hsub : A_W ∩ A_full ⊆ {p | m.ruinTime i u₀ p = ⊤} := by
    rintro p ⟨hWp, hnonexp, hjmp⟩
    dsimp only [mem_ofPred_eq]; rw [m.ruinTime_eq_top_iff]
    intro t
    have hE_low : ∀ s : ℝ≥0,
        Real.exp ((3 / 4 : ℝ) * (s : ℝ) - 1) ≤ affineExpFactorPath 2 1 (m.W · p) s := fun s ↦ by
      have htop := hittingAfter_eq_top_iff.mp hWp s bot_le
      simp only [driftedBrownian_apply, Pi.neg_apply, one_mul, mem_Ici, not_le, Wneg] at htop
      rw [affineExpFactorPath_apply]; exact Real.exp_le_exp.mpr (by linarith)
    have hint_ub :
        ∫ r in (0 : ℝ)..(t : ℝ), (affineExpFactorPath 2 1 (m.W · p) r.toNNReal)⁻¹ ≤
          (4 / 3 : ℝ) * Real.exp 1 := by
      have hcont_inv :
          Continuous (fun r : ℝ ↦ (affineExpFactorPath 2 1 (m.W · p) r.toNNReal)⁻¹) :=
        Continuous.inv₀ ((continuous_affineExpFactorPath 2 1 (m.W_cont p)).comp
          continuous_real_toNNReal) fun r ↦ (affineExpFactorPath_pos 2 1 (m.W · p) r.toNNReal).ne'
      let g : ℝ → ℝ := fun r ↦ Real.exp 1 * Real.exp (-(3 / 4 : ℝ) * r)
      have hg_int : IntervalIntegrable g volume 0 (t : ℝ) :=
        (by fun_prop : Continuous g).intervalIntegrable 0 (t : ℝ)
      have hmono := intervalIntegral.integral_mono_on t.coe_nonneg
        (hcont_inv.intervalIntegrable 0 (t : ℝ)) hg_int fun r hr ↦ by
          have hbd := hE_low r.toNNReal; rw [Real.coe_toNNReal r hr.1] at hbd
          have hinv := inv_anti₀ (Real.exp_pos _) hbd
          rwa [← Real.exp_neg, show -((3 / 4 : ℝ) * r - 1) = 1 + -(3 / 4 : ℝ) * r by ring,
            Real.exp_add] at hinv
      let F : ℝ → ℝ := fun r ↦ -(4 / 3 : ℝ) * Real.exp 1 * Real.exp (-(3 / 4 : ℝ) * r)
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) (t : ℝ), HasDerivAt F (g r) r := fun r _ ↦
        (((Real.hasDerivAt_exp (-(3 / 4 : ℝ) * r)).comp r ((hasDerivAt_id r).const_mul
          (-(3 / 4 : ℝ)))).const_mul (-(4 / 3 : ℝ) * Real.exp 1)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_int] at hmono
      have hFt : F (t : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le)
        (Real.exp_pos _).le
      have hF0 : F 0 = -(4 / 3 : ℝ) * Real.exp 1 := by simp [F]
      linarith
    have hdiff_pos : 0 < affineDiffusionPath 2 (-1) 1 u₀ (m.W · p) t := by
      rw [affineDiffusionPath_apply]
      exact mul_pos (affineExpFactorPath_pos 2 1 (m.W · p) t) (by dsimp [u₀]; linarith)
    have hle_cap := affineDiffusionPath_le_capitalPath env i u₀ (m.W_cont p) (m.W_zero p)
      (fun k j ↦ m.stepWait k j p) (fun k j ↦ m.stepMark k j p) ha hσ hc
      (by simpa only [m.arrivalTime_def] using hnonexp) (fun k j z hmk ↦ hjmp k j z hmk) t
    have hcap_eq : capitalPath env i u₀ (m.W · p) (fun k j ↦ m.stepWait k j p)
        (fun k j ↦ m.stepMark k j p) t = m.capitalProcess i u₀ t p := by
      rw [m.capitalProcess_def, canonicalRandomEnvModel_env]
    exact lt_of_lt_of_le hdiff_pos (hle_cap.trans_eq hcap_eq)
  have h_eq : m.P (A_W ∩ A_full) = m.P A_W := measure_congr (eventuallyEqSet_iff.mpr
    (hfull_ae.mono fun p hp ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp⟩⟩))
  rw [m.survivalProb_apply]
  exact lt_of_lt_of_le (by simpa [measureReal_def, h_eq] using hA_W_pos)
    (measureReal_mono hsub (measure_ne_top m.P _))

private def twoRegimeSampleEnv (cFalse : ℝ) : RegimeEnv Bool where
  qMatrix i j := if i = j then -1 else 1
  isMarkovGenerator := Matrix.isMarkovGenerator_iff.mpr
    ⟨(Matrix.isMetzler_iff_hasNonnegOffDiag _).mpr fun {i j} hij ↦ by simp [hij],
      fun i ↦ by cases i <;> simp⟩
  a _ := 2
  sigma _ := 1
  sigma_pos _ := zero_lt_one
  c b := if b then -1 else cFalse
  alpha _ := 1
  alpha_pos _ := zero_lt_one
  jumpDist _ := Measure.dirac 1
  isProb_jumpDist _ := inferInstance
  jumpDist_zero _ := by simp

/-- Non-vacuity witness for Section 5 (`thm_annuity_case`): a genuine two-regime (`Bool`) annuity
model with strictly positive off-diagonal switching rates, negative drifts `c_i < 0`, positive
unit jumps `jumpDist = dirac 1`, non-trivial survival `Φ_i(u₀) > 0`, `C^2(0, ∞)` regularity, and
satisfaction of the coupled 2-regime IDE system. -/
theorem exists_annuity_smooth_survival_witness :
    ∃ m : RandomEnvModel Bool (PathSpace Bool),
      (∀ i j : Bool, i ≠ j → 0 < m.env.qMatrix i j) ∧
      (∀ i : Bool, m.env.c i < 0) ∧
      (∀ i : Bool, m.env.jumpDist i = Measure.dirac 1) ∧
      (∀ i : Bool, m.env.jumpDist i (Iic 0) = 0) ∧
      (∀ i : Bool, ∃ u₀ > 0, 0 < m.survivalProb i u₀) ∧
      (∀ i : Bool, ContDiffOn ℝ 2 (m.survivalProb i) (Ioi 0)) ∧
      (∀ i : Bool, ∀ u ∈ Ioi (0 : ℝ),
        (1 / 2 : ℝ) * m.env.sigma i ^ 2 * u ^ 2 * deriv (deriv (m.survivalProb i)) u +
          (m.env.a i * u + m.env.c i) * deriv (m.survivalProb i) u +
          (∑ j : Bool, m.env.qMatrix i j * m.survivalProb j u) +
          m.env.alpha i * ∫ z,
            (Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ m.survivalProb i (u + z)) z -
              m.survivalProb i u) ∂(m.env.jumpDist i) = 0) := by
  let env := twoRegimeSampleEnv (-1); let m := canonicalRandomEnvModel env
  have hc : ∀ j : Bool, m.env.c j < 0 := fun j ↦ by
    rw [canonicalRandomEnvModel_env]; cases j <;> norm_num [env, twoRegimeSampleEnv]
  have hsupp : ∀ j : Bool, m.env.jumpDist j (Iic 0) = 0 := fun j ↦ by
    rw [canonicalRandomEnvModel_env]
    simp [env, twoRegimeSampleEnv, Measure.dirac_apply' _ measurableSet_Iic]
  refine ⟨m, fun i j hij ↦ by
      rw [canonicalRandomEnvModel_env]; simp [env, twoRegimeSampleEnv, hij],
    hc, fun _ ↦ by rw [canonicalRandomEnvModel_env]; rfl, hsupp,
    twoRegime_survivalProb_pos env (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun j ↦ by cases j <;> norm_num [env, twoRegimeSampleEnv]) (fun _ ↦ rfl),
    thm_annuity_case m hc hsupp, survivalProb_satisfies_ide_of_annuity m hc hsupp⟩

/-- Non-vacuity witness for Section 6 (`thm_mixed_case`): a genuine two-regime (`Bool`)
mixed-drift model with strictly positive switching rates, `σ_i² / 2 < a_i`, `c true < 0` and
`0 < c false`, `survZeroLimit true = 0`, non-trivial survival `Φ_i(u₀) > 0` in both regimes,
`C^2(0, ∞)` regularity, and satisfaction of the coupled 2-regime IDE system. -/
theorem exists_mixed_nontrivial_smooth_survival_witness :
    ∃ m : RandomEnvModel Bool (PathSpace Bool),
      (∀ i j : Bool, i ≠ j → 0 < m.env.qMatrix i j) ∧
      (∀ i : Bool, m.env.sigma i ^ 2 / 2 < m.env.a i) ∧
      m.env.c true < 0 ∧ 0 < m.env.c false ∧
      m.survZeroLimit true = 0 ∧
      (∀ i : Bool, ∃ u₀ > 0, 0 < m.survivalProb i u₀) ∧
      (∀ i : Bool, ContDiffOn ℝ 2 (m.survivalProb i) (Ioi 0)) ∧
      (∀ i : Bool, ∀ u ∈ Ioi (0 : ℝ),
        (1 / 2 : ℝ) * m.env.sigma i ^ 2 * u ^ 2 * deriv (deriv (m.survivalProb i)) u +
          (m.env.a i * u + m.env.c i) * deriv (m.survivalProb i) u +
          (∑ j : Bool, m.env.qMatrix i j * m.survivalProb j u) +
          m.env.alpha i * ∫ z,
            (Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ m.survivalProb i (u + z)) z -
              m.survivalProb i u) ∂(m.env.jumpDist i) = 0) := by
  let env := twoRegimeSampleEnv 1; let m := canonicalRandomEnvModel env
  have hct : m.env.c true < 0 := by
    rw [canonicalRandomEnvModel_env]; norm_num [env, twoRegimeSampleEnv]
  have hcf : 0 < m.env.c false := by
    rw [canonicalRandomEnvModel_env]; norm_num [env, twoRegimeSampleEnv]
  have hcond : ∀ j : Bool, (∀ z < 0, m.env.jumpDist j {z} = 0) ∨ m.survZeroLimit j = 0 :=
    fun j ↦ Or.inl fun z hz ↦ by
      rw [canonicalRandomEnvModel_env]
      simp [env, twoRegimeSampleEnv, Measure.dirac_apply' _ (measurableSet_singleton z),
        (by linarith : (1 : ℝ) ≠ z)]
  refine ⟨m, fun i j hij ↦ by
      rw [canonicalRandomEnvModel_env]; simp [env, twoRegimeSampleEnv, hij],
    fun i ↦ by rw [canonicalRandomEnvModel_env]; norm_num [env, twoRegimeSampleEnv],
    hct, hcf, survZeroLimit_eq_zero_of_neg_drift m true hct,
    twoRegime_survivalProb_pos env (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun b ↦ by cases b <;> norm_num [env, twoRegimeSampleEnv]) (fun _ ↦ rfl),
    thm_mixed_case m hcond, survivalProb_satisfies_ide m hcond⟩

end Witnesses

end Papers.arxiv_2608_06565
