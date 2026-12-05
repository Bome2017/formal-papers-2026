module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Yuchen Fang, Sen Na,
   "TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed
   Noise", arXiv:2609.30732, https://arxiv.org/abs/2609.30732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2609_30732.GlobalConvergence

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Constructive Algorithm 1 Trajectory Generator and Heavy-Tailed Infinite-Variance Law

Constructs a general Algorithm 1 (`TR-SSQP`) Cauchy-point trajectory generator `cauchyTrajectory`
for smooth equality-constrained stochastic optimization problems, proves automatic pathwise
constraint boundedness for globally `C^{1,1}` nonlinear constraints when `a₁ > 1 / 2`, and
constructs an explicit symmetric heavy-tailed probability law `heavyTailLaw` on `ℝ` with finite
`p = 3 / 2` absolute moment and **infinite second moment** (`arXiv:2609.30732`).

## Main declarations

* **General Algorithm 1 Cauchy-point trajectory constructor**:
  `Papers.arxiv_2609_30732.isFractionalCauchyDecrease_tangentialCauchyPoint_of_le_one`,
  `Papers.arxiv_2609_30732.cauchyTrajectory`,
  `Papers.arxiv_2609_30732.norm_constraint_le_of_lipschitzOnWith`.
* **Symmetric heavy-tailed infinite-variance probability law (`p = 3 / 2`, `E[|ξ|²] = ∞`)**:
  `Papers.arxiv_2609_30732.heavyWeight`, `Papers.arxiv_2609_30732.heavyTailLaw`,
  `Papers.arxiv_2609_30732.isProbabilityMeasure_heavyTailLaw`,
  `Papers.arxiv_2609_30732.map_neg_heavyTailLaw`,
  `Papers.arxiv_2609_30732.integrable_and_integral_id_heavyTailLaw`,
  `Papers.arxiv_2609_30732.integral_id_heavyTailLaw`,
  `Papers.arxiv_2609_30732.integrable_rpow_three_halves_heavyTailLaw`,
  `Papers.arxiv_2609_30732.not_integrable_sq_heavyTailLaw`.

## Source correspondence

* Algorithm 1, Assumption 1, and
  Assumption 2 (`\label{ass:oracle}`, heavy-tailed infinite-variance regime `p ∈ (1, 2)`).

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal Gradient InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2609_30732

/-! ### 1. Constructive Algorithm 1 Cauchy-Point Trajectory Generator -/

section CauchyTrajectoryBuilder

/-- For every `η ≤ 1` and `0 ≤ Δt`, `tangentialCauchyPoint` satisfies
`IsFractionalCauchyDecrease η g B Z w Δt`. -/
theorem isFractionalCauchyDecrease_tangentialCauchyPoint_of_le_one {d m : ℕ}
    {η : ℝ} (hη : η ≤ 1) (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin (d - m)) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    IsFractionalCauchyDecrease η g B Z w Δt (tangentialCauchyPoint g B Z w Δt) := by
  rw [isFractionalCauchyDecrease_iff]
  have hcp := Optimization.isCauchyDecrease_cauchyPoint
    (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap
    (WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp)) hΔt
  refine ⟨by rw [tangentialCauchyPoint_def]; exact hcp.norm_le, ?_⟩
  have hnonpos : tangentialSubQuad g B Z w (tangentialCauchyPoint g B Z w Δt) ≤ 0 := by
    rw [tangentialSubQuad_def, tangentialCauchyPoint_def]
    exact hcp.nonpos
  nlinarith

private lemma continuous_mulVec_toLp {d m : ℕ} :
    Continuous (fun p : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) : EuclideanSpace ℝ (Fin m))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  dsimp only [mulVec, dotProduct]
  have hterm : ∀ j : Fin d,
      Continuous (fun p : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        p.1 i j * p.2.ofLp j) := fun j ↦
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hterm j).add ih

private lemma measurable_relaxationFactor {d : ℕ} (θ Δ : ℝ) :
    Measurable (relaxationFactor (d := d) θ Δ) := by
  classical
  have heq : relaxationFactor (d := d) θ Δ =
      fun v : EuclideanSpace ℝ (Fin d) ↦ if v = 0 then 1 else min (θ * Δ / ‖v‖) 1 :=
    funext (relaxationFactor_def θ Δ)
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.div continuous_norm.measurable).min measurable_const)

private lemma measurable_normalStep {d m : ℕ} (θ Δ : ℝ) :
    Measurable (fun p : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin m) ↦
      normalStep θ Δ p.1 p.2) := by
  have hGT : Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦ Gᵀ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hGGt : Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦ G * Gᵀ) :=
    TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk hGT)
  have hmat : Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦ -(Gᵀ * (G * Gᵀ)⁻¹)) :=
    (TauCeti.measurable_matrix_mul.comp
      (hGT.prodMk (TauCeti.measurable_matrix_inv.comp hGGt))).neg
  have hv : Measurable (fun p : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin m) ↦
      minNormNormalDir p.1 p.2) := by
    have heq : (fun p : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin m) ↦
        minNormNormalDir p.1 p.2) =
      fun p ↦ WithLp.toLp 2 ((-(p.1ᵀ * (p.1 * p.1ᵀ)⁻¹)) *ᵥ p.2.ofLp) := by
      funext p
      rw [minNormNormalDir_def, Matrix.neg_mulVec]
    rw [heq]
    exact continuous_mulVec_toLp.measurable.comp ((hmat.comp measurable_fst).prodMk measurable_snd)
  have hns : (fun p : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin m) ↦
      normalStep θ Δ p.1 p.2) =
    fun p ↦ relaxationFactor θ Δ (minNormNormalDir p.1 p.2) • minNormNormalDir p.1 p.2 :=
    funext fun p ↦ normalStep_def θ Δ p.1 p.2
  rw [hns]
  exact ((measurable_relaxationFactor θ Δ).comp hv).smul hv

private lemma measurable_cauchyPoint_matrix {d : ℕ} :
    Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      Optimization.cauchyPoint p.1.toEuclideanLin.toContinuousLinearMap p.2.1 p.2.2) := by
  classical
  let qForm : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ ⟪p.2.1, p.1.toEuclideanLin.toContinuousLinearMap p.2.1⟫_ℝ
  have hBp_cont : Continuous
      (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
        p.1.toEuclideanLin.toContinuousLinearMap p.2.1) :=
    continuous_mulVec_toLp.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hq_cont : Continuous qForm :=
    (continuous_fst.comp continuous_snd).inner hBp_cont
  have hS1 : MeasurableSet
      {p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ |
        0 < p.2.2 ∧ p.2.1 ≠ 0} :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).measurableSet.inter
      ((isOpen_compl_singleton).preimage (continuous_fst.comp continuous_snd)).measurableSet
  have hS2 : MeasurableSet
      {p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ |
        ‖p.2.1‖ ^ 3 ≤ p.2.2 * qForm p} :=
    (isClosed_le (((continuous_fst.comp continuous_snd).norm).pow 3)
      ((continuous_snd.comp continuous_snd).mul hq_cont)).measurableSet
  have hg_meas : Measurable
      (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2.1) :=
    (continuous_fst.comp continuous_snd).measurable
  have hΔ_meas : Measurable
      (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2.2) :=
    (continuous_snd.comp continuous_snd).measurable
  let br1 : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ -(‖p.2.1‖ ^ 2 / qForm p) • p.2.1
  let br2 : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ -(p.2.2 / ‖p.2.1‖) • p.2.1
  have hbr1 : Measurable br1 :=
    (((hg_meas.norm.pow_const 2).div hq_cont.measurable).neg).smul hg_meas
  have hbr2 : Measurable br2 :=
    ((hΔ_meas.div hg_meas.norm).neg).smul hg_meas
  have heq : (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      Optimization.cauchyPoint p.1.toEuclideanLin.toContinuousLinearMap p.2.1 p.2.2) =
    fun p ↦ @ite _ (0 < p.2.2 ∧ p.2.1 ≠ 0) (Classical.propDecidable _)
      (@ite _ (‖p.2.1‖ ^ 3 ≤ p.2.2 * qForm p) (Classical.propDecidable _) (br1 p) (br2 p))
      0 := by
    funext p
    rw [Optimization.cauchyPoint_def]
  rw [heq]
  exact Measurable.ite hS1 (Measurable.ite hS2 hbr1 hbr2) measurable_const

private noncomputable def cauchyStepState {d m : ℕ} {Ξ : Type*}
    (prob : EqualityConstrainedStochOpt d m Ξ) (sched : TrSsqpSchedule)
    {Ω : Type*} (x₀ mInit : EuclideanSpace ℝ (Fin d))
    (ξ : (k : ℕ) → Fin (scheduleBatch sched.N₀ sched.a₃ k) → Ω → Ξ)
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → (Ω → EuclideanSpace ℝ (Fin d)) × (Ω → EuclideanSpace ℝ (Fin d))
  | 0 =>
    let x_cur : Ω → EuclideanSpace ℝ (Fin d) := fun _ ↦ x₀
    let m_cur : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (1 - scheduleMomentum sched.ν₀ sched.a₂ 0) • mInit +
        scheduleMomentum sched.ν₀ sched.a₂ 0 •
          ((scheduleBatch sched.N₀ sched.a₃ 0 : ℝ)⁻¹ •
            ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ 0), prob.gradF (x_cur ω) (ξ 0 i ω))
    (x_cur, m_cur)
  | k + 1 =>
    let prev := cauchyStepState prob sched x₀ mInit ξ B k
    let x_prev := prev.1
    let m_prev := prev.2
    let Δ_k := scheduleRadius sched.Δ₀ sched.a₁ k
    let x_next : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      let G_k := jacobianMatrix prob.c (x_prev ω)
      let Z_k := canonicalNullSpaceBasis G_k
      let w_k := normalStep sched.θ Δ_k G_k (prob.c (x_prev ω))
      let Δt_k := tangentialRadius Δ_k w_k
      let u_k := tangentialCauchyPoint (m_prev ω) (B k ω) Z_k w_k Δt_k
      x_prev ω + w_k + WithLp.toLp 2 (Z_k *ᵥ u_k.ofLp)
    let m_next : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) • m_prev ω +
        scheduleMomentum sched.ν₀ sched.a₂ (k + 1) •
          ((scheduleBatch sched.N₀ sched.a₃ (k + 1) : ℝ)⁻¹ •
            ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ (k + 1)),
              prob.gradF (x_next ω) (ξ (k + 1) i ω))
    (x_next, m_next)

private lemma adapted_cauchyStepState {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : EqualityConstrainedStochOpt d m Ξ) (sched : TrSsqpSchedule)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (x₀ mInit : EuclideanSpace ℝ (Fin d))
    (ξ : (k : ℕ) → Fin (scheduleBatch sched.N₀ sched.a₃ k) → Ω → Ξ)
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    {κ₁ κ₂ : ℝ}
    (hc_meas : Measurable prob.c)
    (hG_meas : Measurable (jacobianMatrix prob.c))
    (hgradF_meas : Measurable (Function.uncurry prob.gradF))
    (hGram : ∀ x, HasGramBounds (jacobianMatrix prob.c x) κ₁ κ₂)
    (hξ_meas : ∀ k (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)), Measurable[ℱ (k + 1)] (ξ k i))
    (hB_meas : ∀ k, Measurable[ℱ (k + 1)] (B k)) :
    Adapted ℱ (fun k ↦ (cauchyStepState prob sched x₀ mInit ξ B k).1) := by
  have hGT_meas : Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦ Gᵀ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hGGt_inv_meas : Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦ (G * Gᵀ)⁻¹) :=
    TauCeti.measurable_matrix_inv.comp
      (TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk hGT_meas))
  have hP_alg_meas : Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦
      (1 : Matrix (Fin d) (Fin d) ℝ) - Gᵀ * (G * Gᵀ)⁻¹ * G) :=
    measurable_const.sub
      (TauCeti.measurable_matrix_mul.comp
        ((TauCeti.measurable_matrix_mul.comp (hGT_meas.prodMk hGGt_inv_meas)).prodMk measurable_id))
  have hrec : ∀ k : ℕ,
      Measurable[ℱ k] (cauchyStepState prob sched x₀ mInit ξ B k).1 ∧
        Measurable[ℱ (k + 1)] (cauchyStepState prob sched x₀ mInit ξ B k).2 := by
    intro k
    induction k with
    | zero =>
      dsimp only [cauchyStepState]
      refine ⟨@measurable_const _ _ _ (ℱ 0) x₀, ?_⟩
      have hx0_1 : Measurable[ℱ 1] (fun _ : Ω ↦ x₀) :=
        @measurable_const _ _ _ (ℱ 1) x₀
      have hsum_m : Measurable[ℱ 1] (fun ω ↦
          ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ 0),
            prob.gradF x₀ (ξ 0 i ω)) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          hgradF_meas.comp (hx0_1.prodMk (hξ_meas 0 i))
      exact (@measurable_const _ _ _ (ℱ 1)
          ((1 - scheduleMomentum sched.ν₀ sched.a₂ 0) • mInit)).add
        ((hsum_m.const_smul (scheduleBatch sched.N₀ sched.a₃ 0 : ℝ)⁻¹).const_smul
          (scheduleMomentum sched.ν₀ sched.a₂ 0))
    | succ k ih =>
      rcases ih with ⟨hx_k, hm_k⟩
      have hx_k1 : Measurable[ℱ (k + 1)]
          (cauchyStepState prob sched x₀ mInit ξ B k).1 :=
        hx_k.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      let x_prev := (cauchyStepState prob sched x₀ mInit ξ B k).1
      let m_prev := (cauchyStepState prob sched x₀ mInit ξ B k).2
      let Δ_k := scheduleRadius sched.Δ₀ sched.a₁ k
      have hGk_m : Measurable[ℱ (k + 1)] (fun ω ↦ jacobianMatrix prob.c (x_prev ω)) :=
        hG_meas.comp hx_k1
      have hck_m : Measurable[ℱ (k + 1)] (fun ω ↦ prob.c (x_prev ω)) :=
        hc_meas.comp hx_k1
      have hwk_m : Measurable[ℱ (k + 1)] (fun ω ↦
          normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω)) (prob.c (x_prev ω))) :=
        (measurable_normalStep sched.θ Δ_k).comp (hGk_m.prodMk hck_m)
      have hΔtk_m : Measurable[ℱ (k + 1)] (fun ω ↦
          tangentialRadius Δ_k
            (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω)) (prob.c (x_prev ω)))) := by
        have heq_t : (fun ω ↦ tangentialRadius Δ_k
              (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω)) (prob.c (x_prev ω)))) =
            (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (Δ_k ^ 2 - ‖w‖ ^ 2)) ∘
              fun ω ↦ normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω))
                (prob.c (x_prev ω)) :=
          funext fun ω ↦ tangentialRadius_def Δ_k _
        rw [heq_t]
        have hsq : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
            Real.sqrt (Δ_k ^ 2 - ‖w‖ ^ 2)) :=
          Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
        exact hsq.measurable.comp hwk_m
      have hPk_m : Measurable[ℱ (k + 1)] (fun ω ↦
          kerProjector (jacobianMatrix prob.c (x_prev ω))) := by
        have heq_P : (fun ω ↦ kerProjector (jacobianMatrix prob.c (x_prev ω))) =
            fun ω ↦ (1 : Matrix (Fin d) (Fin d) ℝ) -
              (jacobianMatrix prob.c (x_prev ω))ᵀ *
                (jacobianMatrix prob.c (x_prev ω) * (jacobianMatrix prob.c (x_prev ω))ᵀ)⁻¹ *
                jacobianMatrix prob.c (x_prev ω) := by
          funext ω
          exact kerProjector_eq_one_sub_transpose_mul_inv_mul
            (injective_transpose_mulVec_of_hasGramBounds (hGram (x_prev ω)))
        rw [heq_P]
        exact hP_alg_meas.comp hGk_m
      have hgf_m : Measurable[ℱ (k + 1)] (fun ω ↦
          WithLp.toLp 2 (kerProjector (jacobianMatrix prob.c (x_prev ω)) *ᵥ
            (m_prev ω + WithLp.toLp 2 (B k ω *ᵥ
              (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω))
                (prob.c (x_prev ω))).ofLp)).ofLp)) :=
        continuous_mulVec_toLp.measurable.comp
          (hPk_m.prodMk (hm_k.add (continuous_mulVec_toLp.measurable.comp
            ((hB_meas k).prodMk hwk_m))))
      have htk_m : Measurable[ℱ (k + 1)] (fun ω ↦
          primalTangentialCauchyStep (m_prev ω) (B k ω)
            (jacobianMatrix prob.c (x_prev ω))
            (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω)) (prob.c (x_prev ω)))
            (tangentialRadius Δ_k
              (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω))
                (prob.c (x_prev ω))))) := by
        have heq_pt : (fun ω ↦ primalTangentialCauchyStep (m_prev ω) (B k ω)
              (jacobianMatrix prob.c (x_prev ω))
              (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω)) (prob.c (x_prev ω)))
              (tangentialRadius Δ_k
                (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω))
                  (prob.c (x_prev ω))))) =
            (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
              Optimization.cauchyPoint p.1.toEuclideanLin.toContinuousLinearMap p.2.1 p.2.2) ∘
              fun ω ↦ (B k ω,
                (WithLp.toLp 2 (kerProjector (jacobianMatrix prob.c (x_prev ω)) *ᵥ
                  (m_prev ω + WithLp.toLp 2 (B k ω *ᵥ
                    (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω))
                      (prob.c (x_prev ω))).ofLp)).ofLp),
                tangentialRadius Δ_k
                  (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω))
                    (prob.c (x_prev ω))))) :=
          funext fun ω ↦ primalTangentialCauchyStep_def _ _ _ _ _
        rw [heq_pt]
        exact measurable_cauchyPoint_matrix.comp ((hB_meas k).prodMk (hgf_m.prodMk hΔtk_m))
      have hx_succ_eq : (cauchyStepState prob sched x₀ mInit ξ B (k + 1)).1 =
          fun ω ↦ x_prev ω +
            normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω)) (prob.c (x_prev ω)) +
            primalTangentialCauchyStep (m_prev ω) (B k ω)
              (jacobianMatrix prob.c (x_prev ω))
              (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω)) (prob.c (x_prev ω)))
              (tangentialRadius Δ_k
                (normalStep sched.θ Δ_k (jacobianMatrix prob.c (x_prev ω))
                  (prob.c (x_prev ω)))) := by
        funext ω
        dsimp only [cauchyStepState, x_prev, m_prev, Δ_k]
        rw [mulVec_tangentialCauchyPoint_eq_primalTangentialCauchyStep _ _
          (isNullSpaceBasis_canonicalNullSpaceBasis (hGram (x_prev ω)))]
      have hx_next_m : Measurable[ℱ (k + 1)]
          (cauchyStepState prob sched x₀ mInit ξ B (k + 1)).1 := by
        rw [hx_succ_eq]
        exact (hx_k1.add hwk_m).add htk_m
      refine ⟨hx_next_m, ?_⟩
      have hx_next_k2 : Measurable[ℱ (k + 2)]
          (cauchyStepState prob sched x₀ mInit ξ B (k + 1)).1 :=
        hx_next_m.mono (ℱ.mono (Nat.le_succ (k + 1))) le_rfl
      have hm_prev_k2 : Measurable[ℱ (k + 2)] m_prev :=
        hm_k.mono (ℱ.mono (Nat.le_succ (k + 1))) le_rfl
      have hsum_m : Measurable[ℱ (k + 2)] (fun ω ↦
          ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ (k + 1)),
            prob.gradF ((cauchyStepState prob sched x₀ mInit ξ B (k + 1)).1 ω)
              (ξ (k + 1) i ω)) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          hgradF_meas.comp (hx_next_k2.prodMk (hξ_meas (k + 1) i))
      change Measurable[ℱ (k + 2)] (fun ω ↦
        (1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) • m_prev ω +
          scheduleMomentum sched.ν₀ sched.a₂ (k + 1) •
            ((scheduleBatch sched.N₀ sched.a₃ (k + 1) : ℝ)⁻¹ •
              ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ (k + 1)),
                prob.gradF ((cauchyStepState prob sched x₀ mInit ξ B (k + 1)).1 ω)
                  (ξ (k + 1) i ω)))
      exact (hm_prev_k2.const_smul (1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1))).add
        ((hsum_m.const_smul (scheduleBatch sched.N₀ sched.a₃ (k + 1) : ℝ)⁻¹).const_smul
          (scheduleMomentum sched.ν₀ sched.a₂ (k + 1)))
  intro k
  exact (hrec k).1

/-- **Constructive TR-SSQP Cauchy-point trajectory generator**:
given any smooth equality-constrained stochastic problem `prob` whose Jacobian satisfies global
Gram bounds `HasGramBounds (jacobianMatrix prob.c x) κ₁ κ₂`, any `TrSsqpSchedule`, any
`ℱ (k + 1)`-measurable sample array `ξ` and Hessian approximations `B`, and any initial pair
`(x₀, mInit)`, produces a valid `TrSsqpTrajectory prob sched Ω μ ℱ` using
`canonicalNullSpaceBasis` and `tangentialCauchyPoint`. -/
noncomputable def cauchyTrajectory {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : EqualityConstrainedStochOpt d m Ξ) (sched : TrSsqpSchedule)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (x₀ mInit : EuclideanSpace ℝ (Fin d))
    (ξ : (k : ℕ) → Fin (scheduleBatch sched.N₀ sched.a₃ k) → Ω → Ξ)
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    {κ₁ κ₂ : ℝ}
    (hc_meas : Measurable prob.c)
    (hG_meas : Measurable (jacobianMatrix prob.c))
    (hgradF_meas : Measurable (Function.uncurry prob.gradF))
    (hGram : ∀ x, HasGramBounds (jacobianMatrix prob.c x) κ₁ κ₂)
    (hξ_meas : ∀ k (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)), Measurable[ℱ (k + 1)] (ξ k i))
    (hB_meas : ∀ k, Measurable[ℱ (k + 1)] (B k)) :
    TrSsqpTrajectory prob sched Ω μ ℱ where
  x₀ := x₀
  mInit := mInit
  ξ := ξ
  B := B
  x k := (cauchyStepState prob sched x₀ mInit ξ B k).1
  mVec k := (cauchyStepState prob sched x₀ mInit ξ B k).2
  Z k ω := canonicalNullSpaceBasis
    (jacobianMatrix prob.c ((cauchyStepState prob sched x₀ mInit ξ B k).1 ω))
  u k ω :=
    let xk := (cauchyStepState prob sched x₀ mInit ξ B k).1 ω
    let mk := (cauchyStepState prob sched x₀ mInit ξ B k).2 ω
    let G_k := jacobianMatrix prob.c xk
    let Z_k := canonicalNullSpaceBasis G_k
    let Δ_k := scheduleRadius sched.Δ₀ sched.a₁ k
    let w_k := normalStep sched.θ Δ_k G_k (prob.c xk)
    tangentialCauchyPoint mk (B k ω) Z_k w_k (tangentialRadius Δ_k w_k)
  x_zero _ := rfl
  adapted_x := adapted_cauchyStepState prob sched ℱ x₀ mInit ξ B
    hc_meas hG_meas hgradF_meas hGram hξ_meas hB_meas
  isNullSpaceBasis_Z _ _ := isNullSpaceBasis_canonicalNullSpaceBasis (hGram _)
  mVec_zero _ := rfl
  mVec_succ _ _ := rfl
  isFractionalCauchyDecrease_u k ω := by
    let xk := (cauchyStepState prob sched x₀ mInit ξ B k).1 ω
    let Δ_k := scheduleRadius sched.Δ₀ sched.a₁ k
    let w_k := normalStep sched.θ Δ_k (jacobianMatrix prob.c xk) (prob.c xk)
    have h1θ : 0 ≤ Real.sqrt (1 - sched.θ ^ 2) * Δ_k :=
      mul_nonneg (Real.sqrt_nonneg _) (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le
    have hΔt_nn : 0 ≤ tangentialRadius Δ_k w_k :=
      h1θ.trans (tangentialRadius_bounds sched.hθ_pos sched.hθ_lt
        (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k) _ _).1
    exact isFractionalCauchyDecrease_tangentialCauchyPoint_of_le_one sched.hη_le _ _ _ _ hΔt_nn
  x_succ _ _ := rfl

@[simp]
theorem cauchyTrajectory_x₀ {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : EqualityConstrainedStochOpt d m Ξ) (sched : TrSsqpSchedule)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (x₀ mInit : EuclideanSpace ℝ (Fin d))
    (ξ : (k : ℕ) → Fin (scheduleBatch sched.N₀ sched.a₃ k) → Ω → Ξ)
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) {κ₁ κ₂ : ℝ}
    (hc_meas : Measurable prob.c) (hG_meas : Measurable (jacobianMatrix prob.c))
    (hgradF_meas : Measurable (Function.uncurry prob.gradF))
    (hGram : ∀ x, HasGramBounds (jacobianMatrix prob.c x) κ₁ κ₂)
    (hξ_meas : ∀ k (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)), Measurable[ℱ (k + 1)] (ξ k i))
    (hB_meas : ∀ k, Measurable[ℱ (k + 1)] (B k)) :
    (cauchyTrajectory prob sched μ ℱ x₀ mInit ξ B
      hc_meas hG_meas hgradF_meas hGram hξ_meas hB_meas).x₀ = x₀ := by rfl

@[simp]
theorem cauchyTrajectory_ξ {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : EqualityConstrainedStochOpt d m Ξ) (sched : TrSsqpSchedule)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (x₀ mInit : EuclideanSpace ℝ (Fin d))
    (ξ : (k : ℕ) → Fin (scheduleBatch sched.N₀ sched.a₃ k) → Ω → Ξ)
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) {κ₁ κ₂ : ℝ}
    (hc_meas : Measurable prob.c) (hG_meas : Measurable (jacobianMatrix prob.c))
    (hgradF_meas : Measurable (Function.uncurry prob.gradF))
    (hGram : ∀ x, HasGramBounds (jacobianMatrix prob.c x) κ₁ κ₂)
    (hξ_meas : ∀ k (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)), Measurable[ℱ (k + 1)] (ξ k i))
    (hB_meas : ∀ k, Measurable[ℱ (k + 1)] (B k)) :
    (cauchyTrajectory prob sched μ ℱ x₀ mInit ξ B
      hc_meas hG_meas hgradF_meas hGram hξ_meas hB_meas).ξ = ξ := by rfl

@[simp]
theorem cauchyTrajectory_B {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : EqualityConstrainedStochOpt d m Ξ) (sched : TrSsqpSchedule)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (x₀ mInit : EuclideanSpace ℝ (Fin d))
    (ξ : (k : ℕ) → Fin (scheduleBatch sched.N₀ sched.a₃ k) → Ω → Ξ)
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) {κ₁ κ₂ : ℝ}
    (hc_meas : Measurable prob.c) (hG_meas : Measurable (jacobianMatrix prob.c))
    (hgradF_meas : Measurable (Function.uncurry prob.gradF))
    (hGram : ∀ x, HasGramBounds (jacobianMatrix prob.c x) κ₁ κ₂)
    (hξ_meas : ∀ k (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)), Measurable[ℱ (k + 1)] (ξ k i))
    (hB_meas : ∀ k, Measurable[ℱ (k + 1)] (B k)) :
    (cauchyTrajectory prob sched μ ℱ x₀ mInit ξ B
      hc_meas hG_meas hgradF_meas hGram hξ_meas hB_meas).B = B := by rfl

/-- **Pathwise constraint boundedness for globally `C^{1,1}` nonlinear constraints**:
if `prob.c` has `L_G`-Lipschitz Jacobian on `Set.univ` with global Gram bounds and
`1 / 2 < sched.a₁`, then along any `TrSsqpTrajectory`, `‖prob.c (traj.x k ω)‖` is uniformly
bounded across all iterations `k` and sample paths `ω` by
`‖prob.c traj.x₀‖ + ((L_G : ℝ) / 2) * ∑' j : ℕ, scheduleRadius sched.Δ₀ sched.a₁ j ^ 2`. -/
theorem norm_constraint_le_of_lipschitzOnWith {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {L_G : ℝ≥0} {κ₁_G κ₂_G : ℝ}
    (hc_diff : ∀ z : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ prob.c z)
    (hc_lip : LipschitzOnWith L_G (fderiv ℝ prob.c) Set.univ)
    (hGram : ∀ z : EuclideanSpace ℝ (Fin d), HasGramBounds (jacobianMatrix prob.c z) κ₁_G κ₂_G)
    (ha₁ : 1 / 2 < sched.a₁) (k : ℕ) (ω : Ω) :
    ‖prob.c (traj.x k ω)‖ ≤
      ‖prob.c traj.x₀‖ +
        ((L_G : ℝ) / 2) * ∑' j : ℕ, scheduleRadius sched.Δ₀ sched.a₁ j ^ 2 := by
  have hsum_sq : Summable (fun j : ℕ ↦ scheduleRadius sched.Δ₀ sched.a₁ j ^ 2) :=
    summable_scheduleRadius_sq (Δ₀ := sched.Δ₀) ha₁
  have hfin : ‖prob.c (traj.x k ω)‖ ≤
      ‖prob.c traj.x₀‖ +
        ((L_G : ℝ) / 2) * ∑ j ∈ Finset.range k, scheduleRadius sched.Δ₀ sched.a₁ j ^ 2 := by
    induction k with
    | zero =>
      rw [traj.x_zero ω, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    | succ k ih =>
      let x_k := traj.x k ω
      let dx_k := traj.fullStep k ω
      let G_k := jacobianMatrix prob.c x_k
      let Δ_k := scheduleRadius sched.Δ₀ sched.a₁ k
      have hx_succ : traj.x (k + 1) ω = x_k + (1 : ℝ) • dx_k := by
        rw [one_smul, traj.x_succ]
        dsimp only [x_k, dx_k]
        rw [traj.fullStep_def]
        abel
      have hdx_sq : ‖dx_k‖ ^ 2 ≤ Δ_k ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le).mpr
          (traj.norm_fullStep_le k ω)
      have hc_tay := Optimization.norm_sub_fderiv_le_of_lipschitzOnWith_fderiv convex_univ
        zero_le_one (Set.mem_univ x_k) (Set.mem_univ (x_k + (1 : ℝ) • dx_k))
        (fun z _ ↦ hc_diff z) hc_lip
      rw [← hx_succ, one_smul, one_pow, mul_one,
        ← jacobianMatrix_mulVec_toLp prob.c x_k dx_k] at hc_tay
      have htri := norm_add_le
        (prob.c (traj.x (k + 1) ω) - prob.c x_k - WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp))
        (prob.c x_k + WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp))
      have hsum_eq :
          prob.c (traj.x (k + 1) ω) - prob.c x_k - WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp) +
              (prob.c x_k + WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp)) =
            prob.c (traj.x (k + 1) ω) := by abel
      rw [hsum_eq] at htri
      have hlin_nonpos :
          ‖prob.c x_k + WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp)‖ - ‖prob.c x_k‖ ≤ 0 := by
        dsimp only [dx_k]
        rw [traj.fullStep_def]
        exact norm_add_mulVec_fullStep_sub_norm_nonpos sched.hθ_pos
          (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k)
          (injective_transpose_mulVec_of_hasGramBounds (hGram x_k))
          (traj.isNullSpaceBasis_Z k ω) (prob.c x_k) (traj.u k ω)
      have hL : ((L_G : ℝ) / 2) * ‖dx_k‖ ^ 2 ≤ ((L_G : ℝ) / 2) * Δ_k ^ 2 :=
        mul_le_mul_of_nonneg_left hdx_sq (by positivity)
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have hpart : ∑ j ∈ Finset.range k, scheduleRadius sched.Δ₀ sched.a₁ j ^ 2 ≤
      ∑' j : ℕ, scheduleRadius sched.Δ₀ sched.a₁ j ^ 2 :=
    hsum_sq.sum_le_tsum (Finset.range k) (fun j _ ↦ sq_nonneg _)
  have hmul : ((L_G : ℝ) / 2) * ∑ j ∈ Finset.range k, scheduleRadius sched.Δ₀ sched.a₁ j ^ 2 ≤
      ((L_G : ℝ) / 2) * ∑' j : ℕ, scheduleRadius sched.Δ₀ sched.a₁ j ^ 2 :=
    mul_le_mul_of_nonneg_left hpart (div_nonneg L_G.coe_nonneg zero_le_two)
  linarith

end CauchyTrajectoryBuilder

/-! ### 2. Symmetric Heavy-Tailed Infinite-Variance Probability Law (`p = 3 / 2`) -/

section HeavyTailedLaw

/-- Telescoping tail weight `q_n = (1 / 2) * (1 / (n + 1)² - 1 / (n + 2)²)` (`~ (n + 1)⁻³`). -/
noncomputable def heavyWeight (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2)

theorem heavyWeight_def (n : ℕ) :
    heavyWeight n = (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) := by rfl

theorem heavyWeight_pos (n : ℕ) : 0 < heavyWeight n := by
  rw [heavyWeight_def]
  have hlt : ((n : ℝ) + 1) ^ 2 < ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiv : 1 / ((n : ℝ) + 2) ^ 2 < 1 / ((n : ℝ) + 1) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) hlt
  linarith

theorem two_mul_heavyWeight_le (n : ℕ) :
    2 * heavyWeight n ≤ 3 / ((n : ℝ) + 1) ^ 3 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have heq : 2 * heavyWeight n =
      (2 * (n : ℝ) + 3) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
    rw [heavyWeight_def]
    field_simp [hn1.ne', hn2.ne']
    ring
  rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem lower_bound_two_mul_heavyWeight_mul_sq (n : ℕ) :
    1 / (2 * ((n : ℝ) + 2)) ≤ 2 * heavyWeight n * ((n : ℝ) + 1) ^ 2 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have heq : 2 * heavyWeight n * ((n : ℝ) + 1) ^ 2 = (2 * (n : ℝ) + 3) / ((n : ℝ) + 2) ^ 2 := by
    rw [heavyWeight_def]
    field_simp [hn1.ne', hn2.ne']
    ring
  rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem hasSum_two_mul_heavyWeight : HasSum (fun n : ℕ ↦ 2 * heavyWeight n) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ (mul_pos zero_lt_two (heavyWeight_pos n)).le) 1).mpr ?_
  have hsum : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, 2 * heavyWeight n = 1 - 1 / ((N : ℝ) + 1) ^ 2 := fun N ↦ by
    have hcongr : ∑ n ∈ Finset.range N, 2 * heavyWeight n =
        ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) ^ 2 - 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [heavyWeight_def]
      push_cast
      ring
    rw [hcongr, Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) N]
    norm_num
  simp_rw [hsum]
  have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have hp : Summable (polyStepSize 1 1 2) :=
      (summable_polyStepSize_iff one_pos one_pos).mpr one_lt_two
    refine hp.tendsto_atTop_zero.congr fun N ↦ ?_
    rw [polyStepSize_apply, Real.rpow_two]
  simpa only [sub_zero] using tendsto_const_nhds.sub hinv

/-- Symmetric discrete heavy-tailed law on `ℝ` placing mass `heavyWeight n` at `±(n + 1)`
for each `n : ℕ`. -/
noncomputable def heavyTailLaw : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal (heavyWeight n) •
      (Measure.dirac ((n : ℝ) + 1) + Measure.dirac (-((n : ℝ) + 1)))

instance isProbabilityMeasure_heavyTailLaw : IsProbabilityMeasure heavyTailLaw where
  measure_univ := by
    rw [heavyTailLaw, Measure.sum_apply_of_countable]
    have hterm : ∀ n : ℕ,
        (ENNReal.ofReal (heavyWeight n) •
          (Measure.dirac ((n : ℝ) + 1) + Measure.dirac (-((n : ℝ) + 1)))) Set.univ =
        ENNReal.ofReal (2 * heavyWeight n) := fun n ↦ by
      simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul]
      rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (heavyWeight_pos n).le, mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (mul_pos zero_lt_two (heavyWeight_pos n)).le)
      hasSum_two_mul_heavyWeight.summable, hasSum_two_mul_heavyWeight.tsum_eq, ENNReal.ofReal_one]

/-- Exact symmetry `heavyTailLaw.map Neg.neg = heavyTailLaw`. -/
theorem map_neg_heavyTailLaw : heavyTailLaw.map Neg.neg = heavyTailLaw := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, heavyTailLaw,
    Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_apply, add_apply]
  congr 1
  rw [← Measure.map_apply measurable_neg hs, Measure.map_dirac' measurable_neg,
    ← Measure.map_apply measurable_neg hs, Measure.map_dirac' measurable_neg, neg_neg, add_comm]

private lemma lintegral_abs_rpow_heavyTailLaw {r : ℝ} :
    ∫⁻ z : ℝ, ENNReal.ofReal (|z| ^ r) ∂heavyTailLaw =
      ∑' n : ℕ, ENNReal.ofReal (2 * heavyWeight n * ((n : ℝ) + 1) ^ r) := by
  have hm : Measurable (fun z : ℝ ↦ ENNReal.ofReal (|z| ^ r)) :=
    ((continuous_abs.measurable).pow_const r).ennreal_ofReal
  rw [heavyTailLaw, lintegral_sum_measure]
  refine tsum_congr fun n ↦ ?_
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  rw [lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac' _ hm, lintegral_dirac' _ hm]
  rw [abs_neg, abs_of_pos hn1]
  have htwo : ENNReal.ofReal (((n : ℝ) + 1) ^ r) + ENNReal.ofReal (((n : ℝ) + 1) ^ r) =
      ENNReal.ofReal (2 * ((n : ℝ) + 1) ^ r) := by
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hn1.le r) (Real.rpow_nonneg hn1.le r)]
    ring_nf
  rw [htwo, smul_eq_mul, ← ENNReal.ofReal_mul (heavyWeight_pos n).le]
  exact congrArg ENNReal.ofReal (by ring)

/-- Finite `L¹` first moment and zero mean `∫ z, z ∂heavyTailLaw = 0`. -/
theorem integrable_and_integral_id_heavyTailLaw :
    Integrable id heavyTailLaw ∧ ∫ z : ℝ, z ∂heavyTailLaw = 0 := by
  have hsum_dom : Summable (fun n : ℕ ↦ 3 / ((n : ℝ) + 1) ^ 2) := by
    have hp : Summable (polyStepSize 3 1 2) :=
      (summable_polyStepSize_iff (by norm_num) one_pos).mpr one_lt_two
    refine hp.congr fun n ↦ ?_
    rw [polyStepSize_apply, Real.rpow_two]
  have hsum1 : Summable (fun n : ℕ ↦ 2 * heavyWeight n * ((n : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_pos zero_lt_two (heavyWeight_pos n)).le (by positivity))
      (fun n ↦ ?_) hsum_dom
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    calc 2 * heavyWeight n * ((n : ℝ) + 1)
        ≤ (3 / ((n : ℝ) + 1) ^ 3) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (two_mul_heavyWeight_le n) hn1.le
      _ = 3 / ((n : ℝ) + 1) ^ 2 := by field_simp [hn1.ne']
  have hint : Integrable id heavyTailLaw := by
    rw [← integrable_norm_iff measurable_id.aestronglyMeasurable]
    refine ⟨continuous_norm.measurable.aestronglyMeasurable, (hasFiniteIntegral_def _ _).mpr ?_⟩
    dsimp only [id_eq]
    have heq : (∫⁻ z : ℝ, ‖(‖z‖ : ℝ)‖ₑ ∂heavyTailLaw) =
        ∫⁻ z : ℝ, ENNReal.ofReal (|z| ^ (1 : ℝ)) ∂heavyTailLaw := by
      refine lintegral_congr fun z ↦ ?_
      rw [Real.eNorm_eq_ofReal (norm_nonneg z), Real.norm_eq_abs, Real.rpow_one]
    rw [heq, lintegral_abs_rpow_heavyTailLaw]
    simp_rw [Real.rpow_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (mul_pos zero_lt_two (heavyWeight_pos n)).le (by positivity)) hsum1]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hneg : ∫ z : ℝ, z ∂heavyTailLaw = -(∫ z : ℝ, z ∂heavyTailLaw) := by
    conv_lhs => rw [← map_neg_heavyTailLaw]
    rw [integral_map (f := fun z : ℝ ↦ z) measurable_neg.aemeasurable
      measurable_id.aestronglyMeasurable, integral_neg]
  linarith

theorem integral_id_heavyTailLaw : ∫ z : ℝ, z ∂heavyTailLaw = 0 :=
  integrable_and_integral_id_heavyTailLaw.2

/-- Finite and strictly positive `p = 3 / 2` absolute moment under `heavyTailLaw`. -/
theorem integrable_rpow_three_halves_heavyTailLaw :
    Integrable (fun z : ℝ ↦ |z| ^ (3 / 2 : ℝ)) heavyTailLaw ∧
      0 < ∫ z : ℝ, |z| ^ (3 / 2 : ℝ) ∂heavyTailLaw := by
  have hsum_dom : Summable (fun n : ℕ ↦ 3 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
    ((summable_polyStepSize_iff (c := 3) (γ := 1) (p := 3 / 2)
      (by norm_num) one_pos).mpr (by norm_num)).congr
      fun n ↦ polyStepSize_apply 3 1 (3 / 2) n
  have hsum_p : Summable (fun n : ℕ ↦ 2 * heavyWeight n * ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_pos zero_lt_two (heavyWeight_pos n)).le (by positivity))
      (fun n ↦ ?_) hsum_dom
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc 2 * heavyWeight n * ((n : ℝ) + 1) ^ (3 / 2 : ℝ)
        ≤ (3 / ((n : ℝ) + 1) ^ 3) * ((n : ℝ) + 1) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (two_mul_heavyWeight_le n) (by positivity)
      _ = 3 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_natCast ((n : ℝ) + 1) 3,
            div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← Real.rpow_add hn1]
          exact congrArg (3 * ((n : ℝ) + 1) ^ ·) (by norm_num)
  have hm : Measurable (fun z : ℝ ↦ |z| ^ (3 / 2 : ℝ)) :=
    continuous_abs.measurable.pow_const (3 / 2 : ℝ)
  have hint : Integrable (fun z : ℝ ↦ |z| ^ (3 / 2 : ℝ)) heavyTailLaw := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_def _ _).mpr ?_⟩
    have heq : (∫⁻ z : ℝ, ‖|z| ^ (3 / 2 : ℝ)‖ₑ ∂heavyTailLaw) =
        ∫⁻ z : ℝ, ENNReal.ofReal (|z| ^ (3 / 2 : ℝ)) ∂heavyTailLaw := by
      refine lintegral_congr fun z ↦ ?_
      exact Real.eNorm_eq_ofReal (by positivity)
    rw [heq, lintegral_abs_rpow_heavyTailLaw,
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (mul_pos zero_lt_two (heavyWeight_pos n)).le (by positivity)) hsum_p]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ by positivity)
  rw [lintegral_abs_rpow_heavyTailLaw] at hofReal
  have h0_pos : 0 < ENNReal.ofReal (2 * heavyWeight 0 * (((0 : ℕ) : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
    ENNReal.ofReal_pos.mpr (mul_pos (mul_pos zero_lt_two (heavyWeight_pos 0)) (by positivity))
  have htsum_pos : 0 < ∑' n : ℕ,
      ENNReal.ofReal (2 * heavyWeight n * ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
    h0_pos.trans_le
      (le_tsum (fun n : ℕ ↦ ENNReal.ofReal (2 * heavyWeight n * ((n : ℝ) + 1) ^ (3 / 2 : ℝ))) 0)
  rw [← hofReal] at htsum_pos
  exact ENNReal.ofReal_pos.mp htsum_pos

/-- **Infinite second moment**: `z ↦ |z| ^ 2` is NOT integrable under `heavyTailLaw`. -/
theorem not_integrable_sq_heavyTailLaw :
    ¬ Integrable (fun z : ℝ ↦ |z| ^ (2 : ℝ)) heavyTailLaw := by
  intro hint
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ by positivity)
  rw [lintegral_abs_rpow_heavyTailLaw] at hofReal
  have hfin : (∑' n : ℕ, ENNReal.ofReal (2 * heavyWeight n * ((n : ℝ) + 1) ^ (2 : ℝ))) < ∞ := by
    rw [← hofReal]
    exact ENNReal.ofReal_lt_top
  have hsum_sq : Summable (fun n : ℕ ↦ 2 * heavyWeight n * ((n : ℝ) + 1) ^ 2) := by
    refine summable_of_sum_range_le
      (fun n ↦ mul_nonneg (mul_pos zero_lt_two (heavyWeight_pos n)).le (sq_nonneg _))
      (c := (∑' n : ℕ, ENNReal.ofReal (2 * heavyWeight n * ((n : ℝ) + 1) ^ (2 : ℝ))).toReal)
      fun N ↦ ?_
    have hle : ENNReal.ofReal (∑ n ∈ Finset.range N, 2 * heavyWeight n * ((n : ℝ) + 1) ^ 2) ≤
        ∑' n : ℕ, ENNReal.ofReal (2 * heavyWeight n * ((n : ℝ) + 1) ^ (2 : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦
        mul_nonneg (mul_pos zero_lt_two (heavyWeight_pos n)).le (sq_nonneg _)]
      simp_rw [← Real.rpow_two]
      exact sum_le_tsum (Finset.range N)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hle
  have hharm : Summable (polyStepSize (1 / 2) 2 1) := by
    refine Summable.of_nonneg_of_le (fun n ↦ (polyStepSize_pos (by norm_num) zero_lt_two n).le)
      (fun n ↦ ?_) hsum_sq
    have hlow := lower_bound_two_mul_heavyWeight_mul_sq n
    refine (le_of_eq ?_).trans hlow
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [polyStepSize_apply, Real.rpow_one]
    field_simp [hn2.ne']
  have hnot_harm : ¬ Summable (polyStepSize (1 / 2) 2 1) := by
    rw [summable_polyStepSize_iff (by norm_num) zero_lt_two]
    exact lt_irrefl 1
  exact hnot_harm hharm

end HeavyTailedLaw

end Papers.arxiv_2609_30732
