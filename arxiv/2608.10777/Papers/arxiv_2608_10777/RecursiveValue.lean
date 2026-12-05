module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangyan Liao, Chenglei Yu, Yuchen Yang,
   Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu, "Path Integral Value Matching for
   Linear Quadratic Stochastic Optimal Control", arXiv:2608.10777 (v1),
   https://arxiv.org/abs/2608.10777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Papers.arxiv_2608_10777.AnalyticalBenchmarks
public import Papers.arxiv_2608_10777.BaseRecursion
public import Papers.arxiv_2608_10777.BootstrappingConvergence
public import Papers.arxiv_2608_10777.VarianceAnalysis
public import Papers.arxiv_2608_10777.VarianceDecomposition

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Algorithm Consistency and Joint Intended-Domain Non-Vacuity Witness

This module completes the algorithmic and non-vacuity formalization of `arXiv:2608.10777v1` under
standard Lean axioms (building on `BaseRecursion.lean` for Feynman–Kac and Proposition 3.1):

1. **Algorithm 1 / 2 TD and EMA consistency properties** (`def:pi_td_loss`, `def:pi_td_loss_u`,
   `alg:pi_td`, `alg:pi_td_full`):
   * `piTdLoss_eq_zero_of_mcAvg`, `offPolicyPiTdLoss_eq_zero_of_mcAvg`, `emaUpdate_self`, and
     `emaUpdate_sub_eq`.
2. **Joint Intended-Domain Non-Vacuity Witness**:
   * `exists_joint_lq_soc_witness` on `Fin 2 → ℕ → C(unitInterval, ℝ)` equipped with
     `piGluedWienerMeasure (Fin 2)` and the concrete 2D Linear OU problem (`A = 0`, `σ₀ = I`,
     `γ = e₀ ≠ 0`), jointly instantiating `IsHJBSolution`, `IsControlledDiffusion`, Feynman–Kac
     representation, Proposition 3.1 recursion (under both `P0` and `P_u`), Proposition 3.4
     variance decomposition, and Theorem 4.3 (both strict `0 < κ` and `κ = 0` optimal
     zero-variance).

## Main declarations

* `Papers.arxiv_2608_10777.piTdLoss_eq_zero_of_mcAvg`
* `Papers.arxiv_2608_10777.offPolicyPiTdLoss_eq_zero_of_mcAvg`
* `Papers.arxiv_2608_10777.emaUpdate_self`
* `Papers.arxiv_2608_10777.emaUpdate_sub_eq`
* `Papers.arxiv_2608_10777.exists_joint_lq_soc_witness`

## Source correspondence

* `chapters/3_method.tex`.
* `chapters/5_appendix.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Matrix

namespace Papers.arxiv_2608_10777

/-!
### Section 1: Algorithm 1 & 2 Consistency (`def:pi_td_loss`, `def:pi_td_loss_u`, `alg:pi_td`,
`alg:pi_td_full`)
-/

section AlgorithmConsistency

variable {d m N : ℕ} {Ω : Type*}

/-- **Algorithm 1 On-Policy Loss Zero Attainment (`def:pi_td_loss`)**:
if `V(x, t)` matches the Monte Carlo log-sum-exp estimator
`mcTargetBase prob V_target X_branches t s ω`,
then `piTdLoss prob V V_target X_branches x t s ω = 0`. -/
theorem piTdLoss_eq_zero_of_mcAvg (prob : LQOptimalControl d m)
    (V V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) {ω : Ω}
    (hmatch : Real.exp (-V x (t : ℝ)) = (1 / (N : ℝ)) * ∑ j : Fin N,
      Real.exp (-segmentWork prob (X_branches j) t s ω -
        pinnedValue prob.g V_target (X_branches j s ω) (s : ℝ))) :
    piTdLoss prob V V_target X_branches x t s ω = 0 := by
  rw [piTdLoss_apply, mcTargetBase_apply, ← hmatch, Real.log_exp, neg_neg, sub_self, sq, mul_zero]

/-- **Algorithm 2 Off-Policy Loss Zero Attainment (`def:pi_td_loss_u`, `alg:pi_td`,
`alg:pi_td_full`)**: if `V(x, t)` matches the off-policy importance-sampled Monte Carlo estimator
`mcTargetOffPolicy prob hB V_target u X_branches t s ω`, then
`offPolicyPiTdLoss prob hB V V_target u X_branches x t s ω = 0`. -/
theorem offPolicyPiTdLoss_eq_zero_of_mcAvg {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Fin N → Filtration ℝ≥0 mΩ} {B : Fin N → Fin m → ℝ≥0 → Ω → ℝ}
    (prob : LQOptimalControl d m) (hB : ∀ j : Fin N, IsFilteredIndepPreBrownian (ℱ j) (B j) P)
    (V V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) {ω : Ω}
    (hmatch : Real.exp (-V x (t : ℝ)) = (1 / (N : ℝ)) * ∑ j : Fin N,
      Real.exp (-segmentWork prob (X_branches j) t s ω -
        girsanovActionFunctional (hB j) u (X_branches j) t s ω -
        pinnedValue prob.g V_target (X_branches j s ω) (s : ℝ))) :
    offPolicyPiTdLoss prob hB V V_target u X_branches x t s ω = 0 := by
  rw [offPolicyPiTdLoss_apply, mcTargetOffPolicy_apply, ← hmatch, Real.log_exp, neg_neg, sub_self,
    sq, mul_zero]

/-- **EMA Fixed-Point Consistency (`alg:pi_td`)**: when the target parameter equals the online
parameter `θ_target = θ`, the EMA update leaves `θ` invariant. -/
theorem emaUpdate_self {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (τ : ℝ) (θ : Θ) :
    emaUpdate τ θ θ = θ := by
  rw [emaUpdate_apply, ← add_smul, add_sub_cancel, one_smul]

/-- **EMA Error Contraction (`alg:pi_td`)**: the residual `emaUpdate τ θ θ_target - θ` scales as
`(1 - τ) • (θ_target - θ)`. -/
theorem emaUpdate_sub_eq {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (τ : ℝ) (θ θ_target : Θ) :
    emaUpdate τ θ θ_target - θ = (1 - τ) • (θ_target - θ) := by
  rw [emaUpdate_apply, sub_smul, one_smul, smul_sub]
  module

end AlgorithmConsistency

/-! ### Section 2: Joint Intended-Domain Non-Vacuity Witness -/

section JointDomainWitness

/-- **Joint Intended-Domain Non-Vacuity Witness**: on the nontrivial canonical 2D Wiener path
space `Fin 2 → ℕ → C(unitInterval, ℝ)` equipped with `piGluedWienerMeasure (Fin 2)` and the
2D Linear OU problem (`A = 0`, `σ₀ = I`, `γ = e₀ ≠ 0`), we explicitly instantiate:
* `Nontrivial Ω` and strict control difference `0 < ‖u*‖² = 1`;
* `IsHJBSolution prob V` with explicit optimal control `u* = fun _ _ ↦ -γ`;
* uncontrolled diffusion `IsControlledDiffusion prob hB0 0 X0` satisfying `MemLp 2` for `exp(-V)`,
  Feynman–Kac (`condPathIntegralValue =ᵐ[P0] V`), Proposition 3.1 base recursion, Proposition 3.4
  variance decomposition (`eq:variance_decomposition`), and Theorem 4.3 (`κ = 1` at `u = 0`);
* optimal controlled diffusion `IsControlledDiffusion prob hB0 u* X_opt` jointly satisfying
  Proposition 3.1 off-policy recursion and Theorem 4.3 zero-variance (`κ = 0`). -/
theorem exists_joint_lq_soc_witness :
    let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P0 : Measure Ω := piGluedWienerMeasure (Fin 2)
    let B0 : Fin 2 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2)
    let γ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let prob : LQOptimalControl 2 2 :=
      linearOUControl 2 2 (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) γ
    let V : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      linearOUValue (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) γ
    Nontrivial Ω ∧
    IsHJBSolution prob V ∧
    (0 : ℝ) < ‖optimalControl prob.σ V 0 0‖ ^ 2 ∧
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (hB0 : IsFilteredIndepPreBrownian ℱ B0 P0),
      let X0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) :=
        fun τ ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ B0 i τ ω)
      let X_opt : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) :=
        fun τ ω ↦ X0 τ ω + (τ : ℝ) • optimalControl prob.σ V 0 0
      IsControlledDiffusion prob hB0 0 X0 ∧
      MemLp (fun ω ↦ Real.exp (-V (X0 (1 / 2 : ℝ≥0) ω) (1 / 2 : ℝ))) 2 P0 ∧
      condPathIntegralValue prob P0 ℱ X0 (1 / 2 : ℝ≥0) =ᵐ[P0]
        (fun ω ↦ V (X0 (1 / 2 : ℝ≥0) ω) (1 / 2 : ℝ)) ∧
      ((fun ω ↦ coleHopfTransform V (X0 (1 / 2 : ℝ≥0) ω) (1 / 2 : ℝ)) =ᵐ[P0]
        P0[fun ω ↦ Real.exp (-V (X0 1 ω) 1 - segmentWork prob X0 (1 / 2 : ℝ≥0) 1 ω) |
          ℱ (1 / 2 : ℝ≥0)]) ∧
      (Var[pathBoltzmannWeight prob X0 (1 / 2 : ℝ≥0); P0 | ℱ (1 / 2 : ℝ≥0)] =ᵐ[P0]
        Var[fun ω ↦ P0[pathBoltzmannWeight prob X0 1 | ℱ 1] ω *
          Real.exp (-segmentWork prob X0 (1 / 2 : ℝ≥0) 1 ω); P0 | ℱ (1 / 2 : ℝ≥0)] +
        P0[fun ω ↦ Var[pathBoltzmannWeight prob X0 1; P0 | ℱ 1] ω *
          Real.exp (-2 * segmentWork prob X0 (1 / 2 : ℝ≥0) 1 ω) | ℱ (1 / 2 : ℝ≥0)]) ∧
      (Var[offPolicyPathEstimator prob hB0 V 0 X0 (1 / 2 : ℝ≥0) 1; P0 | ℱ (1 / 2 : ℝ≥0)] ≤ᵐ[P0]
        fun ω ↦ Real.exp (-2 * V (X0 (1 / 2 : ℝ≥0) ω) (1 / 2 : ℝ)) *
          (Real.exp (1 * ((1 : ℝ) - (1 / 2 : ℝ))) - 1)) ∧
      IsControlledDiffusion prob hB0 (optimalControl prob.σ V) X_opt ∧
      ((fun ω ↦ coleHopfTransform V (X_opt (1 / 2 : ℝ≥0) ω) (1 / 2 : ℝ)) =ᵐ[P0]
        P0[offPolicyPathEstimator prob hB0 V (optimalControl prob.σ V)
          X_opt (1 / 2 : ℝ≥0) 1 | ℱ (1 / 2 : ℝ≥0)]) ∧
      Var[offPolicyPathEstimator prob hB0 V (optimalControl prob.σ V)
        X_opt (1 / 2 : ℝ≥0) 1; P0 | ℱ (1 / 2 : ℝ≥0)] =ᵐ[P0] 0 := by
  classical
  intro Ω P0 B0 γ prob V
  have hnt : Nontrivial Ω := ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0,
    fun _ _ ↦ ContinuousMap.const unitInterval 1, fun h ↦ by
      have h01 := congrArg (fun ω : Ω ↦ ω 0 0 0) h; norm_num at h01⟩
  have hV : IsHJBSolution prob V := isHJBSolution_linearOUValue 0 1 γ
  have hopt_eq (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
      optimalControl prob.σ V x r = -γ := by
    rw [linearOU_optimalControl_eq]
    have hpsi : linearOUPsi (0 : Matrix (Fin 2) (Fin 2) ℝ) γ r = γ := by
      simp only [linearOUPsi_apply]
      ext i; simp [Matrix.one_apply]
    rw [hpsi]
    ext i; simp [Matrix.one_apply]
  have hopt_norm_sq : ∀ x r, ‖optimalControl prob.σ V x r‖ ^ 2 = (1 : ℝ) := fun x r ↦ by
    rw [hopt_eq x r, norm_neg]; simp [γ]
  have hκ_pos : (0 : ℝ) < ‖optimalControl prob.σ V 0 0‖ ^ 2 := by
    rw [hopt_norm_sq]; exact zero_lt_one
  let ℱ := Filtration.natural (fun u (ω : Ω) (i : Fin 2) ↦ B0 i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hB0 : IsFilteredIndepPreBrownian ℱ B0 P0 :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hcB0 (r : Fin 2) : ∀ ω : Ω, Continuous (fun τ ↦ B0 r τ ω) := fun ω ↦
    continuous_gluedWienerProcess (ω r)
  have hcB0_ae (r : Fin 2) : ∀ᵐ ω ∂P0, Continuous (fun τ ↦ B0 r τ ω) :=
    Eventually.of_forall (hcB0 r)
  let X0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun τ ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ B0 i τ ω)
  let X_opt : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun τ ω ↦ X0 τ ω + (τ : ℝ) • optimalControl prob.σ V 0 0
  have hX0_pred : IsStronglyPredictable ℱ X0 := by
    have hX_ad : StronglyAdapted ℱ X0 := fun τ ↦ by
      have hm : Measurable[ℱ τ] (fun ω (i : Fin 2) ↦ B0 i τ ω) := by
        let : MeasurableSpace Ω := ℱ τ
        exact measurable_pi_iff.mpr fun i ↦ fun _ hs ↦
          (hB0.coord_isFilteredPreBrownianReal i).adapted τ hs
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).stronglyMeasurable.comp_measurable hm
    refine hX_ad.isStronglyPredictable_of_continuous fun ω ↦ ?_
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ hcB0 i ω)
  have hX_opt_pred : IsStronglyPredictable ℱ X_opt := by
    have hlin : IsStronglyPredictable ℱ
        (fun τ (_ : Ω) ↦ (τ : ℝ) • optimalControl prob.σ V 0 0) :=
      MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ NNReal.continuous_coe.smul continuous_const)
    exact hX0_pred.add hlin
  have hσ_loc (i r : Fin 2) :
      LocallyBrownianIntegrable ℱ P0 (fun s (_ : Ω) ↦ prob.σ (s : ℝ) i r) := by
    have heq : (fun (s : ℝ≥0) (_ : Ω) ↦ prob.σ (s : ℝ) i r) =
        fun _ (_ : Ω) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i r := by
      ext s _; simp [prob, linearOUControl_σ]
    rw [heq]
    exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P0)
      (ξ := fun _ : Ω ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i r)).mpr stronglyMeasurable_const
  have hB0_zero : ∀ᵐ ω ∂P0, ∀ i : Fin 2, B0 i 0 ω = 0 :=
    ae_all_iff.mpr fun i ↦ (hB0.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero
  have hIto1 : ∀ᵐ ω ∂P0, ∀ i : Fin 2, ∀ t : ℝ≥0,
      multiLocalItoIntegral hB0 (fun r s _ ↦ prob.σ (s : ℝ) i r) t ω = B0 i t ω := by
    have hcoord (i r : Fin 2) :
        (hB0.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun s _ ↦ prob.σ (s : ℝ) i r) ≡ᵐ[P0]
          fun t ω ↦ if i = r then B0 r t ω - B0 r 0 ω else 0 := by
      by_cases hir : i = r
      · subst hir
        have heq : (fun (s : ℝ≥0) (_ : Ω) ↦ prob.σ (s : ℝ) i i) = 1 := by
          ext s _; simp [prob, linearOUControl_σ]
        rw [heq]
        have hif : (fun t ω ↦ if i = i then B0 i t ω - B0 i 0 ω else 0) =
            fun t ω ↦ B0 i t ω - B0 i 0 ω := by ext t ω; simp
        rw [hif]
        filter_upwards [(hB0.coord_isFilteredPreBrownianReal i).localItoIntegral_one_indist
            (hcB0_ae i),
          (hB0.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero] with ω h1 h0 t
        rw [h1 t, h0, sub_zero]
      · have heq : (fun (s : ℝ≥0) (_ : Ω) ↦ prob.σ (s : ℝ) i r) = 0 := by
          ext s _; simp [prob, linearOUControl_σ, hir]
        rw [heq]
        have hif : (fun t ω ↦ if i = r then B0 r t ω - B0 r 0 ω else 0) = 0 := by
          ext t ω; simp [hir]
        rw [hif]
        exact (hB0.coord_isFilteredPreBrownianReal r).localItoIntegral_zero_indist (hcB0_ae r)
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦ hcoord i r, hB0_zero]
      with ω hω h0 i t
    rw [multiLocalItoIntegral_apply]
    have hsub (r : Fin 2) :
        (hB0.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun s _ ↦ prob.σ (s : ℝ) i r) t ω = if i = r then B0 r t ω - B0 r 0 ω else 0 :=
      hω i r t
    simp_rw [hsub]
    fin_cases i <;> simp [h0]
  have hX0_sde : IsControlledDiffusion prob hB0 0 X0 := by
    rw [isControlledDiffusion_iff]
    refine ⟨hcB0_ae, hX0_pred,
      (ae_all_iff.mpr hcB0_ae).mono (fun ω hω ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi hω)),
      hσ_loc,
      fun i ↦ .of_forall fun ω ↦ by
        simp [prob, linearOUControl_b, diffusionAction_apply, Matrix.zero_apply],
      ?_⟩
    filter_upwards [hIto1, hB0_zero] with ω hito h0 t _ i
    have hi_eq := hito i t
    rw [multiLocalItoIntegral_apply] at hi_eq
    simp [X0, prob, linearOUControl_b, diffusionAction_apply, Matrix.zero_apply, h0 i]
    simpa [prob, linearOUControl_σ] using hi_eq.symm
  have hX_opt_sde : IsControlledDiffusion prob hB0 (optimalControl prob.σ V) X_opt := by
    rw [isControlledDiffusion_iff]
    refine ⟨hcB0_ae, hX_opt_pred,
      (ae_all_iff.mpr hcB0_ae).mono (fun ω hω ↦
        ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi hω)).add
          (NNReal.continuous_coe.smul continuous_const)),
      hσ_loc,
      fun i ↦ .of_forall fun ω ↦ ?_,
      ?_⟩
    · have hc_eq : (fun s : ℝ≥0 ↦
          controlledDrift prob (optimalControl prob.σ V) (X_opt s ω) (s : ℝ) i) =
          fun _ ↦ (optimalControl prob.σ V 0 0) i := by
        ext s
        simp [controlledDrift_apply, prob, linearOUControl_b, linearOUControl_σ,
          diffusionAction_apply, Matrix.one_apply, hopt_eq]
      rw [hc_eq]
      exact integrableOn_const (by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top)
    · filter_upwards [hIto1, hB0_zero] with ω hito h0 t _ i
      have hc_eq : (fun s : ℝ≥0 ↦
            controlledDrift prob (optimalControl prob.σ V) (X_opt s ω) (s : ℝ) i) =
          fun _ ↦ (optimalControl prob.σ V 0 0) i := by
        ext s
        simp [controlledDrift_apply, prob, linearOUControl_b, linearOUControl_σ,
          diffusionAction_apply, Matrix.one_apply, hopt_eq]
      rw [hc_eq, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Iic,
        ENNReal.coe_toReal, hito i t]
      simp only [X_opt, X0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, NNReal.coe_zero,
        zero_mul, add_zero, h0 i]
      ring
  have hV_val (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
      V x r = x 0 - (1 / 2 : ℝ) * (1 - r) := by
    have hpsi : linearOUPsi (0 : Matrix (Fin 2) (Fin 2) ℝ) γ r = γ := by
      simp only [linearOUPsi_apply]
      ext i; simp [Matrix.one_apply]
    have hnorm : ∀ s : ℝ,
        ‖diffusionAdjointAction (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (linearOUPsi (0 : Matrix (Fin 2) (Fin 2) ℝ) γ s)‖ ^ 2 = 1 := fun s ↦ by
      have hs : linearOUPsi (0 : Matrix (Fin 2) (Fin 2) ℝ) γ s = γ := by
        simp only [linearOUPsi_apply]
        ext i; simp [Matrix.one_apply]
      rw [hs]
      have hadj : diffusionAdjointAction (1 : Matrix (Fin 2) (Fin 2) ℝ) γ = γ := by
        ext i; simp [Matrix.one_apply]
      rw [hadj]; simp [γ]
    rw [show V x r = linearOUValue (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) γ x r from rfl, linearOUValue_apply, hpsi,
      linearOUBeta_apply]
    simp_rw [hnorm]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      show ⟪γ, x⟫_ℝ = x 0 by simp [γ, PiLp.inner_apply]]
    ring
  have hB0_memLp_exp (t : ℝ≥0) :
      MemLp (fun ω ↦ Real.exp (-V (X0 t ω) (t : ℝ))) 2 P0 := by
    have hlaw : HasLaw (B0 0 t) (gaussianReal 0 t) P0 :=
      (hB0.coord_isFilteredPreBrownianReal 0).hasLaw_eval t
    have hint_g : Integrable (fun x : ℝ ↦ Real.exp (-2 * x)) (gaussianReal 0 t) :=
      integrable_exp_mul_gaussianReal (-2)
    have hint_sq : Integrable (fun ω ↦ Real.exp (-2 * B0 0 t ω)) P0 :=
      hlaw.integrable_comp hint_g
    have heq : (fun ω ↦ Real.exp (-V (X0 t ω) (t : ℝ))) =
        fun ω ↦ Real.exp ((1 / 2 : ℝ) * (1 - (t : ℝ))) * Real.exp (-B0 0 t ω) := by
      ext ω
      rw [hV_val (X0 t ω) (t : ℝ), show X0 t ω 0 = B0 0 t ω from rfl, ← Real.exp_add]
      congr 1; ring
    rw [heq]
    refine MemLp.const_mul ?_ _
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (-B0 0 t ω)) P0 :=
      (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.comp_aemeasurable
        hlaw.aemeasurable
    refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
    refine hint_sq.congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [sq, ← Real.exp_add]; congr 1; ring
  have hXopt_memLp_exp (t : ℝ≥0) :
      MemLp (fun ω ↦ Real.exp (-V (X_opt t ω) (t : ℝ))) 2 P0 := by
    have heq : (fun ω ↦ Real.exp (-V (X_opt t ω) (t : ℝ))) =
        fun ω ↦ Real.exp (-((t : ℝ) * optimalControl prob.σ V 0 0 0)) *
          Real.exp (-V (X0 t ω) (t : ℝ)) := by
      ext ω
      rw [hV_val (X_opt t ω) (t : ℝ), hV_val (X0 t ω) (t : ℝ), ← Real.exp_add]
      congr 1
      simp only [X_opt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact (hB0_memLp_exp t).const_mul _
  have hf_cont : Continuous (Function.uncurry prob.f) := by
    have heq : Function.uncurry prob.f = fun _ ↦ (0 : ℝ) := by
      ext ⟨x, r⟩; simp [prob, linearOUControl_f]
    rw [heq]; exact continuous_const
  have hf_path0 : ∀ r : ℝ≥0, ∀ᵐ ω ∂P0,
      IntegrableOn (fun τ ↦ prob.f (X0 τ ω) (τ : ℝ)) (Set.Ioc r 1) nnvolume := fun r ↦
    .of_forall fun ω ↦ by simp [prob, linearOUControl_f]
  have hf_pathOpt : ∀ r : ℝ≥0, ∀ᵐ ω ∂P0,
      IntegrableOn (fun τ ↦ prob.f (X_opt τ ω) (τ : ℝ)) (Set.Ioc r 1) nnvolume := fun r ↦
    .of_forall fun ω ↦ by simp [prob, linearOUControl_f]
  have hX0_from := hX0_sde.toFrom zero_le_one
  have hX_opt_from := hX_opt_sde.toFrom zero_le_one
  have hFK := condPathIntegralValue_eq_of_isHJBSolution hX0_from hV zero_le
    (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) (hf_path0 (1 / 2))
    (fun x r _ ↦ (hopt_norm_sq x r).le) (hB0_memLp_exp (1 / 2))
  have hrec0 := coleHopfTransform_eq_condExp_base_recursion hX0_from hV hf_cont zero_le
    (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) le_rfl (hf_path0 (1 / 2))
    (fun x r _ ↦ (hopt_norm_sq x r).le) (hB0_memLp_exp (1 / 2)) (hB0_memLp_exp 1)
  have hZs_L2 : MemLp (pathBoltzmannWeight prob X0 1) 2 P0 := by
    have heq : pathBoltzmannWeight prob X0 1 = fun ω ↦ Real.exp (-V (X0 1 ω) 1) := by
      ext ω; simp [pathBoltzmannWeight_apply, workFunctional_apply, hV.terminal (X0 1 ω)]
    rw [heq]; exact hB0_memLp_exp 1
  have hZt_L2 : MemLp (pathBoltzmannWeight prob X0 (1 / 2 : ℝ≥0)) 2 P0 := by
    have heq : pathBoltzmannWeight prob X0 (1 / 2 : ℝ≥0) = pathBoltzmannWeight prob X0 1 := by
      ext ω
      simp [pathBoltzmannWeight_apply, workFunctional_apply, prob, linearOUControl_f]
    rw [heq]; exact hZs_L2
  have hΓ_meas : AEStronglyMeasurable[ℱ 1]
      (fun ω ↦ Real.exp (-segmentWork prob X0 (1 / 2 : ℝ≥0) 1 ω)) P0 :=
    (stronglyMeasurable_exp_neg_segmentWork prob
      (fun τ ↦ (hX0_pred.stronglyAdapted τ).measurable)
      (fun ω ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ hcB0 i ω)) hf_cont).aestronglyMeasurable
  have hvar_dec := condVar_pathBoltzmannWeight_eq prob (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) le_rfl
    (hf_path0 (1 / 2)) hΓ_meas hZs_L2 hZt_L2
  have hvar0 := condVar_offPolicyPathEstimator_le hX0_from hV zero_le
    (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) le_rfl (fun _ ↦ stronglyMeasurable_const)
    (hf_path0 (1 / 2)) (κ := 1) (fun x r _ ↦ by simpa using (hopt_norm_sq x r).le)
    (hB0_memLp_exp (1 / 2))
  have hopt_pred (k : Fin 2) :
      IsStronglyPredictable ℱ
        (fun (τ : ℝ≥0) (ω : Ω) ↦ optimalControl prob.σ V (X_opt τ ω) (τ : ℝ) k) := by
    have heq : (fun (τ : ℝ≥0) (ω : Ω) ↦ optimalControl prob.σ V (X_opt τ ω) (τ : ℝ) k) =
        fun _ _ ↦ optimalControl prob.σ V 0 0 k := by
      ext τ ω; rw [hopt_eq, hopt_eq]
    rw [heq]
    exact stronglyMeasurable_const
  have hrecOpt := coleHopfTransform_eq_condExp_offPolicy_recursion hX_opt_from hV zero_le
    (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) le_rfl hopt_pred
    (hf_pathOpt (1 / 2)) (κ := 0) (fun x r _ ↦ by simp) (hXopt_memLp_exp (1 / 2))
  have hvarOpt := condVar_offPolicyPathEstimator_optimalControl_eq_zero hV hX_opt_from zero_le
    (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) le_rfl (hf_pathOpt (1 / 2))
    (hXopt_memLp_exp (1 / 2))
  exact ⟨hnt, hV, hκ_pos, ℱ, hB0, hX0_sde, hB0_memLp_exp (1 / 2), hFK, hrec0, hvar_dec, hvar0,
    hX_opt_sde, hrecOpt, hvarOpt⟩

end JointDomainWitness

end Papers.arxiv_2608_10777
end
