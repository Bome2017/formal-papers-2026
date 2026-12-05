module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.FlowMap

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Time Regularity and Smooth Rate Calculus for Regular Finite-State MFGs

First-order `C^1` time regularity of equilibrium trajectories `(valueSolOn, measureSolOn)`,
uniform time-Lipschitz estimates, the zero-sum simplex tangent subspace, the smooth optimal-rate
representation `FiniteStateMFG.rateApprox`, and linearized Lasry–Lions monotonicity
(`arXiv:2602.13169v1`).

## Source correspondence
- Section 2.1, Assumption B.2:
  `zeroSumSubspace`, `linearized_lasryLions_monotone`.
- Appendix B: `FiniteStateMFG.rateApprox`,
  `rateApprox_eq_rateSelector_of_mem_openGradBox`, `fderiv_rateApprox_symm`,
  `inner_fderiv_rateApprox_le`.
- Appendix C & Appendix E.1:
  `contDiffOn_valueSolOn`, `contDiffOn_measureSolOn`, `exists_lipschitzOnWith_solOn_time`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace ContDiff

namespace Papers.arxiv_2602_13169

private theorem tendsto_sum_finset {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ## 1. `C^1` Time Regularity and Uniform Time-Lipschitz Bounds for Canonical MFG Solutions -/

/-- Vector-valued time derivative of `M.valueSolOn t₀ η` on `Icc t₀ M.horizon`. -/
theorem FiniteStateMFG.valueSolOn_hasDerivWithinAt {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) :
    HasDerivWithinAt (M.valueSolOn t₀ η)
      (hjbFieldOfMeasure M (M.measureSolOn t₀ η) t (M.valueSolOn t₀ η t)) (Icc t₀ M.horizon) t :=
  hasDerivWithinAt_of_coord_hasDerivWithinAt _ fun x ↦
    (M.isMFGSystemSolutionOn_sol hreg ht₀ η).2.2.2.2.2.2.1 t ht x

/-- Vector-valued time derivative of `M.measureSolOn t₀ η` on `Icc t₀ M.horizon`. -/
theorem FiniteStateMFG.measureSolOn_hasDerivWithinAt {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) :
    HasDerivWithinAt (M.measureSolOn t₀ η)
      (kfpField (M.equilibriumControl (M.valueSolOn t₀ η)) t (M.measureSolOn t₀ η t))
      (Icc t₀ M.horizon) t :=
  hasDerivWithinAt_of_coord_hasDerivWithinAt _ fun x ↦ by
    simpa only [kfpField_ofLp, FiniteStateMFG.equilibriumControl_apply] using
      (M.isMFGSystemSolutionOn_sol hreg ht₀ η).2.2.2.2.2.2.2 t ht x

/-- Continuity on `Icc t₀ M.horizon` of the HJB time-derivative vector field. -/
theorem FiniteStateMFG.continuousOn_deriv_valueSolOn {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d) :
    ContinuousOn (fun t ↦ hjbFieldOfMeasure M (M.measureSolOn t₀ η) t (M.valueSolOn t₀ η t))
      (Icc t₀ M.horizon) := by
  have hsol := M.isMFGSystemSolutionOn_sol hreg ht₀ η
  obtain ⟨_, hA_ne, hA_comp, _, hf_cont, _, hF_diff, _, _, _, _, _, _⟩ := hreg
  obtain ⟨_, _, hLH⟩ := exists_lipschitzWith_hamiltonian_max M hA_ne hA_comp hf_cont
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.2 fun x ↦ ?_)
  change ContinuousOn (fun t ↦ -(M.hamiltonian x (discreteGrad (M.valueSolOn t₀ η t) x) +
    M.runningMeanFieldCost x (M.measureSolOn t₀ η t))) (Icc t₀ M.horizon)
  exact (((hLH x).continuous.comp_continuousOn ((continuous_discreteGrad x).comp_continuousOn
    hsol.2.1)).add ((ContinuousOn.comp
      (fun η₁ hη₁ ↦ (hF_diff x η₁ hη₁).continuousAt.continuousWithinAt)
      hsol.2.2.1 hsol.2.2.2.1))).neg

/-- Continuity on `Icc t₀ M.horizon` of the KFP time-derivative vector field. -/
theorem FiniteStateMFG.continuousOn_deriv_measureSolOn {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d) :
    ContinuousOn
      (fun t ↦ kfpField (M.equilibriumControl (M.valueSolOn t₀ η)) t (M.measureSolOn t₀ η t))
      (Icc t₀ M.horizon) := by
  have hsol := M.isMFGSystemSolutionOn_sol hreg ht₀ η
  obtain ⟨_, _, hA_comp, _, hf_cont, hγ, _, _, _, _, _, _, _⟩ := hreg
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.2 fun x ↦ continuousOn_finsetSum _ fun y _ ↦
      ((EuclideanSpace.proj y).continuous.comp_continuousOn hsol.2.2.1).mul
        ((EuclideanSpace.proj x).continuous.comp_continuousOn
          ((continuous_of_isOptimalRateSelector hA_comp (hf_cont y) (hγ y)).comp_continuousOn
            ((continuous_discreteGrad y).comp_continuousOn hsol.2.1))))

/-- `C^1` regularity (`ContDiffOn ℝ 1`) of `M.valueSolOn t₀ η` on `Icc t₀ M.horizon`
when `0 ≤ t₀ < M.horizon`. -/
theorem FiniteStateMFG.contDiffOn_valueSolOn {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀_lt : t₀ < M.horizon)
    (η : ProbSimplex d) : ContDiffOn ℝ 1 (M.valueSolOn t₀ η) (Icc t₀ M.horizon) := by
  have ht₀_mem : t₀ ∈ Icc 0 M.horizon := ⟨ht₀, ht₀_lt.le⟩
  have hU := uniqueDiffOn_Icc ht₀_lt
  exact (contDiffOn_one_iff_derivWithin hU).2
    ⟨fun _ ht ↦ (M.valueSolOn_hasDerivWithinAt hreg ht₀_mem η ht).differentiableWithinAt,
      (M.continuousOn_deriv_valueSolOn hreg ht₀_mem η).congr fun t ht ↦
        (M.valueSolOn_hasDerivWithinAt hreg ht₀_mem η ht).derivWithin (hU t ht)⟩

/-- `C^1` regularity (`ContDiffOn ℝ 1`) of `M.measureSolOn t₀ η` on `Icc t₀ M.horizon`
when `0 ≤ t₀ < M.horizon`. -/
theorem FiniteStateMFG.contDiffOn_measureSolOn {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀_lt : t₀ < M.horizon)
    (η : ProbSimplex d) : ContDiffOn ℝ 1 (M.measureSolOn t₀ η) (Icc t₀ M.horizon) := by
  have ht₀_mem : t₀ ∈ Icc 0 M.horizon := ⟨ht₀, ht₀_lt.le⟩
  have hU := uniqueDiffOn_Icc ht₀_lt
  exact (contDiffOn_one_iff_derivWithin hU).2
    ⟨fun _ ht ↦ (M.measureSolOn_hasDerivWithinAt hreg ht₀_mem η ht).differentiableWithinAt,
      (M.continuousOn_deriv_measureSolOn hreg ht₀_mem η).congr fun t ht ↦
        (M.measureSolOn_hasDerivWithinAt hreg ht₀_mem η ht).derivWithin (hU t ht)⟩

/-- `C^1` regularity of `M.valueSol η` on `Icc 0 M.horizon` under `IsRegularMFG M`. -/
theorem FiniteStateMFG.contDiffOn_valueSol {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) (η : ProbSimplex d) :
    ContDiffOn ℝ 1 (M.valueSol η) (Icc 0 M.horizon) :=
  M.contDiffOn_valueSolOn hreg le_rfl hreg.1 η

/-- `C^1` regularity of `M.measureSol η` on `Icc 0 M.horizon` under `IsRegularMFG M`. -/
theorem FiniteStateMFG.contDiffOn_measureSol {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) (η : ProbSimplex d) :
    ContDiffOn ℝ 1 (M.measureSol η) (Icc 0 M.horizon) :=
  M.contDiffOn_measureSolOn hreg le_rfl hreg.1 η

/-- Uniform time-Lipschitz constant for `M.valueSolOn t₀ η` and `M.measureSolOn t₀ η`. -/
theorem FiniteStateMFG.exists_lipschitzOnWith_solOn_time {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C_time : ℝ≥0, 0 < (C_time : ℝ) ∧ ∀ t₀ ∈ Icc 0 M.horizon, ∀ η : ProbSimplex d,
      LipschitzOnWith C_time (M.valueSolOn t₀ η) (Icc t₀ M.horizon) ∧
      LipschitzOnWith C_time (M.measureSolOn t₀ η) (Icc t₀ M.horizon) := by
  have hreg_c := hreg
  obtain ⟨_, hA_ne, hA_comp, hA_nn, hf_cont, hγ, hF_diff, hg_diff, _, _, _, _,
    W, _, _, _, _, _, ⟨r₀, hr₀, hr₀W⟩, _⟩ := hreg_c
  obtain ⟨L_H, _, hLH⟩ := exists_lipschitzWith_hamiltonian_max M hA_ne hA_comp hf_cont
  obtain ⟨R_A, hRA_nn, hRA⟩ := exists_norm_bound_admissibleRateVec (d := d) M.rateSet hA_ne hA_comp
  choose M_Fx hMFx using fun x : Fin d ↦
    (isCompact_probSimplexSet d).exists_bound_of_continuousOn
      fun η₁ hη₁ ↦ (hF_diff x η₁ hη₁).continuousAt.continuousWithinAt
  let B_H0 : ℝ := max (Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |M.hamiltonian x 0|)) 0
  let B_F : ℝ := max (Finset.univ.sup' Finset.univ_nonempty M_Fx) 0
  let B_u : ℝ := B_H0 + (L_H : ℝ) * (Real.sqrt (d : ℝ) * max W 0) + B_F
  let C_raw : ℝ := Real.sqrt (d : ℝ) * max B_u R_A + 1
  refine ⟨C_raw.toNNReal, by rw [Real.coe_toNNReal _ (by positivity)]; positivity,
    fun t₀ ht₀ η ↦ ?_⟩
  have hsol := M.isMFGSystemSolutionOn_sol hreg ht₀ η
  refine ⟨(convex_Icc t₀ M.horizon).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun _ hr ↦ M.valueSolOn_hasDerivWithinAt hreg ht₀ η hr) fun r hr ↦ ?_,
    (convex_Icc t₀ M.horizon).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun _ hr ↦ M.measureSolOn_hasDerivWithinAt hreg ht₀ η hr) fun r hr ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
    refine (norm_le_sqrt_mul_of_abs_ofLp_le (B := B_u) (by positivity) fun x ↦ ?_).trans
      (by nlinarith [Real.sqrt_nonneg (d : ℝ), le_max_left B_u R_A])
    change |-(M.hamiltonian x (discreteGrad (M.valueSolOn t₀ η r) x) +
      M.runningMeanFieldCost x (M.measureSolOn t₀ η r))| ≤ B_u
    rw [abs_neg]
    have hp_norm : ‖discreteGrad (M.valueSolOn t₀ η r) x‖ ≤ Real.sqrt (d : ℝ) * max W 0 :=
      norm_le_sqrt_mul_of_abs_ofLp_le (le_max_right W 0) fun y ↦
        ((M.abs_discreteGrad_le_oscBoundAt hr₀ hA_comp hA_nn hf_cont
          (fun z η₁ hη₁ ↦ (hF_diff z η₁ hη₁).continuousAt.continuousWithinAt)
          (fun z η₁ hη₁ ↦ (hg_diff z η₁ hη₁).continuousAt.continuousWithinAt)
          ht₀.1 hsol hr x y).trans hr₀W).trans
          (le_max_left W 0)
    have h0 : |M.hamiltonian x 0| ≤ B_H0 :=
      (Finset.le_sup' (fun z ↦ |M.hamiltonian z 0|) (Finset.mem_univ x)).trans (le_max_left _ _)
    have hd_lip : |M.hamiltonian x (discreteGrad (M.valueSolOn t₀ η r) x) - M.hamiltonian x 0| ≤
        (L_H : ℝ) * (Real.sqrt (d : ℝ) * max W 0) := by
      have h1 : |M.hamiltonian x (discreteGrad (M.valueSolOn t₀ η r) x) - M.hamiltonian x 0| ≤
          (L_H : ℝ) * ‖discreteGrad (M.valueSolOn t₀ η r) x‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using
          (hLH x).dist_le_mul (discreteGrad (M.valueSolOn t₀ η r) x) 0
      exact h1.trans (mul_le_mul_of_nonneg_left hp_norm (NNReal.coe_nonneg L_H))
    have hF_bd : |M.runningMeanFieldCost x (M.measureSolOn t₀ η r)| ≤ B_F :=
      ((hMFx x _ (hsol.2.2.2.1 r hr)).trans (Finset.le_sup' M_Fx (Finset.mem_univ x))).trans
        (le_max_left _ _)
    have htri := abs_add_le (M.hamiltonian x (discreteGrad (M.valueSolOn t₀ η r) x))
      (M.runningMeanFieldCost x (M.measureSolOn t₀ η r))
    have htriH := abs_sub_le (M.hamiltonian x (discreteGrad (M.valueSolOn t₀ η r) x))
      (M.hamiltonian x 0) 0
    simp only [sub_zero] at htriH; dsimp only [B_u]
    linarith only [htri, htriH, h0, hd_lip, hF_bd]
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
    have hμ_sim := hsol.2.2.2.1 r hr
    refine (norm_le_sqrt_mul_of_abs_ofLp_le hRA_nn fun x ↦ ?_).trans
      (by nlinarith [Real.sqrt_nonneg (d : ℝ), le_max_right B_u R_A])
    rw [kfpField_ofLp]
    calc |∑ y : Fin d, (M.measureSolOn t₀ η r).ofLp y *
          M.equilibriumControl (M.valueSolOn t₀ η) r y x|
      _ ≤ ∑ y : Fin d, (M.measureSolOn t₀ η r).ofLp y * R_A :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg (hμ_sim.1 y), FiniteStateMFG.equilibriumControl_apply]
            have hc : |(M.rateSelector y (discreteGrad (M.valueSolOn t₀ η r) y)).ofLp x| ≤
                ‖M.rateSelector y (discreteGrad (M.valueSolOn t₀ η r) y)‖ := by
              simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le (M.rateSelector y (discreteGrad (M.valueSolOn t₀ η r) y)) x
            exact mul_le_mul_of_nonneg_left (hc.trans (hRA y _ (hγ y _).1)) (hμ_sim.1 y)
      _ = R_A := by rw [← Finset.sum_mul, hμ_sim.2, one_mul]

/-! ## 2. Zero-Sum Subspace, Smooth Rate Representation, and Linearized Monotonicity -/

/-- Tangent subspace `{h : EuclideanSpace ℝ (Fin d) | ∑ x, h.ofLp x = 0}` to `probSimplexSet d`. -/
def zeroSumSubspace (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {h | ∑ x : Fin d, h.ofLp x = 0}
  add_mem' {a b} ha hb := by
    change ∑ x, (a + b).ofLp x = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib]; rw [ha, hb, add_zero]
  zero_mem' := by change ∑ x : Fin d, (0 : EuclideanSpace ℝ (Fin d)).ofLp x = 0; simp
  smul_mem' c {a} ha := by
    change ∑ x, (c • a).ofLp x = 0
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rw [ha, mul_zero]

/-- Defining carrier equality for `zeroSumSubspace d`. -/
theorem zeroSumSubspace_def (d : ℕ) :
    (zeroSumSubspace d : Set (EuclideanSpace ℝ (Fin d))) = {h | ∑ x : Fin d, h.ofLp x = 0} := rfl

/-- Coordinate-sum characterization of membership in `zeroSumSubspace d`. -/
@[simp, grind =]
theorem mem_zeroSumSubspace_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d)} :
    h ∈ zeroSumSubspace d ↔ ∑ x : Fin d, h.ofLp x = 0 := Iff.rfl

/-- Differences of probability-simplex vectors belong to `zeroSumSubspace d`. -/
theorem sub_mem_zeroSumSubspace_of_mem_probSimplexSet {d : ℕ}
    {η₁ η₂ : EuclideanSpace ℝ (Fin d)} (h₁ : η₁ ∈ probSimplexSet d) (h₂ : η₂ ∈ probSimplexSet d) :
    η₁ - η₂ ∈ zeroSumSubspace d := by
  simp [mem_zeroSumSubspace_iff, PiLp.sub_apply, Finset.sum_sub_distrib, h₁.2, h₂.2]

/-- Point-mass differences `basisSimplex z - basisSimplex x` belong to `zeroSumSubspace d`. -/
theorem basisSimplex_sub_mem_zeroSumSubspace {d : ℕ} (z x : Fin d) :
    (basisSimplex z : EuclideanSpace ℝ (Fin d)) - (basisSimplex x : EuclideanSpace ℝ (Fin d)) ∈
      zeroSumSubspace d :=
  sub_mem_zeroSumSubspace_of_mem_probSimplexSet (basisSimplex z).2 (basisSimplex x).2

/-- Smooth representation of the optimal rate selector at state `x` from off-diagonal directional
derivatives of `M.hamiltonian x`, balanced on the diagonal so coordinates sum to `0`. -/
noncomputable def FiniteStateMFG.rateApprox {d : ℕ} (M : FiniteStateMFG d) (x : Fin d)
    (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ z ∈ Finset.univ.erase x,
    (fderiv ℝ (M.hamiltonian x) p (basisSimplex z : EuclideanSpace ℝ (Fin d))) •
      ((basisSimplex z : EuclideanSpace ℝ (Fin d)) - (basisSimplex x : EuclideanSpace ℝ (Fin d)))

/-- Defining equality for `FiniteStateMFG.rateApprox`. -/
theorem FiniteStateMFG.rateApprox_def {d : ℕ} (M : FiniteStateMFG d) (x : Fin d)
    (p : EuclideanSpace ℝ (Fin d)) :
    M.rateApprox x p = ∑ z ∈ Finset.univ.erase x,
      (fderiv ℝ (M.hamiltonian x) p (basisSimplex z : EuclideanSpace ℝ (Fin d))) •
        ((basisSimplex z : EuclideanSpace ℝ (Fin d)) -
          (basisSimplex x : EuclideanSpace ℝ (Fin d))) := rfl

private noncomputable def rateApproxCLM {d : ℕ} (x : Fin d) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ z ∈ Finset.univ.erase x, ContinuousLinearMap.smulRight
    (ContinuousLinearMap.apply ℝ ℝ (basisSimplex z : EuclideanSpace ℝ (Fin d)))
    ((basisSimplex z : EuclideanSpace ℝ (Fin d)) - (basisSimplex x : EuclideanSpace ℝ (Fin d)))

private theorem rateApprox_eq_clm_comp {d : ℕ} (M : FiniteStateMFG d) (x : Fin d) :
    M.rateApprox x = rateApproxCLM x ∘ fderiv ℝ (M.hamiltonian x) := by
  ext p y; simp [FiniteStateMFG.rateApprox_def, rateApproxCLM]

theorem ofLp_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (y : Fin d) :
    (∑ z ∈ s, f z).ofLp y = ∑ z ∈ s, (f z).ofLp y := map_sum (EuclideanSpace.proj y) f s

/-- Every value `M.rateApprox x p` belongs to `zeroSumSubspace d`. -/
theorem FiniteStateMFG.rateApprox_mem_zeroSumSubspace {d : ℕ} (M : FiniteStateMFG d) (x : Fin d)
    (p : EuclideanSpace ℝ (Fin d)) : M.rateApprox x p ∈ zeroSumSubspace d :=
  Submodule.sum_mem (zeroSumSubspace d) fun z _ ↦
    (zeroSumSubspace d).smul_mem _ (basisSimplex_sub_mem_zeroSumSubspace z x)

/-- Every directional derivative `fderiv ℝ (M.rateApprox x) p q` belongs to `zeroSumSubspace d`. -/
theorem FiniteStateMFG.fderiv_rateApprox_mem_zeroSumSubspace {d : ℕ} (M : FiniteStateMFG d)
    (x : Fin d) (p q : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (M.rateApprox x) p q ∈ zeroSumSubspace d := by
  by_cases hd : DifferentiableAt ℝ (M.rateApprox x) p
  · let sumCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ y : Fin d, EuclideanSpace.proj y
    have hcomp : sumCLM ∘ M.rateApprox x = fun _ ↦ (0 : ℝ) := by
      ext z; simpa [sumCLM, sum_apply] using M.rateApprox_mem_zeroSumSubspace x z
    have hf1 := sumCLM.hasFDerivAt.comp p hd.hasFDerivAt
    have hf2 : HasFDerivAt (sumCLM ∘ M.rateApprox x) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) p := by
      rw [hcomp]; exact hasFDerivAt_const (0 : ℝ) p
    simpa [sumCLM, sum_apply] using DFunLike.congr_fun (hf1.unique hf2) q
  · rw [fderiv_zero_of_not_differentiableAt hd]; exact (zeroSumSubspace d).zero_mem

/-- On `openGradBox d W' x ∩ gradSubspace x`, `M.rateApprox x p = M.rateSelector x p`. -/
theorem FiniteStateMFG.rateApprox_eq_rateSelector_of_mem_openGradBox {d : ℕ} (M : FiniteStateMFG d)
    (hA_comp : IsCompact M.rateSet)
    (hf_cont : ∀ y : Fin d, ContinuousOn (M.runningActionCost y) (AdmissibleRateVec M.rateSet y))
    {x : Fin d} {W' : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hγ : IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p)
    (hH_c2 : ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox d W' x))
    (hp : p ∈ openGradBox d W' x ∩ gradSubspace x) :
    M.rateApprox x p = M.rateSelector x p := by
  have hdiff : DifferentiableAt ℝ (M.hamiltonian x) p :=
    (hH_c2.differentiableOn two_ne_zero p hp.1).differentiableAt
      ((isOpen_openGradBox d W' x).mem_nhds hp.1)
  have hcoord_z : ∀ z ∈ Finset.univ.erase x,
      fderiv ℝ (M.hamiltonian x) p (basisSimplex z : EuclideanSpace ℝ (Fin d)) =
        (M.rateSelector x p).ofLp z := fun z hz ↦ by
    have hz_mem : (basisSimplex z : EuclideanSpace ℝ (Fin d)) ∈ gradSubspace x := by
      simp [mem_gradSubspace_iff, basisSimplex_ofLp, (Finset.ne_of_mem_erase hz).symm]
    rw [M.fderiv_hamiltonian_apply_eq_inner hA_comp hf_cont hp.2 hz_mem hγ hdiff, PiLp.inner_apply]
    simp [basisSimplex_ofLp]
  ext y; rw [FiniteStateMFG.rateApprox_def, ofLp_finset_sum]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, basisSimplex_ofLp]
  rw [Finset.sum_congr rfl fun z hz ↦ by rw [hcoord_z z hz]]
  by_cases hyx : y = x
  · subst hyx
    have hsum : ∑ z ∈ Finset.univ.erase y,
        (M.rateSelector y p).ofLp z * ((if y = z then (1 : ℝ) else 0) - 1) =
        -∑ z ∈ Finset.univ.erase y, (M.rateSelector y p).ofLp z := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z hz ↦ by simp [(Finset.ne_of_mem_erase hz).symm]
    simp only [↓reduceIte, hsum, hγ.1.2]
  · simp only [hyx, ↓reduceIte, sub_zero]
    rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy.symm])
      (fun hy_not ↦ absurd (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩) hy_not)]
    simp

/-- `ContDiffOn ℝ 1` smoothness of `M.rateApprox x` on `openGradBox d W' x`. -/
theorem FiniteStateMFG.contDiffOn_rateApprox {d : ℕ} (M : FiniteStateMFG d) {x : Fin d} {W' : ℝ}
    (hH_c2 : ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox d W' x)) :
    ContDiffOn ℝ 1 (M.rateApprox x) (openGradBox d W' x) := by
  rw [rateApprox_eq_clm_comp]
  exact (rateApproxCLM x).contDiff.comp_contDiffOn
    (hH_c2.fderiv_of_isOpen (isOpen_openGradBox d W' x) (by norm_num))

private theorem fderiv_rateApprox_eq_clm_comp {d : ℕ} (M : FiniteStateMFG d) {x : Fin d} {W' : ℝ}
    (hH_c2 : ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox d W' x))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ openGradBox d W' x) :
    fderiv ℝ (M.rateApprox x) p =
      (rateApproxCLM x).comp (fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p) := by
  have hc1 : ContDiffOn ℝ 1 (fderiv ℝ (M.hamiltonian x)) (openGradBox d W' x) :=
    hH_c2.fderiv_of_isOpen (isOpen_openGradBox d W' x) (by norm_num)
  have hd := (hc1.differentiableOn one_ne_zero p hp).differentiableAt
    ((isOpen_openGradBox d W' x).mem_nhds hp)
  exact (show HasFDerivAt (M.rateApprox x) _ p from by
    rw [rateApprox_eq_clm_comp]; exact (rateApproxCLM x).hasFDerivAt.comp p hd.hasFDerivAt).fderiv

/-- Uniform Lipschitz continuity of `fderiv ℝ (M.rateApprox x)` on `closedGradBox d W x`. -/
theorem FiniteStateMFG.exists_lipschitzOnWith_fderiv_rateApprox {d : ℕ} (M : FiniteStateMFG d)
    {W W' : ℝ} {L_H2 : ℝ≥0} (hWW' : W < W')
    (hH_c2 : ∀ x : Fin d, ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox d W' x))
    (hH2_lip : ∀ x : Fin d,
      LipschitzOnWith L_H2 (fderiv ℝ (fderiv ℝ (M.hamiltonian x))) (closedGradBox d W x)) :
    ∃ L_dγ : ℝ≥0, ∀ x : Fin d,
      LipschitzOnWith L_dγ (fderiv ℝ (M.rateApprox x)) (closedGradBox d W x) := by
  let LOf : Fin d → ℝ≥0 := fun x ↦ ‖rateApproxCLM x‖₊ * L_H2
  refine ⟨Finset.univ.sup LOf, fun x ↦ LipschitzOnWith.weaken
    (LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_)
    (Finset.le_sup (f := LOf) (Finset.mem_univ x))⟩
  rw [dist_eq_norm, dist_eq_norm, show (LOf x : ℝ) = ‖rateApproxCLM x‖ * (L_H2 : ℝ) by simp [LOf],
    fderiv_rateApprox_eq_clm_comp M (hH_c2 x) (closedGradBox_subset_openGradBox hWW' x hp₁),
    fderiv_rateApprox_eq_clm_comp M (hH_c2 x) (closedGradBox_subset_openGradBox hWW' x hp₂),
    ← ContinuousLinearMap.comp_sub]
  exact ((rateApproxCLM x).opNorm_comp_le _).trans <|
    (mul_le_mul_of_nonneg_left ((hH2_lip x).norm_sub_le hp₁ hp₂) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm

/-- Exact bilinear pairing identity: for `p ∈ openGradBox d W' x` and `q₂ ∈ gradSubspace x`,
`⟪fderiv ℝ (M.rateApprox x) p q₁, q₂⟫ = fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p q₁ q₂`. -/
theorem FiniteStateMFG.inner_fderiv_rateApprox_eq_second_fderiv {d : ℕ} (M : FiniteStateMFG d)
    {x : Fin d} {W' : ℝ} (hH_c2 : ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox d W' x))
    {p q₁ q₂ : EuclideanSpace ℝ (Fin d)} (hp : p ∈ openGradBox d W' x) (hq₂ : q₂ ∈ gradSubspace x) :
    ⟪fderiv ℝ (M.rateApprox x) p q₁, q₂⟫ = fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p q₁ q₂ := by
  rw [fderiv_rateApprox_eq_clm_comp M hH_c2 hp]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p q₁
  change ⟪rateApproxCLM x L, q₂⟫ = L q₂
  have hq₂_x : q₂.ofLp x = 0 := hq₂
  have hq₂_decomp : q₂ = ∑ z ∈ Finset.univ.erase x,
      q₂.ofLp z • (basisSimplex z : EuclideanSpace ℝ (Fin d)) := by
    ext y; rw [ofLp_finset_sum]; simp only [PiLp.smul_apply, smul_eq_mul, basisSimplex_ofLp]
    by_cases hyx : y = x
    · subst hyx; rw [hq₂_x, eq_comm]
      exact Finset.sum_eq_zero fun z hz ↦ by simp [(Finset.ne_of_mem_erase hz).symm]
    · rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy.symm])
        (fun hy_not ↦ absurd (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩) hy_not)]
      simp
  dsimp only [rateApproxCLM]; rw [sum_apply, sum_inner]
  calc ∑ z ∈ Finset.univ.erase x, ⟪(L (basisSimplex z : EuclideanSpace ℝ (Fin d))) •
        ((basisSimplex z : EuclideanSpace ℝ (Fin d)) -
          (basisSimplex x : EuclideanSpace ℝ (Fin d))), q₂⟫
    _ = ∑ z ∈ Finset.univ.erase x, q₂.ofLp z * L (basisSimplex z : EuclideanSpace ℝ (Fin d)) :=
        Finset.sum_congr rfl fun z _ ↦ by
          rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, PiLp.inner_apply,
            PiLp.inner_apply]
          simp [basisSimplex_ofLp, hq₂_x, mul_comm]
    _ = L q₂ := by
        conv_rhs => rw [hq₂_decomp, map_sum]
        exact (Finset.sum_congr rfl fun z _ ↦ by rw [map_smul, smul_eq_mul]).symm

/-- Symmetry of `fderiv ℝ (M.rateApprox x) p` on `gradSubspace x` for `p ∈ openGradBox d W' x`. -/
theorem FiniteStateMFG.fderiv_rateApprox_symm {d : ℕ} (M : FiniteStateMFG d) {x : Fin d} {W' : ℝ}
    (hH_c2 : ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox d W' x))
    {p q₁ q₂ : EuclideanSpace ℝ (Fin d)} (hp : p ∈ openGradBox d W' x)
    (hq₁ : q₁ ∈ gradSubspace x) (hq₂ : q₂ ∈ gradSubspace x) :
    ⟪fderiv ℝ (M.rateApprox x) p q₁, q₂⟫ = ⟪fderiv ℝ (M.rateApprox x) p q₂, q₁⟫ := by
  rw [M.inner_fderiv_rateApprox_eq_second_fderiv hH_c2 hp hq₂,
    M.inner_fderiv_rateApprox_eq_second_fderiv hH_c2 hp hq₁]
  have hc1 : ContDiffOn ℝ 1 (fderiv ℝ (M.hamiltonian x)) (openGradBox d W' x) :=
    hH_c2.fderiv_of_isOpen (isOpen_openGradBox d W' x) (by norm_num)
  have hev : ∀ᶠ y in 𝓝 p, HasFDerivAt (M.hamiltonian x) (fderiv ℝ (M.hamiltonian x) y) y := by
    filter_upwards [(isOpen_openGradBox d W' x).mem_nhds hp] with y hy
    exact ((hH_c2.differentiableOn two_ne_zero y hy).differentiableAt
      ((isOpen_openGradBox d W' x).mem_nhds hy)).hasFDerivAt
  exact second_derivative_symmetric_of_eventually_of_real hev
    (((hc1.differentiableOn one_ne_zero p hp).differentiableAt
      ((isOpen_openGradBox d W' x).mem_nhds hp)).hasFDerivAt) q₁ q₂

/-- Uniform strong coercivity of `fderiv ℝ (M.rateApprox x) p` on `gradSubspace x`. -/
theorem FiniteStateMFG.inner_fderiv_rateApprox_le {d : ℕ} (M : FiniteStateMFG d)
    {x : Fin d} {W W' C2H : ℝ} (hWW' : W < W')
    (hH_c2 : ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox d W' x))
    (hH_conc : ∀ z ∈ closedGradBox d W x, ∀ v ∈ gradSubspace x,
      fderiv ℝ (fderiv ℝ (M.hamiltonian x)) z v v ≤ -2 * C2H * ‖v‖ ^ 2)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ closedGradBox d W x) (hq : q ∈ gradSubspace x) :
    ⟪fderiv ℝ (M.rateApprox x) p q, q⟫ ≤ -2 * C2H * ‖q‖ ^ 2 := by
  rw [M.inner_fderiv_rateApprox_eq_second_fderiv hH_c2
    (closedGradBox_subset_openGradBox hWW' x hp) hq]
  exact hH_conc p hp q hq

/-- **Linearized Lasry–Lions monotonicity** on `zeroSumSubspace d`. -/
theorem linearized_lasryLions_monotone {d : ℕ} {φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_diff : ∀ x : Fin d, ∀ η ∈ probSimplexSet d, DifferentiableAt ℝ (φ x) η)
    (hφ_cont : ∀ x : Fin d, ContinuousOn (fderiv ℝ (φ x)) (probSimplexSet d))
    (hφ_mono : IsLasryLionsMonotone φ)
    {η h : EuclideanSpace ℝ (Fin d)} (hη : η ∈ probSimplexSet d) (hh : h ∈ zeroSumSubspace d) :
    0 ≤ ∑ x : Fin d, fderiv ℝ (φ x) η h * h.ofLp x := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  have : NeZero d := ⟨hd0⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let η_mid : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ) / (d : ℝ))
  have hη_mid : η_mid ∈ probSimplexSet d := mem_probSimplexSet_iff.2 ⟨fun _ ↦ by positivity, by
    simp [η_mid, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_inv_cancel₀ hd_pos.ne']⟩
  let ηOf : ℝ → EuclideanSpace ℝ (Fin d) := fun δ ↦ (1 - δ) • η + δ • η_mid
  have hηOf_mem : ∀ δ ∈ Ioo (0 : ℝ) 1, ηOf δ ∈ probSimplexSet d := fun δ hδ ↦
    convex_probSimplexSet d hη hη_mid (sub_nonneg.mpr hδ.2.le) hδ.1.le (by ring)
  have hinterior : ∀ δ ∈ Ioo (0 : ℝ) 1,
      0 ≤ ∑ x : Fin d, fderiv ℝ (φ x) (ηOf δ) h * h.ofLp x := fun δ hδ ↦ by
    have hδ_pos : 0 < δ := hδ.1
    let r : ℝ := (δ / (d : ℝ)) / (‖h‖ + 1)
    have hev_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 ≤ ∑ x : Fin d, ((φ x (ηOf δ + ε • h) - φ x (ηOf δ)) / ε) * h.ofLp x := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r)] with ε hε
      have hpert_mem : ηOf δ + ε • h ∈ probSimplexSet d := mem_probSimplexSet_iff.2 ⟨fun x ↦ by
        have hx_lo : δ / (d : ℝ) ≤ (ηOf δ).ofLp x := by
          change δ / (d : ℝ) ≤ (1 - δ) * η.ofLp x + δ * (1 / (d : ℝ))
          rw [mul_one_div]; linarith [mul_nonneg (sub_nonneg.mpr hδ.2.le) (hη.1 x)]
        have hh_abs : |h.ofLp x| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h x
        have hε_le : ε * (‖h‖ + 1) ≤ δ / (d : ℝ) := ((lt_div_iff₀ (by positivity)).mp hε.2).le
        change 0 ≤ (ηOf δ).ofLp x + ε * h.ofLp x
        have h2 : -(ε * (‖h‖ + 1)) ≤ ε * h.ofLp x := by
          nlinarith only [hε.1, (neg_le_abs (h.ofLp x)).trans hh_abs]
        linarith only [hx_lo, hε_le, h2], by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, (hηOf_mem δ hδ).2, mem_zeroSumSubspace_iff.mp hh, mul_zero, add_zero]⟩
      refine (div_nonneg (hφ_mono ⟨ηOf δ + ε • h, hpert_mem⟩ ⟨ηOf δ, hηOf_mem δ hδ⟩)
        (sq_nonneg ε)).trans_eq ?_
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
      have hε_ne : ε ≠ 0 := hε.1.ne'; field_simp [hε_ne]
    refine ge_of_tendsto (tendsto_sum_finset fun x _ ↦ Tendsto.mul_const _ ?_) hev_pos
    have harg : HasDerivAt (fun ε : ℝ ↦ ηOf δ + ε • h) h 0 := by
      simpa [Pi.add_def] using
        (hasDerivAt_const (0 : ℝ) (ηOf δ)).add ((hasDerivAt_id' (0 : ℝ)).smul_const h)
    have hf0 : HasFDerivAt (φ x) (fderiv ℝ (φ x) (ηOf δ)) (ηOf δ + (0 : ℝ) • h) := by
      simpa using (hφ_diff x (ηOf δ) (hηOf_mem δ hδ)).hasFDerivAt
    exact (show HasDerivAt (fun ε : ℝ ↦ φ x (ηOf δ + ε • h)) _ 0 from by
      simpa [Function.comp_def] using hf0.comp_hasDerivAt 0 harg).tendsto_slope_zero_right.congr
      fun ε ↦ by simp [div_eq_inv_mul]
  have hηOf_tend : Tendsto ηOf (𝓝[>] 0) (𝓝[probSimplexSet d] η) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      have hc : Continuous ηOf := by fun_prop
      have h0 : ηOf 0 = η := by simp [ηOf]
      exact (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ using hηOf_mem δ hδ⟩
  refine ge_of_tendsto (tendsto_sum_finset fun x _ ↦ Tendsto.mul_const _
    (((ContinuousLinearMap.apply ℝ ℝ h).continuous.tendsto _).comp
      (((hφ_cont x).continuousWithinAt hη).tendsto.comp hηOf_tend))) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ using hinterior δ hδ


theorem hasDerivAt_ofLp {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {df : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hf : HasDerivAt f df s) (x : Fin d) :
    HasDerivAt (fun r ↦ (f r).ofLp x) (df.ofLp x) s :=
  hasDerivAt_pi.1 ((EuclideanSpace.equiv (Fin d) ℝ).hasFDerivAt.comp_hasDerivAt s hf) x

theorem hasDerivWithinAt_ofLp {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {df : EuclideanSpace ℝ (Fin d)} {S : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f df S s) (x : Fin d) :
    HasDerivWithinAt (fun r ↦ (f r).ofLp x) (df.ofLp x) S s :=
  hasDerivWithinAt_pi.1 ((EuclideanSpace.equiv (Fin d) ℝ).hasFDerivAt.comp_hasDerivWithinAt s hf) x


end Papers.arxiv_2602_13169
