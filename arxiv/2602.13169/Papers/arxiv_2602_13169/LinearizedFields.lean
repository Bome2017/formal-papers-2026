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

public import Papers.arxiv_2602_13169.RateCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Linearized MFG Operators, Solution Predicate, and Uniform Regularity Bounds

Linearized HJB and KFP vector fields (`linHJBField`, `linKFPField`), terminal condition
(`linTerminalVal`), classical BVP predicate (`IsLinearizedMFGSolutionOn`), uniform continuity and
operator-norm bounds along regular MFG equilibria (`arXiv:2602.13169v1`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace ContDiff

namespace Papers.arxiv_2602_13169

/-- Linearized backward HJB vector field along a background trajectory `(u, μ)`. -/
noncomputable def linHJBField {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v ρ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun x : Fin d ↦
    -⟪M.rateSelector x (discreteGrad (u s) x), discreteGrad v x⟫ -
      fderiv ℝ (M.runningMeanFieldCost x) (μ s) ρ

/-- Defining equality for `linHJBField`. -/
theorem linHJBField_def {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v ρ : EuclideanSpace ℝ (Fin d)) :
    linHJBField M u μ s v ρ = WithLp.toLp 2 fun x : Fin d ↦
      -⟪M.rateSelector x (discreteGrad (u s) x), discreteGrad v x⟫ -
        fderiv ℝ (M.runningMeanFieldCost x) (μ s) ρ := rfl

/-- Coordinate evaluation of `linHJBField`. -/
@[simp, grind =]
theorem linHJBField_ofLp {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v ρ : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    (linHJBField M u μ s v ρ).ofLp x =
      -⟪M.rateSelector x (discreteGrad (u s) x), discreteGrad v x⟫ -
        fderiv ℝ (M.runningMeanFieldCost x) (μ s) ρ := rfl

/-- Linearized forward KFP vector field along a background trajectory `(u, μ)`. -/
noncomputable def linKFPField {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v ρ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun x : Fin d ↦ ∑ y : Fin d,
    (ρ.ofLp y * (M.rateSelector y (discreteGrad (u s) y)).ofLp x + (μ s).ofLp y *
      (fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad v y)).ofLp x)

/-- Defining equality for `linKFPField`. -/
theorem linKFPField_def {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v ρ : EuclideanSpace ℝ (Fin d)) :
    linKFPField M u μ s v ρ = WithLp.toLp 2 fun x : Fin d ↦ ∑ y : Fin d,
      (ρ.ofLp y * (M.rateSelector y (discreteGrad (u s) y)).ofLp x + (μ s).ofLp y *
        (fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad v y)).ofLp x) := rfl

/-- Coordinate evaluation of `linKFPField`. -/
@[simp, grind =]
theorem linKFPField_ofLp {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v ρ : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    (linKFPField M u μ s v ρ).ofLp x = ∑ y : Fin d,
      (ρ.ofLp y * (M.rateSelector y (discreteGrad (u s) y)).ofLp x + (μ s).ofLp y *
        (fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad v y)).ofLp x) := rfl

/-- Linearized terminal value map `(fderiv ℝ (M.terminalCost x) μT ρT)_x`. -/
noncomputable def linTerminalVal {d : ℕ} (M : FiniteStateMFG d)
    (μT ρT : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun x : Fin d ↦ fderiv ℝ (M.terminalCost x) μT ρT

/-- Defining equality for `linTerminalVal`. -/
theorem linTerminalVal_def {d : ℕ} (M : FiniteStateMFG d) (μT ρT : EuclideanSpace ℝ (Fin d)) :
    linTerminalVal M μT ρT = WithLp.toLp 2 fun x : Fin d ↦ fderiv ℝ (M.terminalCost x) μT ρT := rfl

/-- Coordinate evaluation of `linTerminalVal`. -/
@[simp, grind =]
theorem linTerminalVal_ofLp {d : ℕ} (M : FiniteStateMFG d)
    (μT ρT : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    (linTerminalVal M μT ρT).ofLp x = fderiv ℝ (M.terminalCost x) μT ρT := rfl

theorem linHJBField_add {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v₁ ρ₁ v₂ ρ₂ : EuclideanSpace ℝ (Fin d)) :
    linHJBField M u μ s (v₁ + v₂) (ρ₁ + ρ₂) =
      linHJBField M u μ s v₁ ρ₁ + linHJBField M u μ s v₂ ρ₂ := by
  ext x; simp only [PiLp.add_apply, linHJBField_ofLp, discreteGrad_add, inner_add_right, map_add]
  ring

theorem linHJBField_smul {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s c : ℝ) (v ρ : EuclideanSpace ℝ (Fin d)) :
    linHJBField M u μ s (c • v) (c • ρ) = c • linHJBField M u μ s v ρ := by
  ext x; simp only [PiLp.smul_apply, smul_eq_mul, linHJBField_ofLp, discreteGrad_smul,
    inner_smul_right, map_smul]; ring

theorem linHJBField_sub {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v₁ ρ₁ v₂ ρ₂ : EuclideanSpace ℝ (Fin d)) :
    linHJBField M u μ s (v₁ - v₂) (ρ₁ - ρ₂) =
      linHJBField M u μ s v₁ ρ₁ - linHJBField M u μ s v₂ ρ₂ := by
  ext x; simp only [PiLp.sub_apply, linHJBField_ofLp, discreteGrad_sub, inner_sub_right, map_sub]
  ring

theorem linKFPField_add {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v₁ ρ₁ v₂ ρ₂ : EuclideanSpace ℝ (Fin d)) :
    linKFPField M u μ s (v₁ + v₂) (ρ₁ + ρ₂) =
      linKFPField M u μ s v₁ ρ₁ + linKFPField M u μ s v₂ ρ₂ := by
  ext x; simp only [PiLp.add_apply, linKFPField_ofLp, discreteGrad_add, map_add,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem linKFPField_smul {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s c : ℝ) (v ρ : EuclideanSpace ℝ (Fin d)) :
    linKFPField M u μ s (c • v) (c • ρ) = c • linKFPField M u μ s v ρ := by
  ext x; simp only [PiLp.smul_apply, smul_eq_mul, linKFPField_ofLp, discreteGrad_smul, map_smul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem linKFPField_sub {d : ℕ} (M : FiniteStateMFG d)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v₁ ρ₁ v₂ ρ₂ : EuclideanSpace ℝ (Fin d)) :
    linKFPField M u μ s (v₁ - v₂) (ρ₁ - ρ₂) =
      linKFPField M u μ s v₁ ρ₁ - linKFPField M u μ s v₂ ρ₂ := by
  ext x; simp only [PiLp.sub_apply, linKFPField_ofLp, discreteGrad_sub, map_sub,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem linTerminalVal_add {d : ℕ} (M : FiniteStateMFG d)
    (μT ρ₁ ρ₂ : EuclideanSpace ℝ (Fin d)) :
    linTerminalVal M μT (ρ₁ + ρ₂) = linTerminalVal M μT ρ₁ + linTerminalVal M μT ρ₂ := by
  ext x; simp [linTerminalVal_ofLp, map_add]

theorem linTerminalVal_smul {d : ℕ} (M : FiniteStateMFG d) (c : ℝ)
    (μT ρ : EuclideanSpace ℝ (Fin d)) :
    linTerminalVal M μT (c • ρ) = c • linTerminalVal M μT ρ := by
  ext x; simp [linTerminalVal_ofLp, map_smul]

theorem linTerminalVal_sub {d : ℕ} (M : FiniteStateMFG d)
    (μT ρ₁ ρ₂ : EuclideanSpace ℝ (Fin d)) :
    linTerminalVal M μT (ρ₁ - ρ₂) = linTerminalVal M μT ρ₁ - linTerminalVal M μT ρ₂ := by
  ext x; simp [linTerminalVal_ofLp, map_sub]

/-- Classical solution `(v, ρ)` on `[t₀, M.horizon]` to the linearized forward–backward MFG BVP
along `(M.valueSolOn t₀ η, M.measureSolOn t₀ η)` with initial measure perturbation `h` at `t₀`. -/
def IsLinearizedMFGSolutionOn {d : ℕ} (M : FiniteStateMFG d) (t₀ : ℝ) (η : ProbSimplex d)
    (h : EuclideanSpace ℝ (Fin d)) (v ρ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  t₀ ≤ M.horizon ∧ ContinuousOn v (Icc t₀ M.horizon) ∧ ContinuousOn ρ (Icc t₀ M.horizon) ∧
    ρ t₀ = h ∧
    (∀ x : Fin d, (v M.horizon).ofLp x =
      fderiv ℝ (M.terminalCost x) (M.measureSolOn t₀ η M.horizon) (ρ M.horizon)) ∧
    (∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d, HasDerivWithinAt (fun s ↦ (v s).ofLp x)
      (-⟪M.rateSelector x (discreteGrad (M.valueSolOn t₀ η t) x), discreteGrad (v t) x⟫ -
        fderiv ℝ (M.runningMeanFieldCost x) (M.measureSolOn t₀ η t) (ρ t)) (Icc t₀ M.horizon) t) ∧
    ∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d, HasDerivWithinAt (fun s ↦ (ρ s).ofLp x)
      (∑ y : Fin d, ((ρ t).ofLp y * (M.rateSelector y (discreteGrad (M.valueSolOn t₀ η t) y)).ofLp x
        + (M.measureSolOn t₀ η t).ofLp y *
            (fderiv ℝ (M.rateApprox y) (discreteGrad (M.valueSolOn t₀ η t) y)
              (discreteGrad (v t) y)).ofLp x)) (Icc t₀ M.horizon) t

/-- Defining equality for `IsLinearizedMFGSolutionOn`. -/
theorem isLinearizedMFGSolutionOn_def {d : ℕ} (M : FiniteStateMFG d) (t₀ : ℝ) (η : ProbSimplex d)
    (h : EuclideanSpace ℝ (Fin d)) (v ρ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLinearizedMFGSolutionOn M t₀ η h v ρ =
      (t₀ ≤ M.horizon ∧ ContinuousOn v (Icc t₀ M.horizon) ∧ ContinuousOn ρ (Icc t₀ M.horizon) ∧
        ρ t₀ = h ∧
        (∀ x : Fin d, (v M.horizon).ofLp x =
          fderiv ℝ (M.terminalCost x) (M.measureSolOn t₀ η M.horizon) (ρ M.horizon)) ∧
        (∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d, HasDerivWithinAt (fun s ↦ (v s).ofLp x)
          (-⟪M.rateSelector x (discreteGrad (M.valueSolOn t₀ η t) x), discreteGrad (v t) x⟫ -
            fderiv ℝ (M.runningMeanFieldCost x) (M.measureSolOn t₀ η t) (ρ t))
          (Icc t₀ M.horizon) t) ∧
        ∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d, HasDerivWithinAt (fun s ↦ (ρ s).ofLp x)
          (∑ y : Fin d, ((ρ t).ofLp y *
            (M.rateSelector y (discreteGrad (M.valueSolOn t₀ η t) y)).ofLp x +
            (M.measureSolOn t₀ η t).ofLp y *
              (fderiv ℝ (M.rateApprox y) (discreteGrad (M.valueSolOn t₀ η t) y)
                (discreteGrad (v t) y)).ofLp x)) (Icc t₀ M.horizon) t) := rfl

theorem IsLinearizedMFGSolutionOn.vec_eqs {d : ℕ} {M : FiniteStateMFG d} {t₀ : ℝ}
    {η : ProbSimplex d} {h : EuclideanSpace ℝ (Fin d)} {v ρ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsLinearizedMFGSolutionOn M t₀ η h v ρ) :
    v M.horizon = linTerminalVal M (M.measureSolOn t₀ η M.horizon) (ρ M.horizon) ∧
      (∀ t ∈ Icc t₀ M.horizon, HasDerivWithinAt v
        (linHJBField M (M.valueSolOn t₀ η) (M.measureSolOn t₀ η) t (v t) (ρ t))
        (Icc t₀ M.horizon) t) ∧
      (∀ t ∈ Icc t₀ M.horizon, HasDerivWithinAt ρ
        (linKFPField M (M.valueSolOn t₀ η) (M.measureSolOn t₀ η) t (v t) (ρ t))
        (Icc t₀ M.horizon) t) ∧
      (∀ t ∈ Ioo t₀ M.horizon, HasDerivAt v
        (linHJBField M (M.valueSolOn t₀ η) (M.measureSolOn t₀ η) t (v t) (ρ t)) t) ∧
      (∀ t ∈ Ioo t₀ M.horizon, HasDerivAt ρ
        (linKFPField M (M.valueSolOn t₀ η) (M.measureSolOn t₀ η) t (v t) (ρ t)) t) :=
  ⟨by ext x; exact hsol.2.2.2.2.1 x,
    fun t ht ↦ hasDerivWithinAt_of_coord_hasDerivWithinAt _ (hsol.2.2.2.2.2.1 t ht),
    fun t ht ↦ hasDerivWithinAt_of_coord_hasDerivWithinAt _ (hsol.2.2.2.2.2.2 t ht),
    fun t ht ↦ hasDerivAt_of_coord_hasDerivWithinAt _ ht
      (hsol.2.2.2.2.2.1 t (Ioo_subset_Icc_self ht)),
    fun t ht ↦ hasDerivAt_of_coord_hasDerivWithinAt _ ht
      (hsol.2.2.2.2.2.2 t (Ioo_subset_Icc_self ht))⟩

theorem linKFPField_mem_zeroSumSubspace {d : ℕ} {M : FiniteStateMFG d}
    (hγ : ∀ y p, IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector y p)
    (u μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (v ρ : EuclideanSpace ℝ (Fin d)) :
    linKFPField M u μ s v ρ ∈ zeroSumSubspace d := by
  rw [mem_zeroSumSubspace_iff]; simp only [linKFPField_ofLp]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_ofLp_eq_zero_of_mem_admissibleRateVec (hγ y _).1,
    mem_zeroSumSubspace_iff.mp (M.fderiv_rateApprox_mem_zeroSumSubspace y _ _),
    mul_zero, mul_zero, add_zero]

theorem sum_mul_eq_inner_discreteGrad {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : ∑ x : Fin d, w.ofLp x = 0) (z : EuclideanSpace ℝ (Fin d)) (y : Fin d) :
    ∑ x : Fin d, z.ofLp x * w.ofLp x = ⟪w, discreteGrad z y⟫ := by
  rw [PiLp.inner_apply, ← sub_zero (∑ x : Fin d, z.ofLp x * w.ofLp x),
    ← mul_zero (z.ofLp y), ← hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by
    simp only [discreteGrad_ofLp, RCLike.inner_apply, conj_trivial]; ring

private theorem isCompact_closedGradBox_inter {d : ℕ} (W : ℝ) (x : Fin d) :
    IsCompact (closedGradBox d W x ∩ gradSubspace x) := by
  have hclosed : IsClosed (closedGradBox d W x ∩ gradSubspace x) := by
    refine IsClosed.inter ?_ (gradSubspace x).isClosed_of_finiteDimensional
    rw [show closedGradBox d W x = ⋂ y ∈ (Finset.univ.erase x : Finset (Fin d)),
        (fun p : EuclideanSpace ℝ (Fin d) ↦ |p.ofLp y|) ⁻¹' Iic W by ext p; simp [Finset.mem_erase]]
    exact isClosed_biInter fun y _ ↦ isClosed_Iic.preimage (EuclideanSpace.proj y).continuous.abs
  refine isCompact_of_isClosed_isBounded hclosed (isBounded_iff_forall_norm_le.mpr
    ⟨Real.sqrt (d : ℝ) * max W 0, fun p hp ↦ norm_le_sqrt_mul_of_abs_ofLp_le
      (le_max_right W 0) fun y ↦ ?_⟩)
  by_cases hy : y = x
  · subst hy; rw [show p.ofLp y = 0 from hp.2, abs_zero]; exact le_max_right W 0
  · exact (hp.1 y hy).trans (le_max_left W 0)

theorem extract_mfg_reg_bounds {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ W W' C2H R_A B_dF B_dg B_dγ B_H2 : ℝ, ∃ L_F L_g L_γ L_dγ : ℝ≥0,
      0 < C2H ∧ W < W' ∧ 0 ≤ R_A ∧ 0 ≤ B_dF ∧ 0 ≤ B_dg ∧ 0 ≤ B_dγ ∧ 0 ≤ B_H2 ∧
      (∀ t₀ ∈ Icc 0 M.horizon, ∀ η : ProbSimplex d, ∀ s ∈ Icc t₀ M.horizon, ∀ y : Fin d,
        discreteGrad (M.valueSolOn t₀ η s) y ∈ closedGradBox d W y ∩ gradSubspace y) ∧
      (∀ x : Fin d, ∀ a ∈ AdmissibleRateVec M.rateSet x, ‖a‖ ≤ R_A) ∧
      (∀ x : Fin d, LipschitzOnWith L_γ (M.rateSelector x)
        (closedGradBox d W x ∩ gradSubspace x)) ∧
      (∀ x : Fin d, ContDiffOn ℝ 2 (M.hamiltonian x) (openGradBox d W' x)) ∧
      (∀ x : Fin d, ∀ p ∈ closedGradBox d W x, ∀ q ∈ gradSubspace x,
        ⟪fderiv ℝ (M.rateApprox x) p q, q⟫ ≤ -2 * C2H * ‖q‖ ^ 2) ∧
      (∀ x : Fin d, LipschitzOnWith L_dγ (fderiv ℝ (M.rateApprox x)) (closedGradBox d W x)) ∧
      (∀ x : Fin d, ∀ p ∈ closedGradBox d W x ∩ gradSubspace x,
        ‖fderiv ℝ (M.rateApprox x) p‖ ≤ B_dγ) ∧
      (∀ x : Fin d, ∀ p ∈ closedGradBox d W x ∩ gradSubspace x,
        ‖fderiv ℝ (fderiv ℝ (M.hamiltonian x)) p‖ ≤ B_H2) ∧
      (∀ x : Fin d, LipschitzOnWith L_F (fderiv ℝ (M.runningMeanFieldCost x))
        (probSimplexSet d)) ∧
      (∀ x : Fin d, LipschitzOnWith L_g (fderiv ℝ (M.terminalCost x)) (probSimplexSet d)) ∧
      (∀ x : Fin d, ∀ ν ∈ probSimplexSet d, ‖fderiv ℝ (M.runningMeanFieldCost x) ν‖ ≤ B_dF) ∧
      (∀ x : Fin d, ∀ ν ∈ probSimplexSet d, ‖fderiv ℝ (M.terminalCost x) ν‖ ≤ B_dg) := by
  have hreg_c := hreg
  obtain ⟨_, hA_ne, hA_comp, hA_nn, hf_cont, hγ, hF_diff, hg_diff, ⟨L_F, hF_lip⟩, ⟨L_g, hg_lip⟩,
    _, _, W, W', C2H, L_H2, hC2H, hWW', ⟨r₀, hr₀, hr₀W⟩, hH_reg⟩ := hreg_c
  obtain ⟨R_A, hRA_nn, hRA⟩ := exists_norm_bound_admissibleRateVec (d := d) M.rateSet hA_ne hA_comp
  obtain ⟨L_dγ, hLdγ⟩ := M.exists_lipschitzOnWith_fderiv_rateApprox hWW'
    (fun x ↦ (hH_reg x).1) (fun x ↦ (hH_reg x).2.1)
  choose CFx hCFx using fun x ↦
    (isCompact_probSimplexSet d).exists_bound_of_continuousOn (hF_lip x).continuousOn
  choose Cgx hCgx using fun x ↦
    (isCompact_probSimplexSet d).exists_bound_of_continuousOn (hg_lip x).continuousOn
  choose Cγx hCγx using fun x ↦ (isCompact_closedGradBox_inter W x).exists_bound_of_continuousOn
    ((hLdγ x).continuousOn.mono inter_subset_left)
  choose CH2x hCH2x using fun x ↦ (isCompact_closedGradBox_inter W x).exists_bound_of_continuousOn
    (((hH_reg x).2.1).continuousOn.mono inter_subset_left)
  let B_dF : ℝ := max (Finset.univ.sup' Finset.univ_nonempty CFx) 0
  let B_dg : ℝ := max (Finset.univ.sup' Finset.univ_nonempty Cgx) 0
  let B_dγ : ℝ := max (Finset.univ.sup' Finset.univ_nonempty Cγx) 0
  let B_H2 : ℝ := max (Finset.univ.sup' Finset.univ_nonempty CH2x) 0
  have hBdγ_le : ∀ x : Fin d, ∀ p ∈ closedGradBox d W x ∩ gradSubspace x,
      ‖fderiv ℝ (M.rateApprox x) p‖ ≤ B_dγ := fun x p hp ↦
    ((hCγx x p hp).trans (Finset.le_sup' Cγx (Finset.mem_univ x))).trans (le_max_left _ _)
  have hLγ : ∀ x : Fin d, LipschitzOnWith B_dγ.toNNReal (M.rateSelector x)
      (closedGradBox d W x ∩ gradSubspace x) := fun x ↦ by
    have hK_sub : closedGradBox d W x ∩ gradSubspace x ⊆ openGradBox d W' x :=
      inter_subset_left.trans (closedGradBox_subset_openGradBox hWW' x)
    have hconv := (convex_closedGradBox d W x).inter (gradSubspace x).convex
    have hlip_app : LipschitzOnWith B_dγ.toNNReal (M.rateApprox x)
        (closedGradBox d W x ∩ gradSubspace x) :=
      hconv.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun p hp ↦ (((M.contDiffOn_rateApprox (hH_reg x).1).differentiableOn one_ne_zero p
          (hK_sub hp)).differentiableAt ((isOpen_openGradBox d W' x).mem_nhds (hK_sub hp))))
        fun p hp ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
          exact hBdγ_le x p hp
    exact LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ by
      rw [← M.rateApprox_eq_rateSelector_of_mem_openGradBox hA_comp hf_cont (hγ x p₁) (hH_reg x).1
          ⟨hK_sub hp₁, hp₁.2⟩,
        ← M.rateApprox_eq_rateSelector_of_mem_openGradBox hA_comp hf_cont (hγ x p₂) (hH_reg x).1
          ⟨hK_sub hp₂, hp₂.2⟩]
      exact hlip_app.dist_le_mul p₁ hp₁ p₂ hp₂
  exact ⟨W, W', C2H, R_A, B_dF, B_dg, B_dγ, B_H2, L_F, L_g, B_dγ.toNNReal, L_dγ,
    hC2H, hWW', hRA_nn, le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun t₀ ht₀ η s hs y ↦ ⟨fun z _ ↦ (M.abs_discreteGrad_le_oscBoundAt hr₀ hA_comp hA_nn hf_cont
      (fun w η₁ hη₁ ↦ (hF_diff w η₁ hη₁).continuousAt.continuousWithinAt)
      (fun w η₁ hη₁ ↦ (hg_diff w η₁ hη₁).continuousAt.continuousWithinAt)
      ht₀.1 (M.isMFGSystemSolutionOn_sol hreg ht₀ η) hs y z).trans hr₀W,
      discreteGrad_mem_gradSubspace _ y⟩,
    hRA, hLγ, fun x ↦ (hH_reg x).1,
    fun x p hp q hq ↦ M.inner_fderiv_rateApprox_le hWW' (hH_reg x).1 (hH_reg x).2.2 hp hq,
    hLdγ, hBdγ_le,
    fun x p hp ↦ ((hCH2x x p hp).trans (Finset.le_sup' CH2x (Finset.mem_univ x))).trans
      (le_max_left _ _), hF_lip, hg_lip,
    fun x ν hν ↦ ((hCFx x ν hν).trans (Finset.le_sup' CFx (Finset.mem_univ x))).trans
      (le_max_left _ _),
    fun x ν hν ↦ ((hCgx x ν hν).trans (Finset.le_sup' Cgx (Finset.mem_univ x))).trans
      (le_max_left _ _)⟩

theorem continuousOn_linHJBField {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {a : ℝ} (ha : a ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    {v ρ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn v (Icc a M.horizon)) (hρ : ContinuousOn ρ (Icc a M.horizon)) :
    ContinuousOn (fun s ↦ linHJBField M (M.valueSolOn a η) (M.measureSolOn a η) s (v s) (ρ s))
      (Icc a M.horizon) := by
  have hsol := M.isMFGSystemSolutionOn_sol hreg ha η
  obtain ⟨_, _, hA_comp, _, hf_cont, hγ, _, _, ⟨L_F, hF_lip⟩, _, _, _, _⟩ := hreg
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.2 fun x ↦ ((((continuous_of_isOptimalRateSelector hA_comp (hf_cont x)
      (hγ x)).comp_continuousOn ((continuous_discreteGrad x).comp_continuousOn hsol.2.1)).inner
        ((continuous_discreteGrad x).comp_continuousOn hv)).neg).sub
          (((hF_lip x).continuousOn.comp hsol.2.2.1 hsol.2.2.2.1).clm_apply hρ))

theorem continuousOn_linKFPField {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {a : ℝ} (ha : a ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    {v ρ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn v (Icc a M.horizon)) (hρ : ContinuousOn ρ (Icc a M.horizon)) :
    ContinuousOn (fun s ↦ linKFPField M (M.valueSolOn a η) (M.measureSolOn a η) s (v s) (ρ s))
      (Icc a M.horizon) := by
  have hsol := M.isMFGSystemSolutionOn_sol hreg ha η
  obtain ⟨W, _, _, _, _, _, _, _, _, _, _, L_dγ, _, _, _, _, _, _, _, hbox, _, _, _, _, hLdγ,
    _, _, _, _, _, _⟩ := extract_mfg_reg_bounds hreg
  obtain ⟨_, _, hA_comp, _, hf_cont, hγ, _, _, _, _, _, _, _⟩ := hreg
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.2 fun x ↦ continuousOn_finsetSum _ fun y _ ↦
      (((EuclideanSpace.proj y).continuous.comp_continuousOn hρ).mul
        ((EuclideanSpace.proj x).continuous.comp_continuousOn
          ((continuous_of_isOptimalRateSelector hA_comp (hf_cont y) (hγ y)).comp_continuousOn
            ((continuous_discreteGrad y).comp_continuousOn hsol.2.1)))).add
        (((EuclideanSpace.proj y).continuous.comp_continuousOn hsol.2.2.1).mul
          ((EuclideanSpace.proj x).continuous.comp_continuousOn
            (((hLdγ y).continuousOn.comp ((continuous_discreteGrad y).comp_continuousOn hsol.2.1)
              fun s hs ↦ (hbox a ha η s hs y).1).clm_apply
                ((continuous_discreteGrad y).comp_continuousOn hv)))))

theorem norm_linHJBField_le {d : ℕ} {M : FiniteStateMFG d}
    {u μ : ℝ → EuclideanSpace ℝ (Fin d)} {s R_A B_dF : ℝ}
    (hRA_nn : 0 ≤ R_A) (hBdF_nn : 0 ≤ B_dF)
    (hRA : ∀ x : Fin d, ‖M.rateSelector x (discreteGrad (u s) x)‖ ≤ R_A)
    (hBdF : ∀ x : Fin d, ‖fderiv ℝ (M.runningMeanFieldCost x) (μ s)‖ ≤ B_dF)
    (v ρ : EuclideanSpace ℝ (Fin d)) :
    ‖linHJBField M u μ s v ρ‖ ≤
      2 * (d : ℝ) * R_A * ‖v‖ + Real.sqrt (d : ℝ) * B_dF * ‖ρ‖ := by
  refine (norm_le_sqrt_mul_of_abs_ofLp_le (B := 2 * Real.sqrt (d : ℝ) * R_A * ‖v‖ + B_dF * ‖ρ‖)
    (by positivity) fun x ↦ ?_).trans_eq (by
      calc Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ) * R_A * ‖v‖ + B_dF * ‖ρ‖)
        _ = 2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * R_A * ‖v‖ +
              Real.sqrt (d : ℝ) * B_dF * ‖ρ‖ := by ring
        _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)])
  rw [linHJBField_ofLp, show -⟪M.rateSelector x (discreteGrad (u s) x), discreteGrad v x⟫ -
      fderiv ℝ (M.runningMeanFieldCost x) (μ s) ρ =
      -(⟪M.rateSelector x (discreteGrad (u s) x), discreteGrad v x⟫ +
        fderiv ℝ (M.runningMeanFieldCost x) (μ s) ρ) by ring, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans ((mul_le_mul (hRA x)
      (norm_discreteGrad_le (norm_nonneg v)
        (fun y ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v y) x)
      (norm_nonneg _) hRA_nn).trans_eq (by ring)))
    (by rw [← Real.norm_eq_abs]; exact ((fderiv ℝ (M.runningMeanFieldCost x) (μ s)).le_opNorm
      ρ).trans (mul_le_mul_of_nonneg_right (hBdF x) (norm_nonneg _))))

theorem norm_linKFPField_le {d : ℕ} {M : FiniteStateMFG d}
    {u μ : ℝ → EuclideanSpace ℝ (Fin d)} {s R_A B_dγ : ℝ}
    (hRA_nn : 0 ≤ R_A) (hBdγ_nn : 0 ≤ B_dγ) (hμ : μ s ∈ probSimplexSet d)
    (hRA : ∀ y : Fin d, ‖M.rateSelector y (discreteGrad (u s) y)‖ ≤ R_A)
    (hBdγ : ∀ y : Fin d, ‖fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y)‖ ≤ B_dγ)
    (v ρ : EuclideanSpace ℝ (Fin d)) :
    ‖linKFPField M u μ s v ρ‖ ≤ 2 * (d : ℝ) * B_dγ * ‖v‖ + (d : ℝ) * R_A * ‖ρ‖ := by
  let α_u : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun r y x ↦ (M.rateSelector y (discreteGrad (u r) y)).ofLp x
  let w_s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun x : Fin d ↦ ∑ y : Fin d,
    (μ s).ofLp y * (fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad v y)).ofLp x
  have hsplit : linKFPField M u μ s v ρ = kfpField α_u s ρ + w_s := by
    ext x; rw [PiLp.add_apply, linKFPField_ofLp, kfpField_ofLp]
    simp [α_u, w_s, Finset.sum_add_distrib]
  have hk : ‖kfpField α_u s ρ‖ ≤ (d : ℝ) * R_A * ‖ρ‖ := by
    have h0 : kfpField α_u s 0 = 0 := by ext x; rw [kfpField_ofLp]; simp
    simpa [h0, sub_zero] using norm_kfpField_sub_le (s := s) hRA_nn (fun y x ↦
      (by simpa [α_u, Real.norm_eq_abs] using
        PiLp.norm_apply_le (M.rateSelector y (discreteGrad (u s) y)) x :
          |α_u s y x| ≤ _).trans (hRA y)) ρ 0
  have hw : ‖w_s‖ ≤ 2 * (d : ℝ) * B_dγ * ‖v‖ := by
    refine (norm_le_sqrt_mul_of_abs_ofLp_le (B := 2 * Real.sqrt (d : ℝ) * B_dγ * ‖v‖)
      (by positivity) fun x ↦ ?_).trans_eq (by
        calc Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ) * B_dγ * ‖v‖)
          _ = 2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * B_dγ * ‖v‖ := by ring
          _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)])
    calc |∑ y : Fin d, (μ s).ofLp y *
          (fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad v y)).ofLp x|
      _ ≤ ∑ y : Fin d, (μ s).ofLp y * (2 * Real.sqrt (d : ℝ) * B_dγ * ‖v‖) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg (hμ.1 y)]; refine mul_le_mul_of_nonneg_left ?_ (hμ.1 y)
            have hc : |(fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y)
                (discreteGrad v y)).ofLp x| ≤
                ‖fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad v y)‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
                (fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad v y)) x
            have hdg := norm_discreteGrad_le (norm_nonneg v)
              (fun z ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v z) y
            exact hc.trans (((fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y)).le_opNorm _).trans
              ((mul_le_mul (hBdγ y) hdg (norm_nonneg _) hBdγ_nn).trans_eq (by ring)))
      _ = 2 * Real.sqrt (d : ℝ) * B_dγ * ‖v‖ := by rw [← Finset.sum_mul, hμ.2, one_mul]
  rw [hsplit, add_comm]; exact (norm_add_le _ _).trans (add_le_add hw hk)

theorem norm_linFields_le {d : ℕ} {M : FiniteStateMFG d}
    {u μ : ℝ → EuclideanSpace ℝ (Fin d)} {s R_A B_dF B_dγ : ℝ}
    (hRA_nn : 0 ≤ R_A) (hBdF_nn : 0 ≤ B_dF) (hBdγ_nn : 0 ≤ B_dγ) (hμ : μ s ∈ probSimplexSet d)
    (hRA : ∀ x : Fin d, ‖M.rateSelector x (discreteGrad (u s) x)‖ ≤ R_A)
    (hBdF : ∀ x : Fin d, ‖fderiv ℝ (M.runningMeanFieldCost x) (μ s)‖ ≤ B_dF)
    (hBdγ : ∀ y : Fin d, ‖fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y)‖ ≤ B_dγ)
    (v ρ : EuclideanSpace ℝ (Fin d)) :
    ‖linHJBField M u μ s v ρ‖ ≤ max (2 * (d : ℝ) * R_A + Real.sqrt (d : ℝ) * B_dF)
        (2 * (d : ℝ) * B_dγ + (d : ℝ) * R_A) * max ‖v‖ ‖ρ‖ ∧
      ‖linKFPField M u μ s v ρ‖ ≤ max (2 * (d : ℝ) * R_A + Real.sqrt (d : ℝ) * B_dF)
        (2 * (d : ℝ) * B_dγ + (d : ℝ) * R_A) * max ‖v‖ ‖ρ‖ := by
  have hm_nn : 0 ≤ max ‖v‖ ‖ρ‖ := (norm_nonneg v).trans (le_max_left _ _)
  refine ⟨(norm_linHJBField_le hRA_nn hBdF_nn hRA hBdF v ρ).trans ?_,
    (norm_linKFPField_le hRA_nn hBdγ_nn hμ hRA hBdγ v ρ).trans ?_⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))).trans
      ((by ring : _ = (2 * (d : ℝ) * R_A + Real.sqrt (d : ℝ) * B_dF) * max ‖v‖ ‖ρ‖).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hm_nn))
  · exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))).trans
      ((by ring : _ = (2 * (d : ℝ) * B_dγ + (d : ℝ) * R_A) * max ‖v‖ ‖ρ‖).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hm_nn))


end Papers.arxiv_2602_13169
