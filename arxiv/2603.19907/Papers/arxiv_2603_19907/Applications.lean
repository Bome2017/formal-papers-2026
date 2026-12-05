module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kewei Wang and Georg Stadler,
"Infinite-dimensional spherical-radial decomposition for probabilistic functions, with
application to constrained optimal control and Gaussian process regression",
arXiv:2603.19907 (v1), https://arxiv.org/abs/2603.19907.
Original paper copyright (c) 2026 Kewei Wang and Georg Stadler, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2603_19907/README.md.
-/

public import Papers.arxiv_2603_19907.AffineConstraints

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Applications of `hiSRD` to PDE Optimal Control and Gaussian Process Regression

This module formalizes the mathematical formulations and structural reductions showing that both
motivating applications in `arXiv:2603.19907v1` (Examples 1.1–1.2 and Sections 4–5) fit the
hybrid infinite-dimensional spherical-radial decomposition (`hiSRD`) framework on genuine Hilbert
and Euclidean carriers.

## Main declarations

- **PDE-constrained chance optimization (Example 1.1, Section 4)**:
  `pdeReducedState`, `pdeReducedState_solves`, `continuous_pdeReducedState`,
  `pdeReducedState_add_right`, `pdeBoxLinear`, `pdeBoxOffset`, `pdeBoxMaxConstraint`,
  `convexOn_pdeBoxMaxConstraint`, `continuous_pdeBoxMaxConstraint`,
  `measurableSet_sublevel_pdeBoxMaxConstraint`, `probFunc_pdeBox_eq_integral_max_extendedChiCDF`,
  `integral_hiSRDEstimator_pdeBox_eq_probFunc`, `hiSRDTotalVar_pdeBox_eq_add`,
  `hiSRDEstimator_pdeBox_eq_mod`, `exists_pdeBox_slater_and_pullbackR2CQ`.
- **Chance-constrained Gaussian process regression (Example 1.2, Section 5)**:
  `gprRBFKernel`, `gprRBFKernel_symm`, `gprRBFKernel_diag_pos`, `gprPosteriorMap`,
  `isGaussian_map_gprPosteriorMap`, `charFun_map_gprPosteriorMap`,
  `gprOneSidedLinear`, `gprOneSidedOffset`, `gprTwoSidedLinear`, `gprTwoSidedOffset`,
  `gprTwoSidedMaxConstraint`, `probFunc_gprTwoSided_eq_integral_max_extendedChiCDF`,
  `integral_hiSRDEstimator_gprTwoSided_eq_probFunc`, `hiSRDTotalVar_gprTwoSided_eq_add`,
  `hiSRDEstimator_gprTwoSided_eq_mod`.

## Source correspondence

- Example 1.1 (`\label{ex:optcont}`, `\eqref{eq:ex:opt-contr}`, `\eqref{eq:redstate}`,
  `\eqref{eq:chance}`), Section 4 (`\eqref{eq:ex1-J}`–`\eqref{eq:state_linear3}`):
  `pdeReducedState`, `pdeReducedState_solves`, `pdeBoxMaxConstraint`, and the `hiSRD` theorems
  `probFunc_pdeBox_eq_integral_max_extendedChiCDF`, `integral_hiSRDEstimator_pdeBox_eq_probFunc`,
  `hiSRDTotalVar_pdeBox_eq_add`, `hiSRDEstimator_pdeBox_eq_mod`,
  `exists_pdeBox_slater_and_pullbackR2CQ`.
- Example 1.2 (`\label{ex:GPR}`, `\eqref{Eq:ObjFunc}`, `\eqref{Eq:ChanceConstrGPR}`,
  `\eqref{Eq:GPtransform}`), Section 5 (`\eqref{Eq:GPkernel}`–`\eqref{Eq:HeurConstr}`):
  `gprRBFKernel`, `gprPosteriorMap`, `isGaussian_map_gprPosteriorMap`,
  `charFun_map_gprPosteriorMap`, `gprOneSidedLinear`, `gprTwoSidedMaxConstraint`, and the
  `hiSRD` unbiasedness / variance decomposition theorems.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2603_19907

/-! ### 1. PDE-Constrained Chance Optimization (Example 1.1 & Section 4) -/

section PDEControl

variable {U H Y W : Type*}
  [AddCommMonoid U] [TopologicalSpace U] [Module ℝ U]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Reduced PDE state operator `y(u, ξ) = A⁻¹ (f - B ξ - C u)` solving `A y + B ξ + C u = f`
(`\eqref{eq:redstate}`, `\eqref{eq:state_linear1}`–`\eqref{eq:state_linear3}`). -/
def pdeReducedState (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W) (f : W) (u : U)
    (ξ : H) : Y :=
  A.symm (f - B ξ - C u)

theorem pdeReducedState_def (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W) (f : W) (u : U)
    (ξ : H) : pdeReducedState A B C f u ξ = A.symm (f - B ξ - C u) := by rfl

@[simp, grind =] theorem pdeReducedState_apply (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W)
    (f : W) (u : U) (ξ : H) : pdeReducedState A B C f u ξ = A.symm (f - B ξ - C u) := by rfl

/-- `pdeReducedState` solves the linear operator equation `A y + B ξ + C u = f`
(`\eqref{eq:redstate}`). -/
theorem pdeReducedState_solves (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W) (f : W) (u : U)
    (ξ : H) : A (pdeReducedState A B C f u ξ) + B ξ + C u = f := by
  rw [pdeReducedState_apply, A.apply_symm_apply]
  abel

/-- For fixed control `u`, `pdeReducedState A B C f u` is continuous in `ξ`. -/
theorem continuous_pdeReducedState (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W) (f : W)
    (u : U) : Continuous (pdeReducedState A B C f u) :=
  A.symm.continuous.comp ((continuous_const.sub B.continuous).sub continuous_const)

/-- Affine translation law of `pdeReducedState` in the stochastic input `ξ`:
`y(u, ξ₁ + ξ₂) = y(u, ξ₁) - A⁻¹ (B ξ₂)`. -/
theorem pdeReducedState_add_right (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W) (f : W)
    (u : U) (ξ₁ ξ₂ : H) :
    pdeReducedState A B C f u (ξ₁ + ξ₂) = pdeReducedState A B C f u ξ₁ - A.symm (B ξ₂) := by
  simp only [pdeReducedState_apply, map_add, map_sub]
  abel

/-- Continuous linear part of the `M`-point two-sided state box constraint (`Fin (M + M)`):
lower-bound rows `y_lo j - obs j y` have slope `ξ ↦ obs j (A⁻¹ (B ξ))`, while upper-bound rows
`obs j y - y_hi j` have slope `ξ ↦ -obs j (A⁻¹ (B ξ))`. -/
def pdeBoxLinear {M : ℕ} (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (obs : Fin M → (Y →L[ℝ] ℝ)) :
    Fin (M + M) → U → (H →L[ℝ] ℝ) :=
  Fin.append (fun j _ ↦ (obs j).comp (A.symm.toContinuousLinearMap.comp B))
    (fun j _ ↦ -((obs j).comp (A.symm.toContinuousLinearMap.comp B)))

omit [AddCommMonoid U] [TopologicalSpace U] [Module ℝ U] in
theorem pdeBoxLinear_def {M : ℕ} (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) :
    pdeBoxLinear (U := U) A B obs =
      Fin.append (fun j _ ↦ (obs j).comp (A.symm.toContinuousLinearMap.comp B))
        (fun j _ ↦ -((obs j).comp (A.symm.toContinuousLinearMap.comp B))) := by rfl

omit [AddCommMonoid U] [TopologicalSpace U] [Module ℝ U] in
@[simp] theorem pdeBoxLinear_castAdd {M : ℕ} (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) (j : Fin M) (u : U) :
    pdeBoxLinear (U := U) A B obs (Fin.castAdd M j) u =
      (obs j).comp (A.symm.toContinuousLinearMap.comp B) := by
  rw [pdeBoxLinear_def, Fin.append_left]

omit [AddCommMonoid U] [TopologicalSpace U] [Module ℝ U] in
@[simp] theorem pdeBoxLinear_addNat {M : ℕ} (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) (j : Fin M) (u : U) :
    pdeBoxLinear (U := U) A B obs (j.addNat M) u =
      -((obs j).comp (A.symm.toContinuousLinearMap.comp B)) := by
  rw [← Fin.natAdd_eq_addNat, pdeBoxLinear_def, Fin.append_right]

/-- Affine offset of the two-sided PDE state box constraint (`Fin (M + M)`). -/
def pdeBoxOffset {M : ℕ} (A : Y ≃L[ℝ] W) (C : U →L[ℝ] W) (f : W) (obs : Fin M → (Y →L[ℝ] ℝ))
    (y_lo y_hi : Fin M → ℝ) : Fin (M + M) → U → ℝ :=
  Fin.append (fun j u ↦ y_lo j - obs j (A.symm (f - C u)))
    (fun j u ↦ obs j (A.symm (f - C u)) - y_hi j)

theorem pdeBoxOffset_def {M : ℕ} (A : Y ≃L[ℝ] W) (C : U →L[ℝ] W) (f : W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) :
    pdeBoxOffset A C f obs y_lo y_hi =
      Fin.append (fun j u ↦ y_lo j - obs j (A.symm (f - C u)))
        (fun j u ↦ obs j (A.symm (f - C u)) - y_hi j) := by rfl

@[simp] theorem pdeBoxOffset_castAdd {M : ℕ} (A : Y ≃L[ℝ] W) (C : U →L[ℝ] W) (f : W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (j : Fin M) (u : U) :
    pdeBoxOffset A C f obs y_lo y_hi (Fin.castAdd M j) u =
      y_lo j - obs j (A.symm (f - C u)) := by
  rw [pdeBoxOffset_def, Fin.append_left]

@[simp] theorem pdeBoxOffset_addNat {M : ℕ} (A : Y ≃L[ℝ] W) (C : U →L[ℝ] W) (f : W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (j : Fin M) (u : U) :
    pdeBoxOffset A C f obs y_lo y_hi (j.addNat M) u =
      obs j (A.symm (f - C u)) - y_hi j := by
  rw [← Fin.natAdd_eq_addNat, pdeBoxOffset_def, Fin.append_right]

/-- Lower-bound row `y_lo j - obs j (pdeReducedState A B C f u ξ)` equals the `castAdd` affine
constraint row. -/
theorem pdeBoxRow_castAdd_eq {M : ℕ} (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W) (f : W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (j : Fin M) (u : U) (ξ : H) :
    affineConstraint (pdeBoxLinear A B obs (Fin.castAdd M j))
        (pdeBoxOffset A C f obs y_lo y_hi (Fin.castAdd M j)) u ξ =
      y_lo j - obs j (pdeReducedState A B C f u ξ) := by
  simp only [affineConstraint_apply, pdeBoxLinear_castAdd, pdeBoxOffset_castAdd,
    pdeReducedState_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hsub : f - B ξ - C u = (f - C u) - B ξ := by abel
  rw [hsub]
  simp only [map_sub]
  ring

/-- Upper-bound row `obs j (pdeReducedState A B C f u ξ) - y_hi j` equals the `natAdd` affine
constraint row. -/
theorem pdeBoxRow_natAdd_eq {M : ℕ} (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W) (f : W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (j : Fin M) (u : U) (ξ : H) :
    affineConstraint (pdeBoxLinear A B obs (Fin.natAdd M j))
        (pdeBoxOffset A C f obs y_lo y_hi (Fin.natAdd M j)) u ξ =
      obs j (pdeReducedState A B C f u ξ) - y_hi j := by
  simp only [affineConstraint_apply, Fin.natAdd_eq_addNat, pdeBoxLinear_addNat, pdeBoxOffset_addNat,
    pdeReducedState_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  have hsub : f - B ξ - C u = (f - C u) - B ξ := by abel
  rw [hsub]
  simp only [map_sub]
  ring

/-- Discretized joint box constraint `g(u, ξ) = sup_j max (y_lo j - obs j y) (obs j y - y_hi j)`
for the PDE-constrained chance problem (`\eqref{eq:chance}`). -/
noncomputable def pdeBoxMaxConstraint {M : ℕ} (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W)
    (f : W) (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) : U → H → ℝ :=
  maxAffineConstraint (pdeBoxLinear A B obs) (pdeBoxOffset A C f obs y_lo y_hi)

theorem pdeBoxMaxConstraint_def {M : ℕ} (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W)
    (f : W) (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) :
    pdeBoxMaxConstraint A B C f obs y_lo y_hi =
      maxAffineConstraint (pdeBoxLinear A B obs) (pdeBoxOffset A C f obs y_lo y_hi) := by
  rfl

@[simp, grind =] theorem pdeBoxMaxConstraint_apply {M : ℕ} (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W)
    (C : U →L[ℝ] W) (f : W) (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (u : U)
    (ξ : H) :
    pdeBoxMaxConstraint A B C f obs y_lo y_hi u ξ =
      maxAffineConstraint (pdeBoxLinear A B obs) (pdeBoxOffset A C f obs y_lo y_hi) u ξ := by
  rfl

/-- `pdeBoxMaxConstraint ... u ξ ≤ 0` holds iff `y_lo j ≤ obs j (pdeReducedState ...) ≤ y_hi j`
for every observation point `j : Fin M`. -/
theorem pdeBoxMaxConstraint_nonpos_iff {M : ℕ} [NeZero M] (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W)
    (C : U →L[ℝ] W) (f : W) (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (u : U)
    (ξ : H) :
    pdeBoxMaxConstraint A B C f obs y_lo y_hi u ξ ≤ 0 ↔
      ∀ j : Fin M, y_lo j ≤ obs j (pdeReducedState A B C f u ξ) ∧
        obs j (pdeReducedState A B C f u ξ) ≤ y_hi j := by
  have : NeZero (M + M) := ⟨by have := NeZero.ne M; omega⟩
  rw [pdeBoxMaxConstraint_apply, maxAffineConstraint_le_iff]
  constructor
  · intro h j
    have h1 := h (Fin.castAdd M j)
    have h2 := h (Fin.natAdd M j)
    rw [pdeBoxRow_castAdd_eq] at h1
    rw [pdeBoxRow_natAdd_eq] at h2
    exact ⟨by linarith, by linarith⟩
  · intro h k
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
    · rw [pdeBoxRow_castAdd_eq]; linarith [(h j).1]
    · rw [pdeBoxRow_natAdd_eq]; linarith [(h j).2]

/-- For `[NeZero M]`, `pdeBoxMaxConstraint A B C f obs y_lo y_hi u` is convex on `H`. -/
theorem convexOn_pdeBoxMaxConstraint {M : ℕ} [NeZero M] (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W)
    (C : U →L[ℝ] W) (f : W) (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (u : U) :
    ConvexOn ℝ univ (pdeBoxMaxConstraint A B C f obs y_lo y_hi u) := by
  have : NeZero (M + M) := ⟨by have := NeZero.ne M; omega⟩
  rw [pdeBoxMaxConstraint_def]
  exact convexOn_maxAffineConstraint (pdeBoxLinear A B obs)
    (pdeBoxOffset A C f obs y_lo y_hi) u

/-- For `[NeZero M]`, `pdeBoxMaxConstraint A B C f obs y_lo y_hi u` is continuous on `H`. -/
theorem continuous_pdeBoxMaxConstraint {M : ℕ} [NeZero M] (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W)
    (C : U →L[ℝ] W) (f : W) (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (u : U) :
    Continuous (pdeBoxMaxConstraint A B C f obs y_lo y_hi u) := by
  have : NeZero (M + M) := ⟨by have := NeZero.ne M; omega⟩
  rw [pdeBoxMaxConstraint_def]
  exact continuous_maxAffineConstraint (pdeBoxLinear A B obs)
    (pdeBoxOffset A C f obs y_lo y_hi) u

/-- For `[NeZero M]`, the PDE box constraint sublevel set `{ξ | pdeBoxMaxConstraint ... u ξ ≤ 0}`
is closed and Borel measurable. -/
theorem measurableSet_sublevel_pdeBoxMaxConstraint {M : ℕ} [NeZero M] [MeasurableSpace H]
    [BorelSpace H] (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W) (f : W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (u : U) :
    MeasurableSet {ξ : H | pdeBoxMaxConstraint A B C f obs y_lo y_hi u ξ ≤ 0} :=
  (isClosed_le (continuous_pdeBoxMaxConstraint A B C f obs y_lo y_hi u)
    continuous_const).measurableSet

/-- **hiSRD integral representation for PDE-constrained chance optimization.** -/
theorem probFunc_pdeBox_eq_integral_max_extendedChiCDF {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    [MeasurableSpace H] [BorelSpace H] (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W)
    (f : W) (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R]
    (u : U) :
    probFunc (pdeBoxMaxConstraint A B C f obs y_lo y_hi)
      (((stdGaussian (EuclideanSpace ℝ (Fin K))).prod μ_R).map
        (fun p ↦ ξ_bar + L_K p.1 + p.2)) u =
      ∫ z : H, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1,
        max 0 (extendedChiCDF K (rayExitDist (pdeBoxMaxConstraint A B C f obs y_lo y_hi)
            ξ_bar L_K u v z) -
          extendedChiCDF K (rayEntryDist (pdeBoxMaxConstraint A B C f obs y_lo y_hi)
            ξ_bar L_K u v z))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))) ∂μ_R :=
  probFunc_prod_gaussian_eq_integral_max_extendedChiCDF hK
    (pdeBoxMaxConstraint A B C f obs y_lo y_hi) ξ_bar L_K μ_R u
    (measurableSet_sublevel_pdeBoxMaxConstraint A B C f obs y_lo y_hi u)
    (convexOn_pdeBoxMaxConstraint A B C f obs y_lo y_hi u)

/-- **hiSRD estimator unbiasedness for PDE-constrained chance optimization.** -/
theorem integral_hiSRDEstimator_pdeBox_eq_probFunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K M : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) [NeZero M] [MeasurableSpace H] [BorelSpace H]
    (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W) (f : W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R]
    (u : U) {v : Fin N → Ω → sphere (0 : EuclideanSpace ℝ (Fin K)) 1} {z : Fin N → Ω → H}
    (h_law : ∀ i : Fin N, HasLaw (fun ω ↦ (v i ω, z i ω))
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R) P) :
    ∫ ω, hiSRDEstimator (pdeBoxMaxConstraint A B C f obs y_lo y_hi) ξ_bar L_K N
        (fun i ↦ v i ω) (fun i ↦ z i ω) u ∂P =
      probFunc (pdeBoxMaxConstraint A B C f obs y_lo y_hi)
        (((stdGaussian (EuclideanSpace ℝ (Fin K))).prod μ_R).map
          (fun p ↦ ξ_bar + L_K p.1 + p.2)) u :=
  integral_hiSRDEstimator_eq_probFunc hN hK (pdeBoxMaxConstraint A B C f obs y_lo y_hi)
    ξ_bar L_K μ_R u (convexOn_pdeBoxMaxConstraint A B C f obs y_lo y_hi u)
    (measurableSet_sublevel_pdeBoxMaxConstraint A B C f obs y_lo y_hi u) h_law

/-- **hiSRD total variance decomposition for PDE-constrained chance optimization.** -/
theorem hiSRDTotalVar_pdeBox_eq_add {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    [MeasurableSpace H] [BorelSpace H] (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W)
    (f : W) (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R]
    (u : U) :
    hiSRDTotalVar (pdeBoxMaxConstraint A B C f obs y_lo y_hi) ξ_bar L_K μ_R u =
      hiSRDSphericalVar (pdeBoxMaxConstraint A B C f obs y_lo y_hi) ξ_bar L_K μ_R u +
        hiSRDRemainderVar (pdeBoxMaxConstraint A B C f obs y_lo y_hi) ξ_bar L_K μ_R u :=
  hiSRDTotalVar_eq_add hK (pdeBoxMaxConstraint A B C f obs y_lo y_hi) ξ_bar L_K μ_R u
    (measurableSet_sublevel_pdeBoxMaxConstraint A B C f obs y_lo y_hi u)

/-- **Modified ray-distance identity for PDE box constraints (`\eqref{Eq:phi_u_dis2}`).** -/
theorem hiSRDEstimator_pdeBox_eq_mod {K M : ℕ} [NeZero M]
    (A : Y ≃L[ℝ] W) (B : H →L[ℝ] W) (C : U →L[ℝ] W) (f : W)
    (obs : Fin M → (Y →L[ℝ] ℝ)) (y_lo y_hi : Fin M → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : Fin N → H) (u : U)
    (h_ne : ∀ (i : Fin N) (j : Fin (M + M)),
      affineConstraint (pdeBoxLinear A B obs j)
        (pdeBoxOffset A C f obs y_lo y_hi j) u (ξ_bar + z i) ≠ 0) :
    hiSRDEstimator (pdeBoxMaxConstraint A B C f obs y_lo y_hi) ξ_bar L_K N v z u =
      (N : ℝ)⁻¹ * ∑ i : Fin N, max 0
        (extendedChiCDF K
          (modRayExitDist (pdeBoxLinear A B obs)
            (pdeBoxOffset A C f obs y_lo y_hi) ξ_bar L_K u (v i) (z i)) -
         extendedChiCDF K
          (modRayEntryDist (pdeBoxLinear A B obs)
            (pdeBoxOffset A C f obs y_lo y_hi) ξ_bar L_K u (v i) (z i))) := by
  have : NeZero (M + M) := ⟨by have := NeZero.ne M; omega⟩
  rw [pdeBoxMaxConstraint_def]
  exact hiSRDEstimator_maxAffine_eq_mod (pdeBoxLinear A B obs)
    (pdeBoxOffset A C f obs y_lo y_hi) ξ_bar L_K N v z u h_ne

/-- **Non-degenerate concrete witness (`M = 2`, `Y = ℝ`, `A = id`, `B ≠ 0`, `C ≠ 0`)**
satisfying strict mean feasibility `g_j(u, ξ_bar) < 0` for all `j : Fin 4` and
`SatisfiesPullbackR2CQ` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_pdeBox_slater_and_pullbackR2CQ :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (C : ℝ →L[ℝ] ℝ) (f : ℝ)
      (obs : Fin 2 → (ℝ →L[ℝ] ℝ)) (y_lo y_hi : Fin 2 → ℝ) (u : ℝ)
      (ξ_bar : EuclideanSpace ℝ (Fin 2))
      (L_2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      B ≠ 0 ∧ C ≠ 0 ∧
      (∀ j : Fin (2 + 2),
        affineConstraint (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs j)
          (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi j) u ξ_bar < 0) ∧
      SatisfiesPullbackR2CQ (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs)
        (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi) L_2 u := by
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 1)
  let C : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let f : ℝ := 1
  let obs : Fin 2 → (ℝ →L[ℝ] ℝ) :=
    ![ContinuousLinearMap.id ℝ ℝ, (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ]
  let y_lo : Fin 2 → ℝ := ![-1, -1]
  let y_hi : Fin 2 → ℝ := ![1, 1]
  let u : ℝ := 1
  let ξ_bar : EuclideanSpace ℝ (Fin 2) := 0
  let L_2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hrow0 (ξ : EuclideanSpace ℝ (Fin 2)) :
      affineConstraint (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs ⟨0, by omega⟩)
        (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi ⟨0, by omega⟩) u ξ =
        ξ.ofLp 0 - 1 := by
    change affineConstraint (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs (Fin.castAdd 2 0))
        (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi (Fin.castAdd 2 0)) u ξ = _
    rw [pdeBoxRow_castAdd_eq]
    simp [B, C, f, obs, y_lo, u, EuclideanSpace.inner_single_left]
    ring
  have hrow1 (ξ : EuclideanSpace ℝ (Fin 2)) :
      affineConstraint (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs ⟨1, by omega⟩)
        (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi ⟨1, by omega⟩) u ξ =
        2 * ξ.ofLp 0 - 1 := by
    change affineConstraint (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs (Fin.castAdd 2 1))
        (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi (Fin.castAdd 2 1)) u ξ = _
    rw [pdeBoxRow_castAdd_eq]
    simp [B, C, f, obs, y_lo, u, EuclideanSpace.inner_single_left]
    ring
  have hrow2 (ξ : EuclideanSpace ℝ (Fin 2)) :
      affineConstraint (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs ⟨2, by omega⟩)
        (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi ⟨2, by omega⟩) u ξ =
        -ξ.ofLp 0 - 1 := by
    change affineConstraint (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs (Fin.natAdd 2 0))
        (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi (Fin.natAdd 2 0)) u ξ = _
    rw [pdeBoxRow_natAdd_eq]
    simp [B, C, f, obs, y_hi, u, EuclideanSpace.inner_single_left]
  have hrow3 (ξ : EuclideanSpace ℝ (Fin 2)) :
      affineConstraint (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs ⟨3, by omega⟩)
        (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi ⟨3, by omega⟩) u ξ =
        -2 * ξ.ofLp 0 - 1 := by
    change affineConstraint (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs (Fin.natAdd 2 1))
        (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi (Fin.natAdd 2 1)) u ξ = _
    rw [pdeBoxRow_natAdd_eq]
    simp [B, C, f, obs, y_hi, u, EuclideanSpace.inner_single_left]
  refine ⟨B, C, f, obs, y_lo, y_hi, u, ξ_bar, L_2, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := DFunLike.congr_fun h0 (EuclideanSpace.single 0 1)
    simp [B] at h1
  · intro h0
    have h1 := DFunLike.congr_fun h0 1
    simp [C] at h1
  · intro j
    fin_cases j
    · dsimp only; rw [hrow0]; simp [ξ_bar]
    · dsimp only; rw [hrow1]; simp [ξ_bar]
    · dsimp only; rw [hrow2]; simp [ξ_bar]
    · dsimp only; rw [hrow3]; simp [ξ_bar]
  · rw [satisfiesPullbackR2CQ_iff]
    have hrow (k : Fin (2 + 2)) (ξ : EuclideanSpace ℝ (Fin 2)) :
        affineConstraint (pdeBoxLinear (ContinuousLinearEquiv.refl ℝ ℝ) B obs k)
          (pdeBoxOffset (ContinuousLinearEquiv.refl ℝ ℝ) C f obs y_lo y_hi k) u ξ =
        if k = 0 then ξ.ofLp 0 - 1
        else if k = 1 then 2 * ξ.ofLp 0 - 1
        else if k = 2 then -ξ.ofLp 0 - 1
        else -2 * ξ.ofLp 0 - 1 := by
      fin_cases k
      · exact hrow0 ξ
      · exact hrow1 ξ
      · exact hrow2 ξ
      · exact hrow3 ξ
    intro i j hij ⟨ξ, hξi, hξj⟩
    exfalso
    rw [hrow i ξ] at hξi
    rw [hrow j ξ] at hξj
    fin_cases i <;> fin_cases j <;> simp at hij hξi hξj <;> linarith

end PDEControl

/-! ### 2. Chance-Constrained Gaussian Process Regression (Example 1.2 & Section 5) -/

section GPR

variable {U H : Type*}

/-- Squared-exponential (RBF) covariance kernel with nugget (`\eqref{Eq:GPkernel}`):
`K(x, x') = σ^2 * exp (-‖x - x'‖^2 / (2 * l^2)) + δ_{x, x'} * σ_n^2`. -/
noncomputable def gprRBFKernel {d : ℕ} (l σ σ_n : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ ^ 2 * Real.exp (-‖x - x'‖ ^ 2 / (2 * l ^ 2)) + if x = x' then σ_n ^ 2 else 0

theorem gprRBFKernel_def {d : ℕ} (l σ σ_n : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    gprRBFKernel l σ σ_n x x' =
      σ ^ 2 * Real.exp (-‖x - x'‖ ^ 2 / (2 * l ^ 2)) + if x = x' then σ_n ^ 2 else 0 := by
  rfl

/-- Symmetry of `gprRBFKernel` in its spatial arguments. -/
theorem gprRBFKernel_symm {d : ℕ} (l σ σ_n : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    gprRBFKernel l σ σ_n x x' = gprRBFKernel l σ σ_n x' x := by
  simp only [gprRBFKernel_def, norm_sub_rev, eq_comm]

/-- Diagonal positivity of `gprRBFKernel` whenever `0 < σ` or `0 < σ_n`. -/
theorem gprRBFKernel_diag_pos {d : ℕ} {l σ σ_n : ℝ} (hpos : 0 < σ ∨ 0 < σ_n)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gprRBFKernel l σ σ_n x x := by
  simp only [gprRBFKernel_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one, ↓reduceIte]
  rcases hpos with hσ | hσn
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (sq_nonneg σ_n)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_pos hσn)

section PosteriorTransform

/-- Affine posterior reparameterization `ξ_post(u) = A(u) ξ_ref + ξ^*(u)`
(`\eqref{Eq:GPtransform}`). -/
def gprPosteriorMap [AddCommMonoid H] [TopologicalSpace H] [Module ℝ H] (A_op : H →L[ℝ] H)
    (ξ_star : H) (ξ_ref : H) : H :=
  A_op ξ_ref + ξ_star

theorem gprPosteriorMap_def [AddCommMonoid H] [TopologicalSpace H] [Module ℝ H] (A_op : H →L[ℝ] H)
    (ξ_star : H) (ξ_ref : H) :
    gprPosteriorMap A_op ξ_star ξ_ref = A_op ξ_ref + ξ_star := by rfl

@[simp, grind =] theorem gprPosteriorMap_apply [AddCommMonoid H] [TopologicalSpace H]
    [Module ℝ H] (A_op : H →L[ℝ] H) (ξ_star : H) (ξ_ref : H) :
    gprPosteriorMap A_op ξ_star ξ_ref = A_op ξ_ref + ξ_star := by rfl

/-- Pushforward of a Gaussian measure on a separable real Hilbert space under `gprPosteriorMap`
remains Gaussian (`\eqref{Eq:GPtransform}`). -/
theorem isGaussian_map_gprPosteriorMap [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] (μ_ref : Measure H) [IsGaussian μ_ref]
    (A_op : H →L[ℝ] H) (ξ_star : H) :
    IsGaussian (μ_ref.map (gprPosteriorMap A_op ξ_star)) := by
  have hcomp : μ_ref.map (gprPosteriorMap A_op ξ_star) =
      (μ_ref.map A_op).map (fun y : H ↦ y + ξ_star) := by
    rw [Measure.map_map (by fun_prop) A_op.continuous.measurable]
    rfl
  rw [hcomp]
  infer_instance

/-- **Covariance and mean transformation law for `gprPosteriorMap` (`\eqref{Eq:GPtransform}`).**
If `μ_ref` is a Borel measure on `H` with centered Gaussian characteristic function of covariance
operator `K₀ : H →L[ℝ] H` (`charFun μ_ref t = Complex.exp (-((⟪K₀ t, t⟫_ℝ : ℂ) / 2))`), then
`μ_ref.map (gprPosteriorMap A_op ξ_star)` has characteristic function with mean `ξ_star` and
covariance operator `A_op ∘L K₀ ∘L A_op†`. -/
theorem charFun_map_gprPosteriorMap [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ_ref : Measure H) (K₀ : H →L[ℝ] H) (A_op : H →L[ℝ] H) (ξ_star : H)
    (h_cf : ∀ t : H, charFun μ_ref t = Complex.exp (-((⟪K₀ t, t⟫_ℝ : ℂ) / 2))) (t : H) :
    charFun (μ_ref.map (gprPosteriorMap A_op ξ_star)) t =
      Complex.exp ((⟪t, ξ_star⟫_ℝ : ℂ) * Complex.I -
        (((⟪(A_op.comp (K₀.comp (ContinuousLinearMap.adjoint A_op))) t, t⟫_ℝ : ℂ)) / 2)) := by
  have hmeas : Measurable (gprPosteriorMap A_op ξ_star) :=
    (A_op.continuous.add continuous_const).measurable
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hpt (x : H) : Complex.exp ((⟪gprPosteriorMap A_op ξ_star x, t⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp ((⟪t, ξ_star⟫_ℝ : ℂ) * Complex.I) *
        Complex.exp ((⟪x, (ContinuousLinearMap.adjoint A_op) t⟫_ℝ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [gprPosteriorMap_apply, inner_add_left, Complex.ofReal_add, add_mul]
    rw [ContinuousLinearMap.adjoint_inner_right A_op x t, real_inner_comm t ξ_star]
    ring
  simp_rw [hpt, integral_const_mul]
  have hcf_adj : ∫ x : H,
      Complex.exp ((⟪x, (ContinuousLinearMap.adjoint A_op) t⟫_ℝ : ℂ) * Complex.I) ∂μ_ref =
      charFun μ_ref ((ContinuousLinearMap.adjoint A_op) t) := by
    rw [charFun_apply]
  rw [hcf_adj, h_cf ((ContinuousLinearMap.adjoint A_op) t), ← Complex.exp_add]
  congr 1
  simp only [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right A_op
    (K₀ ((ContinuousLinearMap.adjoint A_op) t)) t]
  ring

end PosteriorTransform

section GPRChanceConstraints

variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Continuous linear functional rows for discretized one-sided GPR lower-bound chance
constraints `ξ_lo j - obs j (A(u) ξ_ref + ξ_star(u)) ≤ 0` (Section 5.1, `M = n`). -/
def gprOneSidedLinear {M : ℕ} (A_op : U → H →L[ℝ] H) (obs : Fin M → (H →L[ℝ] ℝ)) :
    Fin M → U → (H →L[ℝ] ℝ) :=
  fun j u ↦ -((obs j).comp (A_op u))

theorem gprOneSidedLinear_def {M : ℕ} (A_op : U → H →L[ℝ] H) (obs : Fin M → (H →L[ℝ] ℝ)) :
    gprOneSidedLinear A_op obs = fun j u ↦ -((obs j).comp (A_op u)) := by rfl

/-- Affine offset rows for discretized one-sided GPR lower-bound chance constraints. -/
def gprOneSidedOffset {M : ℕ} (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo : Fin M → ℝ) :
    Fin M → U → ℝ :=
  fun j u ↦ ξ_lo j - obs j (ξ_star u)

theorem gprOneSidedOffset_def {M : ℕ} (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ))
    (ξ_lo : Fin M → ℝ) :
    gprOneSidedOffset ξ_star obs ξ_lo = fun j u ↦ ξ_lo j - obs j (ξ_star u) := by rfl

/-- Each one-sided GPR affine row equals
`ξ_lo j - obs j (gprPosteriorMap (A_op u) (ξ_star u) ξ_ref)`. -/
theorem gprOneSidedRow_eq {M : ℕ} (A_op : U → H →L[ℝ] H) (ξ_star : U → H)
    (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo : Fin M → ℝ) (j : Fin M) (u : U) (ξ_ref : H) :
    affineConstraint (gprOneSidedLinear A_op obs j) (gprOneSidedOffset ξ_star obs ξ_lo j) u
        ξ_ref =
      ξ_lo j - obs j (gprPosteriorMap (A_op u) (ξ_star u) ξ_ref) := by
  simp only [affineConstraint_apply, gprOneSidedLinear_def, gprOneSidedOffset_def,
    gprPosteriorMap_apply, neg_apply, ContinuousLinearMap.comp_apply, map_add]
  ring

/-- Continuous linear functional rows for two-sided GPR chance constraints
(`\eqref{Eq:ChanceConstrGPR}`) over `Fin (M + M)`. -/
def gprTwoSidedLinear {M : ℕ} (A_op : U → H →L[ℝ] H) (obs : Fin M → (H →L[ℝ] ℝ)) :
    Fin (M + M) → U → (H →L[ℝ] ℝ) :=
  Fin.append (fun j u ↦ -((obs j).comp (A_op u))) (fun j u ↦ (obs j).comp (A_op u))

theorem gprTwoSidedLinear_def {M : ℕ} (A_op : U → H →L[ℝ] H) (obs : Fin M → (H →L[ℝ] ℝ)) :
    gprTwoSidedLinear A_op obs =
      Fin.append (fun j u ↦ -((obs j).comp (A_op u))) (fun j u ↦ (obs j).comp (A_op u)) := by
  rfl

@[simp] theorem gprTwoSidedLinear_castAdd {M : ℕ} (A_op : U → H →L[ℝ] H)
    (obs : Fin M → (H →L[ℝ] ℝ)) (j : Fin M) (u : U) :
    gprTwoSidedLinear A_op obs (Fin.castAdd M j) u = -((obs j).comp (A_op u)) := by
  rw [gprTwoSidedLinear_def, Fin.append_left]

@[simp] theorem gprTwoSidedLinear_addNat {M : ℕ} (A_op : U → H →L[ℝ] H)
    (obs : Fin M → (H →L[ℝ] ℝ)) (j : Fin M) (u : U) :
    gprTwoSidedLinear A_op obs (j.addNat M) u = (obs j).comp (A_op u) := by
  rw [← Fin.natAdd_eq_addNat, gprTwoSidedLinear_def, Fin.append_right]

/-- Affine offset rows for two-sided GPR chance constraints (`\eqref{Eq:ChanceConstrGPR}`) over
`Fin (M + M)`. -/
def gprTwoSidedOffset {M : ℕ} (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ))
    (ξ_lo ξ_hi : Fin M → ℝ) : Fin (M + M) → U → ℝ :=
  Fin.append (fun j u ↦ ξ_lo j - obs j (ξ_star u)) (fun j u ↦ obs j (ξ_star u) - ξ_hi j)

theorem gprTwoSidedOffset_def {M : ℕ} (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ))
    (ξ_lo ξ_hi : Fin M → ℝ) :
    gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi =
      Fin.append (fun j u ↦ ξ_lo j - obs j (ξ_star u))
        (fun j u ↦ obs j (ξ_star u) - ξ_hi j) := by rfl

@[simp] theorem gprTwoSidedOffset_castAdd {M : ℕ} (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ))
    (ξ_lo ξ_hi : Fin M → ℝ) (j : Fin M) (u : U) :
    gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi (Fin.castAdd M j) u =
      ξ_lo j - obs j (ξ_star u) := by
  rw [gprTwoSidedOffset_def, Fin.append_left]

@[simp] theorem gprTwoSidedOffset_addNat {M : ℕ} (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ))
    (ξ_lo ξ_hi : Fin M → ℝ) (j : Fin M) (u : U) :
    gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi (j.addNat M) u =
      obs j (ξ_star u) - ξ_hi j := by
  rw [← Fin.natAdd_eq_addNat, gprTwoSidedOffset_def, Fin.append_right]

/-- Discretized two-sided GPR chance constraint (`\eqref{Eq:ChanceConstrGPR}`). -/
noncomputable def gprTwoSidedMaxConstraint {M : ℕ} (A_op : U → H →L[ℝ] H) (ξ_star : U → H)
    (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo ξ_hi : Fin M → ℝ) : U → H → ℝ :=
  maxAffineConstraint (gprTwoSidedLinear A_op obs) (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi)

theorem gprTwoSidedMaxConstraint_def {M : ℕ} (A_op : U → H →L[ℝ] H) (ξ_star : U → H)
    (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo ξ_hi : Fin M → ℝ) :
    gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi =
      maxAffineConstraint (gprTwoSidedLinear A_op obs)
        (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi) := by
  rfl

@[simp, grind =] theorem gprTwoSidedMaxConstraint_apply {M : ℕ} (A_op : U → H →L[ℝ] H)
    (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo ξ_hi : Fin M → ℝ) (u : U)
    (ξ_ref : H) :
    gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u ξ_ref =
      maxAffineConstraint (gprTwoSidedLinear A_op obs)
        (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi) u ξ_ref := by
  rfl

/-- `gprTwoSidedMaxConstraint ... u ξ_ref ≤ 0` holds iff
`ξ_lo j ≤ obs j (gprPosteriorMap (A_op u) (ξ_star u) ξ_ref) ≤ ξ_hi j` for all `j : Fin M`. -/
theorem gprTwoSidedMaxConstraint_nonpos_iff {M : ℕ} [NeZero M] (A_op : U → H →L[ℝ] H)
    (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo ξ_hi : Fin M → ℝ) (u : U)
    (ξ_ref : H) :
    gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u ξ_ref ≤ 0 ↔
      ∀ j : Fin M, ξ_lo j ≤ obs j (gprPosteriorMap (A_op u) (ξ_star u) ξ_ref) ∧
        obs j (gprPosteriorMap (A_op u) (ξ_star u) ξ_ref) ≤ ξ_hi j := by
  have : NeZero (M + M) := ⟨by have := NeZero.ne M; omega⟩
  rw [gprTwoSidedMaxConstraint_apply, maxAffineConstraint_le_iff]
  have hcast (j : Fin M) :
      affineConstraint (gprTwoSidedLinear A_op obs (Fin.castAdd M j))
          (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi (Fin.castAdd M j)) u ξ_ref =
        ξ_lo j - obs j (gprPosteriorMap (A_op u) (ξ_star u) ξ_ref) := by
    simp only [affineConstraint_apply, gprTwoSidedLinear_castAdd, gprTwoSidedOffset_castAdd,
      gprPosteriorMap_apply, neg_apply, ContinuousLinearMap.comp_apply, map_add]
    ring
  have hnat (j : Fin M) :
      affineConstraint (gprTwoSidedLinear A_op obs (Fin.natAdd M j))
          (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi (Fin.natAdd M j)) u ξ_ref =
        obs j (gprPosteriorMap (A_op u) (ξ_star u) ξ_ref) - ξ_hi j := by
    simp only [affineConstraint_apply, Fin.natAdd_eq_addNat, gprTwoSidedLinear_addNat,
      gprTwoSidedOffset_addNat, gprPosteriorMap_apply, ContinuousLinearMap.comp_apply, map_add]
    ring
  constructor
  · intro h j
    have h1 := h (Fin.castAdd M j)
    have h2 := h (Fin.natAdd M j)
    rw [hcast] at h1
    rw [hnat] at h2
    exact ⟨by linarith, by linarith⟩
  · intro h k
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
    · rw [hcast]; linarith [(h j).1]
    · rw [hnat]; linarith [(h j).2]

/-- For `[NeZero M]`, `gprTwoSidedMaxConstraint` is convex on `H`. -/
theorem convexOn_gprTwoSidedMaxConstraint {M : ℕ} [NeZero M] (A_op : U → H →L[ℝ] H)
    (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo ξ_hi : Fin M → ℝ) (u : U) :
    ConvexOn ℝ univ (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u) := by
  have : NeZero (M + M) := ⟨by have := NeZero.ne M; omega⟩
  rw [gprTwoSidedMaxConstraint_def]
  exact convexOn_maxAffineConstraint (gprTwoSidedLinear A_op obs)
    (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi) u

/-- For `[NeZero M]`, `gprTwoSidedMaxConstraint` is continuous on `H`. -/
theorem continuous_gprTwoSidedMaxConstraint {M : ℕ} [NeZero M] (A_op : U → H →L[ℝ] H)
    (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo ξ_hi : Fin M → ℝ) (u : U) :
    Continuous (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u) := by
  have : NeZero (M + M) := ⟨by have := NeZero.ne M; omega⟩
  rw [gprTwoSidedMaxConstraint_def]
  exact continuous_maxAffineConstraint (gprTwoSidedLinear A_op obs)
    (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi) u

/-- For `[NeZero M]`, `{ξ_ref | gprTwoSidedMaxConstraint ... u ξ_ref ≤ 0}` is Borel measurable. -/
theorem measurableSet_sublevel_gprTwoSidedMaxConstraint {M : ℕ} [NeZero M]
    [MeasurableSpace H] [BorelSpace H] (A_op : U → H →L[ℝ] H) (ξ_star : U → H)
    (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo ξ_hi : Fin M → ℝ) (u : U) :
    MeasurableSet {ξ_ref : H | gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u ξ_ref ≤ 0} :=
  (isClosed_le (continuous_gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u)
    continuous_const).measurableSet

/-- **hiSRD integral representation for two-sided GPR chance constraints.** -/
theorem probFunc_gprTwoSided_eq_integral_max_extendedChiCDF {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    [MeasurableSpace H] [BorelSpace H] (A_op : U → H →L[ℝ] H) (ξ_star : U → H)
    (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo ξ_hi : Fin M → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R]
    (u : U) :
    probFunc (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi)
      (((stdGaussian (EuclideanSpace ℝ (Fin K))).prod μ_R).map
        (fun p ↦ ξ_bar + L_K p.1 + p.2)) u =
      ∫ z : H, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1,
        max 0 (extendedChiCDF K (rayExitDist (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi)
            ξ_bar L_K u v z) -
          extendedChiCDF K (rayEntryDist (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi)
            ξ_bar L_K u v z))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))) ∂μ_R :=
  probFunc_prod_gaussian_eq_integral_max_extendedChiCDF hK
    (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi) ξ_bar L_K μ_R u
    (measurableSet_sublevel_gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u)
    (convexOn_gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u)

/-- **hiSRD estimator unbiasedness for two-sided GPR chance constraints.** -/
theorem integral_hiSRDEstimator_gprTwoSided_eq_probFunc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N K M : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) [NeZero M]
    [MeasurableSpace H] [BorelSpace H] (A_op : U → H →L[ℝ] H) (ξ_star : U → H)
    (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo ξ_hi : Fin M → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R]
    (u : U) {v : Fin N → Ω → sphere (0 : EuclideanSpace ℝ (Fin K)) 1} {z : Fin N → Ω → H}
    (h_law : ∀ i : Fin N, HasLaw (fun ω ↦ (v i ω, z i ω))
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R) P) :
    ∫ ω, hiSRDEstimator (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi) ξ_bar L_K N
        (fun i ↦ v i ω) (fun i ↦ z i ω) u ∂P =
      probFunc (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi)
        (((stdGaussian (EuclideanSpace ℝ (Fin K))).prod μ_R).map
          (fun p ↦ ξ_bar + L_K p.1 + p.2)) u :=
  integral_hiSRDEstimator_eq_probFunc hN hK
    (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi) ξ_bar L_K μ_R u
    (convexOn_gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u)
    (measurableSet_sublevel_gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u) h_law

/-- **hiSRD total variance decomposition for two-sided GPR chance constraints.** -/
theorem hiSRDTotalVar_gprTwoSided_eq_add {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    [MeasurableSpace H] [BorelSpace H] (A_op : U → H →L[ℝ] H) (ξ_star : U → H)
    (obs : Fin M → (H →L[ℝ] ℝ)) (ξ_lo ξ_hi : Fin M → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (μ_R : Measure H) [IsProbabilityMeasure μ_R]
    (u : U) :
    hiSRDTotalVar (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi) ξ_bar L_K μ_R u =
      hiSRDSphericalVar (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi) ξ_bar L_K μ_R u +
        hiSRDRemainderVar (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi) ξ_bar L_K μ_R u :=
  hiSRDTotalVar_eq_add hK (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi) ξ_bar L_K μ_R u
    (measurableSet_sublevel_gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi u)

/-- **Modified ray-distance identity for two-sided GPR chance constraints
(`\eqref{Eq:phi_u_dis2}`).** -/
theorem hiSRDEstimator_gprTwoSided_eq_mod {K M : ℕ} [NeZero M]
    (A_op : U → H →L[ℝ] H) (ξ_star : U → H) (obs : Fin M → (H →L[ℝ] ℝ))
    (ξ_lo ξ_hi : Fin M → ℝ) (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : Fin N → H) (u : U)
    (h_ne : ∀ (i : Fin N) (j : Fin (M + M)),
      affineConstraint (gprTwoSidedLinear A_op obs j)
        (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi j) u (ξ_bar + z i) ≠ 0) :
    hiSRDEstimator (gprTwoSidedMaxConstraint A_op ξ_star obs ξ_lo ξ_hi) ξ_bar L_K N v z u =
      (N : ℝ)⁻¹ * ∑ i : Fin N, max 0
        (extendedChiCDF K
          (modRayExitDist (gprTwoSidedLinear A_op obs)
            (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi) ξ_bar L_K u (v i) (z i)) -
         extendedChiCDF K
          (modRayEntryDist (gprTwoSidedLinear A_op obs)
            (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi) ξ_bar L_K u (v i) (z i))) := by
  have : NeZero (M + M) := ⟨by have := NeZero.ne M; omega⟩
  rw [gprTwoSidedMaxConstraint_def]
  exact hiSRDEstimator_maxAffine_eq_mod (gprTwoSidedLinear A_op obs)
    (gprTwoSidedOffset ξ_star obs ξ_lo ξ_hi) ξ_bar L_K N v z u h_ne

end GPRChanceConstraints

end GPR

end Papers.arxiv_2603_19907
