module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Hayat, Nathan Lichtlé, "Exponential
   stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov
   function", arXiv:2603.06411 (v1), https://arxiv.org/abs/2603.06411v1, DOI:
   https://doi.org/10.1109/TAC.2025.3644127. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06411.Diagonality
public import Mathlib.LinearAlgebra.LinearPMap
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized Spatial Differential Operator on `L²((0, L); ℝ²)`

This module embeds continuous states `(h, v)` on `[0, L]` into the Hilbert space
`L2StateSpace L = L²((0, L); ℝ²)`, constructs the graph `linSpatialGraph` of the linearized
viscous Saint-Venant spatial operator `𝒜 = -(A ∂_{xx} + B(x) ∂_x + C(x))` on classical `C²`
states satisfying the linearized boundary conditions, proves single-valuedness of this graph to
obtain the unbounded `LinearPMap` `linSpatialOperator`, and establishes density of its domain
`D(𝒜)` in `L²((0, L); ℝ²)`.

## Main declarations

* `stateVec`, `memLp_stateVec_of_continuousOn`, `toL2State`: pointwise `ℝ²` state vector and its
  canonical `L²((0, L); ℝ²)` embedding for functions continuous on `[0, L]`.
* `eqOn_Icc_of_toL2State_eq`: injectivity of `toL2State` on `C⁰([0, L]; ℝ²)` for `0 < L`.
* `HasRegularSteadyCoeffs`: regularity and non-vanishing coefficient conditions on `(H*, V*)`.
* `linSpatialGraph`, `linSpatialGraph_single_valued`, `linSpatialOperator`,
  `linSpatialOperator_congr_eqOn`: graph, unbounded linear operator
  `𝒜 : L2StateSpace L →ₗ.[ℝ] L2StateSpace L`, and congruence under equality on `[0, L]`.
* `toL2State_mem_linSpatialOperator_domain`, `linSpatialOperator_apply_toL2State`: domain
  membership and action of `𝒜` on classical `C²` states.
* `linSpatialOperator_domain_dense`: density of `D(𝒜)` in `L²((0, L); ℝ²)` via compactly
  supported `C²` approximation on `(0, L)`.

## Source correspondence

* Appendix D, Equations (69)–(70): `linSpatialGraph`,
  `linSpatialOperator`.
* Appendix D, property `(i)`: `linSpatialOperator_domain_dense`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix ENNReal Topology ContDiff

namespace Papers.arxiv_2603_06411

/-! ## Embedding of Continuous States into `L²((0, L); ℝ²)` -/

/-- Pointwise state vector `y(x) = (h(x), v(x))ᵀ ∈ ℝ²` in `EuclideanSpace ℝ (Fin 2)`. -/
def stateVec (h v : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![h x, v x]

/-- Unfolding lemma for `stateVec`. -/
theorem stateVec_def (h v : ℝ → ℝ) (x : ℝ) :
    stateVec h v x = WithLp.toLp 2 ![h x, v x] :=
  rfl

@[simp]
theorem stateVec_apply_zero (h v : ℝ → ℝ) (x : ℝ) : stateVec h v x 0 = h x :=
  rfl

@[simp]
theorem stateVec_apply_one (h v : ℝ → ℝ) (x : ℝ) : stateVec h v x 1 = v x :=
  rfl

private lemma continuousOn_stateVec {s : Set ℝ} {h v : ℝ → ℝ}
    (hh : ContinuousOn h s) (hv : ContinuousOn v s) :
    ContinuousOn (stateVec h v) s := by
  have hpi : ContinuousOn (fun x ↦ ![h x, v x]) s := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · simpa using hh
    · simpa using hv
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.continuous.comp_continuousOn
    hpi

/-- Any pair `(h, v)` continuous on `[0, L]` defines an `L²((0, L); ℝ²)`-integrable state
vector `x ↦ (h(x), v(x))ᵀ`. -/
theorem memLp_stateVec_of_continuousOn {L : ℝ} {h v : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (0 : ℝ) L)) (hv : ContinuousOn v (Icc (0 : ℝ) L)) :
    MemLp (stateVec h v) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
  (continuousOn_stateVec hh hv).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- Canonical embedding of a continuous state `(h, v)` on `[0, L]` into the Hilbert space
`L²((0, L); ℝ²)`. -/
def toL2State (L : ℝ) {h v : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (0 : ℝ) L)) (hv : ContinuousOn v (Icc (0 : ℝ) L)) :
    L2StateSpace L :=
  (memLp_stateVec_of_continuousOn hh hv).toLp (stateVec h v)

/-- Unfolding lemma for `toL2State`. -/
theorem toL2State_def (L : ℝ) {h v : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (0 : ℝ) L)) (hv : ContinuousOn v (Icc (0 : ℝ) L)) :
    toL2State L hh hv = (memLp_stateVec_of_continuousOn hh hv).toLp (stateVec h v) :=
  rfl

/-- The zero state embeds to `0` in `L2StateSpace L`. -/
theorem toL2State_zero (L : ℝ) :
    toL2State L (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (0 : ℝ) L))
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (0 : ℝ) L)) = 0 := by
  rw [Lp.ext_iff]
  have h1 := (memLp_stateVec_of_continuousOn
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (0 : ℝ) L))
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (0 : ℝ) L))).coeFn_toLp
  have h2 := Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Ioo (0 : ℝ) L))
  filter_upwards [h1, h2] with x hx1 hx2
  dsimp only [toL2State]
  rw [hx1, hx2]
  ext i
  fin_cases i <;> rfl

/-- Additivity of `toL2State` on pairs of continuous functions on `[0, L]`. -/
theorem toL2State_add {L : ℝ} {h₁ v₁ h₂ v₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Icc (0 : ℝ) L)) (hv₁ : ContinuousOn v₁ (Icc (0 : ℝ) L))
    (hh₂ : ContinuousOn h₂ (Icc (0 : ℝ) L)) (hv₂ : ContinuousOn v₂ (Icc (0 : ℝ) L)) :
    toL2State L (hh₁.add hh₂) (hv₁.add hv₂) =
      toL2State L hh₁ hv₁ + toL2State L hh₂ hv₂ := by
  rw [Lp.ext_iff]
  have h1 := (memLp_stateVec_of_continuousOn (hh₁.add hh₂) (hv₁.add hv₂)).coeFn_toLp
  have h2 := Lp.coeFn_add (toL2State L hh₁ hv₁) (toL2State L hh₂ hv₂)
  have h3 := (memLp_stateVec_of_continuousOn hh₁ hv₁).coeFn_toLp
  have h4 := (memLp_stateVec_of_continuousOn hh₂ hv₂).coeFn_toLp
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  change ((memLp_stateVec_of_continuousOn (hh₁.add hh₂) (hv₁.add hv₂)).toLp
    (stateVec (h₁ + h₂) (v₁ + v₂)) : ℝ → EuclideanSpace ℝ (Fin 2)) x = _
  rw [hx1, hx2, Pi.add_apply]
  change _ = (toL2State L hh₁ hv₁ : ℝ → EuclideanSpace ℝ (Fin 2)) x +
    (toL2State L hh₂ hv₂ : ℝ → EuclideanSpace ℝ (Fin 2)) x
  rw [toL2State, toL2State, hx3, hx4]
  ext i
  fin_cases i <;> simp [stateVec]

/-- Scalar homogeneity of `toL2State` on pairs of continuous functions on `[0, L]`. -/
theorem toL2State_smul {L : ℝ} (c : ℝ) {h v : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (0 : ℝ) L)) (hv : ContinuousOn v (Icc (0 : ℝ) L)) :
    toL2State L (hh.const_smul c) (hv.const_smul c) = c • toL2State L hh hv := by
  rw [Lp.ext_iff]
  have h1 := (memLp_stateVec_of_continuousOn (hh.const_smul c) (hv.const_smul c)).coeFn_toLp
  have h2 := Lp.coeFn_smul c (toL2State L hh hv)
  have h3 := (memLp_stateVec_of_continuousOn hh hv).coeFn_toLp
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change ((memLp_stateVec_of_continuousOn (hh.const_smul c) (hv.const_smul c)).toLp
    (stateVec (c • h) (c • v)) : ℝ → EuclideanSpace ℝ (Fin 2)) x = _
  rw [hx1, hx2, Pi.smul_apply]
  change _ = c • (toL2State L hh hv : ℝ → EuclideanSpace ℝ (Fin 2)) x
  rw [toL2State, hx3]
  ext i
  fin_cases i <;> simp [stateVec]

/-- Injectivity of `toL2State` on pairs of functions continuous on `[0, L]` when `0 < L`:
equal `L²((0, L); ℝ²)` classes agree pointwise everywhere on `[0, L]`. -/
theorem eqOn_Icc_of_toL2State_eq {L : ℝ} (hL : 0 < L) {h₁ v₁ h₂ v₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Icc (0 : ℝ) L)) (hv₁ : ContinuousOn v₁ (Icc (0 : ℝ) L))
    (hh₂ : ContinuousOn h₂ (Icc (0 : ℝ) L)) (hv₂ : ContinuousOn v₂ (Icc (0 : ℝ) L))
    (heq : toL2State L hh₁ hv₁ = toL2State L hh₂ hv₂) :
    EqOn h₁ h₂ (Icc (0 : ℝ) L) ∧ EqOn v₁ v₂ (Icc (0 : ℝ) L) := by
  rw [toL2State, toL2State, MemLp.toLp_eq_toLp_iff] at heq
  have hIoo : EqOn (stateVec h₁ v₁) (stateVec h₂ v₂) (Ioo (0 : ℝ) L) :=
    Measure.eqOn_Ioo_of_ae_eq volume heq
      ((continuousOn_stateVec hh₁ hv₁).mono Ioo_subset_Icc_self)
      ((continuousOn_stateVec hh₂ hv₂).mono Ioo_subset_Icc_self)
  have hIcc : EqOn (stateVec h₁ v₁) (stateVec h₂ v₂) (Icc (0 : ℝ) L) :=
    hIoo.of_subset_closure (continuousOn_stateVec hh₁ hv₁) (continuousOn_stateVec hh₂ hv₂)
      Ioo_subset_Icc_self (closure_Ioo hL.ne).symm.subset
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa using congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (hIcc hx)
  · simpa using congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (hIcc hx)

/-! ## Regularity of Steady Coefficients and Continuity of `𝒜(h, v)` -/

/-- Regularity and non-degeneracy conditions on the steady-state profiles `(H*, V*)` on `[0, L]`
ensuring that `linDifferentialExpr` maps `C²` states to `C⁰([0, L]; ℝ²)`. -/
def HasRegularSteadyCoeffs (L κ μ : ℝ) (Hstar Vstar : ℝ → ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ 2 Hstar ∧ ContDiff ℝ 2 Vstar ∧
    ∀ x ∈ Icc (0 : ℝ) L, Hstar x ≠ 0 ∧ Vstar x ≠ 0 ∧ 1 + κ * Hstar x / (3 * μ) ≠ 0

/-- Positive `C²` equilibrium profiles `(H*, V*)` with `0 ≤ κ` and `0 < μ` satisfy
`HasRegularSteadyCoeffs`. -/
theorem HasRegularSteadyCoeffs.of_pos {L κ μ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hμ : 0 < μ)
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar)
    (hHV : ∀ x ∈ Icc (0 : ℝ) L, 0 < Hstar x ∧ 0 < Vstar x) :
    HasRegularSteadyCoeffs L κ μ Hstar Vstar := by
  refine ⟨hL, hH, hV, fun x hx ↦ ?_⟩
  obtain ⟨hHx, hVx⟩ := hHV x hx
  refine ⟨hHx.ne', hVx.ne', ?_⟩
  positivity

private lemma contDiff_one_continuous_deriv' {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp hf).2.2.continuous

private lemma contDiff_two_continuous_deriv2' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  contDiff_one_continuous_deriv' ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2

private lemma continuousOn_linDifferentialExpr_coords {L g κ μ : ℝ}
    {Hstar Vstar h v : ℝ → ℝ}
    (hreg : HasRegularSteadyCoeffs L κ μ Hstar Vstar)
    (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 2 v) :
    ContinuousOn (fun x ↦ linDifferentialExpr g κ μ Hstar Vstar h v x 0) (Icc (0 : ℝ) L) ∧
      ContinuousOn (fun x ↦ linDifferentialExpr g κ μ Hstar Vstar h v x 1) (Icc (0 : ℝ) L) := by
  obtain ⟨_, hH, hV, hnondeg⟩ := hreg
  have hcH : ContinuousOn Hstar (Icc (0 : ℝ) L) := hH.continuous.continuousOn
  have hcV : ContinuousOn Vstar (Icc (0 : ℝ) L) := hV.continuous.continuousOn
  have hcdH : ContinuousOn (deriv Hstar) (Icc (0 : ℝ) L) :=
    (contDiff_one_continuous_deriv' (hH.of_le one_le_two)).continuousOn
  have hcdV : ContinuousOn (deriv Vstar) (Icc (0 : ℝ) L) :=
    (contDiff_one_continuous_deriv' (hV.of_le one_le_two)).continuousOn
  have hch : ContinuousOn h (Icc (0 : ℝ) L) := hh.continuous.continuousOn
  have hcv : ContinuousOn v (Icc (0 : ℝ) L) := hv.continuous.continuousOn
  have hcdh : ContinuousOn (deriv h) (Icc (0 : ℝ) L) :=
    (contDiff_one_continuous_deriv' (hh.of_le one_le_two)).continuousOn
  have hcdv : ContinuousOn (deriv v) (Icc (0 : ℝ) L) :=
    (contDiff_one_continuous_deriv' (hv.of_le one_le_two)).continuousOn
  have hcddv : ContinuousOn (deriv (deriv v)) (Icc (0 : ℝ) L) :=
    (contDiff_two_continuous_deriv2' hv).continuousOn
  have hcf : ContinuousOn (fun x ↦ frictionTerm κ μ (Hstar x) (Vstar x)) (Icc (0 : ℝ) L) := by
    intro x hx
    have hden : 1 + κ * Hstar x / (3 * μ) ≠ 0 := (hnondeg x hx).2.2
    simp only [frictionTerm_def]
    exact ((continuousWithinAt_const.mul (hcV x hx)).div
      (continuousWithinAt_const.add
        ((continuousWithinAt_const.mul (hcH x hx)).div_const _)) hden)
  refine ⟨?_, ?_⟩
  · have heq0 : (fun x ↦ linDifferentialExpr g κ μ Hstar Vstar h v x 0) = fun x ↦
        -(Vstar x * deriv h x + Hstar x * deriv v x +
          (deriv Vstar x * h x + deriv Hstar x * v x)) := by
      ext x
      simp [linDifferentialExpr_def, linMatrixA_def, linMatrixB_def, linMatrixC_def]
      ring
    rw [heq0]
    fun_prop
  · have hterm_B : ContinuousOn (fun x ↦
        (g - 4 * μ * deriv Vstar x / Hstar x) * deriv h x +
        (Vstar x - 4 * μ * deriv Hstar x / Hstar x) * deriv v x) (Icc (0 : ℝ) L) := by
      intro x hx
      have hHx : Hstar x ≠ 0 := (hnondeg x hx).1
      have h1 : ContinuousWithinAt (fun t ↦ g - 4 * μ * deriv Vstar t / Hstar t) (Icc 0 L) x :=
        continuousWithinAt_const.sub
          (((continuousWithinAt_const.mul (hcdV x hx)).div (hcH x hx) hHx))
      have h2 :
          ContinuousWithinAt (fun t ↦ Vstar t - 4 * μ * deriv Hstar t / Hstar t) (Icc 0 L) x :=
        (hcV x hx).sub (((continuousWithinAt_const.mul (hcdH x hx)).div (hcH x hx) hHx))
      exact (h1.mul (hcdh x hx)).add (h2.mul (hcdv x hx))
    have hterm_C1 : ContinuousOn (fun x ↦
        ((4 * μ * deriv Hstar x * deriv Vstar x - frictionTerm κ μ (Hstar x) (Vstar x)) /
          Hstar x ^ 2 -
          frictionTerm κ μ (Hstar x) (Vstar x) ^ 2 / (3 * μ * Hstar x * Vstar x)) * h x)
        (Icc (0 : ℝ) L) := by
      intro x hx
      have hHx : Hstar x ≠ 0 := (hnondeg x hx).1
      have hVx : Vstar x ≠ 0 := (hnondeg x hx).2.1
      have h1 : ContinuousWithinAt
          (fun t ↦ (4 * μ * deriv Hstar t * deriv Vstar t -
            frictionTerm κ μ (Hstar t) (Vstar t)) / Hstar t ^ 2) (Icc 0 L) x :=
        ((((continuousWithinAt_const.mul (hcdH x hx)).mul (hcdV x hx)).sub (hcf x hx)).div
          ((hcH x hx).pow 2) (pow_ne_zero 2 hHx))
      have h2 : ContinuousWithinAt
          (fun t ↦ frictionTerm κ μ (Hstar t) (Vstar t) ^ 2 / (3 * μ * Hstar t * Vstar t))
          (Icc 0 L) x := by
        by_cases hμ : μ = 0
        · simp only [hμ, mul_zero, zero_mul, div_zero]
          exact continuousWithinAt_const
        · have hden2 : 3 * μ * Hstar x * Vstar x ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hμ) hHx) hVx
          exact ((hcf x hx).pow 2).div
            (((continuousWithinAt_const.mul (hcH x hx)).mul (hcV x hx))) hden2
      exact (h1.sub h2).mul (hch x hx)
    have hterm_C2 : ContinuousOn (fun x ↦
        (deriv Vstar x + frictionTerm κ μ (Hstar x) (Vstar x) / (Hstar x * Vstar x)) * v x)
        (Icc (0 : ℝ) L) := by
      intro x hx
      have hHx : Hstar x ≠ 0 := (hnondeg x hx).1
      have hVx : Vstar x ≠ 0 := (hnondeg x hx).2.1
      have h1 : ContinuousWithinAt
          (fun t ↦ deriv Vstar t + frictionTerm κ μ (Hstar t) (Vstar t) / (Hstar t * Vstar t))
          (Icc 0 L) x :=
        (hcdV x hx).add ((hcf x hx).div ((hcH x hx).mul (hcV x hx)) (mul_ne_zero hHx hVx))
      exact h1.mul (hcv x hx)
    have heq1 : (fun x ↦ linDifferentialExpr g κ μ Hstar Vstar h v x 1) = fun x ↦
        -(-4 * μ * deriv (deriv v) x +
          ((g - 4 * μ * deriv Vstar x / Hstar x) * deriv h x +
            (Vstar x - 4 * μ * deriv Hstar x / Hstar x) * deriv v x) +
          (((4 * μ * deriv Hstar x * deriv Vstar x - frictionTerm κ μ (Hstar x) (Vstar x)) /
              Hstar x ^ 2 -
            frictionTerm κ μ (Hstar x) (Vstar x) ^ 2 / (3 * μ * Hstar x * Vstar x)) * h x +
            (deriv Vstar x +
              frictionTerm κ μ (Hstar x) (Vstar x) / (Hstar x * Vstar x)) * v x)) := by
      ext x
      simp [linDifferentialExpr_def, linMatrixA_def, linMatrixB_def, linMatrixC_def]
      ring
    rw [heq1]
    exact (((continuousOn_const.mul hcddv).add hterm_B).add (hterm_C1.add hterm_C2)).neg

/-! ## Graph and Unbounded Linear Operator `𝒜` -/

/-- Generator predicate for the graph of `𝒜`: classical `C²` states `(h, v)` satisfying the
linearized boundary conditions together with their image under `linDifferentialExpr`. -/
def IsClassicalGraphPair (L g κ μ b₀ b₁ c₁ : ℝ) (Hstar Vstar : ℝ → ℝ)
    (p : L2StateSpace L × L2StateSpace L) : Prop :=
  HasRegularSteadyCoeffs L κ μ Hstar Vstar ∧
    ∃ (h v : ℝ → ℝ)
      (hh : ContinuousOn h (Icc (0 : ℝ) L))
      (hv : ContinuousOn v (Icc (0 : ℝ) L))
      (h𝒜h : ContinuousOn (fun x ↦ linDifferentialExpr g κ μ Hstar Vstar h v x 0) (Icc (0 : ℝ) L))
      (h𝒜v : ContinuousOn (fun x ↦ linDifferentialExpr g κ μ Hstar Vstar h v x 1) (Icc (0 : ℝ) L)),
      IsClassicalDomainState L b₀ b₁ c₁ μ h v ∧
        p = (toL2State L hh hv, toL2State L h𝒜h h𝒜v)

/-- Graph of the linearized spatial differential operator `𝒜` in
`L²((0, L); ℝ²) × L²((0, L); ℝ²)` generated by `C²` states satisfying the linearized boundary
conditions (Appendix D, Equations (69)–(70)). -/
def linSpatialGraph (L g κ μ b₀ b₁ c₁ : ℝ) (Hstar Vstar : ℝ → ℝ) :
    Submodule ℝ (L2StateSpace L × L2StateSpace L) :=
  Submodule.span ℝ {p | IsClassicalGraphPair L g κ μ b₀ b₁ c₁ Hstar Vstar p}

private lemma isClassicalDomainState_zero (L b₀ b₁ c₁ μ : ℝ) :
    IsClassicalDomainState L b₀ b₁ c₁ μ 0 0 :=
  ⟨contDiff_const, contDiff_const, by simp, by simp, by simp⟩

private lemma isClassicalDomainState_add {L b₀ b₁ c₁ μ : ℝ} {h₁ v₁ h₂ v₂ : ℝ → ℝ}
    (h1 : IsClassicalDomainState L b₀ b₁ c₁ μ h₁ v₁)
    (h2 : IsClassicalDomainState L b₀ b₁ c₁ μ h₂ v₂) :
    IsClassicalDomainState L b₀ b₁ c₁ μ (h₁ + h₂) (v₁ + v₂) := by
  obtain ⟨hh₁, hv₁, hb0₁, hdv0₁, hbL₁⟩ := h1
  obtain ⟨hh₂, hv₂, hb0₂, hdv0₂, hbL₂⟩ := h2
  have hdv_add : ∀ x, deriv (v₁ + v₂) x = deriv v₁ x + deriv v₂ x := fun x ↦
    deriv_add (hv₁.differentiable two_ne_zero x) (hv₂.differentiable two_ne_zero x)
  refine ⟨hh₁.add hh₂, hv₁.add hv₂, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply]; linarith
  · simp only [hdv_add]; linarith
  · simp only [Pi.add_apply, hdv_add]; linarith

private lemma isClassicalDomainState_smul {L b₀ b₁ c₁ μ : ℝ} (c : ℝ) {h v : ℝ → ℝ}
    (h1 : IsClassicalDomainState L b₀ b₁ c₁ μ h v) :
    IsClassicalDomainState L b₀ b₁ c₁ μ (c • h) (c • v) := by
  obtain ⟨hh, hv, hb0, hdv0, hbL⟩ := h1
  have hdv_smul : ∀ x, deriv (c • v) x = c * deriv v x := fun x ↦
    deriv_const_smul c (hv.differentiable two_ne_zero x)
  refine ⟨hh.const_smul c, hv.const_smul c, ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hb0
  · simp only [hdv_smul]; linear_combination c * hdv0
  · simp only [Pi.smul_apply, smul_eq_mul, hdv_smul]; linear_combination c * hbL

private lemma linDifferentialExpr_zero (g κ μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    linDifferentialExpr g κ μ Hstar Vstar 0 0 x = 0 := by
  ext i
  fin_cases i <;>
    simp [linDifferentialExpr_def, linMatrixA_def, linMatrixB_def, linMatrixC_def]

private lemma linDifferentialExpr_add {g κ μ : ℝ} {Hstar Vstar h₁ v₁ h₂ v₂ : ℝ → ℝ}
    (hh₁ : ContDiff ℝ 2 h₁) (hv₁ : ContDiff ℝ 2 v₁)
    (hh₂ : ContDiff ℝ 2 h₂) (hv₂ : ContDiff ℝ 2 v₂) (x : ℝ) :
    linDifferentialExpr g κ μ Hstar Vstar (h₁ + h₂) (v₁ + v₂) x =
      linDifferentialExpr g κ μ Hstar Vstar h₁ v₁ x +
        linDifferentialExpr g κ μ Hstar Vstar h₂ v₂ x := by
  have hd_h : deriv (h₁ + h₂) x = deriv h₁ x + deriv h₂ x :=
    deriv_add (hh₁.differentiable two_ne_zero x) (hh₂.differentiable two_ne_zero x)
  have hd_v : deriv (v₁ + v₂) x = deriv v₁ x + deriv v₂ x :=
    deriv_add (hv₁.differentiable two_ne_zero x) (hv₂.differentiable two_ne_zero x)
  have hdd_h : deriv (deriv (h₁ + h₂)) x = deriv (deriv h₁) x + deriv (deriv h₂) x := by
    have hfun : deriv (h₁ + h₂) = deriv h₁ + deriv h₂ := funext fun t ↦
      deriv_add (hh₁.differentiable two_ne_zero t) (hh₂.differentiable two_ne_zero t)
    rw [hfun]
    exact deriv_add (((contDiff_succ_iff_deriv (n := 1)).mp hh₁).2.2.differentiable one_ne_zero x)
      (((contDiff_succ_iff_deriv (n := 1)).mp hh₂).2.2.differentiable one_ne_zero x)
  have hdd_v : deriv (deriv (v₁ + v₂)) x = deriv (deriv v₁) x + deriv (deriv v₂) x := by
    have hfun : deriv (v₁ + v₂) = deriv v₁ + deriv v₂ := funext fun t ↦
      deriv_add (hv₁.differentiable two_ne_zero t) (hv₂.differentiable two_ne_zero t)
    rw [hfun]
    exact deriv_add (((contDiff_succ_iff_deriv (n := 1)).mp hv₁).2.2.differentiable one_ne_zero x)
      (((contDiff_succ_iff_deriv (n := 1)).mp hv₂).2.2.differentiable one_ne_zero x)
  ext i
  fin_cases i <;>
    simp [linDifferentialExpr_def, linMatrixA_def, linMatrixB_def, linMatrixC_def,
      hd_h, hd_v, hdd_h, hdd_v] <;>
    ring

private lemma linDifferentialExpr_smul {g κ μ : ℝ} {Hstar Vstar h v : ℝ → ℝ}
    (c : ℝ) (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 2 v) (x : ℝ) :
    linDifferentialExpr g κ μ Hstar Vstar (c • h) (c • v) x =
      c • linDifferentialExpr g κ μ Hstar Vstar h v x := by
  have hd_h : deriv (c • h) x = c * deriv h x :=
    deriv_const_smul c (hh.differentiable two_ne_zero x)
  have hd_v : deriv (c • v) x = c * deriv v x :=
    deriv_const_smul c (hv.differentiable two_ne_zero x)
  have hdd_h : deriv (deriv (c • h)) x = c * deriv (deriv h) x := by
    have hfun : deriv (c • h) = c • deriv h := funext fun t ↦
      deriv_const_smul c (hh.differentiable two_ne_zero t)
    rw [hfun]
    exact deriv_const_smul c
      (((contDiff_succ_iff_deriv (n := 1)).mp hh).2.2.differentiable one_ne_zero x)
  have hdd_v : deriv (deriv (c • v)) x = c * deriv (deriv v) x := by
    have hfun : deriv (c • v) = c • deriv v := funext fun t ↦
      deriv_const_smul c (hv.differentiable two_ne_zero t)
    rw [hfun]
    exact deriv_const_smul c
      (((contDiff_succ_iff_deriv (n := 1)).mp hv).2.2.differentiable one_ne_zero x)
  ext i
  fin_cases i <;>
    simp [linDifferentialExpr_def, linMatrixA_def, linMatrixB_def, linMatrixC_def,
      hd_h, hd_v, hdd_h, hdd_v] <;>
    ring

private lemma toL2State_congr {L : ℝ} {h₁ v₁ h₂ v₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Icc (0 : ℝ) L)) (hv₁ : ContinuousOn v₁ (Icc (0 : ℝ) L))
    (hh₂ : ContinuousOn h₂ (Icc (0 : ℝ) L)) (hv₂ : ContinuousOn v₂ (Icc (0 : ℝ) L))
    (heqh : h₁ = h₂) (heqv : v₁ = v₂) :
    toL2State L hh₁ hv₁ = toL2State L hh₂ hv₂ := by
  subst heqh
  subst heqv
  rfl

/-- Every element of `linSpatialGraph` is either `0` or generated by a classical `C²` state
satisfying the linearized boundary conditions (`IsClassicalGraphPair`). -/
theorem mem_linSpatialGraph_imp_isClassicalGraphPair {L g κ μ b₀ b₁ c₁ : ℝ}
    {Hstar Vstar : ℝ → ℝ} {p : L2StateSpace L × L2StateSpace L}
    (hp : p ∈ linSpatialGraph L g κ μ b₀ b₁ c₁ Hstar Vstar) :
    p = 0 ∨ IsClassicalGraphPair L g κ μ b₀ b₁ c₁ Hstar Vstar p := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact Or.inr hx
  | zero => exact Or.inl rfl
  | add x y _ _ ihx ihy =>
    rcases ihx with rfl | hx
    · simpa using ihy
    rcases ihy with rfl | hy
    · simpa using Or.inr hx
    obtain ⟨hreg, h₁, v₁, hh₁, hv₁, h𝒜h₁, h𝒜v₁, hdom₁, rfl⟩ := hx
    obtain ⟨_, h₂, v₂, hh₂, hv₂, h𝒜h₂, h𝒜v₂, hdom₂, rfl⟩ := hy
    have hdom_add := isClassicalDomainState_add hdom₁ hdom₂
    obtain ⟨h𝒜h_add, h𝒜v_add⟩ :=
      continuousOn_linDifferentialExpr_coords (g := g) hreg hdom_add.1 hdom_add.2.1
    refine Or.inr ⟨hreg, h₁ + h₂, v₁ + v₂, hh₁.add hh₂, hv₁.add hv₂, h𝒜h_add, h𝒜v_add,
      hdom_add, ?_⟩
    rw [Prod.mk_add_mk]
    refine Prod.ext (toL2State_add hh₁ hv₁ hh₂ hv₂).symm ?_
    have hcongr_h : (fun t ↦ linDifferentialExpr g κ μ Hstar Vstar (h₁ + h₂) (v₁ + v₂) t 0) =
        (fun t ↦ linDifferentialExpr g κ μ Hstar Vstar h₁ v₁ t 0) +
          (fun t ↦ linDifferentialExpr g κ μ Hstar Vstar h₂ v₂ t 0) :=
      funext fun t ↦ by
        simp [linDifferentialExpr_add hdom₁.1 hdom₁.2.1 hdom₂.1 hdom₂.2.1 t]
    have hcongr_v : (fun t ↦ linDifferentialExpr g κ μ Hstar Vstar (h₁ + h₂) (v₁ + v₂) t 1) =
        (fun t ↦ linDifferentialExpr g κ μ Hstar Vstar h₁ v₁ t 1) +
          (fun t ↦ linDifferentialExpr g κ μ Hstar Vstar h₂ v₂ t 1) :=
      funext fun t ↦ by
        simp [linDifferentialExpr_add hdom₁.1 hdom₁.2.1 hdom₂.1 hdom₂.2.1 t]
    exact ((toL2State_congr h𝒜h_add h𝒜v_add (h𝒜h₁.add h𝒜h₂) (h𝒜v₁.add h𝒜v₂)
      hcongr_h hcongr_v).trans (toL2State_add h𝒜h₁ h𝒜v₁ h𝒜h₂ h𝒜v₂)).symm
  | smul c x _ ihx =>
    rcases ihx with rfl | hx
    · exact Or.inl (smul_zero c)
    obtain ⟨hreg, h₁, v₁, hh₁, hv₁, h𝒜h₁, h𝒜v₁, hdom₁, rfl⟩ := hx
    have hdom_smul := isClassicalDomainState_smul c hdom₁
    obtain ⟨h𝒜h_smul, h𝒜v_smul⟩ :=
      continuousOn_linDifferentialExpr_coords (g := g) hreg hdom_smul.1 hdom_smul.2.1
    refine Or.inr ⟨hreg, c • h₁, c • v₁, hh₁.const_smul c, hv₁.const_smul c,
      h𝒜h_smul, h𝒜v_smul, hdom_smul, ?_⟩
    rw [Prod.smul_mk]
    refine Prod.ext (toL2State_smul c hh₁ hv₁).symm ?_
    have hcongr_h : (fun t ↦ linDifferentialExpr g κ μ Hstar Vstar (c • h₁) (c • v₁) t 0) =
        c • (fun t ↦ linDifferentialExpr g κ μ Hstar Vstar h₁ v₁ t 0) :=
      funext fun t ↦ by
        simp [linDifferentialExpr_smul c hdom₁.1 hdom₁.2.1 t]
    have hcongr_v : (fun t ↦ linDifferentialExpr g κ μ Hstar Vstar (c • h₁) (c • v₁) t 1) =
        c • (fun t ↦ linDifferentialExpr g κ μ Hstar Vstar h₁ v₁ t 1) :=
      funext fun t ↦ by
        simp [linDifferentialExpr_smul c hdom₁.1 hdom₁.2.1 t]
    exact ((toL2State_congr h𝒜h_smul h𝒜v_smul (h𝒜h₁.const_smul c) (h𝒜v₁.const_smul c)
      hcongr_h hcongr_v).trans (toL2State_smul c h𝒜h₁ h𝒜v₁)).symm

private lemma deriv_eq_zero_of_eqOn_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hzero : EqOn f 0 (Icc (0 : ℝ) L)) :
    EqOn (deriv f) 0 (Icc (0 : ℝ) L) := by
  intro x hx
  have h1 : HasDerivWithinAt f (deriv f x) (Icc (0 : ℝ) L) x :=
    (hf x).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Icc (0 : ℝ) L) x :=
    (hasDerivWithinAt_const x (Icc (0 : ℝ) L) (0 : ℝ)).congr hzero (hzero hx)
  exact (h1.derivWithin (uniqueDiffOn_Icc hL x hx)).symm.trans
    (h2.derivWithin (uniqueDiffOn_Icc hL x hx))

/-- Single-valuedness of `linSpatialGraph`: if `(0, w)` belongs to the graph, then `w = 0`. -/
theorem linSpatialGraph_single_valued {L g κ μ b₀ b₁ c₁ : ℝ} {Hstar Vstar : ℝ → ℝ}
    {p : L2StateSpace L × L2StateSpace L}
    (hp : p ∈ linSpatialGraph L g κ μ b₀ b₁ c₁ Hstar Vstar) (hp0 : p.1 = 0) :
    p.2 = 0 := by
  rcases mem_linSpatialGraph_imp_isClassicalGraphPair hp with rfl | hgen
  · rfl
  obtain ⟨hreg, h, v, hh, hv, h𝒜h, h𝒜v, hdom, rfl⟩ := hgen
  have hL : 0 < L := hreg.1
  have h0_eq : toL2State L hh hv =
      toL2State L (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 L))
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 L)) := by
    change (toL2State L hh hv, toL2State L h𝒜h h𝒜v).1 = _
    rw [hp0, toL2State_zero]
  obtain ⟨hh_zero, hv_zero⟩ :=
    eqOn_Icc_of_toL2State_eq (h₂ := fun _ ↦ 0) (v₂ := fun _ ↦ 0) hL hh hv
      continuousOn_const continuousOn_const h0_eq
  have hdh_zero := deriv_eq_zero_of_eqOn_Icc hL (hdom.1.differentiable two_ne_zero) hh_zero
  have hdv_zero := deriv_eq_zero_of_eqOn_Icc hL (hdom.2.1.differentiable two_ne_zero) hv_zero
  have hddh_zero := deriv_eq_zero_of_eqOn_Icc hL
    (((contDiff_succ_iff_deriv (n := 1)).mp hdom.1).2.2.differentiable one_ne_zero) hdh_zero
  have hddv_zero := deriv_eq_zero_of_eqOn_Icc hL
    (((contDiff_succ_iff_deriv (n := 1)).mp hdom.2.1).2.2.differentiable one_ne_zero) hdv_zero
  have h𝒜_zero : ∀ x ∈ Icc (0 : ℝ) L, linDifferentialExpr g κ μ Hstar Vstar h v x = 0 := by
    intro x hx
    have hx1 : h x = 0 := hh_zero hx
    have hx2 : v x = 0 := hv_zero hx
    have hx3 : deriv h x = 0 := hdh_zero hx
    have hx4 : deriv v x = 0 := hdv_zero hx
    have hx5 : deriv (deriv h) x = 0 := hddh_zero hx
    have hx6 : deriv (deriv v) x = 0 := hddv_zero hx
    ext i
    fin_cases i <;>
      simp [linDifferentialExpr_def, linMatrixA_def, linMatrixB_def, linMatrixC_def,
        hx1, hx2, hx3, hx4, hx5, hx6]
  have h𝒜_toL2 : toL2State L h𝒜h h𝒜v =
      toL2State L (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 L))
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 L)) := by
    simp only [toL2State, MemLp.toLp_eq_toLp_iff]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    have h0 := h𝒜_zero x (Ioo_subset_Icc_self hx)
    ext i
    fin_cases i <;> simp [stateVec, h0]
  change toL2State L h𝒜h h𝒜v = 0
  rw [h𝒜_toL2, toL2State_zero]

/-- The unbounded linearized spatial differential operator
`𝒜 : L2StateSpace L →ₗ.[ℝ] L2StateSpace L` constructed from its single-valued graph
`linSpatialGraph` (Appendix D, Equations (69)–(70)). -/
def linSpatialOperator (L g κ μ b₀ b₁ c₁ : ℝ) (Hstar Vstar : ℝ → ℝ) :
    L2StateSpace L →ₗ.[ℝ] L2StateSpace L :=
  (linSpatialGraph L g κ μ b₀ b₁ c₁ Hstar Vstar).toLinearPMap

private lemma deriv_eqOn_Icc_of_eqOn' {L : ℝ} (hL : 0 < L) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (heq : EqOn f₁ f₂ (Icc (0 : ℝ) L)) :
    EqOn (deriv f₁) (deriv f₂) (Icc (0 : ℝ) L) := fun x hx ↦ by
  have h1 : HasDerivWithinAt f₁ (deriv f₁ x) (Icc (0 : ℝ) L) x :=
    (hf₁ x).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f₁ (deriv f₂ x) (Icc (0 : ℝ) L) x :=
    ((hf₂ x).hasDerivAt.hasDerivWithinAt).congr heq (heq hx)
  exact (h1.derivWithin (uniqueDiffOn_Icc hL x hx)).symm.trans
    (h2.derivWithin (uniqueDiffOn_Icc hL x hx))

private lemma isClassicalGraphPair_of_eqOn {L g κ μ b₀ b₁ c₁ : ℝ}
    {H₁ V₁ H₂ V₂ : ℝ → ℝ} {p : L2StateSpace L × L2StateSpace L}
    (hreg₂ : HasRegularSteadyCoeffs L κ μ H₂ V₂)
    (hH : EqOn H₁ H₂ (Icc (0 : ℝ) L)) (hV : EqOn V₁ V₂ (Icc (0 : ℝ) L))
    (hp : IsClassicalGraphPair L g κ μ b₀ b₁ c₁ H₁ V₁ p) :
    IsClassicalGraphPair L g κ μ b₀ b₁ c₁ H₂ V₂ p := by
  obtain ⟨hreg₁, h, v, hh, hv, h𝒜h₁, h𝒜v₁, hdom, rfl⟩ := hp
  have hL : 0 < L := hreg₁.1
  have hdH := deriv_eqOn_Icc_of_eqOn' hL (hreg₁.2.1.differentiable two_ne_zero)
    (hreg₂.2.1.differentiable two_ne_zero) hH
  have hdV := deriv_eqOn_Icc_of_eqOn' hL (hreg₁.2.2.1.differentiable two_ne_zero)
    (hreg₂.2.2.1.differentiable two_ne_zero) hV
  obtain ⟨h𝒜h₂, h𝒜v₂⟩ := continuousOn_linDifferentialExpr_coords (g := g) hreg₂ hdom.1 hdom.2.1
  refine ⟨hreg₂, h, v, hh, hv, h𝒜h₂, h𝒜v₂, hdom, Prod.ext rfl ?_⟩
  simp only [toL2State, MemLp.toLp_eq_toLp_iff]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
  have hx' : x ∈ Icc (0 : ℝ) L := Ioo_subset_Icc_self hx
  have hB : linMatrixB g μ H₁ V₁ x = linMatrixB g μ H₂ V₂ x := by
    simp only [linMatrixB_def, hH hx', hV hx', hdH hx', hdV hx']
  have hC : linMatrixC κ μ H₁ V₁ x = linMatrixC κ μ H₂ V₂ x := by
    simp only [linMatrixC_def, hH hx', hV hx', hdH hx', hdV hx']
  have hE : linDifferentialExpr g κ μ H₁ V₁ h v x = linDifferentialExpr g κ μ H₂ V₂ h v x := by
    simp only [linDifferentialExpr_def, hB, hC]
  ext i; fin_cases i <;> simp [stateVec, hE]

/-- Congruence of `linSpatialOperator` under pointwise equality of steady-state profiles on
`[0, L]`: because `[0, L]` (`0 < L`) determines `C²` derivatives uniquely, any two regular steady
states agreeing on `[0, L]` induce the identical unbounded spatial operator on `L²((0, L); ℝ²)`. -/
theorem linSpatialOperator_congr_eqOn {L g κ μ b₀ b₁ c₁ : ℝ}
    {H₁ V₁ H₂ V₂ : ℝ → ℝ}
    (hreg₁ : HasRegularSteadyCoeffs L κ μ H₁ V₁)
    (hreg₂ : HasRegularSteadyCoeffs L κ μ H₂ V₂)
    (hH : EqOn H₁ H₂ (Icc (0 : ℝ) L)) (hV : EqOn V₁ V₂ (Icc (0 : ℝ) L)) :
    linSpatialOperator L g κ μ b₀ b₁ c₁ H₁ V₁ = linSpatialOperator L g κ μ b₀ b₁ c₁ H₂ V₂ := by
  have hset : {p | IsClassicalGraphPair L g κ μ b₀ b₁ c₁ H₁ V₁ p} =
      {p | IsClassicalGraphPair L g κ μ b₀ b₁ c₁ H₂ V₂ p} :=
    Set.ext fun p ↦ ⟨isClassicalGraphPair_of_eqOn hreg₂ hH hV,
      isClassicalGraphPair_of_eqOn hreg₁ hH.symm hV.symm⟩
  simp only [linSpatialOperator, linSpatialGraph, hset]

/-- Any `C²` state `(h, v)` satisfying the linearized boundary conditions belongs to the domain of
`linSpatialOperator`. -/
theorem toL2State_mem_linSpatialOperator_domain {L g κ μ b₀ b₁ c₁ : ℝ}
    {Hstar Vstar h v : ℝ → ℝ}
    (hreg : HasRegularSteadyCoeffs L κ μ Hstar Vstar)
    (hdom : IsClassicalDomainState L b₀ b₁ c₁ μ h v)
    (hh : ContinuousOn h (Icc (0 : ℝ) L) := hdom.1.continuous.continuousOn)
    (hv : ContinuousOn v (Icc (0 : ℝ) L) := hdom.2.1.continuous.continuousOn) :
    toL2State L hh hv ∈ (linSpatialOperator L g κ μ b₀ b₁ c₁ Hstar Vstar).domain := by
  rw [linSpatialOperator, Submodule.toLinearPMap_domain, Submodule.mem_map]
  obtain ⟨h𝒜h, h𝒜v⟩ := continuousOn_linDifferentialExpr_coords (g := g) hreg hdom.1 hdom.2.1
  refine ⟨(toL2State L hh hv, toL2State L h𝒜h h𝒜v), Submodule.subset_span ?_, rfl⟩
  exact ⟨hreg, h, v, hh, hv, h𝒜h, h𝒜v, hdom, rfl⟩

/-- On a classical `C²` domain state `(h, v)`, `linSpatialOperator` evaluates to the `L²` class of
`linDifferentialExpr g κ μ Hstar Vstar h v`. -/
theorem linSpatialOperator_apply_toL2State {L g κ μ b₀ b₁ c₁ : ℝ}
    {Hstar Vstar h v : ℝ → ℝ}
    (hreg : HasRegularSteadyCoeffs L κ μ Hstar Vstar)
    (hdom : IsClassicalDomainState L b₀ b₁ c₁ μ h v)
    {hh : ContinuousOn h (Icc (0 : ℝ) L)}
    {hv : ContinuousOn v (Icc (0 : ℝ) L)}
    {h𝒜h : ContinuousOn (fun x ↦ linDifferentialExpr g κ μ Hstar Vstar h v x 0) (Icc (0 : ℝ) L)}
    {h𝒜v : ContinuousOn (fun x ↦ linDifferentialExpr g κ μ Hstar Vstar h v x 1) (Icc (0 : ℝ) L)}
    (hmem : toL2State L hh hv ∈ (linSpatialOperator L g κ μ b₀ b₁ c₁ Hstar Vstar).domain) :
    linSpatialOperator L g κ μ b₀ b₁ c₁ Hstar Vstar ⟨toL2State L hh hv, hmem⟩ =
      toL2State L h𝒜h h𝒜v := by
  let G := linSpatialGraph L g κ μ b₀ b₁ c₁ Hstar Vstar
  have hsingle : ∀ p ∈ G, p.1 = 0 → p.2 = 0 := fun p hp hp0 ↦
    linSpatialGraph_single_valued hp hp0
  have h1 : (toL2State L hh hv, G.toLinearPMap ⟨toL2State L hh hv, hmem⟩) ∈ G :=
    G.mem_graph_toLinearPMap hsingle ⟨toL2State L hh hv, hmem⟩
  have h2 : (toL2State L hh hv, toL2State L h𝒜h h𝒜v) ∈ G :=
    Submodule.subset_span ⟨hreg, h, v, hh, hv, h𝒜h, h𝒜v, hdom, rfl⟩
  have hdiff : (0, G.toLinearPMap ⟨toL2State L hh hv, hmem⟩ - toL2State L h𝒜h h𝒜v) ∈ G := by
    simpa using G.sub_mem h1 h2
  exact sub_eq_zero.mp (hsingle _ hdiff rfl)

/-! ## Density of `D(𝒜)` in `L²((0, L); ℝ²)` (Appendix D, `(i)`) -/

private lemma compactlySupportedSmooth_subset_closure_domain
    {L g κ μ b₀ b₁ c₁ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hreg : HasRegularSteadyCoeffs L κ μ Hstar Vstar) :
    {f : L2StateSpace L | ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 2)),
        f =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] ψ ∧ HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ} ⊆
      closure
        ((linSpatialOperator L g κ μ b₀ b₁ c₁ Hstar Vstar).domain : Set (L2StateSpace L)) := by
  intro f ⟨ψ, hfψ, hψ_supp, hψ_cd⟩
  have hL : 0 < L := hreg.1
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bound : ∀ x ∈ Icc (0 : ℝ) L, ‖ψ x‖ ≤ M := fun x hx ↦
    (hM₀ x hx).trans (le_max_left M₀ 1)
  let δ : ℝ := min (L / 4) ((ε / 2) ^ 2 / (4 * M ^ 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_L : δ ≤ L / 4 := min_le_left _ _
  have hδ_eps : δ ≤ (ε / 2) ^ 2 / (4 * M ^ 2) := min_le_right _ _
  let b : ContDiffBump (L / 2) := ⟨L / 2 - δ, L / 2 - δ / 2, by linarith, by linarith⟩
  let h_δ : ℝ → ℝ := fun x ↦ b x * ψ x 0
  let v_δ : ℝ → ℝ := fun x ↦ b x * ψ x 1
  have hψ_cd2 : ContDiff ℝ 2 ψ := hψ_cd.of_le (by simp)
  have hψ0_cd : ContDiff ℝ 2 (fun x ↦ ψ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hψ_cd2
  have hψ1_cd : ContDiff ℝ 2 (fun x ↦ ψ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hψ_cd2
  have hh_cd : ContDiff ℝ 2 h_δ := b.contDiff.mul hψ0_cd
  have hv_cd : ContDiff ℝ 2 v_δ := b.contDiff.mul hψ1_cd
  have hb_supp : tsupport (b : ℝ → ℝ) ⊆ Ioo (0 : ℝ) L := by
    rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    dsimp [b] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh_supp : tsupport h_δ ⊆ Ioo (0 : ℝ) L :=
    (closure_mono (Function.support_mul_subset_left _ _)).trans hb_supp
  have hv_supp : tsupport v_δ ⊆ Ioo (0 : ℝ) L :=
    (closure_mono (Function.support_mul_subset_left _ _)).trans hb_supp
  have hdom : IsClassicalDomainState L b₀ b₁ c₁ μ h_δ v_δ :=
    isClassicalDomainState_of_tsupport_subset_Ioo hh_cd hv_cd hh_supp hv_supp
  let u : L2StateSpace L :=
    toL2State L hh_cd.continuous.continuousOn hv_cd.continuous.continuousOn
  refine ⟨u, toL2State_mem_linSpatialOperator_domain hreg hdom, ?_⟩
  have hψ_mem : MemLp ψ 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    hψ_cd.continuous.memLp_of_hasCompactSupport hψ_supp
  have hf_eq : f = hψ_mem.toLp ψ := by
    rw [Lp.ext_iff]
    exact hfψ.trans hψ_mem.coeFn_toLp.symm
  rw [hf_eq, dist_comm, Lp.dist_def]
  have hdiff_ae :
      (u : ℝ → EuclideanSpace ℝ (Fin 2)) -
        (hψ_mem.toLp ψ : ℝ → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ (b x - 1) • ψ x := by
    have hu_ae := (memLp_stateVec_of_continuousOn (L := L)
      hh_cd.continuous.continuousOn hv_cd.continuous.continuousOn).coeFn_toLp
    have hψ_ae := hψ_mem.coeFn_toLp
    dsimp only [u, toL2State]
    filter_upwards [hu_ae, hψ_ae] with x hx1 hx2
    simp only [Pi.sub_apply, hx1, hx2]
    ext i
    fin_cases i <;> simp [stateVec, h_δ, v_δ, sub_mul]
  have haesm : AEStronglyMeasurable (fun x ↦ (b x - 1) • ψ x)
      (volume.restrict (Ioo (0 : ℝ) L)) :=
    ((b.continuous.sub continuous_const).smul hψ_cd.continuous).aestronglyMeasurable
  rw [eLpNorm_congr_ae hdiff_ae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haesm]
  simp only [eNorm_eq_nnNorm]
  have h_integrand_ae :
      ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) L)),
        (‖(b x - 1) • ψ x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
          (Ioo (0 : ℝ) δ ∪ Ioo (L - δ) L).indicator (fun _ ↦ ENNReal.ofReal (M ^ 2)) x := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hxIoo ↦ ?_
    by_cases hx_mid : x ∈ Icc δ (L - δ)
    · have hx_ball : x ∈ Metric.closedBall (L / 2) b.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp [b]
        exact ⟨by linarith [hx_mid.1], by linarith [hx_mid.2]⟩
      rw [b.one_of_mem_closedBall hx_ball]
      simp
    · have hx_ends : x ∈ Ioo (0 : ℝ) δ ∪ Ioo (L - δ) L := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx_mid
        rcases hx_mid with hlt | hgt
        · exact Or.inl ⟨hxIoo.1, hlt⟩
        · exact Or.inr ⟨hgt, hxIoo.2⟩
      rw [Set.indicator_of_mem hx_ends]
      have hb_abs : |b x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [b.nonneg (x := x)],
        by linarith [b.le_one (x := x)]⟩
      have hnorm_le : ‖(b x - 1) • ψ x‖ ≤ M := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |b x - 1| * ‖ψ x‖ ≤ 1 * M :=
              mul_le_mul hb_abs (hM_bound x (Ioo_subset_Icc_self hxIoo))
                (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      have hnn_le : (‖(b x - 1) • ψ x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M := by
        rw [← eNorm_eq_nnNorm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hnorm_le
      calc (‖(b x - 1) • ψ x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ (ENNReal.ofReal M) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hnn_le (by norm_num)
        _ = ENNReal.ofReal (M ^ 2) := by
            rw [ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul hM_pos.le, ← sq]
  have hmeas_ends : MeasurableSet (Ioo (0 : ℝ) δ ∪ Ioo (L - δ) L) :=
    measurableSet_Ioo.union measurableSet_Ioo
  have hvol_ends : volume (Ioo (0 : ℝ) δ ∪ Ioo (L - δ) L) ≤ ENNReal.ofReal (2 * δ) := by
    calc volume (Ioo (0 : ℝ) δ ∪ Ioo (L - δ) L)
        ≤ volume (Ioo (0 : ℝ) δ) + volume (Ioo (L - δ) L) := measure_union_le _ _
      _ = ENNReal.ofReal (δ - 0) + ENNReal.ofReal (L - (L - δ)) := by
          rw [Real.volume_Ioo, Real.volume_Ioo]
      _ = ENNReal.ofReal (2 * δ) := by
          have h1 : δ - 0 = δ := sub_zero δ
          have h2 : L - (L - δ) = δ := by ring
          rw [h1, h2, ← ENNReal.ofReal_add hδ_pos.le hδ_pos.le]
          ring_nf
  have h2δM : 2 * δ * M ^ 2 ≤ (ε / 2) ^ 2 := by
    have hmul : δ * (4 * M ^ 2) ≤ (ε / 2) ^ 2 :=
      (le_div_iff₀ (by positivity)).mp hδ_eps
    nlinarith [sq_nonneg M, sq_nonneg (ε / 2)]
  have hlint_le :
      ∫⁻ x in Ioo (0 : ℝ) L, (‖(b x - 1) • ψ x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal ((ε / 2) ^ 2) := by
    calc ∫⁻ x in Ioo (0 : ℝ) L, (‖(b x - 1) • ψ x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ x in Ioo (0 : ℝ) L,
            (Ioo (0 : ℝ) δ ∪ Ioo (L - δ) L).indicator (fun _ ↦ ENNReal.ofReal (M ^ 2)) x
            ∂volume := lintegral_mono_ae h_integrand_ae
      _ ≤ ∫⁻ x,
            (Ioo (0 : ℝ) δ ∪ Ioo (L - δ) L).indicator (fun _ ↦ ENNReal.ofReal (M ^ 2)) x
            ∂volume := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (M ^ 2) * volume (Ioo (0 : ℝ) δ ∪ Ioo (L - δ) L) :=
          lintegral_indicator_const hmeas_ends _
      _ ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (2 * δ) := by
          gcongr
      _ = ENNReal.ofReal (2 * δ * M ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg M), mul_comm (M ^ 2) (2 * δ)]
      _ ≤ ENNReal.ofReal ((ε / 2) ^ 2) := ENNReal.ofReal_le_ofReal h2δM
  have hrpow_le :
      ((∫⁻ x in Ioo (0 : ℝ) L, (‖(b x - 1) • ψ x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume) ^
        (1 / (2 : ℝ≥0∞).toReal)) ≤ ENNReal.ofReal (ε / 2) := by
    have hhalf : (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    calc ((∫⁻ x in Ioo (0 : ℝ) L, (‖(b x - 1) • ψ x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume) ^
          (1 / 2 : ℝ))
        ≤ (ENNReal.ofReal ((ε / 2) ^ 2)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hlint_le (by norm_num)
      _ = ENNReal.ofReal (((ε / 2) ^ 2) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
          norm_num
  have htoReal_le :
      ((∫⁻ x in Ioo (0 : ℝ) L, (‖(b x - 1) • ψ x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume) ^
        (1 / (2 : ℝ≥0∞).toReal)).toReal ≤ ε / 2 := by
    calc ((∫⁻ x in Ioo (0 : ℝ) L, (‖(b x - 1) • ψ x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume) ^
          (1 / (2 : ℝ≥0∞).toReal)).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hrpow_le
      _ = ε / 2 := ENNReal.toReal_ofReal (by positivity)
  have htwo_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htwo_toReal] at htoReal_le ⊢
  linarith

/-- Density of the classical operator domain `D(𝒜)` in `L²((0, L); ℝ²)` (Appendix D, `(i)`):
since every `C²` state compactly supported in `(0, L)` belongs to `D(𝒜)` and `C_c^∞((0, L); ℝ²)`
is dense in `L²((0, L); ℝ²)`, `D(𝒜)` is dense in `L²((0, L); ℝ²)`. -/
theorem linSpatialOperator_domain_dense {L g κ μ b₀ b₁ c₁ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hreg : HasRegularSteadyCoeffs L κ μ Hstar Vstar) :
    Dense ((linSpatialOperator L g κ μ b₀ b₁ c₁ Hstar Vstar).domain : Set (L2StateSpace L)) := by
  have hdense : Dense
      {f : L2StateSpace L | ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 2)),
        f =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] ψ ∧ HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ} :=
    MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := EuclideanSpace ℝ (Fin 2))
      (μ := volume.restrict (Ioo (0 : ℝ) L)) (p := 2) (by norm_num)
  rw [dense_iff_closure_eq] at hdense ⊢
  exact Set.univ_subset_iff.mp
    (hdense.symm.trans_subset (closure_minimal (compactlySupportedSmooth_subset_closure_domain hreg)
      isClosed_closure))

end Papers.arxiv_2603_06411

end
