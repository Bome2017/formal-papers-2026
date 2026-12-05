module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Silano, Martin Saska, "Tilt as a
   Certified Resource: Preserving Motor Wrench-Rate Authority on Articulated Multirotors",
   arXiv:2609.21580 (v1), https://arxiv.org/abs/2609.21580v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2609_21580.Defs
public import Papers.arxiv_2609_21580.ReadinessGradients

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Enforcement Through Physical Commands: Unified QP and Feasibility Margin

Actuator-level barrier dynamics, relative-degree-one regularity, the Unified Physical-Command
Quadratic Program (UPC-QP), its well-posedness and redundancy resolution, and its closed-form
$\mathcal{O}(n)$ feasibility margin for actively articulated multirotors following Silano and
Saska (`arXiv:2609.21580v1`), formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_21580.ArticulatedMultirotor.plantField`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradVOf`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradAlphaOf`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradVOf_readinessLevel`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradAlphaOf_readinessLevel`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.cbfRowVec`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.barrierDriftOf`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.aCBF`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.barrierDrift`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.aCBF_vStarVec_inl_eq_zero`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.barrier_relative_degree_one_iff`: actuator
  vector field, partial gradient operators, closed-form readiness gradient bridges, control-affine
  barrier row vector and drift scalar, vanishing motor block at $v^\star$, and relative-degree-one
  characterization.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.targetWrenchRate`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.trimCommand`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.servoLower`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.servoUpper`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.commandBox`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.cbfHalfSpace`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.upcqpFeasibleSet`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.upcqpObjective`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.upcqpHessian`: proportional target wrench rate,
  steady-state trim command, physical-command box, barrier half-space, feasible set, strictly
  convex quadratic objective, and positive-definite Hessian.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.finrank_ker_tracking_ge`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.strictConvexOn_upcqpObjective`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.upcqpObjective_sub_eq_trim_of_sub_mem_ker`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.isCompact_commandBox`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.convex_commandBox`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.commandBox_nonempty`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.existsUnique_upcqp_minimizer`: tracking-kernel
  redundancy nullity bound, strict convexity, null-space trim resolution, box compactness and
  nonemptiness, and existence and uniqueness of the UPC-QP minimizer.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.feasibilityMargin`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.feasibilityMarginClosedForm`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.marginMaximizer`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.feasibilityMargin_eq_closedForm`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.upcqpFeasibleSet_nonempty_iff_margin_nonneg`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.barrierFeasibilityMarginOf`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.barrierFeasibilityMargin`: exact
  $\mathcal{O}(n)$ vertex evaluation of $\rho_{\mathrm{CBF}}$ and compatibility equivalence.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21580v1`):

- `\label{sec:upcqp}`, `\label{as:reg}`: control-affine
  barrier time derivative, row vector $a_{\mathrm{CBF}}$, barrier drift $\delta_h$, readiness
  gradient specialization, vanishing motor block at $v^\star$, and relative-degree-one regularity.
- `\label{eq:wtar}`, `\label{eq:alphabox}`: proportional target wrench rate and the Unified
  Physical-Command Quadratic Program.
- `\label{prop:well}`: tracking-Hessian nullity $\ge 2n - m$, strict convexity, box compactness and
  nonemptiness, and unique UPC-QP minimizer.
- `\label{def:rho}`, `\label{eq:rho}`: closed-form feasibility margin $\rho_{\mathrm{CBF}}$ and
  compatibility characterization.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21580

open scoped Matrix

namespace ArticulatedMultirotor

variable {m n : ℕ}

section Helpers

private lemma update_eq_add_sub_smul_single (w : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Function.update w i t = w + (t - w i) • Pi.single i (1 : ℝ) := by
  ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]

end Helpers

section BarrierDynamics

/-- Actuator plant vector field $(\dot{v}, \dot{\alpha})$ mapping state $x = (v, \alpha)$ and
physical command $u = [\tau^{\!\top}, \alpha_c^{\!\top}]^{\!\top}$ to state rates. -/
noncomputable def plantField (V : ArticulatedMultirotor m n)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) (u : Fin n ⊕ Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i ↦ V.motorAccel x.1 (u ∘ Sum.inl) i, fun i ↦ V.servoRate x.2 (u ∘ Sum.inr) i)

/-- Defining equation for `plantField`. -/
theorem plantField_def (V : ArticulatedMultirotor m n)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) (u : Fin n ⊕ Fin n → ℝ) :
    V.plantField x u =
      (fun i ↦ V.motorAccel x.1 (u ∘ Sum.inl) i, fun i ↦ V.servoRate x.2 (u ∘ Sum.inr) i) :=
  (rfl)

@[simp, grind =]
theorem plantField_fst (V : ArticulatedMultirotor m n)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) (u : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    (V.plantField x u).1 i = V.motorAccel x.1 (u ∘ Sum.inl) i := (rfl)

@[simp, grind =]
theorem plantField_snd (V : ArticulatedMultirotor m n)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) (u : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    (V.plantField x u).2 i = V.servoRate x.2 (u ∘ Sum.inr) i := (rfl)

/-- Control-affine wrench-rate identity in terms of `plantField`. -/
theorem inputMapM_mulVec_add_driftVec_eq_plantField (V : ArticulatedMultirotor m n)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) (u : Fin n ⊕ Fin n → ℝ) :
    V.inputMapM x.1 x.2 *ᵥ u + V.driftVec x.1 x.2 =
      V.jacV x.1 x.2 *ᵥ (V.plantField x u).1 + V.jacAlpha x.1 x.2 *ᵥ (V.plantField x u).2 := by
  have hu : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by ext k; cases k <;> rfl
  simpa [plantField_def, hu] using
    V.inputMapM_mulVec_add_driftVec x.1 x.2 (u ∘ Sum.inl) (u ∘ Sum.inr)

/-- Partial-derivative vector $\nabla_v h(x)$ of $h(v, \alpha)$ with respect to $v$. -/
noncomputable def gradVOf (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ deriv (fun t ↦ h (Function.update x.1 i t, x.2)) (x.1 i)

/-- Defining equation for `gradVOf`. -/
theorem gradVOf_def (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    gradVOf h x = fun i ↦ deriv (fun t ↦ h (Function.update x.1 i t, x.2)) (x.1 i) := (rfl)

@[simp, grind =]
theorem gradVOf_apply (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    gradVOf h x i = deriv (fun t ↦ h (Function.update x.1 i t, x.2)) (x.1 i) := (rfl)

/-- Partial-derivative vector $\nabla_\alpha h(x)$ of $h(v, \alpha)$ with respect to $\alpha$. -/
noncomputable def gradAlphaOf (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ deriv (fun s ↦ h (x.1, Function.update x.2 i s)) (x.2 i)

/-- Defining equation for `gradAlphaOf`. -/
theorem gradAlphaOf_def (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    gradAlphaOf h x = fun i ↦ deriv (fun s ↦ h (x.1, Function.update x.2 i s)) (x.2 i) := (rfl)

@[simp, grind =]
theorem gradAlphaOf_apply (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    gradAlphaOf h x i = deriv (fun s ↦ h (x.1, Function.update x.2 i s)) (x.2 i) := (rfl)

/-- Shifting `readinessLevel` by $-\ell_{\min}$ preserves $\nabla_v$. -/
@[simp]
theorem gradVOf_barrier (V : ArticulatedMultirotor m n) (lmin : ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    gradVOf (fun z ↦ V.barrier lmin z.1 z.2) x =
      gradVOf (fun z ↦ V.readinessLevel z.1 z.2) x := by
  ext i; simp only [gradVOf_apply, barrier_def]; exact deriv_sub_const lmin

/-- Shifting `readinessLevel` by $-\ell_{\min}$ preserves $\nabla_\alpha$. -/
@[simp]
theorem gradAlphaOf_barrier (V : ArticulatedMultirotor m n) (lmin : ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    gradAlphaOf (fun z ↦ V.barrier lmin z.1 z.2) x =
      gradAlphaOf (fun z ↦ V.readinessLevel z.1 z.2) x := by
  ext i; simp only [gradAlphaOf_apply, barrier_def]; exact deriv_sub_const lmin

/-- When $D(v,\alpha) \succ 0$, `gradVOf` applied to `readinessLevel` coincides with the closed-form
spin readiness gradient `V.gradVReadiness v α`. -/
theorem gradVOf_readinessLevel {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) :
    gradVOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α) = V.gradVReadiness v α := by
  ext i
  rw [gradVOf_apply, V.deriv_readinessLevel_v hD i, gradVReadiness_apply]

/-- When $D(v,\alpha) \succ 0$ and each wrench-map column is differentiable at $\alpha_i$,
`gradAlphaOf` applied to `readinessLevel` coincides with `V.gradAlphaReadiness v α`. -/
theorem gradAlphaOf_readinessLevel {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (hcol : ∀ i, DifferentiableAt ℝ (V.col i) (α i)) :
    gradAlphaOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α) = V.gradAlphaReadiness v α := by
  ext i
  rw [gradAlphaOf_apply, V.deriv_readinessLevel_alpha hD (hcol i), gradAlphaReadiness_apply]

/-- Decomposition of the Fréchet derivative of $h$ on $(v, \alpha)$-space into its spin and tilt
partial-derivative inner products. -/
theorem fderiv_apply_eq_gradVOf_add_gradAlphaOf {h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {x : (Fin n → ℝ) × (Fin n → ℝ)} (hd : DifferentiableAt ℝ h x)
    (d : (Fin n → ℝ) × (Fin n → ℝ)) :
    fderiv ℝ h x d = gradVOf h x ⬝ᵥ d.1 + gradAlphaOf h x ⬝ᵥ d.2 := by
  have hgV : ∀ i : Fin n, gradVOf h x i = fderiv ℝ h x (Pi.single i 1, 0) := fun i ↦ by
    have hγ : HasDerivAt (fun t : ℝ ↦ (Function.update x.1 i t, x.2))
        (Pi.single i (1 : ℝ), (0 : Fin n → ℝ)) (x.1 i) := by
      have h1 :
          HasDerivAt (fun t : ℝ ↦ x + (t - x.1 i) • (Pi.single i (1 : ℝ), (0 : Fin n → ℝ)))
            (Pi.single i (1 : ℝ), (0 : Fin n → ℝ)) (x.1 i) := by
        simpa using (((hasDerivAt_id (x.1 i)).sub_const (x.1 i)).smul_const
          (Pi.single i (1 : ℝ), (0 : Fin n → ℝ))).const_add x
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      ext j <;> simp [update_eq_add_sub_smul_single]
    have h0 : (Function.update x.1 i (x.1 i), x.2) = x := by simp
    have hd' : HasFDerivAt h (fderiv ℝ h x) (Function.update x.1 i (x.1 i), x.2) := by
      convert hd.hasFDerivAt using 1
    simpa only [gradVOf_apply, Function.comp_def] using (hd'.comp_hasDerivAt (x.1 i) hγ).deriv
  have hgA : ∀ i : Fin n, gradAlphaOf h x i = fderiv ℝ h x (0, Pi.single i 1) := fun i ↦ by
    have hδ : HasDerivAt (fun s : ℝ ↦ (x.1, Function.update x.2 i s))
        ((0 : Fin n → ℝ), Pi.single i (1 : ℝ)) (x.2 i) := by
      have h1 :
          HasDerivAt (fun s : ℝ ↦ x + (s - x.2 i) • ((0 : Fin n → ℝ), Pi.single i (1 : ℝ)))
            ((0 : Fin n → ℝ), Pi.single i (1 : ℝ)) (x.2 i) := by
        simpa using (((hasDerivAt_id (x.2 i)).sub_const (x.2 i)).smul_const
          ((0 : Fin n → ℝ), Pi.single i (1 : ℝ))).const_add x
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      ext j <;> simp [update_eq_add_sub_smul_single]
    have h0 : (x.1, Function.update x.2 i (x.2 i)) = x := by simp
    have hd' : HasFDerivAt h (fderiv ℝ h x) (x.1, Function.update x.2 i (x.2 i)) := by
      convert hd.hasFDerivAt using 1
    simpa only [gradAlphaOf_apply, Function.comp_def] using (hd'.comp_hasDerivAt (x.2 i) hδ).deriv
  have hd_eq : d = (∑ i : Fin n, d.1 i • (Pi.single i (1 : ℝ), (0 : Fin n → ℝ))) +
      ∑ i : Fin n, d.2 i • ((0 : Fin n → ℝ), Pi.single i (1 : ℝ)) := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · rw [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Prod.fst_sum]
      simp [Finset.sum_apply, Pi.single_apply]
    · rw [Prod.snd_add, Pi.add_apply, Prod.snd_sum, Prod.snd_sum]
      simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hd_eq]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, dotProduct, hgV, hgA]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Control-affine barrier row vector
$a_{\mathrm{CBF}}(g_v, g_\alpha) = [(D_m g_v)^{\!\top}, (\tau_s^{-1} g_\alpha)^{\!\top}]^{\!\top}$.
-/
noncomputable def cbfRowVec (V : ArticulatedMultirotor m n) (gV gAlpha : Fin n → ℝ) :
    Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i ↦ (V.jm i)⁻¹ * gV i) (fun i ↦ (V.tauS)⁻¹ * gAlpha i)

/-- Defining equation for `cbfRowVec`. -/
theorem cbfRowVec_def (V : ArticulatedMultirotor m n) (gV gAlpha : Fin n → ℝ) :
    V.cbfRowVec gV gAlpha =
      Sum.elim (fun i ↦ (V.jm i)⁻¹ * gV i) (fun i ↦ (V.tauS)⁻¹ * gAlpha i) := (rfl)

@[simp, grind =]
theorem cbfRowVec_inl (V : ArticulatedMultirotor m n) (gV gAlpha : Fin n → ℝ) (i : Fin n) :
    V.cbfRowVec gV gAlpha (Sum.inl i) = (V.jm i)⁻¹ * gV i := (rfl)

@[simp, grind =]
theorem cbfRowVec_inr (V : ArticulatedMultirotor m n) (gV gAlpha : Fin n → ℝ) (i : Fin n) :
    V.cbfRowVec gV gAlpha (Sum.inr i) = (V.tauS)⁻¹ * gAlpha i := (rfl)

/-- Scalar barrier drift
$\delta_h = g_v^{\!\top} D_m (b \odot \phi(v)) + g_\alpha^{\!\top} D_s \alpha$. -/
noncomputable def barrierDriftOf (V : ArticulatedMultirotor m n) (v α gV gAlpha : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, gV i * ((V.jm i)⁻¹ * (V.drag i * phi (v i)))) +
    ∑ i : Fin n, gAlpha i * ((V.tauS)⁻¹ * α i)

/-- Defining equation for `barrierDriftOf`. -/
theorem barrierDriftOf_def (V : ArticulatedMultirotor m n) (v α gV gAlpha : Fin n → ℝ) :
    V.barrierDriftOf v α gV gAlpha =
      (∑ i : Fin n, gV i * ((V.jm i)⁻¹ * (V.drag i * phi (v i)))) +
        ∑ i : Fin n, gAlpha i * ((V.tauS)⁻¹ * α i) := (rfl)

/-- Readiness barrier row vector $a_{\mathrm{CBF}}(v, \alpha)$ evaluated on the partial gradients of
$L(v, \alpha)$. -/
noncomputable def aCBF (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  V.cbfRowVec (gradVOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α))
    (gradAlphaOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α))

/-- Defining equation for `aCBF`. -/
theorem aCBF_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.aCBF v α =
      V.cbfRowVec (gradVOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α))
        (gradAlphaOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α)) := (rfl)

@[simp, grind =]
theorem aCBF_inl (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.aCBF v α (Sum.inl i) =
      (V.jm i)⁻¹ * gradVOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α) i := (rfl)

@[simp, grind =]
theorem aCBF_inr (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.aCBF v α (Sum.inr i) =
      (V.tauS)⁻¹ * gradAlphaOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α) i := (rfl)

/-- Readiness barrier drift $\delta_h(v, \alpha)$ evaluated on the partial gradients of
$L(v, \alpha)$. -/
noncomputable def barrierDrift (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) : ℝ :=
  V.barrierDriftOf v α (gradVOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α))
    (gradAlphaOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α))

/-- Defining equation for `barrierDrift`. -/
theorem barrierDrift_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.barrierDrift v α =
      V.barrierDriftOf v α (gradVOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α))
        (gradAlphaOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α)) := (rfl)

/-- Closed-form expression for `aCBF` in terms of `gradVReadiness` and `gradAlphaReadiness` when
$D(v,\alpha) \succ 0$ and each column of $A(\alpha)$ is differentiable. -/
theorem aCBF_eq_cbfRowVec_readiness {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (hcol : ∀ i, DifferentiableAt ℝ (V.col i) (α i)) :
    V.aCBF v α = V.cbfRowVec (V.gradVReadiness v α) (V.gradAlphaReadiness v α) := by
  rw [aCBF_def, V.gradVOf_readinessLevel hD, V.gradAlphaOf_readinessLevel hD hcol]

/-- Closed-form expression for `barrierDrift` in terms of `gradVReadiness` and
`gradAlphaReadiness` when $D(v,\alpha) \succ 0$ and each column of $A(\alpha)$ is differentiable. -/
theorem barrierDrift_eq_barrierDriftOf_readiness {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (hcol : ∀ i, DifferentiableAt ℝ (V.col i) (α i)) :
    V.barrierDrift v α =
      V.barrierDriftOf v α (V.gradVReadiness v α) (V.gradAlphaReadiness v α) := by
  rw [barrierDrift_def, V.gradVOf_readinessLevel hD, V.gradAlphaOf_readinessLevel hD hcol]

/-- At the optimal readiness spin speed $v^\star$, the motor-torque block of `aCBF` vanishes
identically, so only the servo block contributes to the barrier row. -/
theorem aCBF_vStarVec_inl_eq_zero {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    {α : Fin n → ℝ} (hD : (V.coMetric V.vStarVec α).PosDef) (i : Fin n) :
    V.aCBF V.vStarVec α (Sum.inl i) = 0 := by
  rw [aCBF_inl, V.gradVOf_readinessLevel hD, V.gradVReadiness_vStarVec hV α, Pi.zero_apply,
    mul_zero]

/-- Algebraic affine barrier-rate identity: contracting $(g_v, g_\alpha)$ with the actuator rates
yields $a_{\mathrm{CBF}}^{\!\top} u - \delta_h$. -/
theorem barrier_rate_affine_of_grad (V : ArticulatedMultirotor m n)
    (v α gV gAlpha : Fin n → ℝ) (u : Fin n ⊕ Fin n → ℝ) :
    gV ⬝ᵥ (fun i ↦ V.motorAccel v (u ∘ Sum.inl) i) +
        gAlpha ⬝ᵥ (fun i ↦ V.servoRate α (u ∘ Sum.inr) i) =
      V.cbfRowVec gV gAlpha ⬝ᵥ u - V.barrierDriftOf v α gV gAlpha := by
  simp only [dotProduct, Fintype.sum_sum_type, cbfRowVec_inl, cbfRowVec_inr, barrierDriftOf_def,
    motorAccel_def, servoRate_def, Function.comp_apply, div_eq_mul_inv,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Fréchet-derivative form of the affine barrier-rate identity along `plantField`. -/
theorem fderiv_plantField_eq_cbfRowVec_sub_drift (V : ArticulatedMultirotor m n)
    {h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {x : (Fin n → ℝ) × (Fin n → ℝ)}
    (hd : DifferentiableAt ℝ h x) (u : Fin n ⊕ Fin n → ℝ) :
    fderiv ℝ h x (V.plantField x u) =
      V.cbfRowVec (gradVOf h x) (gradAlphaOf h x) ⬝ᵥ u -
        V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x) := by
  rw [fderiv_apply_eq_gradVOf_add_gradAlphaOf hd, plantField_def, barrier_rate_affine_of_grad]

/-- Affine barrier-rate identity specialized to $h(v, \alpha) = L(v, \alpha) - \ell_{\min}$. -/
theorem fderiv_barrier_plantField (V : ArticulatedMultirotor m n) (lmin : ℝ) {v α : Fin n → ℝ}
    (hd : DifferentiableAt ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.barrier lmin z.1 z.2) (v, α))
    (u : Fin n ⊕ Fin n → ℝ) :
    fderiv ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.barrier lmin z.1 z.2) (v, α)
        (V.plantField (v, α) u) =
      V.aCBF v α ⬝ᵥ u - V.barrierDrift v α := by
  rw [V.fderiv_plantField_eq_cbfRowVec_sub_drift hd u, gradVOf_barrier, gradAlphaOf_barrier,
    ← aCBF_def, ← barrierDrift_def]

/-- Relative-degree-one regularity equivalence: under `PositiveActuators`,
$a_{\mathrm{CBF}}(g_v, g_\alpha) \neq 0 \leftrightarrow (g_v, g_\alpha) \neq (0, 0)$. -/
theorem cbfRowVec_ne_zero_iff {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    (gV gAlpha : Fin n → ℝ) :
    V.cbfRowVec gV gAlpha ≠ 0 ↔ (gV, gAlpha) ≠ (0, 0) := by
  refine not_iff_not.mpr ⟨fun h ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_), fun h ↦ ?_⟩
  · simpa [cbfRowVec_inl, (hV.jm_pos i).ne'] using congr_fun h (Sum.inl i)
  · simpa [cbfRowVec_inr, hV.tauS_pos.ne'] using congr_fun h (Sum.inr i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; ext k; cases k <;> simp

/-- Relative-degree-one equivalence specialized to `aCBF`. -/
theorem aCBF_ne_zero_iff {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    (v α : Fin n → ℝ) :
    V.aCBF v α ≠ 0 ↔
      (gradVOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α),
        gradAlphaOf (fun z ↦ V.readinessLevel z.1 z.2) (v, α)) ≠ (0, 0) :=
  cbfRowVec_ne_zero_iff hV _ _

/-- At $v = v^\star$, relative-degree-one regularity $a_{\mathrm{CBF}}(v^\star, \alpha) \neq 0$
reduces solely to nonvanishing of the tilt readiness gradient $\nabla_\alpha L(v^\star, \alpha)$.
-/
theorem aCBF_vStarVec_ne_zero_iff {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    {α : Fin n → ℝ} (hD : (V.coMetric V.vStarVec α).PosDef)
    (hcol : ∀ i, DifferentiableAt ℝ (V.col i) (α i)) :
    V.aCBF V.vStarVec α ≠ 0 ↔ V.gradAlphaReadiness V.vStarVec α ≠ 0 := by
  rw [V.aCBF_ne_zero_iff hV, V.gradVOf_readinessLevel hD, V.gradAlphaOf_readinessLevel hD hcol,
    V.gradVReadiness_vStarVec hV α]
  refine not_iff_not.mpr ⟨fun h ↦ (Prod.mk.inj h).2, fun h ↦ Prod.ext rfl h⟩

/-- Under `PositiveActuators` and Fréchet differentiability of $h$ at $x$, the affine barrier-rate
map $u \mapsto \mathrm{D}h(x)[f_{\mathrm{plant}}(x, u)]$ is surjective onto $\mathbb{R}$ if and
only if $(g_v, g_\alpha) \neq (0, 0)$. -/
theorem barrier_relative_degree_one_iff {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    {h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {x : (Fin n → ℝ) × (Fin n → ℝ)}
    (hd : DifferentiableAt ℝ h x) :
    Function.Surjective (fun u ↦ fderiv ℝ h x (V.plantField x u)) ↔
      (gradVOf h x, gradAlphaOf h x) ≠ (0, 0) := by
  rw [← cbfRowVec_ne_zero_iff hV]
  set a := V.cbfRowVec (gradVOf h x) (gradAlphaOf h x)
  set δ := V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x)
  rw [show (fun u ↦ fderiv ℝ h x (V.plantField x u)) = fun u ↦ a ⬝ᵥ u - δ from
    funext fun u ↦ V.fderiv_plantField_eq_cbfRowVec_sub_drift hd u]
  refine ⟨fun hsurj ha ↦ by obtain ⟨u, hu⟩ := hsurj (-δ + 1); simp [ha] at hu, fun ha r ↦ ?_⟩
  have hnorm : 0 < a ⬝ᵥ a := by
    by_contra hle
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (a k)).mp
      (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (a k)))
    exact ha (funext fun k ↦ mul_self_eq_zero.mp (hall k (Finset.mem_univ k)))
  exact ⟨((r + δ) / (a ⬝ᵥ a)) • a, by
    change a ⬝ᵥ (((r + δ) / (a ⬝ᵥ a)) • a) - δ = r
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hnorm.ne', add_sub_cancel_right]⟩

end BarrierDynamics

section PhysicalCommandQP

/-- Proportional outer-loop target wrench rate
$\dot{w}_{\mathrm{tar}} = K_w (w_{\mathrm{des}} - w)$. -/
def targetWrenchRate (V : ArticulatedMultirotor m n) (kw : ℝ) (wDes : Fin m → ℝ)
    (v α : Fin n → ℝ) : Fin m → ℝ :=
  kw • (wDes - V.wrench v α)

/-- Defining equation for `targetWrenchRate`. -/
theorem targetWrenchRate_def (V : ArticulatedMultirotor m n) (kw : ℝ) (wDes : Fin m → ℝ)
    (v α : Fin n → ℝ) : V.targetWrenchRate kw wDes v α = kw • (wDes - V.wrench v α) := (rfl)

@[simp, grind =]
theorem targetWrenchRate_apply (V : ArticulatedMultirotor m n) (kw : ℝ) (wDes : Fin m → ℝ)
    (v α : Fin n → ℝ) (j : Fin m) :
    V.targetWrenchRate kw wDes v α j = kw * (wDes j - V.wrench v α j) := (rfl)

/-- Steady-state trim physical command
$u_{\mathrm{ref}} = [b \odot \phi(v)^{\!\top}, \alpha^{\!\top}]^{\!\top}$. -/
def trimCommand (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i ↦ V.drag i * phi (v i)) α

/-- Defining equation for `trimCommand`. -/
theorem trimCommand_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.trimCommand v α = Sum.elim (fun i ↦ V.drag i * phi (v i)) α := (rfl)

@[simp, grind =]
theorem trimCommand_inl (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.trimCommand v α (Sum.inl i) = V.drag i * phi (v i) := (rfl)

@[simp, grind =]
theorem trimCommand_inr (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.trimCommand v α (Sum.inr i) = α i := (rfl)

/-- At `trimCommand`, both motor spin accelerations and servo angular rates vanish. -/
@[simp]
theorem plantField_trimCommand (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.plantField (v, α) (V.trimCommand v α) = (0, 0) :=
  Prod.ext (funext fun i ↦ by simp [plantField_fst, motorAccel_def])
    (funext fun i ↦ by simp [plantField_snd, servoRate_def])

/-- Lower bound $\max(\alpha_i - \tau_s \bar{u}, \underline{\alpha})$ of the servo setpoint
interval. -/
def servoLower (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (α i - V.tauS * V.uBar) V.alphaMin

/-- Defining equation for `servoLower`. -/
theorem servoLower_def (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) (i : Fin n) :
    V.servoLower α i = max (α i - V.tauS * V.uBar) V.alphaMin := (rfl)

/-- Upper bound $\min(\alpha_i + \tau_s \bar{u}, \overline{\alpha})$ of the servo setpoint
interval. -/
def servoUpper (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) (i : Fin n) : ℝ :=
  min (α i + V.tauS * V.uBar) V.alphaMax

/-- Defining equation for `servoUpper`. -/
theorem servoUpper_def (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) (i : Fin n) :
    V.servoUpper α i = min (α i + V.tauS * V.uBar) V.alphaMax := (rfl)

/-- Admissible physical-command box $\mathcal{U}(\alpha)$ enforcing $|\tau_i| \le \bar{\tau}_i$ and
$\alpha_{c,i} \in [\alpha_i - \tau_s \bar{u}, \alpha_i + \tau_s \bar{u}] \cap
[\underline{\alpha}, \overline{\alpha}]$. -/
def commandBox (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) : Set (Fin n ⊕ Fin n → ℝ) :=
  {u | (∀ i, |u (Sum.inl i)| ≤ V.tauBar i) ∧
    ∀ i, u (Sum.inr i) ∈ Set.Icc (α i - V.tauS * V.uBar) (α i + V.tauS * V.uBar) ∩
      Set.Icc V.alphaMin V.alphaMax}

/-- Defining equation for `commandBox`. -/
theorem commandBox_def (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    V.commandBox α = {u | (∀ i, |u (Sum.inl i)| ≤ V.tauBar i) ∧
      ∀ i, u (Sum.inr i) ∈ Set.Icc (α i - V.tauS * V.uBar) (α i + V.tauS * V.uBar) ∩
        Set.Icc V.alphaMin V.alphaMax} := (rfl)

@[simp, grind =]
theorem mem_commandBox_iff (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (u : Fin n ⊕ Fin n → ℝ) :
    u ∈ V.commandBox α ↔ (∀ i, |u (Sum.inl i)| ≤ V.tauBar i) ∧
      ∀ i, u (Sum.inr i) ∈ Set.Icc (α i - V.tauS * V.uBar) (α i + V.tauS * V.uBar) ∩
        Set.Icc V.alphaMin V.alphaMax := by rfl

/-- Coordinatewise closed-interval product representation of `commandBox`. -/
theorem commandBox_eq_pi (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    V.commandBox α = Set.univ.pi (Sum.elim (fun i ↦ Set.Icc (-V.tauBar i) (V.tauBar i))
      (fun i ↦ Set.Icc (V.servoLower α i) (V.servoUpper α i))) := by
  ext u
  simp only [mem_commandBox_iff, Set.mem_univ_pi, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Set.Icc_inter_Icc, servoLower_def, servoUpper_def, Set.mem_Icc, abs_le]

/-- Equivalence between $\alpha_{c,i} \in [\alpha_i - \tau_s \bar{u}, \alpha_i + \tau_s \bar{u}]$
and $|\dot{\alpha}_i| \le \bar{u}$ when $\tau_s > 0$. -/
theorem mem_servoSlew_iff_abs_servoRate_le {V : ArticulatedMultirotor m n} (hτs : 0 < V.tauS)
    (α : Fin n → ℝ) (u : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    u (Sum.inr i) ∈ Set.Icc (α i - V.tauS * V.uBar) (α i + V.tauS * V.uBar) ↔
      |V.servoRate α (u ∘ Sum.inr) i| ≤ V.uBar := by
  rw [servoRate_def, Function.comp_apply, abs_div, abs_of_pos hτs, div_le_iff₀ hτs, abs_le,
    Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- Every command in `commandBox` satisfies $|\dot{\alpha}_i| \le \bar{u}$ when $\tau_s > 0$. -/
theorem abs_servoRate_le_uBar_of_mem_commandBox {V : ArticulatedMultirotor m n} (hτs : 0 < V.tauS)
    {α : Fin n → ℝ} {u : Fin n ⊕ Fin n → ℝ} (hu : u ∈ V.commandBox α) (i : Fin n) :
    |V.servoRate α (u ∘ Sum.inr) i| ≤ V.uBar :=
  (V.mem_servoSlew_iff_abs_servoRate_le hτs α u i).mp (hu.2 i).1

/-- Closed barrier half-space $\{u : a_{\mathrm{CBF}}^{\!\top} u \ge -\chi h + \delta_h\}$. -/
def cbfHalfSpace (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) : Set (Fin n ⊕ Fin n → ℝ) :=
  {u | -chi * hVal + deltaH ≤ aRow ⬝ᵥ u}

/-- Defining equation for `cbfHalfSpace`. -/
theorem cbfHalfSpace_def (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    cbfHalfSpace aRow chi hVal deltaH = {u | -chi * hVal + deltaH ≤ aRow ⬝ᵥ u} := (rfl)

@[simp, grind =]
theorem mem_cbfHalfSpace_iff (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ)
    (u : Fin n ⊕ Fin n → ℝ) :
    u ∈ cbfHalfSpace aRow chi hVal deltaH ↔ -chi * hVal + deltaH ≤ aRow ⬝ᵥ u := by rfl

/-- Feasible set $\mathcal{U}(\alpha) \cap \{u : a_{\mathrm{CBF}}^{\!\top} u \ge -\chi h +
\delta_h\}$ of the Unified Physical-Command QP. -/
def upcqpFeasibleSet (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) : Set (Fin n ⊕ Fin n → ℝ) :=
  V.commandBox α ∩ cbfHalfSpace aRow chi hVal deltaH

/-- Defining equation for `upcqpFeasibleSet`. -/
theorem upcqpFeasibleSet_def (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    V.upcqpFeasibleSet α aRow chi hVal deltaH =
      V.commandBox α ∩ cbfHalfSpace aRow chi hVal deltaH := (rfl)

@[simp, grind =]
theorem mem_upcqpFeasibleSet_iff (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) (u : Fin n ⊕ Fin n → ℝ) :
    u ∈ V.upcqpFeasibleSet α aRow chi hVal deltaH ↔
      u ∈ V.commandBox α ∧ -chi * hVal + deltaH ≤ aRow ⬝ᵥ u := by rfl

/-- Quadratic objective $\frac{1}{2}\|M u + d - \dot{w}_{\mathrm{tar}}\|_W^2 +
\frac{1}{2}\|u - u_{\mathrm{ref}}\|_R^2$ of the Unified Physical-Command QP. -/
noncomputable def upcqpObjective (V : ArticulatedMultirotor m n) (W : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (v α : Fin n → ℝ) (wDotTar : Fin m → ℝ)
    (u : Fin n ⊕ Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      ((V.inputMapM v α *ᵥ u + V.driftVec v α - wDotTar) ⬝ᵥ
        (W *ᵥ (V.inputMapM v α *ᵥ u + V.driftVec v α - wDotTar))) +
    (1 / 2 : ℝ) * ((u - V.trimCommand v α) ⬝ᵥ (R *ᵥ (u - V.trimCommand v α)))

/-- Defining equation for `upcqpObjective`. -/
theorem upcqpObjective_def (V : ArticulatedMultirotor m n) (W : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (v α : Fin n → ℝ) (wDotTar : Fin m → ℝ) :
    V.upcqpObjective W R v α wDotTar = fun u ↦
      (1 / 2 : ℝ) * ((V.inputMapM v α *ᵥ u + V.driftVec v α - wDotTar) ⬝ᵥ
        (W *ᵥ (V.inputMapM v α *ᵥ u + V.driftVec v α - wDotTar))) +
      (1 / 2 : ℝ) * ((u - V.trimCommand v α) ⬝ᵥ (R *ᵥ (u - V.trimCommand v α))) := (rfl)

/-- Hessian matrix $H(v, \alpha) = M(v, \alpha)^{\!\top} W M(v, \alpha) + R$ of `upcqpObjective`. -/
noncomputable def upcqpHessian (V : ArticulatedMultirotor m n) (W : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (v α : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (V.inputMapM v α)ᵀ * W * V.inputMapM v α + R

/-- Defining equation for `upcqpHessian`. -/
theorem upcqpHessian_def (V : ArticulatedMultirotor m n) (W : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (v α : Fin n → ℝ) :
    V.upcqpHessian W R v α = (V.inputMapM v α)ᵀ * W * V.inputMapM v α + R := (rfl)

end PhysicalCommandQP

section WellPosednessAndRedundancy

/-- Whenever $W \succeq 0$, the tracking Hessian block $M^{\!\top} W M$ is positive semidefinite. -/
theorem trackingHessian_posSemidef (V : ArticulatedMultirotor m n)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (v α : Fin n → ℝ) :
    ((V.inputMapM v α)ᵀ * W * V.inputMapM v α).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hW.conjTranspose_mul_mul_same (V.inputMapM v α)

/-- Redundancy nullity lower bound: when $m < 2n$, $\ker(M^{\!\top} W M)$ has dimension at least
$2n - m > 0$. -/
theorem finrank_ker_tracking_ge (V : ArticulatedMultirotor m n) (W : Matrix (Fin m) (Fin m) ℝ)
    (v α : Fin n → ℝ) (hmn : m < 2 * n) :
    2 * n - m ≤
        Module.finrank ℝ (LinearMap.ker ((V.inputMapM v α)ᵀ * W * V.inputMapM v α).mulVecLin) ∧
      0 < Module.finrank ℝ
        (LinearMap.ker ((V.inputMapM v α)ᵀ * W * V.inputMapM v α).mulVecLin) := by
  have hker_mono : Module.finrank ℝ (LinearMap.ker (V.inputMapM v α).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker ((V.inputMapM v α)ᵀ * W * V.inputMapM v α).mulVecLin) :=
    Submodule.finrank_mono fun z hz ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz ⊢
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker (V.inputMapM v α).mulVecLin
  have hdom : Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) = 2 * n := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin n ⊕ Fin n)), Fintype.card_sum,
      Fintype.card_fin]
    omega
  have hran : Module.finrank ℝ (LinearMap.range (V.inputMapM v α).mulVecLin) ≤ m :=
    (Submodule.finrank_le _).trans_eq <| by
      rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin m)), Fintype.card_fin]
  exact ⟨by omega, by omega⟩

/-- Positive definiteness of `upcqpHessian` when $W \succeq 0$ and $R \succ 0$. -/
theorem upcqpHessian_posDef_of_posSemidef (V : ArticulatedMultirotor m n)
    {W : Matrix (Fin m) (Fin m) ℝ} {R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hW : W.PosSemidef) (hR : R.PosDef) (v α : Fin n → ℝ) :
    (V.upcqpHessian W R v α).PosDef := by
  have hT := V.trackingHessian_posSemidef hW v α
  rw [upcqpHessian_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hT.isHermitian.add hR.isHermitian) fun z hz ↦ ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hT.dotProduct_mulVec_nonneg z) (hR.dotProduct_mulVec_pos hz)

/-- Positive definiteness of `upcqpHessian` when $W \succ 0$ and $R \succ 0$. -/
theorem upcqpHessian_posDef (V : ArticulatedMultirotor m n)
    {W : Matrix (Fin m) (Fin m) ℝ} {R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hW : W.PosDef) (hR : R.PosDef) (v α : Fin n → ℝ) :
    (V.upcqpHessian W R v α).PosDef :=
  V.upcqpHessian_posDef_of_posSemidef hW.posSemidef hR v α

private lemma symm_quad_combo {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    (x y : ι → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * (x ⬝ᵥ (Q *ᵥ x)) + b * (y ⬝ᵥ (Q *ᵥ y)) -
        (a • x + b • y) ⬝ᵥ (Q *ᵥ (a • x + b • y)) =
      a * b * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) := by
  have hQT : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ
  have hxy : y ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQT, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul,
    hxy, show b = 1 - a by linarith]
  ring

/-- Convex-combination curvature identity for `upcqpObjective` in terms of `upcqpHessian`. -/
theorem upcqpObjective_combo_sub (V : ArticulatedMultirotor m n)
    {W : Matrix (Fin m) (Fin m) ℝ} {R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hW : W.IsHermitian) (hR : R.IsHermitian) (v α : Fin n → ℝ) (wDotTar : Fin m → ℝ)
    (u₁ u₂ : Fin n ⊕ Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * V.upcqpObjective W R v α wDotTar u₁ + b * V.upcqpObjective W R v α wDotTar u₂ -
        V.upcqpObjective W R v α wDotTar (a • u₁ + b • u₂) =
      (1 / 2 : ℝ) * (a * b) * ((u₁ - u₂) ⬝ᵥ (V.upcqpHessian W R v α *ᵥ (u₁ - u₂))) := by
  set e₁ := V.inputMapM v α *ᵥ u₁ + V.driftVec v α - wDotTar
  set e₂ := V.inputMapM v α *ᵥ u₂ + V.driftVec v α - wDotTar
  set r₁ := u₁ - V.trimCommand v α
  set r₂ := u₂ - V.trimCommand v α
  have he_comb : V.inputMapM v α *ᵥ (a • u₁ + b • u₂) + V.driftVec v α - wDotTar =
      a • e₁ + b • e₂ := by
    ext j; simp only [e₁, e₂, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, show b = 1 - a by linarith]; ring
  have he_sub : e₁ - e₂ = V.inputMapM v α *ᵥ (u₁ - u₂) := by
    ext j; simp only [e₁, e₂, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
  have hr_comb : a • u₁ + b • u₂ - V.trimCommand v α = a • r₁ + b • r₂ := by
    ext k; simp only [r₁, r₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      show b = 1 - a by linarith]; ring
  have hr_sub : r₁ - r₂ = u₁ - u₂ := by ext k; simp [r₁, r₂]
  have h1 := symm_quad_combo hW e₁ e₂ hab
  have h2 := symm_quad_combo hR r₁ r₂ hab
  have hquadM : (V.inputMapM v α *ᵥ (u₁ - u₂)) ⬝ᵥ (W *ᵥ (V.inputMapM v α *ᵥ (u₁ - u₂))) =
      (u₁ - u₂) ⬝ᵥ (((V.inputMapM v α)ᵀ * W * V.inputMapM v α) *ᵥ (u₁ - u₂)) := by
    set d := u₁ - u₂
    set M := V.inputMapM v α
    calc
      (M *ᵥ d) ⬝ᵥ (W *ᵥ (M *ᵥ d)) = (W *ᵥ (M *ᵥ d)) ⬝ᵥ (M *ᵥ d) := dotProduct_comm _ _
      _ = (Matrix.vecMul (W *ᵥ (M *ᵥ d)) M) ⬝ᵥ d := Matrix.dotProduct_mulVec _ M d
      _ = (Mᵀ *ᵥ (W *ᵥ (M *ᵥ d))) ⬝ᵥ d := by rw [Matrix.mulVec_transpose]
      _ = d ⬝ᵥ (Mᵀ *ᵥ (W *ᵥ (M *ᵥ d))) := dotProduct_comm _ _
      _ = d ⬝ᵥ ((Mᵀ * W * M) *ᵥ d) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [upcqpObjective_def, he_comb, hr_comb, upcqpHessian_def, Matrix.add_mulVec,
    dotProduct_add]
  rw [he_sub, hquadM] at h1; rw [hr_sub] at h2; linarith

/-- Continuity of `upcqpObjective`. -/
theorem continuous_upcqpObjective (V : ArticulatedMultirotor m n) (W : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (v α : Fin n → ℝ) (wDotTar : Fin m → ℝ) :
    Continuous (V.upcqpObjective W R v α wDotTar) := by
  rw [upcqpObjective_def]
  have hM : Continuous fun u : Fin n ⊕ Fin n → ℝ ↦
      V.inputMapM v α *ᵥ u + V.driftVec v α - wDotTar :=
    (((Matrix.mulVecLin (V.inputMapM v α)).toContinuousLinearMap.continuous).add
      continuous_const).sub continuous_const
  have hr : Continuous fun u : Fin n ⊕ Fin n → ℝ ↦ u - V.trimCommand v α :=
    continuous_id.sub continuous_const
  exact (continuous_const.mul (hM.dotProduct
      ((Matrix.mulVecLin W).toContinuousLinearMap.continuous.comp hM))).add
    (continuous_const.mul (hr.dotProduct
      ((Matrix.mulVecLin R).toContinuousLinearMap.continuous.comp hr)))

/-- Strict convexity of `upcqpObjective` on $\mathbb{R}^{2n}$ when $W \succeq 0$ and $R \succ 0$. -/
theorem strictConvexOn_upcqpObjective_of_posSemidef (V : ArticulatedMultirotor m n)
    {W : Matrix (Fin m) (Fin m) ℝ} {R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hW : W.PosSemidef) (hR : R.PosDef) (v α : Fin n → ℝ) (wDotTar : Fin m → ℝ) :
    StrictConvexOn ℝ Set.univ (V.upcqpObjective W R v α wDotTar) := by
  have hH := V.upcqpHessian_posDef_of_posSemidef hW hR v α
  refine ⟨convex_univ, fun u₁ _ u₂ _ hne a b ha hb hab ↦ ?_⟩
  have hdiff := V.upcqpObjective_combo_sub hW.isHermitian hR.isHermitian v α wDotTar u₁ u₂ hab
  have hpos := hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [star_trivial] at hpos
  have hprod :
      0 < (1 / 2 : ℝ) * (a * b) * ((u₁ - u₂) ⬝ᵥ (V.upcqpHessian W R v α *ᵥ (u₁ - u₂))) := by
    positivity
  simp only [smul_eq_mul]
  linarith

/-- Strict convexity of `upcqpObjective` on $\mathbb{R}^{2n}$ when $W \succ 0$ and $R \succ 0$. -/
theorem strictConvexOn_upcqpObjective (V : ArticulatedMultirotor m n)
    {W : Matrix (Fin m) (Fin m) ℝ} {R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hW : W.PosDef) (hR : R.PosDef) (v α : Fin n → ℝ) (wDotTar : Fin m → ℝ) :
    StrictConvexOn ℝ Set.univ (V.upcqpObjective W R v α wDotTar) :=
  V.strictConvexOn_upcqpObjective_of_posSemidef hW.posSemidef hR v α wDotTar

/-- On commands differing by an element of $\ker M(v,\alpha)$, `upcqpObjective` compares solely
their $R$-weighted distances to `trimCommand`. -/
theorem upcqpObjective_sub_eq_trim_of_sub_mem_ker (V : ArticulatedMultirotor m n)
    (W : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (v α : Fin n → ℝ) (wDotTar : Fin m → ℝ) {u₁ u₂ : Fin n ⊕ Fin n → ℝ}
    (hker : u₁ - u₂ ∈ LinearMap.ker (V.inputMapM v α).mulVecLin) :
    V.upcqpObjective W R v α wDotTar u₁ - V.upcqpObjective W R v α wDotTar u₂ =
      (1 / 2 : ℝ) * ((u₁ - V.trimCommand v α) ⬝ᵥ (R *ᵥ (u₁ - V.trimCommand v α))) -
        (1 / 2 : ℝ) * ((u₂ - V.trimCommand v α) ⬝ᵥ (R *ᵥ (u₂ - V.trimCommand v α))) := by
  have hMu : V.inputMapM v α *ᵥ u₁ = V.inputMapM v α *ᵥ u₂ := by
    rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] at hker
  simp only [upcqpObjective_def, hMu]; ring

/-- The physical-command box `commandBox` is compact. -/
theorem isCompact_commandBox (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    IsCompact (V.commandBox α) := by
  rw [commandBox_eq_pi]
  exact isCompact_univ_pi (Sum.rec (fun _ ↦ isCompact_Icc) (fun _ ↦ isCompact_Icc))

/-- The physical-command box `commandBox` is convex. -/
theorem convex_commandBox (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    Convex ℝ (V.commandBox α) := by
  rw [commandBox_eq_pi]; exact convex_pi fun k _ ↦ by cases k <;> exact convex_Icc _ _

/-- Coordinatewise interval-ordering characterization of `(V.commandBox α).Nonempty`. -/
theorem commandBox_nonempty_iff (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    (V.commandBox α).Nonempty ↔
      (∀ i, 0 ≤ V.tauBar i) ∧ ∀ i, V.servoLower α i ≤ V.servoUpper α i := by
  rw [commandBox_eq_pi]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hτ, hs⟩ ↦
    ⟨Sum.elim 0 (fun i ↦ V.servoLower α i), fun k _ ↦ ?_⟩⟩
  · have hi := hu (Sum.inl i) (Set.mem_univ _)
    simp only [Sum.elim_inl, Set.mem_Icc] at hi
    linarith
  · have hi := hu (Sum.inr i) (Set.mem_univ _)
    simp only [Sum.elim_inr, Set.mem_Icc] at hi
    linarith
  · cases k with
    | inl i => exact ⟨neg_nonpos.mpr (hτ i), hτ i⟩
    | inr i => exact ⟨le_rfl, hs i⟩

/-- Zero motor torque $\tau = 0$ paired with $\alpha_c = \alpha$ belongs to `commandBox` when
`PositiveActuators` holds and $\alpha_i \in [\underline{\alpha}, \overline{\alpha}]$. -/
theorem zero_alpha_mem_commandBox {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    {α : Fin n → ℝ} (hα : ∀ i, α i ∈ Set.Icc V.alphaMin V.alphaMax) :
    Sum.elim (0 : Fin n → ℝ) α ∈ V.commandBox α := by
  have hslew : 0 ≤ V.tauS * V.uBar := mul_nonneg hV.tauS_pos.le hV.uBar_pos.le
  refine ⟨fun i ↦ by simpa using (hV.tauBar_pos i).le, fun i ↦ ?_⟩
  simp only [Sum.elim_inr, Set.mem_inter_iff, Set.mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, hα i⟩

/-- Nonemptiness of `commandBox` when `PositiveActuators` holds and current tilts lie in
$[\underline{\alpha}, \overline{\alpha}]$. -/
theorem commandBox_nonempty {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    {α : Fin n → ℝ} (hα : ∀ i, α i ∈ Set.Icc V.alphaMin V.alphaMax) :
    (V.commandBox α).Nonempty :=
  ⟨Sum.elim (0 : Fin n → ℝ) α, V.zero_alpha_mem_commandBox hV hα⟩

/-- `commandBox` is nonempty whenever `PositiveActuators` holds and every tilt lies within one slew
step of $[\underline{\alpha}, \overline{\alpha}]$. -/
theorem commandBox_nonempty_of_mem_enlarged {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc (V.alphaMin - V.tauS * V.uBar) (V.alphaMax + V.tauS * V.uBar)) :
    (V.commandBox α).Nonempty := by
  rw [commandBox_nonempty_iff]
  have hslew : 0 ≤ V.tauS * V.uBar := mul_nonneg hV.tauS_pos.le hV.uBar_pos.le
  refine ⟨fun i ↦ (hV.tauBar_pos i).le, fun i ↦ ?_⟩
  rw [servoLower_def, servoUpper_def, max_le_iff, le_min_iff, le_min_iff]
  exact ⟨⟨by linarith, by linarith [(hα i).2]⟩,
    ⟨by linarith [(hα i).1], hV.alphaMin_le_alphaMax⟩⟩

/-- The barrier half-space `cbfHalfSpace` is closed. -/
theorem isClosed_cbfHalfSpace (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    IsClosed (cbfHalfSpace aRow chi hVal deltaH) :=
  isClosed_le continuous_const (continuous_const.dotProduct continuous_id)

/-- The barrier half-space `cbfHalfSpace` is convex. -/
theorem convex_cbfHalfSpace (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    Convex ℝ (cbfHalfSpace aRow chi hVal deltaH) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_cbfHalfSpace_iff] at hu₁ hu₂ ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc
    -chi * hVal + deltaH = (a + b) * (-chi * hVal + deltaH) := by rw [hab, one_mul]
    _ = a * (-chi * hVal + deltaH) + b * (-chi * hVal + deltaH) := add_mul a b _
    _ ≤ a * (aRow ⬝ᵥ u₁) + b * (aRow ⬝ᵥ u₂) :=
      add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)

/-- The UPC-QP feasible set `upcqpFeasibleSet` is compact. -/
theorem isCompact_upcqpFeasibleSet (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    IsCompact (V.upcqpFeasibleSet α aRow chi hVal deltaH) :=
  (V.isCompact_commandBox α).inter_right (isClosed_cbfHalfSpace aRow chi hVal deltaH)

/-- The UPC-QP feasible set `upcqpFeasibleSet` is convex. -/
theorem convex_upcqpFeasibleSet (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    Convex ℝ (V.upcqpFeasibleSet α aRow chi hVal deltaH) :=
  (V.convex_commandBox α).inter (convex_cbfHalfSpace aRow chi hVal deltaH)

/-- Well-posedness of the Unified Physical-Command QP: whenever $W \succ 0$, $R \succ 0$, and
`upcqpFeasibleSet` is nonempty, `upcqpObjective` attains a unique minimizer on
`upcqpFeasibleSet`. -/
theorem existsUnique_upcqp_minimizer (V : ArticulatedMultirotor m n)
    {W : Matrix (Fin m) (Fin m) ℝ} {R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hW : W.PosDef) (hR : R.PosDef) (v α : Fin n → ℝ) (wDotTar : Fin m → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ)
    (hfeas : (V.upcqpFeasibleSet α aRow chi hVal deltaH).Nonempty) :
    ∃! uStar : Fin n ⊕ Fin n → ℝ,
      uStar ∈ V.upcqpFeasibleSet α aRow chi hVal deltaH ∧
        IsMinOn (V.upcqpObjective W R v α wDotTar)
          (V.upcqpFeasibleSet α aRow chi hVal deltaH) uStar := by
  let S := V.upcqpFeasibleSet α aRow chi hVal deltaH
  obtain ⟨uStar, hu_mem, hu_min⟩ :=
    (V.isCompact_upcqpFeasibleSet α aRow chi hVal deltaH).exists_isMinOn
      hfeas (V.continuous_upcqpObjective W R v α wDotTar).continuousOn
  have hsc : StrictConvexOn ℝ S (V.upcqpObjective W R v α wDotTar) :=
    ⟨V.convex_upcqpFeasibleSet α aRow chi hVal deltaH, fun x _ y _ hne a b ha hb hab ↦
      (V.strictConvexOn_upcqpObjective hW hR v α wDotTar).2 (Set.mem_univ x) (Set.mem_univ y)
        hne ha hb hab⟩
  exact ⟨uStar, ⟨hu_mem, hu_min⟩, fun u' ⟨hu'_mem, hu'_min⟩ ↦
    hsc.eq_of_isMinOn hu'_min hu_min hu'_mem hu_mem⟩

end WellPosednessAndRedundancy

section FeasibilityMargin

/-- Closed-form feasibility margin $\rho_{\mathrm{CBF}} = \sup_{u \in \mathcal{U}(\alpha)}
(a_{\mathrm{CBF}}^{\!\top} u + \chi h - \delta_h)$. -/
noncomputable def feasibilityMargin (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) : ℝ :=
  sSup ((fun u ↦ aRow ⬝ᵥ u + chi * hVal - deltaH) '' V.commandBox α)

/-- Defining equation for `feasibilityMargin`. -/
theorem feasibilityMargin_def (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    V.feasibilityMargin α aRow chi hVal deltaH =
      sSup ((fun u ↦ aRow ⬝ᵥ u + chi * hVal - deltaH) '' V.commandBox α) := (rfl)

/-- Explicit $\mathcal{O}(n)$ box-vertex evaluation of $\rho_{\mathrm{CBF}}$. -/
noncomputable def feasibilityMarginClosedForm (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) : ℝ :=
  (∑ i : Fin n, |aRow (Sum.inl i)| * V.tauBar i) +
    (∑ i : Fin n,
      max (aRow (Sum.inr i) * V.servoLower α i) (aRow (Sum.inr i) * V.servoUpper α i)) +
    chi * hVal - deltaH

/-- Defining equation for `feasibilityMarginClosedForm`. -/
theorem feasibilityMarginClosedForm_def (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    V.feasibilityMarginClosedForm α aRow chi hVal deltaH =
      (∑ i : Fin n, |aRow (Sum.inl i)| * V.tauBar i) +
        (∑ i : Fin n,
          max (aRow (Sum.inr i) * V.servoLower α i) (aRow (Sum.inr i) * V.servoUpper α i)) +
        chi * hVal - deltaH := (rfl)

/-- Sign-aligned vertex of `commandBox` maximizing $u \mapsto a_{\mathrm{CBF}}^{\!\top} u$. -/
noncomputable def marginMaximizer (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i ↦ if 0 ≤ aRow (Sum.inl i) then V.tauBar i else -V.tauBar i)
    (fun i ↦ if 0 ≤ aRow (Sum.inr i) then V.servoUpper α i else V.servoLower α i)

/-- Defining equation for `marginMaximizer`. -/
theorem marginMaximizer_def (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (aRow : Fin n ⊕ Fin n → ℝ) :
    V.marginMaximizer α aRow =
      Sum.elim (fun i ↦ if 0 ≤ aRow (Sum.inl i) then V.tauBar i else -V.tauBar i)
        (fun i ↦ if 0 ≤ aRow (Sum.inr i) then V.servoUpper α i else V.servoLower α i) := (rfl)

/-- Whenever `commandBox` is nonempty, `marginMaximizer` belongs to `commandBox`. -/
theorem marginMaximizer_mem_commandBox {V : ArticulatedMultirotor m n} {α : Fin n → ℝ}
    (hne : (V.commandBox α).Nonempty) (aRow : Fin n ⊕ Fin n → ℝ) :
    V.marginMaximizer α aRow ∈ V.commandBox α := by
  obtain ⟨hτ, hs⟩ := (V.commandBox_nonempty_iff α).mp hne
  rw [commandBox_eq_pi]
  rintro (i | i) _
  · simp only [marginMaximizer_def, Sum.elim_inl, Set.mem_Icc]
    split_ifs <;> exact ⟨by linarith [hτ i], by linarith [hτ i]⟩
  · simp only [marginMaximizer_def, Sum.elim_inr, Set.mem_Icc]
    split_ifs <;> exact ⟨by linarith [hs i], by linarith [hs i]⟩

/-- Evaluating $a_{\mathrm{CBF}}^{\!\top} u + \chi h - \delta_h$ at `marginMaximizer` yields
`feasibilityMarginClosedForm` when `commandBox` is nonempty. -/
theorem marginMaximizer_eval_eq_closedForm {V : ArticulatedMultirotor m n} {α : Fin n → ℝ}
    (hne : (V.commandBox α).Nonempty) (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    aRow ⬝ᵥ V.marginMaximizer α aRow + chi * hVal - deltaH =
      V.feasibilityMarginClosedForm α aRow chi hVal deltaH := by
  obtain ⟨_, hs⟩ := (V.commandBox_nonempty_iff α).mp hne
  simp only [dotProduct, Fintype.sum_sum_type, marginMaximizer_def, Sum.elim_inl, Sum.elim_inr,
    feasibilityMarginClosedForm_def]
  congr 2; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h <;> [rw [abs_of_nonneg h]; (rw [abs_of_neg (not_le.mp h)]; ring)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · exact (max_eq_right (mul_le_mul_of_nonneg_left (hs i) h)).symm
    · exact (max_eq_left (mul_le_mul_of_nonpos_left (hs i) (not_le.mp h).le)).symm

/-- Exact $\mathcal{O}(n)$ evaluation: when `commandBox` is nonempty, `feasibilityMargin` equals
`feasibilityMarginClosedForm`. -/
theorem feasibilityMargin_eq_closedForm {V : ArticulatedMultirotor m n} {α : Fin n → ℝ}
    (hne : (V.commandBox α).Nonempty) (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    V.feasibilityMargin α aRow chi hVal deltaH =
      V.feasibilityMarginClosedForm α aRow chi hVal deltaH := by
  let f : (Fin n ⊕ Fin n → ℝ) → ℝ := fun u ↦ aRow ⬝ᵥ u + chi * hVal - deltaH
  have hf_cont : Continuous f :=
    ((continuous_const.dotProduct continuous_id).add continuous_const).sub continuous_const
  have hbdd : BddAbove (f '' V.commandBox α) :=
    ((V.isCompact_commandBox α).image hf_cont).bddAbove
  rw [feasibilityMargin_def]
  refine le_antisymm (csSup_le (hne.image f) ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    rw [commandBox_eq_pi] at hu
    simp only [dotProduct, Fintype.sum_sum_type, feasibilityMarginClosedForm_def]
    have h1 : ∑ i : Fin n, aRow (Sum.inl i) * u (Sum.inl i) ≤
        ∑ i : Fin n, |aRow (Sum.inl i)| * V.tauBar i :=
      Finset.sum_le_sum fun i _ ↦ by
        have hi := hu (Sum.inl i) (Set.mem_univ _)
        simp only [Sum.elim_inl, Set.mem_Icc, ← abs_le] at hi
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left hi (abs_nonneg _)))
    have h2 : ∑ i : Fin n, aRow (Sum.inr i) * u (Sum.inr i) ≤
        ∑ i : Fin n,
          max (aRow (Sum.inr i) * V.servoLower α i) (aRow (Sum.inr i) * V.servoUpper α i) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hi := hu (Sum.inr i) (Set.mem_univ _)
        simp only [Sum.elim_inr, Set.mem_Icc] at hi
        rcases le_or_gt 0 (aRow (Sum.inr i)) with hpos | hneg
        · exact (mul_le_mul_of_nonneg_left hi.2 hpos).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hi.1 hneg.le).trans (le_max_left _ _)
    linarith
  · rw [← V.marginMaximizer_eval_eq_closedForm hne aRow chi hVal deltaH]
    exact le_csSup hbdd ⟨V.marginMaximizer α aRow, V.marginMaximizer_mem_commandBox hne aRow, rfl⟩

/-- Compatibility equivalence: when `commandBox` is nonempty, `upcqpFeasibleSet` is nonempty if and
only if $\rho_{\mathrm{CBF}} \ge 0$. -/
theorem upcqpFeasibleSet_nonempty_iff_margin_nonneg {V : ArticulatedMultirotor m n} {α : Fin n → ℝ}
    (hne : (V.commandBox α).Nonempty) (aRow : Fin n ⊕ Fin n → ℝ) (chi hVal deltaH : ℝ) :
    (V.upcqpFeasibleSet α aRow chi hVal deltaH).Nonempty ↔
      0 ≤ V.feasibilityMargin α aRow chi hVal deltaH := by
  let f : (Fin n ⊕ Fin n → ℝ) → ℝ := fun u ↦ aRow ⬝ᵥ u + chi * hVal - deltaH
  have hf_cont : Continuous f :=
    ((continuous_const.dotProduct continuous_id).add continuous_const).sub continuous_const
  have hbdd : BddAbove (f '' V.commandBox α) :=
    ((V.isCompact_commandBox α).image hf_cont).bddAbove
  refine ⟨?_, fun hρ ↦ ⟨V.marginMaximizer α aRow, V.marginMaximizer_mem_commandBox hne aRow, ?_⟩⟩
  · rintro ⟨u, hu_box, hu_cbf⟩
    rw [mem_cbfHalfSpace_iff] at hu_cbf
    rw [feasibilityMargin_def]
    exact (show 0 ≤ f u by dsimp [f]; linarith).trans (le_csSup hbdd ⟨u, hu_box, rfl⟩)
  · rw [mem_cbfHalfSpace_iff]
    have heval := V.marginMaximizer_eval_eq_closedForm hne aRow chi hVal deltaH
    rw [← V.feasibilityMargin_eq_closedForm hne aRow chi hVal deltaH] at heval
    linarith

/-- State-indexed CBF feasibility margin $\rho_{\mathrm{CBF}}(x)$ for a scalar barrier $h$. -/
noncomputable def barrierFeasibilityMarginOf (V : ArticulatedMultirotor m n)
    (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (chi : ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  V.feasibilityMargin x.2 (V.cbfRowVec (gradVOf h x) (gradAlphaOf h x)) chi (h x)
    (V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x))

/-- Defining equation for `barrierFeasibilityMarginOf`. -/
theorem barrierFeasibilityMarginOf_def (V : ArticulatedMultirotor m n)
    (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (chi : ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    V.barrierFeasibilityMarginOf h chi x =
      V.feasibilityMargin x.2 (V.cbfRowVec (gradVOf h x) (gradAlphaOf h x)) chi (h x)
        (V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x)) := (rfl)

/-- State-indexed CBF feasibility margin $\rho_{\mathrm{CBF}}(v, \alpha)$ specialized to
`V.barrier lmin`. -/
noncomputable def barrierFeasibilityMargin (V : ArticulatedMultirotor m n) (lmin chi : ℝ)
    (v α : Fin n → ℝ) : ℝ :=
  V.feasibilityMargin α (V.aCBF v α) chi (V.barrier lmin v α) (V.barrierDrift v α)

/-- Defining equation for `barrierFeasibilityMargin`. -/
theorem barrierFeasibilityMargin_def (V : ArticulatedMultirotor m n) (lmin chi : ℝ)
    (v α : Fin n → ℝ) :
    V.barrierFeasibilityMargin lmin chi v α =
      V.feasibilityMargin α (V.aCBF v α) chi (V.barrier lmin v α) (V.barrierDrift v α) := (rfl)

@[simp]
theorem barrierFeasibilityMarginOf_barrier (V : ArticulatedMultirotor m n) (lmin chi : ℝ)
    (v α : Fin n → ℝ) :
    V.barrierFeasibilityMarginOf (fun z ↦ V.barrier lmin z.1 z.2) chi (v, α) =
      V.barrierFeasibilityMargin lmin chi v α := by
  simp [barrierFeasibilityMarginOf_def, barrierFeasibilityMargin_def, aCBF_def, barrierDrift_def]

end FeasibilityMargin

end ArticulatedMultirotor

end Papers.arxiv_2609_21580
