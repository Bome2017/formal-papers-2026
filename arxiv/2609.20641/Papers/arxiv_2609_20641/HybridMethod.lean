module

/- Source paper attribution (adapted work):
   Adapted from: Nilo Schwencke and Roland Maier, "Beyond PINNs: A Unified
   Gauss--Newton and Petrov--Galerkin Framework for Neural and Hybrid PDE
   Solvers", arXiv:2609.20641 (v1), https://arxiv.org/abs/2609.20641v1.
   Copyright (c) 2026 Nilo Schwencke, Roland Maier. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2609_20641.Basic
public import Papers.arxiv_2609_20641.Benchmarks

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Hybrid Finite Element--Neural Petrov--Galerkin Method

This module formalizes Section 4 (and the Section 5.2.4 compensator regularity bridge) of Nilo
Schwencke and Roland Maier, *Beyond PINNs: A Unified Gauss--Newton and Petrov--Galerkin Framework
for Neural and Hybrid PDE Solvers* (`arXiv:2609.20641v1`):

1. **Projected hybrid approximation model** (§4.1): left $a$-orthogonal complement $V_n^{\perp, a}$,
   complementary projectors $\mathfrak{P}_n^a$ and $\mathfrak{Q}_n^a = I - \mathfrak{P}_n^a$, exact
   ranges, direct-sum decomposition $V = V_n \oplus V_n^{\perp, a}$, Galerkin reference $u_n$,
   projected hybrid model $v_n^{\mathrm{hyb}}(\theta) = u_n + \mathfrak{Q}_n^a v_\theta$, finite
   element compensator $z_{n, \theta} = u_n - \mathfrak{P}_n^a v_\theta \in V_n$, exactness on
   $V_n$, error projection $v_{\theta, n} - \mathfrak{g}_f = \mathfrak{Q}_n^a(v_\theta -
   \mathfrak{g}_f)$, projected differential $\mathrm{d}(v_n^{\mathrm{hyb}})_\theta =
   \mathfrak{Q}_n^a \mathrm{d}v_\theta$, tangent inclusion in $V_n^{\perp, a}$, and vanishing of
   the hybrid dual residual $r_{\theta, n}^A$ on $V_n$.
2. **Projected Petrov--Galerkin update and numerical realization** (§4.2--§4.3): projected test
   functions $\widetilde{\mathfrak{z}}_i = \mathfrak{Q}_n^a \mathfrak{z}_i \in V_n^{\perp, a}$,
   symmetry-free test-projection invariance of the linearized Petrov--Galerkin defect, symmetric
   reductions onto $V_n^{\perp, a}$, equivalence of the hybrid linearized Petrov--Galerkin system
   with the reduced complement equation, identification of `hybridFeatureResidual` and
   `hybridFeatureJacobian` with `discreteFunctionalResidual` and `discreteFunctionalJacobian` under
   weak test evaluation, and shared stiffness-matrix realization on spanned subspaces.
3. **Intended-domain $H_0^1(\Omega)$ instantiation and compensator vanishing bridge** (§4, §5.2.4):
   specialization to `TauCeti.W1p0 volume Omega 2` ($H_0^1(\Omega)$) with
   `TauCeti.PDE.energyFormH1L0`, positive-dimensional non-vacuity on every open Euclidean ball
   $B(z_0, R) \subset \mathbb{R}^{d+1}$ ($R > 0$), and smooth exact-recovery compensator vanishing.

## Main declarations

* `energyOrthogonalSubmodule`, `energyProjector`, `energyComplementProjector`,
  `range_energyProjector`, `range_energyComplementProjector`, `isCompl_energyOrthogonalSubmodule`.
* `galerkinReference`, `hybridModel`, `hybridCompensator`, `hybridModel_eq_add_hybridCompensator`,
  `apply_hybridModel_eq_of_mem`, `hybridModel_sub_greenLift`, `fderiv_hybridModel`,
  `paramTangentSpace_hybridModel_le`.
* `hybridCompoundModel`, `hybridResidual`, `hybridResidual_apply_of_mem`, `projectedTestFamily`,
  `sub_hybridResidual_apply_eq_projectedTestFamily`, `hybridLinearizedPetrovGalerkin_iff`.
* `dualTestMeasurements`, `hybridFeatureResidual`, `hybridFeatureJacobianMatrix`,
  `hybridFeatureJacobian`, `hybridFeatureResidual_eq_discreteFunctionalResidual`,
  `hybridFeatureJacobian_eq_discreteFunctionalJacobian`,
  `hybridFeatureJacobian_eq_hybridFeatureResidual_iff`, `linearParamModel_eq_hybridCompensator_iff`.
* `hybridModel_eq_add_hybridCompensator_energyFormH1L0`,
  `hybridResidual_apply_of_mem_energyFormH1L0`, `hybridLinearizedPetrovGalerkin_energyFormH1L0_iff`,
  `exists_nontrivial_hybridMethod_on_ball`, `eval_hybridCompensator_eq_zero_of_exact_recovery`.

## Source correspondence

* `main.tex` (`arXiv:2609.20641v1`):
  * `\label{sec:hybrid-method}`, `\label{subsec:hybrid-mathematical-description}`:
    `energyOrthogonalSubmodule`, `energyProjector`, `energyComplementProjector`,
    `range_energyProjector`, `range_energyComplementProjector`, `isCompl_energyOrthogonalSubmodule`.
  * `\label{eq:hybrid-fem-reference}`: `galerkinReference`, `galerkinReference_mem`,
    `isGalerkinSolution_galerkinReference`, `galerkinReference_eq_energyProjector_greenLift`.
  * `\label{eq:hybrid-projected-model}`, `\label{eq:fem-compensator}`:
    `hybridModel`, `hybridCompensator`, `hybridCompensator_mem`,
    `hybridModel_eq_add_hybridCompensator`, `apply_hybridModel_eq_of_mem`,
    `hybridModel_sub_greenLift`.
  * `\label{eq:hybrid-projected-tangent}`: `differentiableAt_hybridModel`, `fderiv_hybridModel`,
    `paramDeriv_hybridModel`, `paramTangentSpace_hybridModel`, `paramTangentSpace_hybridModel_le`.
  * `\label{eq:hybrid-compound-model}`,
    `\label{eq:hybrid-residual-vh-orthogonal}`: `hybridCompoundModel`, `hybridResidual`,
    `hybridResidual_apply_of_mem`, `fderiv_hybridCompoundModel_apply_of_mem`.
  * `\label{subsec:hybrid-projected-pg}`, `\label{eq:hybrid-complement-equation}`:
    `projectedTestFamily`, `sub_hybridResidual_apply_eq_projectedTestFamily`,
    `apply_energyComplementProjector_fderiv_projectedTestFamily`,
    `hybridResidual_apply_projectedTestFamily_eq`, `hybridLinearizedPetrovGalerkin_iff`.
  * `\label{eq:hybrid-feature-residual}`,
    `\label{eq:hybrid-linear-system}`: `dualTestMeasurements`, `hybridFeatureResidual`,
    `hybridFeatureJacobianMatrix`, `hybridFeatureJacobian`,
    `hybridFeatureResidual_eq_discreteFunctionalResidual`,
    `hybridFeatureJacobian_eq_discreteFunctionalJacobian`,
    `hybridFeatureJacobian_eq_hybridFeatureResidual_iff`.
  * `\label{subsec:hybrid-numerical-realization}`: `linearParamModel_eq_energyProjector_iff`,
    `linearParamModel_eq_hybridCompensator_iff`, `projectedTestFamily_eq_sub_linearParamModel_iff`,
    `hybridModel_eq_add_hybridCompensator_energyFormH1L0`,
    `hybridResidual_apply_of_mem_energyFormH1L0`,
    `hybridLinearizedPetrovGalerkin_energyFormH1L0_iff`, `IsNontrivialHybridRecovery`,
    `exists_isNontrivialHybridRecovery_of_indep`,
    `exists_isNontrivialHybridRecovery_energyFormH1L0`, `memLp_energyIntegrand_laplacian`,
    `isCoercive_energyFormH1L0_laplacian_ball`, `exists_nontrivial_hybridMethod_on_ball`.
  * Section 5.2.4 compensator regularity analysis (lines 2718--2744):
    `eval_hybridCompensator_eq_zero_of_exact_recovery`,
    `eval_hybridCompensator_eq_zero_of_exact_greenLift_recovery`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_20641


/-! ### 1. Energy-Orthogonal Complement and Projectors (§4.1) -/

section EnergyOrthogonalSubmodule

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma isCoercive_apply_self_pos {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) {v : V}
    (hv : v ≠ 0) : 0 < a v v := by
  obtain ⟨c, hc, h⟩ := ha
  exact (mul_pos (mul_pos hc (norm_pos_iff.mpr hv)) (norm_pos_iff.mpr hv)).trans_le (h v)

/-- The left $a$-orthogonal complement
$V_n^{\perp, a} = \{v \in V \mid \forall w_n \in V_n,\, a(v, w_n) = 0\}$ of a linear subspace
$V_n \subseteq V$ with respect to a continuous bilinear form $a : V \times V \to \mathbb{R}$. -/
def energyOrthogonalSubmodule (a : V →L[ℝ] V →L[ℝ] ℝ) (V_n : Submodule ℝ V) : Submodule ℝ V where
  carrier := {v : V | ∀ w_n ∈ V_n, a v w_n = 0}
  add_mem' hx hy w_n hw := by rw [map_add, add_apply, hx w_n hw, hy w_n hw, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' _ _ hx w_n hw := by
    rw [ContinuousLinearMap.map_smul, smul_apply, hx w_n hw, smul_zero]

theorem energyOrthogonalSubmodule_def (a : V →L[ℝ] V →L[ℝ] ℝ) (V_n : Submodule ℝ V) :
    (energyOrthogonalSubmodule a V_n : Set V) = {v : V | ∀ w_n ∈ V_n, a v w_n = 0} := by rfl

@[simp, grind =]
theorem mem_energyOrthogonalSubmodule_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {V_n : Submodule ℝ V} {v : V} :
    v ∈ energyOrthogonalSubmodule a V_n ↔ ∀ w_n ∈ V_n, a v w_n = 0 := by rfl

/-- An element of `energyOrthogonalSubmodule a V_n` pairs to zero on the left against $V_n$. -/
theorem apply_eq_zero_of_mem_energyOrthogonalSubmodule {a : V →L[ℝ] V →L[ℝ] ℝ}
    {V_n : Submodule ℝ V} {v w_n : V} (hv : v ∈ energyOrthogonalSubmodule a V_n)
    (hw : w_n ∈ V_n) : a v w_n = 0 :=
  hv w_n hw

/-- When `a` is symmetric, every $w_n \in V_n$ pairs to zero on the left against $V_n^{\perp, a}$.
-/
theorem apply_eq_zero_of_mem_of_mem_energyOrthogonalSubmodule {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) {V_n : Submodule ℝ V} {w_n q : V}
    (hw : w_n ∈ V_n) (hq : q ∈ energyOrthogonalSubmodule a V_n) : a w_n q = 0 := by
  rw [hsymm w_n q]; exact hq w_n hw

/-- For any coercive continuous bilinear form `a`, a subspace `V_n` has trivial intersection with
its $a$-orthogonal complement `energyOrthogonalSubmodule a V_n`. -/
theorem disjoint_energyOrthogonalSubmodule {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (V_n : Submodule ℝ V) : Disjoint V_n (energyOrthogonalSubmodule a V_n) := by
  rw [Submodule.disjoint_def]
  intro v hv hperp
  by_contra hv0
  exact (isCoercive_apply_self_pos ha hv0).ne' (hperp v hv)

end EnergyOrthogonalSubmodule

section EnergyProjectors

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- The $a$-orthogonal Galerkin projector $\mathfrak{P}_n^a : V \to_L V$ onto a complete subspace
$V_n \subseteq V$. -/
def energyProjector (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n] : V →L[ℝ] V :=
  ha.galerkinProjector V_n

theorem energyProjector_def (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n] :
    energyProjector ha V_n = ha.galerkinProjector V_n := by rfl

theorem energyProjector_apply (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (v : V) : energyProjector ha V_n v = ha.galerkinProjector V_n v := by rfl

/-- The complementary $a$-orthogonal projector $\mathfrak{Q}_n^a = I - \mathfrak{P}_n^a : V \to_L
V$ onto $V_n^{\perp, a}$. -/
def energyComplementProjector (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n] :
    V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - energyProjector ha V_n

theorem energyComplementProjector_def (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] :
    energyComplementProjector ha V_n =
      ContinuousLinearMap.id ℝ V - energyProjector ha V_n := by rfl

theorem energyComplementProjector_apply (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (v : V) :
    energyComplementProjector ha V_n v = v - energyProjector ha V_n v := by rfl

/-- Operator partition of unity $\mathfrak{P}_n^a + \mathfrak{Q}_n^a = I$. -/
theorem energyProjector_add_energyComplementProjector (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] :
    energyProjector ha V_n + energyComplementProjector ha V_n = ContinuousLinearMap.id ℝ V := by
  rw [energyComplementProjector_def, add_sub_cancel]

/-- Pointwise decomposition $\mathfrak{P}_n^a v + \mathfrak{Q}_n^a v = v$. -/
theorem energyProjector_add_energyComplementProjector_apply (ha : IsCoercive a)
    (V_n : Submodule ℝ V) [CompleteSpace V_n] (v : V) :
    energyProjector ha V_n v + energyComplementProjector ha V_n v = v := by
  rw [energyComplementProjector_apply, add_sub_cancel]

/-- Every $a$-orthogonal projection $\mathfrak{P}_n^a v$ lies in $V_n$. -/
@[simp]
theorem energyProjector_mem (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (v : V) : energyProjector ha V_n v ∈ V_n := by
  rw [energyProjector_apply]; exact ha.galerkinProjector_mem V_n v

/-- Variational characterization $a(\mathfrak{P}_n^a v, w_n) = a(v, w_n)$ for all $w_n \in V_n$. -/
@[simp, grind =]
theorem apply_energyProjector_eq (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (v : V) {w_n : V} (hw : w_n ∈ V_n) : a (energyProjector ha V_n v) w_n = a v w_n := by
  rw [energyProjector_apply]; exact ha.apply_galerkinProjector_eq V_n v hw

/-- The projector $\mathfrak{P}_n^a$ fixes every element of $V_n$. -/
@[simp, grind =]
theorem energyProjector_of_mem (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    {w_n : V} (hw : w_n ∈ V_n) : energyProjector ha V_n w_n = w_n := by
  rw [energyProjector_apply]; exact ha.galerkinProjector_of_mem V_n hw

/-- Pointwise idempotence $\mathfrak{P}_n^a(\mathfrak{P}_n^a v) = \mathfrak{P}_n^a v$. -/
@[simp high, grind =]
theorem energyProjector_idem (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (v : V) : energyProjector ha V_n (energyProjector ha V_n v) = energyProjector ha V_n v :=
  energyProjector_of_mem ha V_n (energyProjector_mem ha V_n v)

/-- Operator idempotence $\mathfrak{P}_n^a \circ \mathfrak{P}_n^a = \mathfrak{P}_n^a$. -/
@[simp, grind =]
theorem energyProjector_comp_self (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n] :
    (energyProjector ha V_n).comp (energyProjector ha V_n) = energyProjector ha V_n := by
  ext v; exact energyProjector_idem ha V_n v

/-- The complementary projector $\mathfrak{Q}_n^a$ annihilates every element of $V_n$. -/
@[simp, grind =]
theorem energyComplementProjector_of_mem (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] {w_n : V} (hw : w_n ∈ V_n) :
    energyComplementProjector ha V_n w_n = 0 := by
  rw [energyComplementProjector_apply, energyProjector_of_mem ha V_n hw, sub_self]

/-- Pointwise annihilation $\mathfrak{P}_n^a(\mathfrak{Q}_n^a v) = 0$. -/
@[simp, grind =]
theorem energyProjector_energyComplementProjector_apply (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (v : V) :
    energyProjector ha V_n (energyComplementProjector ha V_n v) = 0 := by
  rw [energyComplementProjector_apply, map_sub, energyProjector_idem, sub_self]

/-- Operator annihilation $\mathfrak{P}_n^a \circ \mathfrak{Q}_n^a = 0$. -/
@[simp, grind =]
theorem energyProjector_comp_energyComplementProjector (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] :
    (energyProjector ha V_n).comp (energyComplementProjector ha V_n) = 0 := by
  ext v; exact energyProjector_energyComplementProjector_apply ha V_n v

/-- Pointwise annihilation $\mathfrak{Q}_n^a(\mathfrak{P}_n^a v) = 0$. -/
@[simp high, grind =]
theorem energyComplementProjector_energyProjector_apply (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (v : V) :
    energyComplementProjector ha V_n (energyProjector ha V_n v) = 0 :=
  energyComplementProjector_of_mem ha V_n (energyProjector_mem ha V_n v)

/-- Operator annihilation $\mathfrak{Q}_n^a \circ \mathfrak{P}_n^a = 0$. -/
@[simp, grind =]
theorem energyComplementProjector_comp_energyProjector (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] :
    (energyComplementProjector ha V_n).comp (energyProjector ha V_n) = 0 := by
  ext v; exact energyComplementProjector_energyProjector_apply ha V_n v

/-- Pointwise idempotence $\mathfrak{Q}_n^a(\mathfrak{Q}_n^a v) = \mathfrak{Q}_n^a v$. -/
@[simp, grind =]
theorem energyComplementProjector_idem (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (v : V) :
    energyComplementProjector ha V_n (energyComplementProjector ha V_n v) =
      energyComplementProjector ha V_n v := by
  rw [energyComplementProjector_apply, energyProjector_energyComplementProjector_apply, sub_zero]

/-- Operator idempotence $\mathfrak{Q}_n^a \circ \mathfrak{Q}_n^a = \mathfrak{Q}_n^a$. -/
@[simp, grind =]
theorem energyComplementProjector_comp_self (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] :
    (energyComplementProjector ha V_n).comp (energyComplementProjector ha V_n) =
      energyComplementProjector ha V_n := by
  ext v; exact energyComplementProjector_idem ha V_n v

/-- Galerkin orthogonality $a(\mathfrak{Q}_n^a v, w_n) = 0$ for every $w_n \in V_n$. -/
@[simp, grind =]
theorem apply_energyComplementProjector_eq_zero (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (v : V) {w_n : V} (hw : w_n ∈ V_n) :
    a (energyComplementProjector ha V_n v) w_n = 0 := by
  rw [energyComplementProjector_apply, energyProjector_apply]
  exact ha.apply_sub_galerkinProjector_eq_zero V_n v hw

/-- Every complementary projection $\mathfrak{Q}_n^a v$ belongs to $V_n^{\perp, a}$. -/
theorem energyComplementProjector_mem_energyOrthogonalSubmodule (ha : IsCoercive a)
    (V_n : Submodule ℝ V) [CompleteSpace V_n] (v : V) :
    energyComplementProjector ha V_n v ∈ energyOrthogonalSubmodule a V_n :=
  mem_energyOrthogonalSubmodule_iff.mpr fun _ hw ↦
    apply_energyComplementProjector_eq_zero ha V_n v hw

/-- The projector $\mathfrak{P}_n^a$ vanishes on every element of $V_n^{\perp, a}$. -/
@[simp, grind =]
theorem energyProjector_eq_zero_of_mem_energyOrthogonalSubmodule (ha : IsCoercive a)
    (V_n : Submodule ℝ V) [CompleteSpace V_n] {v : V}
    (hv : v ∈ energyOrthogonalSubmodule a V_n) : energyProjector ha V_n v = 0 := by
  rw [energyProjector_apply]
  exact (ha.eq_galerkinProjector V_n V_n.zero_mem fun w_n hw ↦ by
    simp [mem_energyOrthogonalSubmodule_iff.mp hv w_n hw]).symm

/-- Kernel characterization: $\mathfrak{P}_n^a v = 0$ if and only if $v \in V_n^{\perp, a}$. -/
theorem energyProjector_eq_zero_iff (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (v : V) : energyProjector ha V_n v = 0 ↔ v ∈ energyOrthogonalSubmodule a V_n := by
  refine ⟨fun h ↦ ?_, energyProjector_eq_zero_of_mem_energyOrthogonalSubmodule ha V_n⟩
  rw [← energyProjector_add_energyComplementProjector_apply ha V_n v, h, zero_add]
  exact energyComplementProjector_mem_energyOrthogonalSubmodule ha V_n v

/-- The complementary projector $\mathfrak{Q}_n^a$ fixes every element of $V_n^{\perp, a}$. -/
@[simp, grind =]
theorem energyComplementProjector_eq_self_of_mem_energyOrthogonalSubmodule (ha : IsCoercive a)
    (V_n : Submodule ℝ V) [CompleteSpace V_n] {v : V}
    (hv : v ∈ energyOrthogonalSubmodule a V_n) : energyComplementProjector ha V_n v = v := by
  rw [energyComplementProjector_apply,
    energyProjector_eq_zero_of_mem_energyOrthogonalSubmodule ha V_n hv, sub_zero]

/-- Fixed-point characterization: $\mathfrak{Q}_n^a v = v$ if and only if $v \in V_n^{\perp, a}$. -/
theorem energyComplementProjector_eq_self_iff (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (v : V) :
    energyComplementProjector ha V_n v = v ↔ v ∈ energyOrthogonalSubmodule a V_n :=
  ⟨fun h ↦ h ▸ energyComplementProjector_mem_energyOrthogonalSubmodule ha V_n v,
    energyComplementProjector_eq_self_of_mem_energyOrthogonalSubmodule ha V_n⟩

/-- Exact range of the $a$-orthogonal projector: $\mathrm{Im}(\mathfrak{P}_n^a) = V_n$. -/
@[simp]
theorem range_energyProjector (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n] :
    LinearMap.range (energyProjector ha V_n).toLinearMap = V_n :=
  le_antisymm (by rintro _ ⟨v, rfl⟩; exact energyProjector_mem ha V_n v)
    fun w_n hw ↦ ⟨w_n, energyProjector_of_mem ha V_n hw⟩

/-- Exact range of the complementary projector: $\mathrm{Im}(\mathfrak{Q}_n^a) = V_n^{\perp, a}$. -/
@[simp]
theorem range_energyComplementProjector (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] :
    LinearMap.range (energyComplementProjector ha V_n).toLinearMap =
      energyOrthogonalSubmodule a V_n :=
  le_antisymm
    (by rintro _ ⟨v, rfl⟩; exact energyComplementProjector_mem_energyOrthogonalSubmodule ha V_n v)
    fun v hv ↦ ⟨v, energyComplementProjector_eq_self_of_mem_energyOrthogonalSubmodule ha V_n hv⟩

/-- Direct-sum decomposition $V = V_n \oplus V_n^{\perp, a}$ induced by a coercive continuous
bilinear form $a$ and a complete subspace $V_n \subseteq V$. -/
theorem isCompl_energyOrthogonalSubmodule (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] : IsCompl V_n (energyOrthogonalSubmodule a V_n) := by
  refine ⟨disjoint_energyOrthogonalSubmodule ha V_n,
    codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
  rw [← energyProjector_add_energyComplementProjector_apply ha V_n v]
  exact Submodule.add_mem_sup (energyProjector_mem ha V_n v)
    (energyComplementProjector_mem_energyOrthogonalSubmodule ha V_n v)

end EnergyProjectors

/-! ### 2. Projected Hybrid Model, Compensator, and Tangent Restriction (§4.1) -/

section HybridModel

variable {p : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- The finite element Galerkin reference approximation $u_n \in V_n$ solving
$a(u_n, w_n) = \langle f, w_n \rangle$ for all $w_n \in V_n$. -/
def galerkinReference (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) : V :=
  (ha.galerkinSolution V_n f : V)

/-- Definitional unfolding of `galerkinReference`. -/
theorem galerkinReference_def (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) : galerkinReference ha V_n f = (ha.galerkinSolution V_n f : V) := by rfl

/-- Membership $u_n \in V_n$ of the Galerkin reference approximation. -/
@[simp]
theorem galerkinReference_mem (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) : galerkinReference ha V_n f ∈ V_n :=
  (ha.galerkinSolution V_n f).2

@[simp, grind =]
theorem apply_galerkinReference_eq (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {w_n : V} (hw : w_n ∈ V_n) :
    a (galerkinReference ha V_n f) w_n = f w_n := by
  rw [galerkinReference_def]; exact ha.apply_galerkinSolution_eq V_n f hw

/-- `galerkinReference ha V_n f` satisfies `IsGalerkinSolution a f V_n`. -/
theorem isGalerkinSolution_galerkinReference (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) :
    IsGalerkinSolution a f V_n (galerkinReference ha V_n f) := by
  rw [isGalerkinSolution_iff_eq_galerkinSolution ha f V_n, galerkinReference_def]

/-- The projected hybrid finite element--neural approximation model
$v_n^{\mathrm{hyb}} : \mathbb{R}^p \to V$, sending $\theta$ to
$v_{\theta, n} = u_n + \mathfrak{Q}_n^a v_\theta$. -/
def hybridModel (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) : EuclideanSpace ℝ (Fin p) → V :=
  fun θ ↦ galerkinReference ha V_n f + energyComplementProjector ha V_n (v θ)

/-- Definitional unfolding of `hybridModel`. -/
theorem hybridModel_def (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) :
    hybridModel ha V_n f v =
      fun θ ↦ galerkinReference ha V_n f + energyComplementProjector ha V_n (v θ) := by rfl

theorem hybridModel_apply (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) :
    hybridModel ha V_n f v θ =
      galerkinReference ha V_n f + energyComplementProjector ha V_n (v θ) := by rfl

/-- The finite element compensator $z_{n, \theta} = u_n - \mathfrak{P}_n^a v_\theta \in V_n$
associated with parameter $\theta \in \mathbb{R}^p$. -/
def hybridCompensator (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) : V :=
  galerkinReference ha V_n f - energyProjector ha V_n (v θ)

/-- Definitional unfolding of `hybridCompensator`. -/
theorem hybridCompensator_def (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) :
    hybridCompensator ha V_n f v θ =
      galerkinReference ha V_n f - energyProjector ha V_n (v θ) := by rfl

/-- The finite element compensator $z_{n, \theta}$ belongs to $V_n$. -/
@[simp]
theorem hybridCompensator_mem (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) :
    hybridCompensator ha V_n f v θ ∈ V_n := by
  rw [hybridCompensator_def]
  exact V_n.sub_mem (galerkinReference_mem ha V_n f) (energyProjector_mem ha V_n (v θ))

/-- Additive compensator decomposition $v_{\theta, n} = v_\theta + z_{n, \theta}$ of the projected
hybrid model into the neural evaluation plus the finite element compensator in $V_n$. -/
theorem hybridModel_eq_add_hybridCompensator (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V)
    (θ : EuclideanSpace ℝ (Fin p)) :
    hybridModel ha V_n f v θ = v θ + hybridCompensator ha V_n f v θ := by
  rw [hybridModel_apply, energyComplementProjector_apply, hybridCompensator_def]; abel

@[simp, grind =]
theorem energyProjector_hybridModel (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) :
    energyProjector ha V_n (hybridModel ha V_n f v θ) = galerkinReference ha V_n f := by
  rw [hybridModel_apply, map_add,
    energyProjector_of_mem ha V_n (galerkinReference_mem ha V_n f),
    energyProjector_energyComplementProjector_apply, add_zero]

@[simp, grind =]
theorem energyComplementProjector_hybridModel (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V)
    (θ : EuclideanSpace ℝ (Fin p)) :
    energyComplementProjector ha V_n (hybridModel ha V_n f v θ) =
      energyComplementProjector ha V_n (v θ) := by
  rw [hybridModel_apply, map_add,
    energyComplementProjector_of_mem ha V_n (galerkinReference_mem ha V_n f),
    energyComplementProjector_idem, zero_add]

/-- Exact variational satisfaction on $V_n$: for all $\theta \in \mathbb{R}^p$ and $w_n \in V_n$,
$a(v_{\theta, n}, w_n) = \langle f, w_n \rangle$. -/
@[simp, grind =]
theorem apply_hybridModel_eq_of_mem (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p))
    {w_n : V} (hw : w_n ∈ V_n) : a (hybridModel ha V_n f v θ) w_n = f w_n := by
  rw [hybridModel_apply, map_add, add_apply, apply_galerkinReference_eq ha V_n f hw,
    apply_energyComplementProjector_eq_zero ha V_n (v θ) hw, add_zero]

/-- Differentiability of `hybridModel ha V_n f v` at $\theta$ from differentiability of $v$. -/
theorem differentiableAt_hybridModel (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) : DifferentiableAt ℝ (hybridModel ha V_n f v) θ := by
  rw [hybridModel_def]
  exact (differentiableAt_const (galerkinReference ha V_n f)).add
    ((energyComplementProjector ha V_n).differentiableAt.comp θ hv)

/-- Global differentiability of `hybridModel ha V_n f v` from differentiability of $v$. -/
theorem differentiable_hybridModel (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V} (hv : Differentiable ℝ v) :
    Differentiable ℝ (hybridModel ha V_n f v) :=
  fun θ ↦ differentiableAt_hybridModel ha V_n f (hv θ)

/-- Projected differential formula $\mathrm{d}(v_n^{\mathrm{hyb}})_\theta = \mathfrak{Q}_n^a \circ
\mathrm{d}v_\theta$ for $v$ differentiable at $\theta$. -/
theorem fderiv_hybridModel (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) :
    fderiv ℝ (hybridModel ha V_n f v) θ =
      (energyComplementProjector ha V_n).comp (fderiv ℝ v θ) := by
  rw [hybridModel_def]
  exact (((energyComplementProjector ha V_n).hasFDerivAt.comp θ hv.hasFDerivAt).const_add
    (galerkinReference ha V_n f)).fderiv

/-- Coordinate parameter derivative $\partial_j (v_n^{\mathrm{hyb}})_\theta = \mathfrak{Q}_n^a
\partial_j v_\theta$ of the projected hybrid model. -/
theorem paramDeriv_hybridModel (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) (j : Fin p) :
    paramDeriv (hybridModel ha V_n f v) θ j =
      energyComplementProjector ha V_n (paramDeriv v θ j) := by
  rw [paramDeriv_def, fderiv_hybridModel ha V_n f hv, ContinuousLinearMap.comp_apply,
    paramDeriv_def]

/-- Tangent space formula $T_\theta \mathcal{M}_{v_n^{\mathrm{hyb}}} =
\mathfrak{Q}_n^a(T_\theta \mathcal{M}_v)$ for $v$ differentiable at $\theta$. -/
theorem paramTangentSpace_hybridModel (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) :
    paramTangentSpace (hybridModel ha V_n f v) θ =
      (paramTangentSpace v θ).map (energyComplementProjector ha V_n).toLinearMap := by
  ext w
  simp only [mem_paramTangentSpace_iff, Submodule.mem_map, fderiv_hybridModel ha V_n f hv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨fderiv ℝ v θ ξ, ⟨ξ, rfl⟩, hξ⟩, fun ⟨_, ⟨ξ, rfl⟩, hξ⟩ ↦ ⟨ξ, hξ⟩⟩

/-- All tangent directions of `hybridModel ha V_n f v` lie in $V_n^{\perp, a}$. -/
theorem paramTangentSpace_hybridModel_le (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V)
    (θ : EuclideanSpace ℝ (Fin p)) :
    paramTangentSpace (hybridModel ha V_n f v) θ ≤ energyOrthogonalSubmodule a V_n := by
  intro w hw
  obtain ⟨ξ, rfl⟩ := mem_paramTangentSpace_iff.mp hw
  rw [mem_energyOrthogonalSubmodule_iff]
  intro w_n hw_n
  by_cases hdiff : DifferentiableAt ℝ (hybridModel ha V_n f v) θ
  · have hconst : HasFDerivAt (fun τ ↦ a (hybridModel ha V_n f v τ) w_n)
        (0 : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) θ := by
      have heq : (fun τ ↦ a (hybridModel ha V_n f v τ) w_n) = fun _ ↦ f w_n := by
        ext τ; exact apply_hybridModel_eq_of_mem ha V_n f v τ hw_n
      rw [heq]
      exact hasFDerivAt_const (𝕜 := ℝ) (f w_n) θ
    have hchain : HasFDerivAt (fun τ ↦ a (hybridModel ha V_n f v τ) w_n)
        ((a.flip w_n).comp (fderiv ℝ (hybridModel ha V_n f v) θ)) θ :=
      (a.flip w_n).hasFDerivAt.comp θ hdiff.hasFDerivAt
    exact DFunLike.congr_fun (hchain.unique hconst) ξ
  · rw [fderiv_zero_of_not_differentiableAt hdiff]; simp

/-- The hybrid dual compound model
$\Gamma_n^{A, \mathrm{hyb}} = \mathfrak{L}_a \circ v_n^{\mathrm{hyb}} : \mathbb{R}^p \to V'$. -/
def hybridCompoundModel (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) :
    EuclideanSpace ℝ (Fin p) → StrongDual ℝ V :=
  compoundParamModel (weakBilinOperator a) (hybridModel ha V_n f v)

theorem hybridCompoundModel_def (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) :
    hybridCompoundModel ha V_n f v =
      compoundParamModel (weakBilinOperator a) (hybridModel ha V_n f v) := by rfl

theorem hybridCompoundModel_apply (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) :
    hybridCompoundModel ha V_n f v θ = weakBilinOperator a (hybridModel ha V_n f v θ) := by
  rw [hybridCompoundModel_def, compoundParamModel_apply]

@[simp, grind =]
theorem hybridCompoundModel_apply_apply (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V)
    (θ : EuclideanSpace ℝ (Fin p)) (w : V) :
    hybridCompoundModel ha V_n f v θ w = a (hybridModel ha V_n f v θ) w := by
  rw [hybridCompoundModel_apply, weakBilinOperator_apply]

/-- Differentiability of `hybridCompoundModel` at $\theta$ from differentiability of $v$. -/
theorem differentiableAt_hybridCompoundModel (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ) :
    DifferentiableAt ℝ (hybridCompoundModel ha V_n f v) θ := by
  rw [hybridCompoundModel_def]
  exact differentiableAt_compoundParamModel_clm (weakBilinOperator a)
    (differentiableAt_hybridModel ha V_n f hv)

/-- Fréchet derivative $\mathrm{d}(\Gamma_n^{A, \mathrm{hyb}})_\theta = \mathfrak{L}_a \circ
\mathfrak{Q}_n^a \circ \mathrm{d}v_\theta$ of the hybrid compound model. -/
theorem fderiv_hybridCompoundModel (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) :
    fderiv ℝ (hybridCompoundModel ha V_n f v) θ =
      (weakBilinOperator a).comp ((energyComplementProjector ha V_n).comp (fderiv ℝ v θ)) := by
  rw [hybridCompoundModel_def, fderiv_compoundParamModel_clm (weakBilinOperator a)
    (differentiableAt_hybridModel ha V_n f hv), fderiv_hybridModel ha V_n f hv]

theorem fderiv_hybridCompoundModel_apply_apply (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ)
    (ξ : EuclideanSpace ℝ (Fin p)) (w : V) :
    fderiv ℝ (hybridCompoundModel ha V_n f v) θ ξ w =
      a (energyComplementProjector ha V_n (fderiv ℝ v θ ξ)) w := by
  rw [fderiv_hybridCompoundModel ha V_n f hv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, weakBilinOperator_apply]

/-- Coordinate derivative $\partial_j \Gamma_{\theta, n}^{A, \mathrm{hyb}} =
\mathfrak{L}_a(\mathfrak{Q}_n^a \partial_j v_\theta)$ of the hybrid compound model. -/
theorem paramDeriv_hybridCompoundModel (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ) (j : Fin p) :
    paramDeriv (hybridCompoundModel ha V_n f v) θ j =
      weakBilinOperator a (energyComplementProjector ha V_n (paramDeriv v θ j)) := by
  rw [hybridCompoundModel_def, paramDeriv_compoundParamModel_clm (weakBilinOperator a)
    (differentiableAt_hybridModel ha V_n f hv) j, paramDeriv_hybridModel ha V_n f hv]

/-- Every directional variation $\mathrm{d}(\Gamma_n^{A, \mathrm{hyb}})_\theta[\xi]$ vanishes on
$V_n$. -/
theorem fderiv_hybridCompoundModel_apply_of_mem (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ)
    (ξ : EuclideanSpace ℝ (Fin p)) {w_n : V} (hw : w_n ∈ V_n) :
    fderiv ℝ (hybridCompoundModel ha V_n f v) θ ξ w_n = 0 := by
  rw [fderiv_hybridCompoundModel_apply_apply ha V_n f hv ξ w_n]
  exact apply_energyComplementProjector_eq_zero ha V_n (fderiv ℝ v θ ξ) hw

/-- The hybrid dual residual
$r_{\theta, n}^A = \Gamma_{\theta, n}^{A, \mathrm{hyb}} - f = \mathfrak{L}_a v_{\theta, n} - f
\in V'$. -/
def hybridResidual (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V)
    (θ : EuclideanSpace ℝ (Fin p)) : StrongDual ℝ V :=
  functionalResidual (hybridCompoundModel ha V_n f v) f θ

theorem hybridResidual_def (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) :
    hybridResidual ha V_n f v θ =
      functionalResidual (hybridCompoundModel ha V_n f v) f θ := by rfl

theorem hybridResidual_apply (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p))
    (w : V) : hybridResidual ha V_n f v θ w = a (hybridModel ha V_n f v θ) w - f w := by
  rw [hybridResidual_def, functionalResidual_apply, sub_apply, hybridCompoundModel_apply_apply]

/-- Exact Galerkin residual orthogonality: $\langle r_{\theta, n}^A, w_n \rangle = 0$ for every
parameter $\theta \in \mathbb{R}^p$ and every $w_n \in V_n$. -/
@[simp, grind =]
theorem hybridResidual_apply_of_mem (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p))
    {w_n : V} (hw : w_n ∈ V_n) : hybridResidual ha V_n f v θ w_n = 0 := by
  rw [hybridResidual_apply, apply_hybridModel_eq_of_mem ha V_n f v θ hw, sub_self]

end HybridModel

section HybridCompleteAmbient

variable {p : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- On a complete Hilbert space $V$, `galerkinReference` coincides with the $a$-orthogonal
projection $\mathfrak{P}_n^a \mathfrak{g}_f$ of `greenLift ha f`. -/
theorem galerkinReference_eq_energyProjector_greenLift (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) :
    galerkinReference ha V_n f = energyProjector ha V_n (greenLift ha f) := by
  rw [galerkinReference_def, energyProjector_apply, greenLift_def, weakBilinEquiv_symm_apply,
    ha.coe_galerkinSolution_eq_galerkinProjector V_n f]

/-- Hybrid error projection identity $v_{\theta, n} - \mathfrak{g}_f =
\mathfrak{Q}_n^a(v_\theta - \mathfrak{g}_f)$ relative to `greenLift ha f`. -/
theorem hybridModel_sub_greenLift (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) :
    hybridModel ha V_n f v θ - greenLift ha f =
      energyComplementProjector ha V_n (v θ - greenLift ha f) := by
  rw [hybridModel_apply, galerkinReference_eq_energyProjector_greenLift ha V_n f, map_sub,
    energyComplementProjector_apply (ha := ha) (V_n := V_n) (greenLift ha f)]
  abel

/-- For every $\theta \in \mathbb{R}^p$, the hybrid error $v_{\theta, n} - \mathfrak{g}_f$ lies in
$V_n^{\perp, a}$. -/
theorem hybridModel_sub_greenLift_mem_energyOrthogonalSubmodule (ha : IsCoercive a)
    (V_n : Submodule ℝ V) [CompleteSpace V_n] (f : StrongDual ℝ V)
    (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) :
    hybridModel ha V_n f v θ - greenLift ha f ∈ energyOrthogonalSubmodule a V_n := by
  rw [hybridModel_sub_greenLift ha V_n f v θ]
  exact energyComplementProjector_mem_energyOrthogonalSubmodule ha V_n (v θ - greenLift ha f)

end HybridCompleteAmbient

/-! ### 3. Projected Petrov--Galerkin Update and Numerical Realization (§4.2--§4.3) -/

section DualMeasurements

variable {p N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Weak test-evaluation measurement family $\Lambda_\theta = (\lambda_i)_{i=1}^N$ on the extended
tangent space of a dual-valued model $\Gamma : \mathbb{R}^p \to V'$, acting by
$\lambda_i(r) = \langle r, \mathfrak{z}_i \rangle$. -/
def dualTestMeasurements (Γ : EuclideanSpace ℝ (Fin p) → StrongDual ℝ V) (f : StrongDual ℝ V)
    (θ : EuclideanSpace ℝ (Fin p)) (z : Fin N → V) (i : Fin N) :
    Module.Dual ℝ (extendedTangentSpace Γ f θ) where
  toFun r := (r : StrongDual ℝ V) (z i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem dualTestMeasurements_apply (Γ : EuclideanSpace ℝ (Fin p) → StrongDual ℝ V)
    (f : StrongDual ℝ V) (θ : EuclideanSpace ℝ (Fin p)) (z : Fin N → V) (i : Fin N)
    (r : extendedTangentSpace Γ f θ) :
    dualTestMeasurements Γ f θ z i r = (r : StrongDual ℝ V) (z i) := by rfl

end DualMeasurements

section ProjectedPetrovGalerkin

variable {p N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- The projected test family $\widetilde{\mathfrak{z}}_i = \mathfrak{Q}_n^a \mathfrak{z}_i \in
V_n^{\perp, a}$ associated with test functions $\mathfrak{z} : \mathrm{Fin}\,N \to V$. -/
def projectedTestFamily (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (z : Fin N → V) (i : Fin N) : V :=
  energyComplementProjector ha V_n (z i)

theorem projectedTestFamily_def (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (z : Fin N → V) (i : Fin N) :
    projectedTestFamily ha V_n z i = energyComplementProjector ha V_n (z i) := by rfl

/-- Every projected test function $\widetilde{\mathfrak{z}}_i$ belongs to $V_n^{\perp, a}$. -/
theorem projectedTestFamily_mem_energyOrthogonalSubmodule (ha : IsCoercive a)
    (V_n : Submodule ℝ V) [CompleteSpace V_n] (z : Fin N → V) (i : Fin N) :
    projectedTestFamily ha V_n z i ∈ energyOrthogonalSubmodule a V_n := by
  rw [projectedTestFamily_def]
  exact energyComplementProjector_mem_energyOrthogonalSubmodule ha V_n (z i)

/-- Testing the hybrid compound differential against $\mathfrak{z}_i$ agrees with testing against
$\widetilde{\mathfrak{z}}_i = \mathfrak{Q}_n^a \mathfrak{z}_i$, without requiring symmetry of
$a$. -/
theorem fderiv_hybridCompoundModel_apply_projectedTestFamily (ha : IsCoercive a)
    (V_n : Submodule ℝ V) [CompleteSpace V_n] (f : StrongDual ℝ V)
    {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) (z : Fin N → V) (ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    fderiv ℝ (hybridCompoundModel ha V_n f v) θ ξ (z i) =
      fderiv ℝ (hybridCompoundModel ha V_n f v) θ ξ (projectedTestFamily ha V_n z i) := by
  conv_lhs => rw [← energyProjector_add_energyComplementProjector_apply ha V_n (z i)]
  rw [map_add, fderiv_hybridCompoundModel_apply_of_mem ha V_n f hv ξ
    (energyProjector_mem ha V_n (z i)), zero_add, projectedTestFamily_def]

/-- Testing the hybrid dual residual $r_{\theta, n}^A$ against $\mathfrak{z}_i$ agrees with testing
against $\widetilde{\mathfrak{z}}_i = \mathfrak{Q}_n^a \mathfrak{z}_i$, without requiring symmetry
of $a$. -/
theorem hybridResidual_apply_projectedTestFamily (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V)
    (z : Fin N → V) (θ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    hybridResidual ha V_n f v θ (z i) =
      hybridResidual ha V_n f v θ (projectedTestFamily ha V_n z i) := by
  conv_lhs => rw [← energyProjector_add_energyComplementProjector_apply ha V_n (z i)]
  rw [map_add, hybridResidual_apply_of_mem ha V_n f v θ (energyProjector_mem ha V_n (z i)),
    zero_add, projectedTestFamily_def]

/-- Without assuming symmetry of $a$, testing the linearized Petrov--Galerkin defect
$\mathrm{d}(\Gamma_n^{A, \mathrm{hyb}})_\theta[\xi] - r_{\theta, n}^A$ against $\mathfrak{z}_i$
equals testing it against $\widetilde{\mathfrak{z}}_i = \mathfrak{Q}_n^a \mathfrak{z}_i$. -/
theorem sub_hybridResidual_apply_eq_projectedTestFamily (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ) (z : Fin N → V)
    (ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    (fderiv ℝ (hybridCompoundModel ha V_n f v) θ ξ - hybridResidual ha V_n f v θ) (z i) =
      (fderiv ℝ (hybridCompoundModel ha V_n f v) θ ξ - hybridResidual ha V_n f v θ)
        (projectedTestFamily ha V_n z i) := by
  rw [sub_apply, sub_apply, fderiv_hybridCompoundModel_apply_projectedTestFamily ha V_n f hv z ξ i,
    hybridResidual_apply_projectedTestFamily ha V_n f v z θ i]

/-- For symmetric $a$, applying $\mathfrak{Q}_n^a$ on the left leaves $a(w, q)$ unchanged whenever
$q \in V_n^{\perp, a}$. -/
theorem apply_energyComplementProjector_left_of_mem_energyOrthogonalSubmodule
    (ha : IsCoercive a) (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (w : V) {q : V} (hq : q ∈ energyOrthogonalSubmodule a V_n) :
    a (energyComplementProjector ha V_n w) q = a w q := by
  rw [energyComplementProjector_apply, map_sub, sub_apply,
    apply_eq_zero_of_mem_of_mem_energyOrthogonalSubmodule hsymm
      (energyProjector_mem ha V_n w) hq, sub_zero]

/-- Symmetric tangent reduction
$a(\mathfrak{Q}_n^a \mathrm{d}v_\theta[\xi], \widetilde{\mathfrak{z}}_i) =
a(\mathrm{d}v_\theta[\xi], \widetilde{\mathfrak{z}}_i)$ against projected test functions. -/
theorem apply_energyComplementProjector_fderiv_projectedTestFamily (ha : IsCoercive a)
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    a (energyComplementProjector ha V_n (fderiv ℝ v θ ξ)) (projectedTestFamily ha V_n z i) =
      a (fderiv ℝ v θ ξ) (projectedTestFamily ha V_n z i) :=
  apply_energyComplementProjector_left_of_mem_energyOrthogonalSubmodule ha hsymm V_n
    (fderiv ℝ v θ ξ) (projectedTestFamily_mem_energyOrthogonalSubmodule ha V_n z i)

/-- Symmetric residual reduction
$\langle r_{\theta, n}^A, \widetilde{\mathfrak{z}}_i \rangle =
a(v_\theta, \widetilde{\mathfrak{z}}_i) - \langle f, \widetilde{\mathfrak{z}}_i \rangle$ against
projected test functions. -/
theorem hybridResidual_apply_projectedTestFamily_eq (ha : IsCoercive a)
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    hybridResidual ha V_n f v θ (projectedTestFamily ha V_n z i) =
      a (v θ) (projectedTestFamily ha V_n z i) - f (projectedTestFamily ha V_n z i) := by
  have hq := projectedTestFamily_mem_energyOrthogonalSubmodule ha V_n z i
  rw [hybridResidual_apply, hybridModel_apply, map_add, add_apply,
    apply_eq_zero_of_mem_of_mem_energyOrthogonalSubmodule hsymm
      (galerkinReference_mem ha V_n f) hq,
    apply_energyComplementProjector_left_of_mem_energyOrthogonalSubmodule ha hsymm V_n (v θ) hq,
    zero_add]

/-- Projected Petrov--Galerkin equivalence: for a symmetric coercive continuous bilinear form $a$
and $v$ differentiable at $\theta$, the $i$-th hybrid linearized Petrov--Galerkin condition
$\langle \mathrm{d}(\Gamma_n^{A, \mathrm{hyb}})_\theta[\xi] - r_{\theta, n}^A, \mathfrak{z}_i
\rangle = 0$ holds if and only if
$a(\mathrm{d}v_\theta[\xi], \widetilde{\mathfrak{z}}_i) =
a(v_\theta, \widetilde{\mathfrak{z}}_i) - \langle f, \widetilde{\mathfrak{z}}_i \rangle$. -/
theorem hybridLinearizedPetrovGalerkin_iff (ha : IsCoercive a)
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) (z : Fin N → V) (ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    (fderiv ℝ (hybridCompoundModel ha V_n f v) θ ξ - hybridResidual ha V_n f v θ) (z i) = 0 ↔
      a (fderiv ℝ v θ ξ) (projectedTestFamily ha V_n z i) =
        a (v θ) (projectedTestFamily ha V_n z i) - f (projectedTestFamily ha V_n z i) := by
  rw [sub_hybridResidual_apply_eq_projectedTestFamily ha V_n f hv z ξ i, sub_apply,
    fderiv_hybridCompoundModel_apply_apply ha V_n f hv ξ (projectedTestFamily ha V_n z i),
    apply_energyComplementProjector_fderiv_projectedTestFamily ha hsymm V_n v z θ ξ i,
    hybridResidual_apply_projectedTestFamily_eq ha hsymm V_n f v z θ i, sub_eq_zero]

/-- The finite-dimensional hybrid feature residual vector $b_\theta^n \in \mathbb{R}^N$ with
entries $b_{\theta, i}^n = a(v_\theta, \widetilde{\mathfrak{z}}_i) -
\langle f, \widetilde{\mathfrak{z}}_i \rangle$. -/
def hybridFeatureResidual (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦
    a (v θ) (projectedTestFamily ha V_n z i) - f (projectedTestFamily ha V_n z i)

theorem hybridFeatureResidual_def (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ : EuclideanSpace ℝ (Fin p)) :
    hybridFeatureResidual ha V_n f v z θ = WithLp.toLp 2 fun i ↦
      a (v θ) (projectedTestFamily ha V_n z i) - f (projectedTestFamily ha V_n z i) := by rfl

@[simp, grind =]
theorem hybridFeatureResidual_apply (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    hybridFeatureResidual ha V_n f v z θ i =
      a (v θ) (projectedTestFamily ha V_n z i) - f (projectedTestFamily ha V_n z i) := by rfl

/-- The $N \times p$ hybrid feature Jacobian matrix $J_\theta^n$ with entries
$J_{\theta, ij}^n = a(\partial_j v_\theta, \widetilde{\mathfrak{z}}_i)$. -/
def hybridFeatureJacobianMatrix (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V) (θ : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin N) (Fin p) ℝ :=
  Matrix.of fun i j ↦ a (paramDeriv v θ j) (projectedTestFamily ha V_n z i)

theorem hybridFeatureJacobianMatrix_def (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ : EuclideanSpace ℝ (Fin p)) :
    hybridFeatureJacobianMatrix ha V_n v z θ =
      Matrix.of fun i j ↦ a (paramDeriv v θ j) (projectedTestFamily ha V_n z i) := by rfl

@[simp, grind =]
theorem hybridFeatureJacobianMatrix_apply (ha : IsCoercive a) (V_n : Submodule ℝ V)
    [CompleteSpace V_n] (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin N) (j : Fin p) :
    hybridFeatureJacobianMatrix ha V_n v z θ i j =
      a (paramDeriv v θ j) (projectedTestFamily ha V_n z i) := by rfl

/-- The continuous linear hybrid feature Jacobian operator
$J_\theta^n : \mathbb{R}^p \to_L \mathbb{R}^N$ induced by `hybridFeatureJacobianMatrix`. -/
def hybridFeatureJacobian (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (hybridFeatureJacobianMatrix ha V_n v z θ))

theorem hybridFeatureJacobian_def (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V) (θ : EuclideanSpace ℝ (Fin p)) :
    hybridFeatureJacobian ha V_n v z θ = LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (hybridFeatureJacobianMatrix ha V_n v z θ)) := by rfl

@[simp, grind =]
theorem hybridFeatureJacobian_apply (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    hybridFeatureJacobian ha V_n v z θ ξ i =
      a (fderiv ℝ v θ ξ) (projectedTestFamily ha V_n z i) := by
  rw [hybridFeatureJacobian_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  change Matrix.mulVec (hybridFeatureJacobianMatrix ha V_n v z θ) ξ.ofLp i = _
  simp only [Matrix.mulVec, dotProduct, hybridFeatureJacobianMatrix_apply]
  rw [fderiv_apply_eq_sum_paramDeriv v θ ξ, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul, mul_comm]

/-- For symmetric $a$, `hybridFeatureResidual` coincides with `discreteFunctionalResidual` of
`hybridCompoundModel` under weak test evaluation `dualTestMeasurements`. -/
theorem hybridFeatureResidual_eq_discreteFunctionalResidual (ha : IsCoercive a)
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ : EuclideanSpace ℝ (Fin p)) :
    hybridFeatureResidual ha V_n f v z θ =
      discreteFunctionalResidual (hybridCompoundModel ha V_n f v) f θ
        (dualTestMeasurements (hybridCompoundModel ha V_n f v) f θ z) := by
  ext i
  rw [hybridFeatureResidual_apply, discreteFunctionalResidual_apply, dualTestMeasurements_apply,
    Subtype.coe_mk, ← hybridResidual_def, hybridResidual_apply_projectedTestFamily ha V_n f v z θ i,
    hybridResidual_apply_projectedTestFamily_eq ha hsymm V_n f v z θ i]

/-- For symmetric $a$ and $v$ differentiable at $\theta$, `hybridFeatureJacobianMatrix` coincides
with `discreteFunctionalJacobianMatrix` of `hybridCompoundModel` under `dualTestMeasurements`. -/
theorem hybridFeatureJacobianMatrix_eq_discreteFunctionalJacobianMatrix (ha : IsCoercive a)
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) (z : Fin N → V) :
    hybridFeatureJacobianMatrix ha V_n v z θ =
      discreteFunctionalJacobianMatrix (hybridCompoundModel ha V_n f v) f θ
        (dualTestMeasurements (hybridCompoundModel ha V_n f v) f θ z) := by
  ext i j
  rw [hybridFeatureJacobianMatrix_apply, discreteFunctionalJacobianMatrix_apply,
    dualTestMeasurements_apply, Subtype.coe_mk,
    paramDeriv_def (v := hybridCompoundModel ha V_n f v),
    fderiv_hybridCompoundModel_apply_projectedTestFamily ha V_n f hv z _ i,
    fderiv_hybridCompoundModel_apply_apply ha V_n f hv _ (projectedTestFamily ha V_n z i),
    apply_energyComplementProjector_fderiv_projectedTestFamily ha hsymm V_n v z θ _ i,
    ← paramDeriv_def]

/-- For symmetric $a$ and $v$ differentiable at $\theta$, `hybridFeatureJacobian` coincides with
`discreteFunctionalJacobian` of `hybridCompoundModel` under `dualTestMeasurements`. -/
theorem hybridFeatureJacobian_eq_discreteFunctionalJacobian (ha : IsCoercive a)
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) (z : Fin N → V) :
    hybridFeatureJacobian ha V_n v z θ =
      discreteFunctionalJacobian (hybridCompoundModel ha V_n f v) f θ
        (dualTestMeasurements (hybridCompoundModel ha V_n f v) f θ z) := by
  rw [hybridFeatureJacobian_def, discreteFunctionalJacobian_def,
    hybridFeatureJacobianMatrix_eq_discreteFunctionalJacobianMatrix ha hsymm V_n f hv z]

/-- Discrete hybrid Gauss--Newton linear system characterization: for symmetric $a$ and $v$
differentiable at $\theta$, $\xi \in \mathbb{R}^p$ solves $J_\theta^n \xi = b_\theta^n$ if and only
if it satisfies all $N$ hybrid linearized Petrov--Galerkin equations. -/
theorem hybridFeatureJacobian_eq_hybridFeatureResidual_iff (ha : IsCoercive a)
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) (z : Fin N → V) (ξ : EuclideanSpace ℝ (Fin p)) :
    hybridFeatureJacobian ha V_n v z θ ξ = hybridFeatureResidual ha V_n f v z θ ↔
      ∀ i : Fin N,
        (fderiv ℝ (hybridCompoundModel ha V_n f v) θ ξ -
          hybridResidual ha V_n f v θ) (z i) = 0 := by
  rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hybridFeatureJacobian_apply, hybridFeatureResidual_apply,
    hybridLinearizedPetrovGalerkin_iff ha hsymm V_n f hv z ξ i]

end ProjectedPetrovGalerkin

section StiffnessRealization

/-- Every submodule spanned by a finite family $\varphi : \iota \to V$ is finite-dimensional over
$\mathbb{R}$. -/
local instance instFiniteDimensionalSpanRange {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [Finite ι] (φ : ι → V) : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)

/-- Every submodule spanned by a finite family in a real inner product space is complete. -/
local instance instCompleteSpaceSpanRange {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Finite ι] (φ : ι → V) :
    CompleteSpace (Submodule.span ℝ (Set.range φ)) := by
  infer_instance

variable {p m N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- Single stiffness-matrix characterization of $\mathfrak{P}_n^a w$ on
$V_n = \mathrm{span}\{\varphi_1, \dots, \varphi_m\}$: `linearParamModel φ c` equals
`energyProjector` if and only if $\sum_j a(\varphi_j, \varphi_k)\, c_j = a(w, \varphi_k)$ for all
$k$. -/
theorem linearParamModel_eq_energyProjector_iff (ha : IsCoercive a) (φ : Fin m → V) (w : V)
    (c : EuclideanSpace ℝ (Fin m)) :
    linearParamModel φ c = energyProjector ha (Submodule.span ℝ (Set.range φ)) w ↔
      ∀ k : Fin m, ∑ j : Fin m, a (φ j) (φ k) * c j = a w (φ k) := by
  rw [energyProjector_apply, ha.galerkinProjector_def (Submodule.span ℝ (Set.range φ)) w,
    ← isGalerkinSolution_iff_eq_galerkinSolution ha (a w) (Submodule.span ℝ (Set.range φ)),
    isGalerkinSolution_linearParamModel_iff a (a w) φ c]

/-- Single stiffness-matrix characterization of the compensator $z_{n, \theta}$ on
$V_n = \mathrm{span}\{\varphi_1, \dots, \varphi_m\}$: `linearParamModel φ c` equals
`hybridCompensator` if and only if $\sum_j a(\varphi_j, \varphi_k)\, c_j =
f(\varphi_k) - a(v_\theta, \varphi_k)$ for all $k$. -/
theorem linearParamModel_eq_hybridCompensator_iff (ha : IsCoercive a) (f : StrongDual ℝ V)
    (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) (φ : Fin m → V)
    (c : EuclideanSpace ℝ (Fin m)) :
    linearParamModel φ c = hybridCompensator ha (Submodule.span ℝ (Set.range φ)) f v θ ↔
      ∀ k : Fin m, ∑ j : Fin m, a (φ j) (φ k) * c j = f (φ k) - a (v θ) (φ k) := by
  have hcomp : hybridCompensator ha (Submodule.span ℝ (Set.range φ)) f v θ =
      (ha.galerkinSolution (Submodule.span ℝ (Set.range φ)) (f - a (v θ)) : V) := by
    rw [hybridCompensator_def, galerkinReference_def, energyProjector_apply,
      ha.galerkinProjector_def, map_sub, Submodule.coe_sub]
  rw [hcomp, ← isGalerkinSolution_iff_eq_galerkinSolution ha (f - a (v θ))
      (Submodule.span ℝ (Set.range φ)),
    isGalerkinSolution_linearParamModel_iff a (f - a (v θ)) φ c]
  rfl

/-- Projecting $\mathfrak{z}_i$ onto $V_n^{\perp, a}$ uses the same stiffness matrix:
$\widetilde{\mathfrak{z}}_i = \mathfrak{z}_i - \sum_j c_j \varphi_j$ if and only if
$\sum_j a(\varphi_j, \varphi_k)\, c_j = a(\mathfrak{z}_i, \varphi_k)$ for all $k$. -/
theorem projectedTestFamily_eq_sub_linearParamModel_iff (ha : IsCoercive a) (φ : Fin m → V)
    (z : Fin N → V) (i : Fin N) (c : EuclideanSpace ℝ (Fin m)) :
    projectedTestFamily ha (Submodule.span ℝ (Set.range φ)) z i = z i - linearParamModel φ c ↔
      ∀ k : Fin m, ∑ j : Fin m, a (φ j) (φ k) * c j = a (z i) (φ k) := by
  rw [projectedTestFamily_def, energyComplementProjector_apply, sub_right_inj, eq_comm,
    linearParamModel_eq_energyProjector_iff ha φ (z i) c]

end StiffnessRealization

/-! ### 4. Concrete $H_0^1(\Omega)$ Elliptic Instantiation and Open-Ball Non-Vacuity -/

section EllipticSobolevHybrid

attribute [local instance] TauCeti.W1p0.instInnerProductSpace TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

variable {d p N : ℕ} {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {A : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}

/-- Principal divergence-form energy bilinear form `TauCeti.PDE.energyFormH1L0` on
$H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`). -/
def hybridEnergyFormH1L0
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega)) :
    TauCeti.W1p0 MeasureTheory.volume Omega 2 →L[ℝ]
      TauCeti.W1p0 MeasureTheory.volume Omega 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0 (a := A) (b := 0) (c := 0) hcoeff

/-- Definitional unfolding of `hybridEnergyFormH1L0`. -/
theorem hybridEnergyFormH1L0_def
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega)) :
    hybridEnergyFormH1L0 hcoeff =
      TauCeti.PDE.energyFormH1L0 (a := A) (b := 0) (c := 0) hcoeff := by rfl

@[simp, grind =]
theorem hybridEnergyFormH1L0_apply
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega)) (u v : TauCeti.W1p0 MeasureTheory.volume Omega 2) :
    hybridEnergyFormH1L0 hcoeff u v =
      TauCeti.PDE.energyFormH1 A 0 0 (u : TauCeti.W1p MeasureTheory.volume Omega 2)
        (v : TauCeti.W1p MeasureTheory.volume Omega 2) :=
  TauCeti.PDE.energyFormH1L0_apply (a := A) (b := 0) (c := 0) hcoeff u v

/-- Concrete $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`) instantiation of the hybrid
compensator decomposition $v_{\theta, n} = v_\theta + z_{n, \theta}$ for a coercive principal
energy form `hybridEnergyFormH1L0`. -/
theorem hybridModel_eq_add_hybridCompensator_energyFormH1L0
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega))
    (hcoer : IsCoercive (hybridEnergyFormH1L0 hcoeff))
    (V_n : Submodule ℝ (TauCeti.W1p0 MeasureTheory.volume Omega 2)) [CompleteSpace V_n]
    (f : StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume Omega 2))
    (v : EuclideanSpace ℝ (Fin p) → TauCeti.W1p0 MeasureTheory.volume Omega 2)
    (θ : EuclideanSpace ℝ (Fin p)) :
    hybridModel hcoer V_n f v θ = v θ + hybridCompensator hcoer V_n f v θ :=
  hybridModel_eq_add_hybridCompensator hcoer V_n f v θ

/-- Concrete $H_0^1(\Omega)$ instantiation of hybrid residual orthogonality on $V_n$. -/
theorem hybridResidual_apply_of_mem_energyFormH1L0
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega))
    (hcoer : IsCoercive (hybridEnergyFormH1L0 hcoeff))
    (V_n : Submodule ℝ (TauCeti.W1p0 MeasureTheory.volume Omega 2)) [CompleteSpace V_n]
    (f : StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume Omega 2))
    (v : EuclideanSpace ℝ (Fin p) → TauCeti.W1p0 MeasureTheory.volume Omega 2)
    (θ : EuclideanSpace ℝ (Fin p))
    {w_n : TauCeti.W1p0 MeasureTheory.volume Omega 2} (hw : w_n ∈ V_n) :
    hybridResidual hcoer V_n f v θ w_n = 0 :=
  hybridResidual_apply_of_mem hcoer V_n f v θ hw

/-- Concrete $H_0^1(\Omega)$ instantiation of the projected Petrov--Galerkin discrete linear system
equivalence $J_\theta^n \xi = b_\theta^n \iff \forall i,\,
\langle \mathrm{d}(\Gamma_n^{A, \mathrm{hyb}})_\theta[\xi] - r_{\theta, n}^A, \mathfrak{z}_i \rangle
= 0$ for a pointwise symmetric matrix field $A$ with coercive `hybridEnergyFormH1L0`. -/
theorem hybridLinearizedPetrovGalerkin_energyFormH1L0_iff
    (hA_symm : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), (A x).IsSymm)
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega))
    (hcoer : IsCoercive (hybridEnergyFormH1L0 hcoeff))
    (V_n : Submodule ℝ (TauCeti.W1p0 MeasureTheory.volume Omega 2)) [CompleteSpace V_n]
    (f : StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume Omega 2))
    {v : EuclideanSpace ℝ (Fin p) → TauCeti.W1p0 MeasureTheory.volume Omega 2}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ)
    (z : Fin N → TauCeti.W1p0 MeasureTheory.volume Omega 2)
    (ξ : EuclideanSpace ℝ (Fin p)) :
    hybridFeatureJacobian hcoer V_n v z θ ξ = hybridFeatureResidual hcoer V_n f v z θ ↔
      ∀ i : Fin N,
        (fderiv ℝ (hybridCompoundModel hcoer V_n f v) θ ξ -
          hybridResidual hcoer V_n f v θ) (z i) = 0 := by
  have hae_symm : ∀ᵐ x ∂MeasureTheory.volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), (A x).IsSymm :=
    MeasureTheory.ae_restrict_of_forall_mem Omega.isOpen.measurableSet hA_symm
  have hsymm : ∀ u w : TauCeti.W1p0 MeasureTheory.volume Omega 2,
      hybridEnergyFormH1L0 hcoeff u w = hybridEnergyFormH1L0 hcoeff w u :=
    fun u w ↦ energyFormH1L0_zero_zero_comm hcoeff hae_symm u w
  exact hybridFeatureJacobian_eq_hybridFeatureResidual_iff hcoer hsymm V_n f hv z ξ

end EllipticSobolevHybrid

section HybridRecoveryWitness

attribute [local instance] instFiniteDimensionalSpanRange instCompleteSpaceSpanRange

variable {p m N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- Non-degenerate one-step Gauss--Newton recovery predicate for a projected hybrid configuration
`(φ, f, v, z, ξ)` on $V_n = \mathrm{span}(\mathrm{range}\,\varphi)$ at parameter `0`: `v` is
differentiable, the compensator `z_{n, 0}`, projected test vector `z̃_0`, feature residual `b_0^n`,
and update `ξ` are all nonzero, `ξ` solves `J_0^n ξ = b_0^n`, the dual residual vanishes on $V_n$,
and the updated hybrid evaluation `v_{0 - ξ, n}` solves `∀ w : V, a (v_{0 - ξ, n}) w = f w`. -/
def IsNontrivialHybridRecovery (ha : IsCoercive a) (φ : Fin m → V)
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin (N + 1) → V)
    (ξ : EuclideanSpace ℝ (Fin p)) : Prop :=
  let V_n := Submodule.span ℝ (Set.range φ)
  Differentiable ℝ v ∧ hybridCompensator ha V_n f v 0 ≠ 0 ∧
    projectedTestFamily ha V_n z 0 ≠ 0 ∧ hybridFeatureResidual ha V_n f v z 0 ≠ 0 ∧
    ξ ≠ 0 ∧ hybridFeatureJacobian ha V_n v z 0 ξ = hybridFeatureResidual ha V_n f v z 0 ∧
    (∀ w_n ∈ V_n, hybridResidual ha V_n f v 0 w_n = 0) ∧
    ∀ w : V, a (hybridModel ha V_n f v (0 - ξ)) w = f w

/-- Definitional unfolding of `IsNontrivialHybridRecovery`. -/
theorem isNontrivialHybridRecovery_def (ha : IsCoercive a) (φ : Fin m → V)
    (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin (N + 1) → V)
    (ξ : EuclideanSpace ℝ (Fin p)) :
    IsNontrivialHybridRecovery ha φ f v z ξ =
      (let V_n := Submodule.span ℝ (Set.range φ)
       Differentiable ℝ v ∧ hybridCompensator ha V_n f v 0 ≠ 0 ∧
        projectedTestFamily ha V_n z 0 ≠ 0 ∧ hybridFeatureResidual ha V_n f v z 0 ≠ 0 ∧
        ξ ≠ 0 ∧ hybridFeatureJacobian ha V_n v z 0 ξ = hybridFeatureResidual ha V_n f v z 0 ∧
        (∀ w_n ∈ V_n, hybridResidual ha V_n f v 0 w_n = 0) ∧
        ∀ w : V, a (hybridModel ha V_n f v (0 - ξ)) w = f w) := by rfl

@[simp, grind =]
theorem isNontrivialHybridRecovery_iff {ha : IsCoercive a} {φ : Fin m → V}
    {f : StrongDual ℝ V} {v : EuclideanSpace ℝ (Fin p) → V}
    {z : Fin (N + 1) → V} {ξ : EuclideanSpace ℝ (Fin p)} :
    IsNontrivialHybridRecovery ha φ f v z ξ ↔
      Differentiable ℝ v ∧
        hybridCompensator ha (Submodule.span ℝ (Set.range φ)) f v 0 ≠ 0 ∧
        projectedTestFamily ha (Submodule.span ℝ (Set.range φ)) z 0 ≠ 0 ∧
        hybridFeatureResidual ha (Submodule.span ℝ (Set.range φ)) f v z 0 ≠ 0 ∧
        ξ ≠ 0 ∧
        hybridFeatureJacobian ha (Submodule.span ℝ (Set.range φ)) v z 0 ξ =
          hybridFeatureResidual ha (Submodule.span ℝ (Set.range φ)) f v z 0 ∧
        (∀ w_n ∈ Submodule.span ℝ (Set.range φ),
          hybridResidual ha (Submodule.span ℝ (Set.range φ)) f v 0 w_n = 0) ∧
        ∀ w : V, a (hybridModel ha (Submodule.span ℝ (Set.range φ)) f v (0 - ξ)) w = f w := by rfl

/-- On a complete Hilbert space $V$, `IsNontrivialHybridRecovery` implies that the updated hybrid
evaluation `hybridModel` at `0 - ξ` equals `greenLift ha f`. -/
theorem IsNontrivialHybridRecovery.hybridModel_eq_greenLift [CompleteSpace V] {ha : IsCoercive a}
    {φ : Fin m → V} {f : StrongDual ℝ V} {v : EuclideanSpace ℝ (Fin p) → V}
    {z : Fin (N + 1) → V} {ξ : EuclideanSpace ℝ (Fin p)}
    (h : IsNontrivialHybridRecovery ha φ f v z ξ) :
    hybridModel ha (Submodule.span ℝ (Set.range φ)) f v (0 - ξ) = greenLift ha f :=
  (eq_greenLift_iff ha).mpr (isNontrivialHybridRecovery_iff.mp h).2.2.2.2.2.2.2

private def IsIndepPair (w₀ w₁ : V) : Prop :=
  w₀ ≠ 0 ∧ ∀ c : ℝ, c • w₀ ≠ w₁

/-- Abstract Hilbert-space construction of a non-degenerate projected hybrid configuration from any
nonzero trial vector `w₀` and linearly independent vector `w₁`. -/
theorem exists_isNontrivialHybridRecovery_of_indep (ha : IsCoercive a)
    (hsymm : ∀ u₁ u₂ : V, a u₁ u₂ = a u₂ u₁) {w₀ w₁ : V} (hw₀_ne : w₀ ≠ 0)
    (hw₁_indep : ∀ c : ℝ, c • w₀ ≠ w₁) :
    ∃ (φ z : Fin 1 → V) (v : EuclideanSpace ℝ (Fin 1) → V), ∃ f ξ,
      IsNontrivialHybridRecovery ha φ f v z ξ := by
  let φ : Fin 1 → V := fun _ ↦ w₀
  set V_n := Submodule.span ℝ (Set.range φ)
  have hw₁_not_mem : w₁ ∉ V_n := fun hmem ↦ by
    have hsmul : ∀ u ∈ V_n, ∃ c : ℝ, c • w₀ = u := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem _ hx => obtain ⟨_, rfl⟩ := hx; exact ⟨1, one_smul ℝ w₀⟩
      | zero => exact ⟨0, zero_smul ℝ w₀⟩
      | add _ _ _ _ ih₁ ih₂ =>
        obtain ⟨c₁, rfl⟩ := ih₁; obtain ⟨c₂, rfl⟩ := ih₂
        exact ⟨c₁ + c₂, add_smul c₁ c₂ w₀⟩
      | smul r _ _ ih =>
        obtain ⟨c, rfl⟩ := ih
        exact ⟨r * c, mul_smul r c w₀⟩
    obtain ⟨c, hc⟩ := hsmul w₁ hmem
    exact hw₁_indep c hc
  set q₁ := energyComplementProjector ha V_n w₁
  have hq₁_ne : q₁ ≠ 0 := fun hq0 ↦ hw₁_not_mem (by
    have hsum := energyProjector_add_energyComplementProjector_apply ha V_n w₁
    change energyProjector ha V_n w₁ + q₁ = w₁ at hsum
    rw [hq0, add_zero] at hsum; rw [← hsum]; exact energyProjector_mem ha V_n w₁)
  let f : StrongDual ℝ V := weakBilinOperator a (w₀ + q₁)
  let v : EuclideanSpace ℝ (Fin 1) → V := linearParamModel (fun _ : Fin 1 ↦ w₁)
  let z : Fin 1 → V := fun _ ↦ w₁
  let ξ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  have hw₀_mem : w₀ ∈ V_n := Submodule.subset_span ⟨0, rfl⟩
  have href : galerkinReference ha V_n f = w₀ := by
    dsimp only [f]
    rw [galerkinReference_def, weakBilinOperator_def, ← ha.galerkinProjector_def,
      ← energyProjector_apply, map_add, energyProjector_of_mem ha V_n hw₀_mem,
      energyProjector_energyComplementProjector_apply, add_zero]
  have hv0 : v 0 = 0 := by dsimp only [v]; simp [linearParamModel_def]
  have hcomp0 : hybridCompensator ha V_n f v 0 = w₀ := by
    rw [hybridCompensator_def, href, hv0, map_zero, sub_zero]
  have hproj0 : projectedTestFamily ha V_n z 0 = q₁ := rfl
  have ha_q₁_pos : 0 < a q₁ q₁ := isCoercive_apply_self_pos ha hq₁_ne
  have hf_q₁ : f q₁ = a q₁ q₁ := by
    rw [weakBilinOperator_apply, map_add, add_apply,
      apply_eq_zero_of_mem_of_mem_energyOrthogonalSubmodule hsymm hw₀_mem
        (energyComplementProjector_mem_energyOrthogonalSubmodule ha V_n w₁), zero_add]
  have hres0 : hybridFeatureResidual ha V_n f v z 0 0 = -a q₁ q₁ := by
    rw [hybridFeatureResidual_apply, hv0, map_zero, zero_apply, hproj0, hf_q₁, zero_sub]
  have hres_ne : hybridFeatureResidual ha V_n f v z 0 ≠ 0 := fun h0 ↦ by
    have h00 : hybridFeatureResidual ha V_n f v z 0 0 = 0 := by rw [h0]; simp
    linarith
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have h00 : ξ 0 = 0 := by rw [h0]; simp
    simp [ξ] at h00
  have hsys : hybridFeatureJacobian ha V_n v z 0 ξ = hybridFeatureResidual ha V_n f v z 0 := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [hybridFeatureJacobian_apply, hres0, hproj0]
    have hfd : fderiv ℝ v 0 ξ = -w₁ := by
      dsimp only [v]
      rw [fderiv_linearParamModel, linearParamModelCLM_apply, linearParamModel_def,
        Fin.sum_univ_one]
      simp [ξ]
    rw [hfd, map_neg, neg_apply,
      ← apply_energyComplementProjector_left_of_mem_energyOrthogonalSubmodule ha hsymm V_n w₁
        (energyComplementProjector_mem_energyOrthogonalSubmodule ha V_n w₁)]
  have hrec : ∀ w : V, a (hybridModel ha V_n f v (0 - ξ)) w = f w := fun w ↦ by
    rw [hybridModel_apply, href]
    have hv_upd : v (0 - ξ) = w₁ := by
      dsimp only [v]
      rw [linearParamModel_def, Fin.sum_univ_one]
      simp [ξ]
    rw [hv_upd, ← weakBilinOperator_apply]
  exact ⟨φ, z, v, f, ξ, differentiable_linearParamModel _, hcomp0 ▸ hw₀_ne,
    hproj0 ▸ hq₁_ne, hres_ne, hξ_ne, hsys,
    fun w_n hw ↦ hybridResidual_apply_of_mem ha V_n f v 0 hw, hrec⟩

private lemma exists_isNontrivialHybridRecovery_of_exists_indep (ha : IsCoercive a)
    (hsymm : ∀ u₁ u₂ : V, a u₁ u₂ = a u₂ u₁) (hex : ∃ w₀ w₁ : V, IsIndepPair w₀ w₁) :
    ∃ (φ z : Fin 1 → V) (v : EuclideanSpace ℝ (Fin 1) → V), ∃ f ξ,
      IsNontrivialHybridRecovery ha φ f v z ξ := by
  obtain ⟨w₀, w₁, hw₀, hw₁⟩ := hex
  exact exists_isNontrivialHybridRecovery_of_indep ha hsymm hw₀ hw₁

end HybridRecoveryWitness

section EllipticBallInhabitation

attribute [local instance] TauCeti.W1p0.instInnerProductSpace TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

open scoped Distributions ContDiff in
private def bumpTestFunctionOnBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E] {Omega : TopologicalSpace.Opens E} {c : E}
    (ρ : ContDiffBump c) (hsub : Metric.closedBall c ρ.rOut ⊆ (Omega : Set E)) : 𝓓(Omega, ℝ) :=
  ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, by rwa [ρ.tsupport_eq]⟩

open scoped Distributions ContDiff in
private lemma bumpTestFunctionOnBall_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E] {Omega : TopologicalSpace.Opens E} {c : E}
    (ρ : ContDiffBump c) (hsub : Metric.closedBall c ρ.rOut ⊆ (Omega : Set E)) (x : E) :
    bumpTestFunctionOnBall ρ hsub x = ρ x := rfl

private lemma exists_mem_ball_of_ae_restrict {d : ℕ}
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {c : EuclideanSpace ℝ (Fin (d + 1))} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball c r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {P : EuclideanSpace ℝ (Fin (d + 1)) → Prop}
    (hP : ∀ᵐ x ∂MeasureTheory.volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), P x) :
    ∃ x ∈ Metric.ball c r, P x := by
  have hne : (MeasureTheory.ae (MeasureTheory.volume.restrict (Metric.ball c r))).NeBot :=
    MeasureTheory.ae_restrict_neBot.mpr
      (Metric.isOpen_ball.measure_pos MeasureTheory.volume (Metric.nonempty_ball.mpr hr)).ne'
  have hmono : MeasureTheory.ae (MeasureTheory.volume.restrict (Metric.ball c r)) ≤
      MeasureTheory.ae
        (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hsub le_rfl)
  exact ((MeasureTheory.ae_restrict_mem Metric.isOpen_ball.measurableSet).and
    (hP.filter_mono hmono)).exists

open scoped Distributions in
private lemma exists_two_indep_w1p0_of_ball_subset {d : ℕ}
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {z₀ : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ} (hR : 0 < R)
    (hball_in : Metric.ball z₀ R ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∃ w₀ w₁ : TauCeti.W1p0 MeasureTheory.volume Omega 2, IsIndepPair w₀ w₁ := by
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  let c₁ : EuclideanSpace ℝ (Fin (d + 1)) := z₀ + (R / 2) • e₀
  have hdist_c₁ : dist c₁ z₀ = R / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp [e₀]
  let ρ₀ : ContDiffBump z₀ := ⟨R / 8, R / 4, by positivity, by linarith⟩
  let ρ₁ : ContDiffBump c₁ := ⟨R / 8, R / 4, by positivity, by linarith⟩
  have hsub₀ : Metric.closedBall z₀ ρ₀.rOut ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (Metric.closedBall_subset_ball (by change R / 4 < R; linarith)).trans hball_in
  have hsub₁ : Metric.closedBall c₁ ρ₁.rOut ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun x hx ↦ hball_in (Metric.mem_ball.mpr (by
      have hx' : dist x c₁ ≤ R / 4 := Metric.mem_closedBall.mp hx
      linarith [dist_triangle x c₁ z₀, hdist_c₁]))
  have hball_in₀ : Metric.ball z₀ (R / 8) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (Metric.ball_subset_ball (by linarith : R / 8 ≤ R / 4)).trans
      (Metric.ball_subset_closedBall.trans hsub₀)
  have hball_in₁ : Metric.ball c₁ (R / 8) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (Metric.ball_subset_ball (by linarith : R / 8 ≤ R / 4)).trans
      (Metric.ball_subset_closedBall.trans hsub₁)
  let ψ₀ := bumpTestFunctionOnBall ρ₀ hsub₀
  let ψ₁ := bumpTestFunctionOnBall ρ₁ hsub₁
  let w₀ : TauCeti.W1p0 MeasureTheory.volume Omega 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume Omega 2 ψ₀,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ₀⟩
  let w₁ : TauCeti.W1p0 MeasureTheory.volume Omega 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume Omega 2 ψ₁,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ₁⟩
  refine ⟨w₀, w₁, fun hw0 ↦ ?_, fun c hc ↦ ?_⟩
  · have hval0 : TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume Omega 2 ψ₀) =
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume Omega 2 0) := by
      rw [map_zero]; exact congrArg TauCeti.W1p.value (congrArg Subtype.val hw0)
    have hae0 : ∀ᵐ x ∂MeasureTheory.volume.restrict
        (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ψ₀ x = ((0 : 𝓓(Omega, ℝ)) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x := by
      refine (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := MeasureTheory.volume)
        (Omega := Omega) (p := 2) ψ₀).symm.trans ?_
      rw [hval0]; exact TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := MeasureTheory.volume)
        (Omega := Omega) (p := 2) 0
    obtain ⟨x, hx_ball, hx_eq⟩ :=
      exists_mem_ball_of_ae_restrict (r := R / 8) (by positivity) hball_in₀ hae0
    have hψ₀_one : ψ₀ x = 1 := by
      rw [bumpTestFunctionOnBall_apply]
      exact ρ₀.one_of_mem_closedBall (Metric.ball_subset_closedBall hx_ball)
    have hzero_x : ((0 : 𝓓(Omega, ℝ)) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x = 0 := by simp
    linarith [hψ₀_one.symm.trans (hx_eq.trans hzero_x)]
  · have hval_c : TauCeti.W1p.value
        (TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume Omega 2 (c • ψ₀)) =
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume Omega 2 ψ₁) := by
      rw [map_smul]; exact congrArg TauCeti.W1p.value (congrArg Subtype.val hc)
    have haec : ∀ᵐ x ∂MeasureTheory.volume.restrict
        (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ((c • ψ₀ : 𝓓(Omega, ℝ)) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x = ψ₁ x := by
      refine (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := MeasureTheory.volume)
        (Omega := Omega) (p := 2) (c • ψ₀)).symm.trans ?_
      rw [hval_c]; exact TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := MeasureTheory.volume)
        (Omega := Omega) (p := 2) ψ₁
    obtain ⟨x, hx_ball, hx_eq⟩ :=
      exists_mem_ball_of_ae_restrict (r := R / 8) (by positivity) hball_in₁ haec
    have hψ₁_one : ψ₁ x = 1 := by
      rw [bumpTestFunctionOnBall_apply]
      exact ρ₁.one_of_mem_closedBall (Metric.ball_subset_closedBall hx_ball)
    have hψ₀_zero : ψ₀ x = 0 := by
      rw [bumpTestFunctionOnBall_apply]; refine ρ₀.zero_of_le_dist ?_
      change R / 4 ≤ dist x z₀
      have hxc₁ : dist c₁ x < R / 8 := by rw [dist_comm]; exact Metric.mem_ball.mp hx_ball
      linarith [dist_triangle c₁ x z₀]
    have hsmul_x : ((c • ψ₀ : 𝓓(Omega, ℝ)) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x =
        c * ψ₀ x := by simp
    linarith [hψ₁_one.symm.trans (hx_eq.symm.trans (hsmul_x.trans (by rw [hψ₀_zero, mul_zero])))]

/-- For any pointwise symmetric, uniformly elliptic diffusion matrix field $A$ on an open set
$\Omega \subseteq \mathbb{R}^{d+1}$ containing a nonempty ball $B(z_0, r)$ and contained in a ball
$B(z_1, R)$, there exists a positive-dimensional non-degenerate projected hybrid configuration on
$H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`) satisfying `IsNontrivialHybridRecovery`. -/
theorem exists_isNontrivialHybridRecovery_energyFormH1L0 {d : ℕ}
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {A : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {α β : ℝ}
    (hA : TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) A α β)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A (MeasureTheory.volume.restrict Omega))
    (hA_symm : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), (A x).IsSymm)
    {z₀ z₁ : EuclideanSpace ℝ (Fin (d + 1))} {r R : ℝ} (hr : 0 < r)
    (hball_in : Metric.ball z₀ r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hball_out : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ Metric.ball z₁ R)
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega)) :
    ∃ (φ z : Fin 1 → TauCeti.W1p0 MeasureTheory.volume Omega 2)
      (v : EuclideanSpace ℝ (Fin 1) → TauCeti.W1p0 MeasureTheory.volume Omega 2), ∃ f ξ,
      IsNontrivialHybridRecovery
        (isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball hA hA_meas hball_out hcoeff)
        φ f v z ξ := by
  exact exists_isNontrivialHybridRecovery_of_exists_indep
    (isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball hA hA_meas hball_out hcoeff)
    (energyFormH1L0_zero_zero_comm hcoeff
      (MeasureTheory.ae_restrict_of_forall_mem Omega.isOpen.measurableSet hA_symm))
    (exists_two_indep_w1p0_of_ball_subset hr hball_in)

/-- Essential boundedness of the Laplacian energy integrand on any open set $\Omega \subseteq
\mathbb{R}^{d+1}$. -/
theorem memLp_energyIntegrand_laplacian {d : ℕ}
    (Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
    MeasureTheory.MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦
          (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) x) 0 0)
      ⊤ (MeasureTheory.volume.restrict Omega) :=
  memLp_energyIntegrand_of_uniformlyEllipticOn
    (TauCeti.PDE.uniformlyEllipticOn_const_one_one _) MeasureTheory.aestronglyMeasurable_const

/-- Coercivity of the Laplacian `energyFormH1L0` on any open Euclidean ball $B(z_0, R) \subseteq
\mathbb{R}^{d+1}$. -/
theorem isCoercive_energyFormH1L0_laplacian_ball (d : ℕ)
    (z₀ : EuclideanSpace ℝ (Fin (d + 1))) (R : ℝ) :
    IsCoercive (TauCeti.PDE.energyFormH1L0
      (a := fun _ ↦ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (b := 0) (c := 0)
      (memLp_energyIntegrand_laplacian ⟨Metric.ball z₀ R, Metric.isOpen_ball⟩)) :=
  isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball
    (TauCeti.PDE.uniformlyEllipticOn_const_one_one _) MeasureTheory.aestronglyMeasurable_const
    Set.Subset.rfl (memLp_energyIntegrand_laplacian ⟨Metric.ball z₀ R, Metric.isOpen_ball⟩)

/-- Non-vacuity and genuine positive-dimensional inhabitation on every open Euclidean ball
$\Omega = B(z_0, R) \subset \mathbb{R}^{d+1}$ ($R > 0$): for the symmetric uniformly elliptic
Laplacian energy form on $H_0^1(B(z_0, R))$, there exist a nontrivial finite element basis
$\varphi : \mathrm{Fin}\,1 \to H_0^1(B(z_0, R))$, a smooth neural model, a forcing functional, a
test function, and a nonzero update $\xi \in \mathbb{R}^1$ satisfying
`IsNontrivialHybridRecovery`. -/
theorem exists_nontrivial_hybridMethod_on_ball (d : ℕ)
    (z₀ : EuclideanSpace ℝ (Fin (d + 1))) {R : ℝ} (hR : 0 < R) :
    ∃ (φ z : Fin 1 → TauCeti.W1p0 MeasureTheory.volume ⟨Metric.ball z₀ R, Metric.isOpen_ball⟩ 2)
      (v : EuclideanSpace ℝ (Fin 1) →
        TauCeti.W1p0 MeasureTheory.volume ⟨Metric.ball z₀ R, Metric.isOpen_ball⟩ 2), ∃ f ξ,
      IsNontrivialHybridRecovery (isCoercive_energyFormH1L0_laplacian_ball d z₀ R) φ f v z ξ :=
  exists_isNontrivialHybridRecovery_energyFormH1L0
    (Omega := ⟨Metric.ball z₀ R, Metric.isOpen_ball⟩)
    (TauCeti.PDE.uniformlyEllipticOn_const_one_one _) MeasureTheory.aestronglyMeasurable_const
    (fun _ _ ↦ Matrix.isSymm_one) hR Set.Subset.rfl Set.Subset.rfl
    (memLp_energyIntegrand_laplacian ⟨Metric.ball z₀ R, Metric.isOpen_ball⟩)

end EllipticBallInhabitation

/-! ### 5. Smooth Exact-Recovery Compensator Vanishing Bridge (§5.2.4) -/

section CompensatorVanishingBridge

variable {p m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- Bridge from `hybridModel_eq_add_hybridCompensator` to `compensator_eq_zero_of_exact_recovery`:
if an additive function-evaluation map `eval : V → (ℝ → ℝ)` sends every element of $V_n$ to a
continuous piecewise-affine function on a partition `nodes` of $[0, 1]$ vanishing at $0$ and $1$,
while both `eval u` and `eval (v θ)` are $C^1([0, 1])$, then exact recovery
`eval (hybridModel ha V_n f v θ) = eval u` on $[0, 1]$ forces
`eval (hybridCompensator ha V_n f v θ) = 0` and `eval (v θ) = eval u` on $[0, 1]$. -/
theorem eval_hybridCompensator_eq_zero_of_exact_recovery (ha : IsCoercive a)
    (V_n : Submodule ℝ V) [CompleteSpace V_n] (f : StrongDual ℝ V)
    (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p))
    {u : V} {nodes : Fin (m + 1) → ℝ} {eval : V → ℝ → ℝ}
    (heval_add : ∀ w₁ w₂ : V, eval (w₁ + w₂) = eval w₁ + eval w₂)
    (hVn_pw : ∀ w_n ∈ V_n, IsPiecewiseAffineOnUnitPartition nodes (eval w_n))
    (hVn_zero : ∀ w_n ∈ V_n, eval w_n 0 = 0)
    (hVn_one : ∀ w_n ∈ V_n, eval w_n 1 = 0)
    (hu : ContDiffOn ℝ 1 (eval u) (Set.Icc 0 1))
    (hv : ContDiffOn ℝ 1 (eval (v θ)) (Set.Icc 0 1))
    (hrec : ∀ x ∈ Set.Icc (0 : ℝ) 1, eval (hybridModel ha V_n f v θ) x = eval u x) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, eval (hybridCompensator ha V_n f v θ) x = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, eval (v θ) x = eval u x) := by
  have hz_mem : hybridCompensator ha V_n f v θ ∈ V_n := hybridCompensator_mem ha V_n f v θ
  refine compensator_eq_zero_of_exact_recovery hu hv (hVn_pw _ hz_mem) (hVn_zero _ hz_mem)
    (hVn_one _ hz_mem) fun x hx ↦ ?_
  have hsum : eval (hybridModel ha V_n f v θ) x =
      eval (v θ) x + eval (hybridCompensator ha V_n f v θ) x := by
    rw [hybridModel_eq_add_hybridCompensator ha V_n f v θ, heval_add, Pi.add_apply]
  exact hsum.symm.trans (hrec x hx)

/-- Specialization of `eval_hybridCompensator_eq_zero_of_exact_recovery` to exact recovery of the
Lax--Milgram weak solution `greenLift ha f` on a complete Hilbert space $V$. -/
theorem eval_hybridCompensator_eq_zero_of_exact_greenLift_recovery [CompleteSpace V]
    (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n] (f : StrongDual ℝ V)
    (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p))
    {nodes : Fin (m + 1) → ℝ} {eval : V → ℝ → ℝ}
    (heval_add : ∀ w₁ w₂ : V, eval (w₁ + w₂) = eval w₁ + eval w₂)
    (hVn_pw : ∀ w_n ∈ V_n, IsPiecewiseAffineOnUnitPartition nodes (eval w_n))
    (hVn_zero : ∀ w_n ∈ V_n, eval w_n 0 = 0)
    (hVn_one : ∀ w_n ∈ V_n, eval w_n 1 = 0)
    (hu : ContDiffOn ℝ 1 (eval (greenLift ha f)) (Set.Icc 0 1))
    (hv : ContDiffOn ℝ 1 (eval (v θ)) (Set.Icc 0 1))
    (hrec : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      eval (hybridModel ha V_n f v θ) x = eval (greenLift ha f) x) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, eval (hybridCompensator ha V_n f v θ) x = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, eval (v θ) x = eval (greenLift ha f) x) :=
  eval_hybridCompensator_eq_zero_of_exact_recovery ha V_n f v θ heval_add hVn_pw hVn_zero hVn_one
    hu hv hrec

end CompensatorVanishingBridge

end Papers.arxiv_2609_20641
