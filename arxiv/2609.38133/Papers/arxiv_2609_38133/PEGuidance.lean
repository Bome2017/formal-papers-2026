module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Lin, Magnus Egerstedt, Fabio
   Pasqualetti, "Multi-Agent Flow Matching with Decoupled Generative Guidance", arXiv:2609.38133
   (v1), https://arxiv.org/abs/2609.38133v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ExtendedClassK
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_38133.Defs

import PaperLib.Analysis.Calculus.MonotoneDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Private-Entangled (PE) Finite-Horizon Guidance and Feasibility

Formalization of Section 3.2 and Appendices A.3–A.4 of *Multi-Agent Flow Matching with Decoupled
Generative Guidance* (`arXiv:2609.38133v1`) under standard Lean axioms:

1. **Subadditive power gain and affine constraint reduction (`eqn:PE_finite_time_alpha`)**:
   $\alpha^{\mathrm{PE}}(s) = c^{\mathrm{PE}} s^{\rho^{\mathrm{PE}}}$ is a subadditive
   class-$\mathcal{K}_\infty$ function for $c^{\mathrm{PE}} > 0$, $\rho^{\mathrm{PE}} \in (0, 1)$,
   and the agent-local PE guidance inequality reduces to
   $\langle \ell_i^{\mathrm{PE}}, u_i \rangle + b_i^{\mathrm{PE}} \le 0$.
2. **Theorem 3.3 (`thm:private_finite_time`)**: finite-horizon upper bound and exact terminal
   vanishing $V^{\mathrm{PE}}(\mathbf{z}(1) \mid \chi) = 0$ for PE-guided control-affine
   trajectories on $[0, 1]$, proved rigorously using zero-persistence and Saks's monotone
   derivative integral inequality.
3. **Corollary 3.4 (`cor:PE_local_feasibility`)**: closed convex half-space feasibility, exact
   closed-form minimizer $u_i^*$ for the positive-definite quadratic program
   `\label{eqn:PE_local_qp_general}`, and existence and uniqueness of the QP-optimal guidance
   input.
4. **Concrete non-degenerate two-agent witnesses**: explicit `N = 2, d = 2` quadratic private +
   pairwise violation instances demonstrating joint satisfiability, QP optimality, and exact
   finite-horizon vanishing.

## Main declarations

- `Papers.arxiv_2609_38133.peAlpha`, `Papers.arxiv_2609_38133.isSubadditiveClassKInf_peAlpha`,
  `Papers.arxiv_2609_38133.peEll`, `Papers.arxiv_2609_38133.peB`,
  `Papers.arxiv_2609_38133.satisfiesPELocal_peAlpha_iff`
- `Papers.arxiv_2609_38133.peFiniteHorizonConvergence`,
  `Papers.arxiv_2609_38133.pePrivateSatisfaction_at_terminal`
- `Papers.arxiv_2609_38133.peQPConstraintSet`, `Papers.arxiv_2609_38133.peQPMinimizer`,
  `Papers.arxiv_2609_38133.peQPMinimizer_eq_unique_minimizer`,
  `Papers.arxiv_2609_38133.peLocalFeasibility`
- `Papers.arxiv_2609_38133.peGuidance_witness_half`,
  `Papers.arxiv_2609_38133.peGuidance_finiteTime_witness`,
  `Papers.arxiv_2609_38133.witnessE0`, `Papers.arxiv_2609_38133.witnessVi`

## Source correspondence

- `sections/adaptiveDeGG/PE_finite.tex`: `peAlpha`, `peEll`,
  `peB`, and affine local constraint reduction (`arXiv:2609.38133v1`).
- `theorem/thm_PE_finite.tex`,
  `results/prof_PE_finite.tex`: `peFiniteHorizonConvergence` (`arXiv:2609.38133v1`).
- `theorem/coro_PE.tex`,
  `results/prof_coro_PE.tex`: `peQPConstraintSet`, `peQPMinimizer`, and `peLocalFeasibility`
  (`arXiv:2609.38133v1`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_38133

open Filter MeasureTheory Metric Real Set
open scoped BigOperators InnerProductSpace Matrix Topology

public section

/-! ## 1. Subadditive Power Gain and Affine Constraint Reduction -/

/-- Finite-horizon PE comparison gain $\alpha^{\mathrm{PE}}(s) = c s^\rho$. -/
noncomputable def peAlpha (c ρ s : ℝ) : ℝ := c * s ^ ρ

theorem peAlpha_def (c ρ s : ℝ) : peAlpha c ρ s = c * s ^ ρ := by rfl

@[simp] theorem peAlpha_apply (c ρ s : ℝ) : peAlpha c ρ s = c * s ^ ρ := by rfl

theorem peAlpha_nonneg {c ρ s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) : 0 ≤ peAlpha c ρ s :=
  mul_nonneg hc (Real.rpow_nonneg hs ρ)

/-- For $c > 0$ and $\rho \in (0, 1)$, $\alpha^{\mathrm{PE}}(s) = c s^\rho$ is a subadditive
class-$\mathcal{K}_\infty$ function on $\mathbb{R}_{\ge 0}$. -/
theorem isSubadditiveClassKInf_peAlpha {c ρ : ℝ} (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsSubadditiveClassKInf (peAlpha c ρ) := by
  rw [isSubadditiveClassKInf_iff, ODE.isClassKInf_iff,
    show peAlpha c ρ = fun s ↦ c * s ^ ρ from funext fun s ↦ peAlpha_apply c ρ s]
  refine ⟨⟨⟨continuousOn_const.mul (Real.continuous_rpow_const hρ0.le).continuousOn,
    by simp [Real.zero_rpow hρ0.ne'],
    fun x hx y _ hxy ↦ mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hρ0) hc⟩,
    Tendsto.const_mul_atTop hc (tendsto_rpow_atTop hρ0)⟩, fun x hx y hy ↦ ?_⟩
  calc c * (x + y) ^ ρ ≤ c * (x ^ ρ + y ^ ρ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow hx hy hρ0.le hρ1.le) hc.le
    _ = c * x ^ ρ + c * y ^ ρ := mul_add c (x ^ ρ) (y ^ ρ)

/-- Local control-effectiveness gradient
$\ell_i^{\mathrm{PE}} = g_i(\tau, \mathbf{z} \mid \chi)^\top
\nabla_{z_i} V^{\mathrm{PE}}(\tau, \mathbf{z} \mid \chi)$. -/
noncomputable def peEll {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (Vi : Fin N → ℝ → JointState N d → C → ℝ)
    (χ : C) (i : Fin N) (τ : ℝ) (z : JointState N d) : AgentState (m i) :=
  controlTransposeAct (g i τ z χ) (jointAgentGrad (fun y ↦ peTotalViolation Vi τ y χ) i z)

theorem peEll_def {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (Vi : Fin N → ℝ → JointState N d → C → ℝ)
    (χ : C) (i : Fin N) (τ : ℝ) (z : JointState N d) :
    peEll g Vi χ i τ z = controlTransposeAct (g i τ z χ)
      (jointAgentGrad (fun y ↦ peTotalViolation Vi τ y χ) i z) := by rfl

@[simp] theorem peEll_apply {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    (g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ)
    (Vi : Fin N → ℝ → JointState N d → C → ℝ)
    (χ : C) (i : Fin N) (τ : ℝ) (z : JointState N d) :
    peEll g Vi χ i τ z = controlTransposeAct (g i τ z χ)
      (jointAgentGrad (fun y ↦ peTotalViolation Vi τ y χ) i z) := peEll_def g Vi χ i τ z

/-- Local affine drift-plus-dissipation scalar
$b_i^{\mathrm{PE}} = \nabla_{z_i} V^{\mathrm{PE}}(\tau, \mathbf{z} \mid \chi)^\top
f_i^\theta(\tau, \mathbf{z} \mid \chi) +
c \omega(\tau) (V_i(\tau, \mathbf{z} \mid \chi))^\rho$. -/
noncomputable def peB {N d : ℕ} {C : Type*}
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
    (Vi : Fin N → ℝ → JointState N d → C → ℝ)
    (ω : ℝ → ℝ) (c ρ : ℝ) (χ : C) (i : Fin N) (τ : ℝ) (z : JointState N d) : ℝ :=
  ⟪jointAgentGrad (fun y ↦ peTotalViolation Vi τ y χ) i z, fθ i τ z χ⟫_ℝ +
    ω τ * peAlpha c ρ (Vi i τ z χ)

theorem peB_def {N d : ℕ} {C : Type*}
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
    (Vi : Fin N → ℝ → JointState N d → C → ℝ)
    (ω : ℝ → ℝ) (c ρ : ℝ) (χ : C) (i : Fin N) (τ : ℝ) (z : JointState N d) :
    peB fθ Vi ω c ρ χ i τ z =
      ⟪jointAgentGrad (fun y ↦ peTotalViolation Vi τ y χ) i z, fθ i τ z χ⟫_ℝ +
        ω τ * peAlpha c ρ (Vi i τ z χ) := by rfl

@[simp] theorem peB_apply {N d : ℕ} {C : Type*}
    (fθ : Fin N → ℝ → JointState N d → C → AgentState d)
    (Vi : Fin N → ℝ → JointState N d → C → ℝ)
    (ω : ℝ → ℝ) (c ρ : ℝ) (χ : C) (i : Fin N) (τ : ℝ) (z : JointState N d) :
    peB fθ Vi ω c ρ χ i τ z =
      ⟪jointAgentGrad (fun y ↦ peTotalViolation Vi τ y χ) i z, fθ i τ z χ⟫_ℝ +
        ω τ * peAlpha c ρ (Vi i τ z χ) := peB_def fθ Vi ω c ρ χ i τ z

/-- When $\partial_\tau V_i^{\mathrm{PE}}(\tau, \mathbf{z} \mid \chi) = 0$ and
$\alpha^{\mathrm{PE}}(s) = c s^\rho$, `SatisfiesPELocal` reduces to the half-space inequality
$\langle \ell_i^{\mathrm{PE}}, u_i \rangle + b_i^{\mathrm{PE}} \le 0$. -/
theorem satisfiesPELocal_peAlpha_iff {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {Vi : Fin N → ℝ → JointState N d → C → ℝ}
    {ω : ℝ → ℝ} {c ρ : ℝ} {χ : C} {i : Fin N} {τ : ℝ} {z : JointState N d}
    {u_i : AgentState (m i)}
    (ht : timePartial (fun s y ↦ Vi i s y χ) τ z = 0) :
    SatisfiesPELocal fθ g Vi ω (peAlpha c ρ) χ i τ z u_i ↔
      ⟪peEll g Vi χ i τ z, u_i⟫_ℝ + peB fθ Vi ω c ρ χ i τ z ≤ 0 := by
  rw [satisfiesPELocal_iff, peRhs_def, ht, zero_add, peEll_apply, peB_apply, inner_add_right,
    inner_controlAct_eq]
  constructor <;> intro h <;> linarith

/-- When every individual PE violation $V_i \ge 0$, total violation vanishes iff every agent's
private requirement is satisfied ($V_i = 0$). -/
theorem peTotalViolation_eq_zero_iff {N d : ℕ} {C : Type*}
    {Vi : Fin N → ℝ → JointState N d → C → ℝ} {τ : ℝ} {z : JointState N d} {χ : C}
    (hnonneg : ∀ i : Fin N, 0 ≤ Vi i τ z χ) :
    peTotalViolation Vi τ z χ = 0 ↔ ∀ i : Fin N, Vi i τ z χ = 0 := by
  rw [peTotalViolation_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i]; simp

/-! ## 2. Finite-Horizon PE Convergence (Theorem 3.3) -/

private lemma contDiffOn_peTotalViolation {N d : ℕ} {C : Type*}
    {Z : Set (AgentState d)} {Vi : Fin N → ℝ → JointState N d → C → ℝ} {χ : C}
    (hVi_c1 : ∀ i : Fin N, ContDiffOn ℝ 1 (fun p : ℝ × JointState N d ↦ Vi i p.1 p.2 χ)
      (Icc 0 1 ×ˢ jointDomain N Z)) :
    ContDiffOn ℝ 1 (fun p : ℝ × JointState N d ↦ peTotalViolation Vi p.1 p.2 χ)
      (Icc 0 1 ×ˢ jointDomain N Z) := by
  rw [show (fun p : ℝ × JointState N d ↦ peTotalViolation Vi p.1 p.2 χ) =
    fun p ↦ ∑ i : Fin N, Vi i p.1 p.2 χ from funext fun p ↦ peTotalViolation_apply Vi p.1 p.2 χ]
  exact ContDiffOn.sum fun i _ ↦ hVi_c1 i

private lemma timePartial_peTotalViolation_eq_zero {N d : ℕ} {C : Type*}
    {Z : Set (AgentState d)} {Vi : Fin N → ℝ → JointState N d → C → ℝ} {χ : C}
    (hVi_c1 : ∀ i : Fin N, ContDiffOn ℝ 1 (fun p : ℝ × JointState N d ↦ Vi i p.1 p.2 χ)
      (Icc 0 1 ×ˢ jointDomain N Z))
    (hVi_time_const : ∀ i : Fin N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ jointDomain N Z,
      timePartial (fun t w ↦ Vi i t w χ) s y = 0)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {y : JointState N d} (hy : y ∈ jointDomain N Z) :
    timePartial (fun s w ↦ peTotalViolation Vi s w χ) τ y = 0 := by
  have hd : ∀ i : Fin N, HasDerivWithinAt (fun s ↦ Vi i s y χ) 0 (Icc 0 1) τ := fun i ↦ by
    have hcomp : ContDiffOn ℝ 1 (fun s : ℝ ↦ Vi i s y χ) (Icc 0 1) :=
      (hVi_c1 i).comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, hy⟩
    have h0 := (hcomp.differentiableOn (by simp) τ hτ).hasDerivWithinAt
    change HasDerivWithinAt (fun s ↦ Vi i s y χ)
      (derivWithin (fun s ↦ Vi i s y χ) (Icc 0 1) τ) (Icc 0 1) τ at h0
    rwa [← timePartial_def (fun t w ↦ Vi i t w χ) τ y, hVi_time_const i τ hτ y hy] at h0
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin N, Vi i s y χ)
      (∑ _i : Fin N, (0 : ℝ)) (Icc 0 1) τ := HasDerivWithinAt.fun_sum fun i _ ↦ hd i
  simp only [Finset.sum_const_zero] at hsum
  rw [show (fun s ↦ ∑ i : Fin N, Vi i s y χ) = fun s ↦ peTotalViolation Vi s y χ from
    funext fun s ↦ (peTotalViolation_apply Vi s y χ).symm] at hsum
  rw [timePartial_def, hsum.derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)]

/-- **Theorem 3.3 (`thm:private_finite_time`, Finite-horizon convergence for PE guidance)**:
under $\partial_\tau V_i^{\mathrm{PE}} = 0$, $\alpha^{\mathrm{PE}}(s) = c s^\rho$ with $c > 0$
and $\rho \in (0, 1)$, and the local PE guidance inequality along a control-affine trajectory
$\mathbf{z}$ on $[0, 1]$, the total violation satisfies the finite-time decay bound for all
$\tau \in [0, 1]$, and vanishes identically at $\tau = 1$ whenever
$V^{\mathrm{PE}}(\mathbf{z}(0) \mid \chi)^{1 - \rho} \le
c (1 - \rho) \int_0^1 \omega^{\mathrm{PE}}(s)\,\mathrm{d}s$. -/
theorem peFiniteHorizonConvergence {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {Vi : Fin N → ℝ → JointState N d → C → ℝ}
    {ω : ℝ → ℝ} {c ρ : ℝ} {χ : C}
    {u : (i : Fin N) → ℝ → AgentState (m i)} {z : ℝ → JointState N d}
    (hZ : IsOpen Z) (hc : 0 < c) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hω_nonneg : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ ω τ)
    (hω_int : IntervalIntegrable ω volume 0 1)
    (hVi_nonneg : ∀ i : Fin N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ jointDomain N Z, 0 ≤ Vi i s y χ)
    (hVi_time_const : ∀ i : Fin N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ jointDomain N Z,
      timePartial (fun t w ↦ Vi i t w χ) s y = 0)
    (hVi_c1 : ∀ i : Fin N,
      ContDiffOn ℝ 1 (fun p : ℝ × JointState N d ↦ Vi i p.1 p.2 χ) (Icc 0 1 ×ˢ jointDomain N Z))
    (hz : IsGuidedTrajectory Z fθ g χ u z)
    (hlocal : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : Fin N,
      SatisfiesPELocal fθ g Vi ω (peAlpha c ρ) χ i τ (z τ) (u i τ)) :
    (∀ τ ∈ Icc (0 : ℝ) 1,
      peTotalViolation Vi τ (z τ) χ ≤
        (max 0 ((peTotalViolation Vi 0 (z 0) χ) ^ (1 - ρ) -
          c * (1 - ρ) * ∫ s in (0 : ℝ)..τ, ω s)) ^ (1 / (1 - ρ))) ∧
    ((peTotalViolation Vi 0 (z 0) χ) ^ (1 - ρ) ≤
      c * (1 - ρ) * ∫ s in (0 : ℝ)..1, ω s → peTotalViolation Vi 1 (z 1) χ = 0) := by
  have hz' := isGuidedTrajectory_iff.mp hz
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hV_c1 := contDiffOn_peTotalViolation hVi_c1
  have hsub := isSubadditiveClassKInf_peAlpha hc hρ.1 hρ.2
  let v : ℝ → ℝ := fun τ ↦ peTotalViolation Vi τ (z τ) χ
  let v' : ℝ → ℝ := fun τ ↦
    ∑ i : Fin N, ⟪jointAgentGrad (fun y ↦ peTotalViolation Vi τ y χ) i (z τ),
      fθ i τ (z τ) χ + controlAct (g i τ (z τ) χ) (u i τ)⟫_ℝ
  have hv_nonneg : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ v τ := fun τ hτ ↦ by
    dsimp [v]; rw [peTotalViolation_apply]
    exact Finset.sum_nonneg fun i _ ↦ hVi_nonneg i τ hτ (z τ) (hz'.1 τ hτ)
  have hv_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (v' τ) (Icc 0 1) τ := fun τ hτ ↦ by
    have hch := hasDerivWithinAt_comp_jointState hZ (F := fun s y ↦ peTotalViolation Vi s y χ)
      hV_c1 hτ hz'.1 fun i ↦ hz'.2 i τ hτ
    have htp := timePartial_peTotalViolation_eq_zero hVi_c1 hVi_time_const hτ (hz'.1 τ hτ)
    simpa only [v, v', htp, zero_add] using hch
  have hv'_le : ∀ τ ∈ Icc (0 : ℝ) 1, v' τ ≤ -(c * ω τ * (v τ) ^ ρ) := fun τ hτ ↦ by
    have hsum := Finset.sum_nonpos (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ by
      have hi := hlocal τ hτ i
      rwa [satisfiesPELocal_iff, peRhs_def,
        hVi_time_const i τ hτ (z τ) (hz'.1 τ hτ), zero_add] at hi
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsub_sum : peAlpha c ρ (v τ) ≤ ∑ i : Fin N, peAlpha c ρ (Vi i τ (z τ) χ) := by
      have hmap := hsub.map_sum_le Finset.univ fun i _ ↦ hVi_nonneg i τ hτ (z τ) (hz'.1 τ hτ)
      simpa only [v, peTotalViolation_apply] using hmap
    have hmul : ω τ * (c * (v τ) ^ ρ) ≤ ω τ * ∑ i : Fin N, peAlpha c ρ (Vi i τ (z τ) χ) :=
      (peAlpha_apply c ρ (v τ)) ▸ mul_le_mul_of_nonneg_left hsub_sum (hω_nonneg τ hτ)
    linarith
  have hv'_nonpos : ∀ τ ∈ Icc (0 : ℝ) 1, v' τ ≤ 0 := fun τ hτ ↦ by
    have hnn :=
      mul_nonneg (mul_nonneg hc.le (hω_nonneg τ hτ)) (Real.rpow_nonneg (hv_nonneg τ hτ) ρ)
    linarith [hv'_le τ hτ]
  have hv_anti : AntitoneOn v (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun τ hτ ↦ (hv_deriv τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hv_deriv τ (interior_subset hτ)).mono interior_subset)
      (fun τ hτ ↦ hv'_nonpos τ (interior_subset hτ))
  have hbound : ∀ τ ∈ Icc (0 : ℝ) 1,
      v τ ≤ (max 0 (v 0 ^ (1 - ρ) - c * (1 - ρ) * ∫ s in (0 : ℝ)..τ, ω s)) ^ (1 / (1 - ρ)) := by
    intro τ hτ
    rcases (hv_nonneg τ hτ).eq_or_lt with hv0 | hv_pos
    · exact hv0 ▸ Real.rpow_nonneg (le_max_left 0 _) _
    · have hv_pos_on : ∀ s ∈ Icc 0 τ, 0 < v s := fun s hs ↦
        hv_pos.trans_le (hv_anti ⟨hs.1, hs.2.trans hτ.2⟩ hτ hs.2)
      let w : ℝ → ℝ := fun s ↦ (v s) ^ (1 - ρ)
      let w' : ℝ → ℝ := fun s ↦ v' s * (1 - ρ) * (v s) ^ ((1 - ρ) - 1)
      have hw_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt w (w' s) (Icc 0 τ) s := fun s hs ↦
        ((hv_deriv s ⟨hs.1, hs.2.trans hτ.2⟩).mono (Icc_subset_Icc_right hτ.2)).rpow_const
          (Or.inl (hv_pos_on s hs).ne')
      have hw'_le : ∀ s ∈ Icc 0 τ, w' s ≤ -(c * (1 - ρ) * ω s) := fun s hs ↦ by
        have hvs : 0 < v s := hv_pos_on s hs
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hv'_le s ⟨hs.1, hs.2.trans hτ.2⟩) h1ρ.le)
          (Real.rpow_nonneg hvs.le ((1 - ρ) - 1))
        have hpow_id : (v s) ^ ρ * (v s) ^ ((1 - ρ) - 1) = 1 := by
          rw [← Real.rpow_add hvs]; simp
        calc w' s ≤ -(c * ω s * (v s) ^ ρ) * (1 - ρ) * (v s) ^ ((1 - ρ) - 1) := h1
          _ = -(c * (1 - ρ) * ω s * ((v s) ^ ρ * (v s) ^ ((1 - ρ) - 1))) := by ring
          _ = -(c * (1 - ρ) * ω s) := by rw [hpow_id, mul_one]
      have hw'_nonpos : ∀ s ∈ Icc 0 τ, w' s ≤ 0 := fun s hs ↦ by
        have hnn := mul_nonneg (mul_nonneg hc.le h1ρ.le) (hω_nonneg s ⟨hs.1, hs.2.trans hτ.2⟩)
        linarith [hw'_le s hs]
      have hf_mono : MonotoneOn (fun s ↦ -w s) (Icc 0 τ) :=
        (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
          (fun s hs ↦ (hw_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hw_deriv s (interior_subset hs)).mono interior_subset)
          (fun s hs ↦ hw'_nonpos s (interior_subset hs))).neg
      have hderiv_f : ∀ s ∈ Ioo 0 τ, c * (1 - ρ) * ω s ≤ deriv (fun t ↦ -w t) s := fun s hs ↦ by
        have hdw := (hw_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        rw [hdw.fun_neg.deriv]; linarith [hw'_le s (Ioo_subset_Icc_self hs)]
      have hω_int_τ : IntervalIntegrable (fun s ↦ c * (1 - ρ) * ω s) volume 0 τ :=
        (hω_int.mono_set (by
          rw [uIcc_of_le hτ.1, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right hτ.2)).const_mul (c * (1 - ρ))
      have hint_le : c * (1 - ρ) * ∫ s in (0 : ℝ)..τ, ω s ≤ (-w τ) - (-w 0) := by
        calc c * (1 - ρ) * ∫ s in (0 : ℝ)..τ, ω s
            = ∫ s in (0 : ℝ)..τ, c * (1 - ρ) * ω s :=
              (intervalIntegral.integral_const_mul (c * (1 - ρ)) ω).symm
          _ ≤ ∫ s in (0 : ℝ)..τ, deriv (fun t ↦ -w t) s :=
              intervalIntegral.integral_mono_on_of_le_Ioo hτ.1 hω_int_τ
                (PaperLib.MonotoneOn.intervalIntegrable_deriv_Icc hf_mono hτ.1) hderiv_f
          _ ≤ (-w τ) - (-w 0) := PaperLib.MonotoneOn.intervalIntegral_deriv_le_sub hf_mono hτ.1
      have hw_le : w τ ≤ max 0 (v 0 ^ (1 - ρ) - c * (1 - ρ) * ∫ s in (0 : ℝ)..τ, ω s) :=
        le_trans (by dsimp [w] at hint_le ⊢; linarith) (le_max_right _ _)
      have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg (hv_nonneg τ hτ) (1 - ρ)) hw_le
        (div_nonneg zero_le_one h1ρ.le)
      have hcancel : (w τ) ^ (1 / (1 - ρ)) = v τ := by
        dsimp [w]
        rw [← Real.rpow_mul (hv_nonneg τ hτ), mul_one_div_cancel h1ρ.ne', Real.rpow_one]
      rwa [hcancel] at hpow_le
  refine ⟨hbound, fun hvanish ↦ ?_⟩
  have h1 := hbound 1 ⟨zero_le_one, le_rfl⟩
  rw [max_eq_left (sub_nonpos.mpr hvanish), Real.zero_rpow (one_div_ne_zero h1ρ.ne')] at h1
  exact le_antisymm h1 (hv_nonneg 1 ⟨zero_le_one, le_rfl⟩)

/-- Terminal vanishing $V^{\mathrm{PE}}(\mathbf{z}(1) \mid \chi) = 0$ implies that every agent's
private requirement is satisfied ($V_i^{\mathrm{PE}}(1, \mathbf{z}(1) \mid \chi) = 0$). -/
theorem pePrivateSatisfaction_at_terminal {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {Z : Set (AgentState d)}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {Vi : Fin N → ℝ → JointState N d → C → ℝ}
    {ω : ℝ → ℝ} {c ρ : ℝ} {χ : C}
    {u : (i : Fin N) → ℝ → AgentState (m i)} {z : ℝ → JointState N d}
    (hZ : IsOpen Z) (hc : 0 < c) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hω_nonneg : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ ω τ)
    (hω_int : IntervalIntegrable ω volume 0 1)
    (hVi_nonneg : ∀ i : Fin N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ jointDomain N Z, 0 ≤ Vi i s y χ)
    (hVi_time_const : ∀ i : Fin N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ jointDomain N Z,
      timePartial (fun t w ↦ Vi i t w χ) s y = 0)
    (hVi_c1 : ∀ i : Fin N,
      ContDiffOn ℝ 1 (fun p : ℝ × JointState N d ↦ Vi i p.1 p.2 χ) (Icc 0 1 ×ˢ jointDomain N Z))
    (hz : IsGuidedTrajectory Z fθ g χ u z)
    (hlocal : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : Fin N,
      SatisfiesPELocal fθ g Vi ω (peAlpha c ρ) χ i τ (z τ) (u i τ))
    (hvanish : (peTotalViolation Vi 0 (z 0) χ) ^ (1 - ρ) ≤
      c * (1 - ρ) * ∫ s in (0 : ℝ)..1, ω s) :
    ∀ i : Fin N, Vi i 1 (z 1) χ = 0 :=
  (peTotalViolation_eq_zero_iff (fun i ↦ hVi_nonneg i 1 ⟨zero_le_one, le_rfl⟩ (z 1)
    ((isGuidedTrajectory_iff.mp hz).1 1 ⟨zero_le_one, le_rfl⟩))).mp
    ((peFiniteHorizonConvergence hZ hc hρ hω_nonneg hω_int hVi_nonneg hVi_time_const
      hVi_c1 hz hlocal).2 hvanish)

/-! ## 3. Local Feasibility and Quadratic Program Minimizer (Corollary 3.4) -/

/-- Closed convex half-space constraint set $\{u \in \mathbb{R}^m : \langle \ell, u \rangle +
b \le 0\}$ for the local PE guidance quadratic program `\label{eqn:PE_local_qp_general}`. -/
def peQPConstraintSet {m : ℕ} (ℓ : AgentState m) (b : ℝ) : Set (AgentState m) :=
  {u | ⟪ℓ, u⟫_ℝ + b ≤ 0}

theorem peQPConstraintSet_def {m : ℕ} (ℓ : AgentState m) (b : ℝ) :
    peQPConstraintSet ℓ b = {u | ⟪ℓ, u⟫_ℝ + b ≤ 0} := by rfl

@[simp] theorem mem_peQPConstraintSet_iff {m : ℕ} {ℓ : AgentState m} {b : ℝ} {u : AgentState m} :
    u ∈ peQPConstraintSet ℓ b ↔ ⟪ℓ, u⟫_ℝ + b ≤ 0 := by rfl

theorem isClosed_peQPConstraintSet {m : ℕ} (ℓ : AgentState m) (b : ℝ) :
    IsClosed (peQPConstraintSet ℓ b) := by
  rw [peQPConstraintSet_def]
  exact isClosed_le ((continuous_const.inner continuous_id).add continuous_const) continuous_const

theorem convex_peQPConstraintSet {m : ℕ} (ℓ : AgentState m) (b : ℝ) :
    Convex ℝ (peQPConstraintSet ℓ b) := by
  intro u hu v hv a c ha hc hac
  rw [mem_peQPConstraintSet_iff] at hu hv ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * ⟪ℓ, u⟫_ℝ + c * ⟪ℓ, v⟫_ℝ + b
      = a * (⟪ℓ, u⟫_ℝ + b) + c * (⟪ℓ, v⟫_ℝ + b) := by linear_combination -b * hac
    _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu)
        (mul_nonpos_of_nonneg_of_nonpos hc hv)

/-- Closed-form quadratic program minimizer for `\label{eqn:PE_local_qp_general}`:
$u^* = 0$ if $b \le 0$, and $u^* = -\frac{b}{\ell^\top H^{-1} \ell} H^{-1} \ell$ if $b > 0$. -/
noncomputable def peQPMinimizer {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (ℓ : AgentState m) (b : ℝ) : AgentState m :=
  if b ≤ 0 then 0
  else -(b / ⟪ℓ, Matrix.toEuclideanLin H⁻¹ ℓ⟫_ℝ) • Matrix.toEuclideanLin H⁻¹ ℓ

theorem peQPMinimizer_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (ℓ : AgentState m) (b : ℝ) :
    peQPMinimizer H ℓ b =
      (if b ≤ 0 then 0
       else -(b / ⟪ℓ, Matrix.toEuclideanLin H⁻¹ ℓ⟫_ℝ) • Matrix.toEuclideanLin H⁻¹ ℓ) := by rfl

@[simp] theorem peQPMinimizer_of_nonpos {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (ℓ : AgentState m) {b : ℝ} (hb : b ≤ 0) : peQPMinimizer H ℓ b = 0 := by
  rw [peQPMinimizer_def, ite_eq_left_iff.mpr fun h ↦ (h hb).elim]

theorem peQPMinimizer_of_pos {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (ℓ : AgentState m) {b : ℝ} (hb : 0 < b) :
    peQPMinimizer H ℓ b =
      -(b / ⟪ℓ, Matrix.toEuclideanLin H⁻¹ ℓ⟫_ℝ) • Matrix.toEuclideanLin H⁻¹ ℓ := by
  rw [peQPMinimizer_def, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hb h).elim]

/-- For $H \succ 0$ and $\ell \neq 0$, we have $\ell^\top H^{-1} \ell > 0$. -/
theorem inner_inv_toEuclideanLin_pos {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    {ℓ : AgentState m} (hℓ : ℓ ≠ 0) : 0 < ⟪ℓ, Matrix.toEuclideanLin H⁻¹ ℓ⟫_ℝ := by
  rw [← quadObj_def]; exact quadObj_pos_of_ne_zero hH.inv hℓ

private lemma toEuclideanLin_mul_inv {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (v : AgentState m) : Matrix.toEuclideanLin H (Matrix.toEuclideanLin H⁻¹ v) = v := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  change Matrix.toLpLin 2 2 H (Matrix.toLpLin 2 2 H⁻¹ v) = v
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv H hdet,
    Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inner_toEuclideanLin_symm {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (u v : AgentState m) :
    ⟪Matrix.toEuclideanLin H u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin H v⟫_ℝ := by
  have hadj : Matrix.toEuclideanLin H = LinearMap.adjoint (Matrix.toEuclideanLin H) := by
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint H; rwa [hH.1.eq] at h1
  conv_lhs => rw [hadj]
  rw [LinearMap.adjoint_inner_left]

/-- Feasibility of the closed-form minimizer witness `peQPMinimizer H ℓ b`. -/
theorem peQPMinimizer_mem {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    {ℓ : AgentState m} {b : ℝ} (hfeas : b ≤ 0 ∨ (0 < b ∧ ℓ ≠ 0)) :
    peQPMinimizer H ℓ b ∈ peQPConstraintSet ℓ b := by
  rw [mem_peQPConstraintSet_iff]
  rcases hfeas with hb | ⟨hb, hℓ⟩
  · rw [peQPMinimizer_of_nonpos H ℓ hb, inner_zero_right, zero_add]; exact hb
  · have hpos := inner_inv_toEuclideanLin_pos hH hℓ
    rw [peQPMinimizer_of_pos H ℓ hb, real_inner_smul_right, neg_mul,
      div_mul_cancel₀ b hpos.ne', neg_add_cancel]

private lemma posDef_one (k : ℕ) : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing; exact Matrix.PosDef.one

/-- Nonemptiness of the affine half-space constraint set when $b \le 0$, or $b > 0$ and
$\ell \neq 0$. -/
theorem peQPConstraintSet_nonempty {m : ℕ} {ℓ : AgentState m} {b : ℝ}
    (hfeas : b ≤ 0 ∨ (0 < b ∧ ℓ ≠ 0)) : (peQPConstraintSet ℓ b).Nonempty :=
  ⟨peQPMinimizer 1 ℓ b, peQPMinimizer_mem (posDef_one m) hfeas⟩

/-- Existence and uniqueness of a minimizer of `quadObj H` over `peQPConstraintSet ℓ b` when
$H \succ 0$ and either $b \le 0$ or ($b > 0$ and $\ell \neq 0$). -/
theorem existsUnique_quadObj_minimizer_peQPConstraintSet {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) {ℓ : AgentState m} {b : ℝ} (hfeas : b ≤ 0 ∨ (0 < b ∧ ℓ ≠ 0)) :
    ∃! uStar : AgentState m, uStar ∈ peQPConstraintSet ℓ b ∧
      ∀ u ∈ peQPConstraintSet ℓ b, quadObj H uStar ≤ quadObj H u :=
  existsUnique_quadObj_minimizer hH (isClosed_peQPConstraintSet ℓ b)
    (convex_peQPConstraintSet ℓ b) (peQPConstraintSet_nonempty hfeas)

/-- The closed-form vector `peQPMinimizer H ℓ b` strictly minimizes `quadObj H` over
`peQPConstraintSet ℓ b` and therefore equals the unique QP minimizer. -/
theorem peQPMinimizer_isUniqueMin {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    {ℓ : AgentState m} {b : ℝ} (hfeas : b ≤ 0 ∨ (0 < b ∧ ℓ ≠ 0)) :
    peQPMinimizer H ℓ b ∈ peQPConstraintSet ℓ b ∧
      ∀ u ∈ peQPConstraintSet ℓ b, quadObj H (peQPMinimizer H ℓ b) ≤ quadObj H u := by
  refine ⟨peQPMinimizer_mem hH hfeas, fun u hu ↦ ?_⟩
  rcases hfeas with hb | ⟨hb, hℓ⟩
  · rw [peQPMinimizer_of_nonpos H ℓ hb, quadObj_zero]; exact quadObj_nonneg hH u
  · let uStar := peQPMinimizer H ℓ b
    have hpos := inner_inv_toEuclideanLin_pos hH hℓ
    have huStar_eq : ⟪ℓ, uStar⟫_ℝ = -b := by
      dsimp [uStar]; rw [peQPMinimizer_of_pos H ℓ hb, real_inner_smul_right, neg_mul,
        div_mul_cancel₀ b hpos.ne']
    have hHuStar : Matrix.toEuclideanLin H uStar =
        -(b / ⟪ℓ, Matrix.toEuclideanLin H⁻¹ ℓ⟫_ℝ) • ℓ := by
      dsimp [uStar]; rw [peQPMinimizer_of_pos H ℓ hb, map_smul, toEuclideanLin_mul_inv hH ℓ]
    have hcross : 0 ≤ ⟪uStar, Matrix.toEuclideanLin H (u - uStar)⟫_ℝ := by
      rw [← inner_toEuclideanLin_symm hH, hHuStar, real_inner_smul_left, inner_sub_right,
        huStar_eq]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_pos hb hpos).le)
        (by rw [mem_peQPConstraintSet_iff] at hu; linarith)
    have hexpand : quadObj H u = quadObj H uStar +
        2 * ⟪uStar, Matrix.toEuclideanLin H (u - uStar)⟫_ℝ + quadObj H (u - uStar) := by
      rw [quadObj_def, quadObj_def, quadObj_def]
      conv_lhs => rw [show u = uStar + (u - uStar) by abel]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]
      have hsym : ⟪u - uStar, Matrix.toEuclideanLin H uStar⟫_ℝ =
          ⟪uStar, Matrix.toEuclideanLin H (u - uStar)⟫_ℝ := by
        rw [real_inner_comm, inner_toEuclideanLin_symm hH]
      linarith
    linarith [quadObj_nonneg hH (u - uStar)]

/-- Identification of the unique minimizer of `\label{eqn:PE_local_qp_general}` with the explicit
closed-form vector `peQPMinimizer H ℓ b`. -/
theorem peQPMinimizer_eq_unique_minimizer {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    {ℓ : AgentState m} {b : ℝ} (hfeas : b ≤ 0 ∨ (0 < b ∧ ℓ ≠ 0))
    {uStar : AgentState m} (huStar_mem : uStar ∈ peQPConstraintSet ℓ b)
    (huStar_min : ∀ u ∈ peQPConstraintSet ℓ b, quadObj H uStar ≤ quadObj H u) :
    uStar = peQPMinimizer H ℓ b := by
  obtain ⟨_, _, huniq⟩ := existsUnique_quadObj_minimizer_peQPConstraintSet hH hfeas
  exact (huniq uStar ⟨huStar_mem, huStar_min⟩).trans
    (huniq (peQPMinimizer H ℓ b) (peQPMinimizer_isUniqueMin hH hfeas)).symm

/-- **Corollary 3.4 (`cor:PE_local_feasibility`, Feasibility of PE guidance)**:
for an agent $i$ with $\partial_\tau V_i^{\mathrm{PE}} = 0$ along $\mathbf{z}(\tau)$ on $[0, 1]$,
if $b_i^{\mathrm{PE}} \le 0$ or ($b_i^{\mathrm{PE}} > 0$ and $\ell_i^{\mathrm{PE}} \neq 0$) on
$[0, 1]$, then for any $H_i \succ 0$, the local quadratic program
`\label{eqn:PE_local_qp_general}` admits a unique minimizer at every $\tau \in [0, 1]$, and there
exists a guidance input $u_i : \mathbb{R} \to \mathbb{R}^{m_i}$ solving the QP and satisfying
`SatisfiesPELocal` for all $\tau \in [0, 1]$. -/
theorem peLocalFeasibility {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {Vi : Fin N → ℝ → JointState N d → C → ℝ}
    {ω : ℝ → ℝ} {c ρ : ℝ} {χ : C} {i : Fin N} {z : ℝ → JointState N d}
    {H : Matrix (Fin (m i)) (Fin (m i)) ℝ} (hH : H.PosDef)
    (ht_const : ∀ τ ∈ Icc (0 : ℝ) 1, timePartial (fun s y ↦ Vi i s y χ) τ (z τ) = 0)
    (hfeas : ∀ τ ∈ Icc (0 : ℝ) 1,
      peB fθ Vi ω c ρ χ i τ (z τ) ≤ 0 ∨
        (0 < peB fθ Vi ω c ρ χ i τ (z τ) ∧ peEll g Vi χ i τ (z τ) ≠ 0)) :
    (∀ τ ∈ Icc (0 : ℝ) 1, ∃! uStar : AgentState (m i),
      uStar ∈ peQPConstraintSet (peEll g Vi χ i τ (z τ)) (peB fθ Vi ω c ρ χ i τ (z τ)) ∧
        ∀ u ∈ peQPConstraintSet (peEll g Vi χ i τ (z τ)) (peB fθ Vi ω c ρ χ i τ (z τ)),
          quadObj H uStar ≤ quadObj H u) ∧
    (∃ u_i : ℝ → AgentState (m i), ∀ τ ∈ Icc (0 : ℝ) 1,
      (u_i τ ∈ peQPConstraintSet (peEll g Vi χ i τ (z τ)) (peB fθ Vi ω c ρ χ i τ (z τ)) ∧
        ∀ u ∈ peQPConstraintSet (peEll g Vi χ i τ (z τ)) (peB fθ Vi ω c ρ χ i τ (z τ)),
          quadObj H (u_i τ) ≤ quadObj H u) ∧
      SatisfiesPELocal fθ g Vi ω (peAlpha c ρ) χ i τ (z τ) (u_i τ)) := by
  refine ⟨fun τ hτ ↦ existsUnique_quadObj_minimizer_peQPConstraintSet hH (hfeas τ hτ),
    fun τ ↦ peQPMinimizer H (peEll g Vi χ i τ (z τ)) (peB fθ Vi ω c ρ χ i τ (z τ)),
    fun τ hτ ↦ ?_⟩
  have hmin := peQPMinimizer_isUniqueMin hH (hfeas τ hτ)
  refine ⟨hmin, ?_⟩
  rw [satisfiesPELocal_peAlpha_iff (ht_const τ hτ), ← mem_peQPConstraintSet_iff]; exact hmin.1

/-- Pure existence form of Corollary 3.4 without specifying a matrix $H_i$. -/
theorem exists_satisfiesPELocal_peAlpha {N d : ℕ} {m : Fin N → ℕ} {C : Type*}
    {fθ : Fin N → ℝ → JointState N d → C → AgentState d}
    {g : (i : Fin N) → ℝ → JointState N d → C → Matrix (Fin d) (Fin (m i)) ℝ}
    {Vi : Fin N → ℝ → JointState N d → C → ℝ}
    {ω : ℝ → ℝ} {c ρ : ℝ} {χ : C} {i : Fin N} {z : ℝ → JointState N d}
    (ht_const : ∀ τ ∈ Icc (0 : ℝ) 1, timePartial (fun s y ↦ Vi i s y χ) τ (z τ) = 0)
    (hfeas : ∀ τ ∈ Icc (0 : ℝ) 1,
      peB fθ Vi ω c ρ χ i τ (z τ) ≤ 0 ∨
        (0 < peB fθ Vi ω c ρ χ i τ (z τ) ∧ peEll g Vi χ i τ (z τ) ≠ 0)) :
    ∃ u_i : ℝ → AgentState (m i),
      ∀ τ ∈ Icc (0 : ℝ) 1, SatisfiesPELocal fθ g Vi ω (peAlpha c ρ) χ i τ (z τ) (u_i τ) := by
  obtain ⟨_, u_i, hu⟩ := peLocalFeasibility (H := (1 : Matrix (Fin (m i)) (Fin (m i)) ℝ))
    (posDef_one (m i)) ht_const hfeas
  exact ⟨u_i, fun τ hτ ↦ (hu τ hτ).2⟩

/-! ## 4. Concrete Non-Degenerate Two-Agent Witnesses -/

section Witnesses

/-- Unit basis direction $e_0 = (1, 0) \in \mathbb{R}^2$ used in two-agent witnesses. -/
noncomputable def witnessE0 : AgentState 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

theorem witnessE0_def : witnessE0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- Non-degenerate quadratic private-plus-pairwise PE violation
$V_i(\tau, \mathbf{y}) = \frac{1}{4}\|y_i\|^2 + \frac{3}{16}\|y_0 - y_1\|^2$ on
$\mathbb{R}^{2 \times 2}$. -/
noncomputable def witnessVi (i : Fin 2) (_ : ℝ) (y : JointState 2 2) (_ : Unit) : ℝ :=
  (1 / 4 : ℝ) * ‖y i‖ ^ 2 + (3 / 16 : ℝ) * ‖y 0 - y 1‖ ^ 2

theorem witnessVi_def (i : Fin 2) (s : ℝ) (y : JointState 2 2) (u : Unit) :
    witnessVi i s y u = (1 / 4 : ℝ) * ‖y i‖ ^ 2 + (3 / 16 : ℝ) * ‖y 0 - y 1‖ ^ 2 := by rfl

private lemma witnessE0_norm : ‖witnessE0‖ = 1 := by simp [witnessE0_def]

private lemma witnessE0_inner_self : ⟪witnessE0, witnessE0⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, witnessE0_norm, one_pow]

private lemma witnessE0_ne_zero : witnessE0 ≠ 0 := fun h ↦ by
  have hn := witnessE0_norm; rw [h, norm_zero] at hn; norm_num at hn

private lemma witnessVi_nonneg (i : Fin 2) (s : ℝ) (y : JointState 2 2) :
    0 ≤ witnessVi i s y () := by rw [witnessVi_def]; positivity

private lemma witnessVi_contDiffOn (i : Fin 2) :
    ContDiffOn ℝ 1 (fun p : ℝ × JointState 2 2 ↦ witnessVi i p.1 p.2 ())
      (Icc 0 1 ×ˢ jointDomain 2 (univ : Set (AgentState 2))) := by
  let proj := ContinuousLinearMap.snd ℝ ℝ (JointState 2 2)
  let p0 := (PiLp.proj 2 (fun _ : Fin 2 ↦ AgentState 2) 0).comp proj
  let p1 := (PiLp.proj 2 (fun _ : Fin 2 ↦ AgentState 2) 1).comp proj
  let pi := (PiLp.proj 2 (fun _ : Fin 2 ↦ AgentState 2) i).comp proj
  have h1 : ContDiff ℝ 1 (fun p : ℝ × JointState 2 2 ↦ (1 / 4 : ℝ) * ‖pi p‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq (𝕜 := ℝ)).comp pi.contDiff)
  have h2 : ContDiff ℝ 1 (fun p : ℝ × JointState 2 2 ↦ (3 / 16 : ℝ) * ‖(p0 - p1) p‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq (𝕜 := ℝ)).comp (p0 - p1).contDiff)
  rw [show (fun p : ℝ × JointState 2 2 ↦ witnessVi i p.1 p.2 ()) =
    fun p ↦ (1 / 4 : ℝ) * ‖pi p‖ ^ 2 + (3 / 16 : ℝ) * ‖(p0 - p1) p‖ ^ 2 from
    funext fun p ↦ by rw [witnessVi_def]; rfl]
  exact (h1.add h2).contDiffOn

private lemma witnessVi_timePartial (i : Fin 2) (s : ℝ) (y : JointState 2 2) :
    timePartial (fun t w ↦ witnessVi i t w ()) s y = 0 := by
  rw [timePartial_def, show (fun t ↦ witnessVi i t y ()) = fun _ ↦ witnessVi i 0 y () from
    funext fun _ ↦ by rw [witnessVi_def, witnessVi_def],
    ← timePartial_def (fun _ w ↦ witnessVi i 0 w ()) s y]
  exact timePartial_const _ s y

private lemma hasFDerivAt_norm_sq (a x : AgentState 2) :
    HasFDerivAt (fun y : AgentState 2 ↦ ‖y - a‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - a)) x := by
  have hfd_sub : HasFDerivAt (fun y : AgentState 2 ↦ y - a)
      (ContinuousLinearMap.id ℝ (AgentState 2)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
  rw [show (fun y : AgentState 2 ↦ ‖y - a‖ ^ 2) = fun y ↦ ⟪y - a, y - a⟫_ℝ from
    funext fun y ↦ (real_inner_self_eq_norm_sq (y - a)).symm]
  convert hfd_sub.inner ℝ hfd_sub using 1; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
    real_inner_comm v (x - a), smul_eq_mul]; ring

private lemma gradient_quad_pair (c₀ : ℝ) (x₀ y₁ : AgentState 2) :
    gradient (fun x : AgentState 2 ↦
      (1 / 4 : ℝ) * ‖x‖ ^ 2 + c₀ + (3 / 8 : ℝ) * ‖x - y₁‖ ^ 2) x₀ =
      (1 / 2 : ℝ) • x₀ + (3 / 4 : ℝ) • (x₀ - y₁) := by
  have hf0 : HasFDerivAt (fun y : AgentState 2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x₀) x₀ := by
    simpa only [sub_zero] using hasFDerivAt_norm_sq 0 x₀
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  convert ((hf0.const_mul (1 / 4 : ℝ)).add_const c₀).add
    ((hasFDerivAt_norm_sq y₁ x₀).const_mul (3 / 8 : ℝ)) using 1; ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_add_left, real_inner_smul_left, smul_eq_mul]; ring

private lemma witness_total_grad_zero (τ : ℝ) (y : JointState 2 2) :
    jointAgentGrad (fun w ↦ peTotalViolation witnessVi τ w ()) 0 y =
      (1 / 2 : ℝ) • y 0 + (3 / 4 : ℝ) • (y 0 - y 1) := by
  rw [jointAgentGrad_def, show (fun x : AgentState 2 ↦ peTotalViolation witnessVi τ
    (jointUpdate y 0 x) ()) = fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2 + (1 / 4 : ℝ) * ‖y 1‖ ^ 2 +
      (3 / 8 : ℝ) * ‖x - y 1‖ ^ 2 from funext fun x ↦ by
    rw [peTotalViolation_apply, Fin.sum_univ_two, witnessVi_def, witnessVi_def,
      jointUpdate_apply_same, jointUpdate_apply_ne y x (by decide : (1 : Fin 2) ≠ 0)]; ring]
  exact gradient_quad_pair ((1 / 4 : ℝ) * ‖y 1‖ ^ 2) (y 0) (y 1)

private lemma witness_total_grad_one (τ : ℝ) (y : JointState 2 2) :
    jointAgentGrad (fun w ↦ peTotalViolation witnessVi τ w ()) 1 y =
      (1 / 2 : ℝ) • y 1 + (3 / 4 : ℝ) • (y 1 - y 0) := by
  rw [jointAgentGrad_def, show (fun x : AgentState 2 ↦ peTotalViolation witnessVi τ
    (jointUpdate y 1 x) ()) = fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2 + (1 / 4 : ℝ) * ‖y 0‖ ^ 2 +
      (3 / 8 : ℝ) * ‖x - y 0‖ ^ 2 from funext fun x ↦ by
    rw [peTotalViolation_apply, Fin.sum_univ_two, witnessVi_def, witnessVi_def,
      jointUpdate_apply_same, jointUpdate_apply_ne y x (by decide : (0 : Fin 2) ≠ 1),
      norm_sub_rev (y 0) x]; ring]
  exact gradient_quad_pair ((1 / 4 : ℝ) * ‖y 0‖ ^ 2) (y 1) (y 0)

private lemma controlAct_one_apply (u : AgentState 2) :
    controlAct (1 : Matrix (Fin 2) (Fin 2) ℝ) u = u := by
  rw [controlAct_def]; change Matrix.toLpLin 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) u = u
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

private lemma controlTransposeAct_one_apply (v : AgentState 2) :
    controlTransposeAct (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v := by
  rw [controlTransposeAct_def, Matrix.transpose_one]
  change Matrix.toLpLin 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

private lemma hasDerivAt_max_zero_sq (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 (1 - 2 * t)) ^ 2) (-4 * max 0 (1 - 2 * τ)) τ := by
  rcases lt_trichotomy τ (1 / 2 : ℝ) with hlt | rfl | hgt
  · have hev : (fun t : ℝ ↦ (max 0 (1 - 2 * t)) ^ 2) =ᶠ[𝓝 τ] fun t ↦ (1 - 2 * t) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [max_eq_right (by linarith [mem_Iio.mp ht])]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    rw [max_eq_right (by linarith)]
    exact ((hlin.fun_pow 2).congr_deriv (by ring :
      (2 : ℝ) * (1 - 2 * τ) ^ (2 - 1) * (-2) = -4 * (1 - 2 * τ))).congr_of_eventuallyEq hev
  · rw [show max 0 (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ 4 * |t|) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_abs).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_)) hlim
    have hsimp : t⁻¹ • ((max 0 (1 - 2 * (1 / 2 + t))) ^ 2 - (max 0 (1 - 2 * (1 / 2 : ℝ))) ^ 2) =
        t⁻¹ * (max 0 (-2 * t)) ^ 2 := by
      rw [smul_eq_mul, show max 0 (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num,
        show 1 - 2 * (1 / 2 + t) = -2 * t by ring]; ring
    rw [hsimp, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg (max 0 (-2 * t)))]
    have hmax : max 0 (-2 * t) ≤ 2 * |t| := max_le (by positivity) (by
      calc -2 * t ≤ |-2 * t| := le_abs_self _
        _ = 2 * |t| := by rw [abs_mul, abs_neg, abs_of_pos two_pos])
    have htpos : 0 < |t| := abs_pos.mpr ht
    calc |t|⁻¹ * (max 0 (-2 * t)) ^ 2 ≤ |t|⁻¹ * (2 * |t|) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hmax 2)
          (inv_nonneg.mpr htpos.le)
      _ = 4 * |t| := by field_simp [htpos.ne']; ring
  · have hev : (fun t : ℝ ↦ (max 0 (1 - 2 * t)) ^ 2) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [max_eq_left (by linarith [mem_Ioi.mp ht]), sq, mul_zero]
    rw [max_eq_left (by linarith), mul_zero]
    exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev

private noncomputable def witnessTraj (φ : ℝ → ℝ) (τ : ℝ) : JointState 2 2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then φ τ • witnessE0 else -(φ τ • witnessE0)

private lemma witnessTraj_apply (φ : ℝ → ℝ) (τ : ℝ) :
    witnessTraj φ τ 0 = φ τ • witnessE0 ∧ witnessTraj φ τ 1 = -(φ τ • witnessE0) :=
  ⟨by simp [witnessTraj], by simp [witnessTraj]⟩

private lemma witnessVi_witnessTraj (φ : ℝ → ℝ) (i : Fin 2) (τ : ℝ) :
    witnessVi i τ (witnessTraj φ τ) () = (φ τ) ^ 2 := by
  have hdiff : witnessTraj φ τ 0 - witnessTraj φ τ 1 = (2 * φ τ) • witnessE0 := by
    rw [(witnessTraj_apply φ τ).1, (witnessTraj_apply φ τ).2, sub_neg_eq_add, ← add_smul]
    congr 1; ring
  rw [witnessVi_def, hdiff, norm_smul, witnessE0_norm, mul_one, Real.norm_eq_abs, sq_abs]
  fin_cases i <;> dsimp
  · rw [(witnessTraj_apply φ τ).1, norm_smul, witnessE0_norm, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  · rw [(witnessTraj_apply φ τ).2, norm_neg, norm_smul, witnessE0_norm, mul_one,
      Real.norm_eq_abs, sq_abs]; ring

private lemma peTotalViolation_witnessTraj (φ : ℝ → ℝ) (τ : ℝ) :
    peTotalViolation witnessVi τ (witnessTraj φ τ) () = 2 * (φ τ) ^ 2 := by
  rw [peTotalViolation_apply, Fin.sum_univ_two, witnessVi_witnessTraj, witnessVi_witnessTraj]; ring

private lemma witness_grad_witnessTraj (φ : ℝ → ℝ) (τ : ℝ) :
    jointAgentGrad (fun w ↦ peTotalViolation witnessVi τ w ()) 0 (witnessTraj φ τ) =
        (2 * φ τ) • witnessE0 ∧
      jointAgentGrad (fun w ↦ peTotalViolation witnessVi τ w ()) 1 (witnessTraj φ τ) =
        -((2 * φ τ) • witnessE0) := by
  refine ⟨?_, ?_⟩
  · rw [witness_total_grad_zero, (witnessTraj_apply φ τ).1, (witnessTraj_apply φ τ).2,
      sub_neg_eq_add, ← add_smul, smul_smul, smul_smul, ← add_smul]; congr 1; ring
  · rw [witness_total_grad_one, (witnessTraj_apply φ τ).1, (witnessTraj_apply φ τ).2,
      sub_eq_add_neg, ← neg_add, smul_neg, smul_neg, ← neg_add, ← add_smul, smul_smul, smul_smul,
      ← add_smul]; congr 2; ring

private lemma witnessTraj_isGuided {φ φ' : ℝ → ℝ} (u : Fin 2 → ℝ → AgentState 2)
    (hφ : ∀ τ, HasDerivAt φ (φ' τ) τ)
    (hu0 : ∀ τ, u 0 τ = φ' τ • witnessE0) (hu1 : ∀ τ, u 1 τ = -(φ' τ • witnessE0)) :
    IsGuidedTrajectory (univ : Set (AgentState 2)) (fun _ _ _ _ ↦ 0)
      (fun _ _ _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) () u (witnessTraj φ) := by
  rw [isGuidedTrajectory_iff]
  refine ⟨fun _ _ ↦ by simp, fun i τ _ ↦ ?_⟩
  fin_cases i
  · change HasDerivWithinAt (fun s ↦ witnessTraj φ s 0)
      ((0 : AgentState 2) + controlAct 1 (u 0 τ)) (Icc 0 1) τ
    rw [zero_add, hu0 τ, controlAct_one_apply,
      show (fun s ↦ witnessTraj φ s 0) = fun s ↦ φ s • witnessE0 from
        funext fun s ↦ (witnessTraj_apply φ s).1]
    exact ((hφ τ).smul_const witnessE0).hasDerivWithinAt
  · change HasDerivWithinAt (fun s ↦ witnessTraj φ s 1)
      ((0 : AgentState 2) + controlAct 1 (u 1 τ)) (Icc 0 1) τ
    rw [zero_add, hu1 τ, controlAct_one_apply,
      show (fun s ↦ witnessTraj φ s 1) = fun s ↦ -(φ s • witnessE0) from
        funext fun s ↦ (witnessTraj_apply φ s).2]
    exact ((hφ τ).smul_const witnessE0).neg.hasDerivWithinAt

/-- **Non-degenerate two-agent witness (`ρ = 1 / 2`, `ω(τ) = 1`)**: quadratic private and
pairwise costs `witnessVi` with `peTotalViolation ... 0 (z 0) () = 2 > 0` satisfy all
hypotheses of Theorem 3.3 (`peFiniteHorizonConvergence`), obeying the decay bound and reaching
exact terminal vanishing `peTotalViolation ... 1 (z 1) () = 0`. -/
theorem peGuidance_witness_half :
    let fθ : Fin 2 → ℝ → JointState 2 2 → Unit → AgentState 2 := fun _ _ _ _ ↦ 0
    let g : (i : Fin 2) → ℝ → JointState 2 2 → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 1
    let ω : ℝ → ℝ := fun _ ↦ 1
    let z : ℝ → JointState 2 2 := fun τ ↦
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then (1 - τ) • witnessE0 else -((1 - τ) • witnessE0)
    let u : (i : Fin 2) → ℝ → AgentState 2 := fun i _ ↦
      if i = 0 then -witnessE0 else witnessE0
    peTotalViolation witnessVi 0 (z 0) () = 2 ∧
      IsGuidedTrajectory (univ : Set (AgentState 2)) fθ g () u z ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2,
        SatisfiesPELocal fθ g witnessVi ω (peAlpha 2 (1 / 2)) () i τ (z τ) (u i τ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        peTotalViolation witnessVi τ (z τ) () ≤
          (max 0 ((peTotalViolation witnessVi 0 (z 0) ()) ^ (1 - (1 / 2 : ℝ)) -
            2 * (1 - (1 / 2 : ℝ)) * ∫ s in (0 : ℝ)..τ, ω s)) ^ (1 / (1 - (1 / 2 : ℝ)))) ∧
      peTotalViolation witnessVi 1 (z 1) () = 0 := by
  intro fθ g ω z u
  let φ : ℝ → ℝ := fun τ ↦ 1 - τ
  have hz_eq : z = witnessTraj φ := rfl
  have htraj := witnessTraj_isGuided u (φ := φ) (φ' := fun _ ↦ -1)
    (fun τ ↦ by simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_id τ))
    (fun _ ↦ by dsimp [u]; rw [neg_one_smul])
    (fun _ ↦ by dsimp [u]; rw [neg_one_smul, neg_neg])
  have hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2,
      SatisfiesPELocal fθ g witnessVi ω (peAlpha 2 (1 / 2)) () i τ (z τ) (u i τ) := by
    intro τ hτ i
    have hrpow : ((1 - τ) ^ 2) ^ (1 / 2 : ℝ) = 1 - τ := by
      rw [← Real.rpow_natCast (1 - τ) 2, ← Real.rpow_mul (sub_nonneg.mpr hτ.2)]; norm_num
    rw [satisfiesPELocal_peAlpha_iff (witnessVi_timePartial i τ (z τ)), peEll_apply, peB_apply,
      controlTransposeAct_one_apply, hz_eq]
    fin_cases i <;> dsimp
    · rw [(witness_grad_witnessTraj φ τ).1, witnessVi_witnessTraj φ 0 τ, peAlpha_apply, hrpow,
        show u 0 τ = -witnessE0 from rfl, real_inner_smul_left, inner_neg_right,
        witnessE0_inner_self, inner_zero_right]; dsimp [φ, ω]; linarith
    · rw [(witness_grad_witnessTraj φ τ).2, witnessVi_witnessTraj φ 1 τ, peAlpha_apply, hrpow,
        show u 1 τ = witnessE0 from rfl, inner_neg_left, real_inner_smul_left,
        witnessE0_inner_self, inner_zero_right]; dsimp [φ, ω]; linarith
  have hconv := (peFiniteHorizonConvergence isOpen_univ (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) (fun _ _ ↦ zero_le_one) intervalIntegrable_const
    (fun i _ _ y _ ↦ witnessVi_nonneg i 0 y) (fun i s _ y _ ↦ witnessVi_timePartial i s y)
    witnessVi_contDiffOn htraj hloc).1
  exact ⟨by rw [hz_eq, peTotalViolation_witnessTraj]; dsimp [φ]; norm_num, htraj, hloc, hconv,
    by rw [hz_eq, peTotalViolation_witnessTraj]; dsimp [φ]; norm_num⟩

/-- **Non-degenerate two-agent finite-time QP witness (`ρ = 3 / 4`, `ω(τ) = 1`, `c = 8`)**:
uses the exact closed-form QP minimizer from Corollary 3.4 (`peQPMinimizer`), verifies all
hypotheses of Theorem 3.3 (`peFiniteHorizonConvergence`) including the exact vanishing threshold
$V^{\mathrm{PE}}(0)^{1 - \rho} \le c(1 - \rho) \int_0^1 \omega$, and deduces
$V^{\mathrm{PE}}(\mathbf{z}(1) \mid ()) = 0$ directly from Theorem 3.3. -/
theorem peGuidance_finiteTime_witness :
    let fθ : Fin 2 → ℝ → JointState 2 2 → Unit → AgentState 2 := fun _ _ _ _ ↦ 0
    let g : (i : Fin 2) → ℝ → JointState 2 2 → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 1
    let ω : ℝ → ℝ := fun _ ↦ 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let φ : ℝ → ℝ := fun τ ↦ (max 0 (1 - 2 * τ)) ^ 2
    let z : ℝ → JointState 2 2 := fun τ ↦
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then φ τ • witnessE0 else -(φ τ • witnessE0)
    let u : (i : Fin 2) → ℝ → AgentState 2 := fun i τ ↦
      peQPMinimizer H (peEll g witnessVi () i τ (z τ))
        (peB fθ witnessVi ω 8 (3 / 4) () i τ (z τ))
    peTotalViolation witnessVi 0 (z 0) () = 2 ∧
      IsGuidedTrajectory (univ : Set (AgentState 2)) fθ g () u z ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2,
        SatisfiesPELocal fθ g witnessVi ω (peAlpha 8 (3 / 4)) () i τ (z τ) (u i τ) ∧
          ∀ v ∈ peQPConstraintSet (peEll g witnessVi () i τ (z τ))
            (peB fθ witnessVi ω 8 (3 / 4) () i τ (z τ)), quadObj H (u i τ) ≤ quadObj H v) ∧
      (peTotalViolation witnessVi 0 (z 0) ()) ^ (1 - (3 / 4 : ℝ)) ≤
        8 * (1 - (3 / 4 : ℝ)) * ∫ s in (0 : ℝ)..1, ω s ∧
      peTotalViolation witnessVi 1 (z 1) () = 0 := by
  intro fθ g ω H φ z u
  let r : ℝ → ℝ := fun τ ↦ max 0 (1 - 2 * τ)
  have hr_nn : ∀ τ : ℝ, 0 ≤ r τ := fun τ ↦ le_max_left 0 (1 - 2 * τ)
  have hz_eq : z = witnessTraj φ := rfl
  have hell0 : ∀ τ : ℝ, peEll g witnessVi () 0 τ (z τ) = (2 * r τ ^ 2) • witnessE0 := fun τ ↦ by
    rw [peEll_apply, controlTransposeAct_one_apply, hz_eq, (witness_grad_witnessTraj φ τ).1]
  have hell1 : ∀ τ : ℝ, peEll g witnessVi () 1 τ (z τ) = -((2 * r τ ^ 2) • witnessE0) := fun τ ↦ by
    rw [peEll_apply, controlTransposeAct_one_apply, hz_eq, (witness_grad_witnessTraj φ τ).2]
  have hb_val : ∀ i : Fin 2, ∀ τ : ℝ,
      peB fθ witnessVi ω 8 (3 / 4) () i τ (z τ) = 8 * r τ ^ 3 := fun i τ ↦ by
    have hrpow34 : ((r τ ^ 2) ^ 2) ^ (3 / 4 : ℝ) = r τ ^ 3 := by
      rw [show (r τ ^ 2) ^ 2 = r τ ^ 4 by ring, ← Real.rpow_natCast (r τ) 4,
        ← Real.rpow_mul (hr_nn τ)]; norm_num
    rw [peB_apply, inner_zero_right, zero_add, hz_eq, witnessVi_witnessTraj,
      show φ τ = r τ ^ 2 from rfl, peAlpha_apply, hrpow34]; dsimp [ω]; ring
  have hfeas : ∀ τ : ℝ, ∀ i : Fin 2,
      peB fθ witnessVi ω 8 (3 / 4) () i τ (z τ) ≤ 0 ∨
        (0 < peB fθ witnessVi ω 8 (3 / 4) () i τ (z τ) ∧ peEll g witnessVi () i τ (z τ) ≠ 0) := by
    intro τ i; rw [hb_val i τ]
    rcases (hr_nn τ).eq_or_lt with hr0 | hr_pos
    · left; rw [← hr0]; norm_num
    · right; refine ⟨by positivity, ?_⟩; fin_cases i <;> dsimp
      · rw [hell0 τ]; exact smul_ne_zero (by positivity) witnessE0_ne_zero
      · rw [hell1 τ, neg_eq_zero]; exact smul_ne_zero (by positivity) witnessE0_ne_zero
  have hu_vals : ∀ τ : ℝ, u 0 τ = (-4 * r τ) • witnessE0 ∧ u 1 τ = (4 * r τ) • witnessE0 := by
    intro τ
    have hin_one : ∀ v : AgentState 2, Matrix.toEuclideanLin H⁻¹ v = v := fun v ↦ by
      rw [show H⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [H]]
      change Matrix.toLpLin 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v
      rw [Matrix.toLpLin_one, LinearMap.id_apply]
    rcases (hr_nn τ).eq_or_lt with hr0 | hr_pos
    · constructor <;> [dsimp [u]; dsimp [u]]
      · rw [hb_val 0 τ, ← hr0]; norm_num [peQPMinimizer_of_nonpos]
      · rw [hb_val 1 τ, ← hr0]; norm_num [peQPMinimizer_of_nonpos]
    · constructor <;> [dsimp [u]; dsimp [u]]
      · rw [hb_val 0 τ, peQPMinimizer_of_pos H _ (by positivity), hell0 τ, hin_one,
          real_inner_smul_left, real_inner_smul_right, witnessE0_inner_self, smul_smul]
        congr 1; field_simp [hr_pos.ne']; ring
      · rw [hb_val 1 τ, peQPMinimizer_of_pos H _ (by positivity), hell1 τ, hin_one,
          inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left, real_inner_smul_right,
          witnessE0_inner_self, smul_neg, neg_smul, neg_neg, smul_smul]
        congr 1; field_simp [hr_pos.ne']; ring
  have htraj := witnessTraj_isGuided u (φ := φ) (φ' := fun τ ↦ -4 * r τ) hasDerivAt_max_zero_sq
    (fun τ ↦ (hu_vals τ).1) (fun τ ↦ by rw [(hu_vals τ).2]; simp [neg_smul])
  have hloc_qp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2,
      SatisfiesPELocal fθ g witnessVi ω (peAlpha 8 (3 / 4)) () i τ (z τ) (u i τ) ∧
        ∀ v ∈ peQPConstraintSet (peEll g witnessVi () i τ (z τ))
          (peB fθ witnessVi ω 8 (3 / 4) () i τ (z τ)), quadObj H (u i τ) ≤ quadObj H v := by
    intro τ _ i; have hmin := peQPMinimizer_isUniqueMin (H := H) (posDef_one 2) (hfeas τ i)
    refine ⟨?_, hmin.2⟩
    rw [satisfiesPELocal_peAlpha_iff (witnessVi_timePartial i τ (z τ)),
      ← mem_peQPConstraintSet_iff]; exact hmin.1
  have htot0 : peTotalViolation witnessVi 0 (z 0) () = 2 := by
    rw [hz_eq, peTotalViolation_witnessTraj]; dsimp [φ]; norm_num
  have hvanish_hyp : (peTotalViolation witnessVi 0 (z 0) ()) ^ (1 - (3 / 4 : ℝ)) ≤
      8 * (1 - (3 / 4 : ℝ)) * ∫ s in (0 : ℝ)..1, ω s := by
    rw [htot0]; dsimp [ω]; rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num, show (8 : ℝ) * (1 / 4 : ℝ) * 1 = 2 by norm_num]
    have h4 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have hconv := peFiniteHorizonConvergence isOpen_univ (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (3 / 4 : ℝ) ∈ Ioo 0 1) (fun _ _ ↦ zero_le_one) intervalIntegrable_const
    (fun i _ _ y _ ↦ witnessVi_nonneg i 0 y) (fun i s _ y _ ↦ witnessVi_timePartial i s y)
    witnessVi_contDiffOn htraj fun τ hτ i ↦ (hloc_qp τ hτ i).1
  exact ⟨htot0, htraj, hloc_qp, hvanish_hyp, hconv.2 hvanish_hyp⟩

end Witnesses

end

end Papers.arxiv_2609_38133
