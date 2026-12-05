module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RiccatiSplitting
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Probability.LogSobolev.BakryEmery
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Core Definitions and Standing Assumptions for WFR Gradient Flows

This module defines the Euclidean differential operators, Schrödinger potential, strong
log-concavity and smoothness assumptions, WFR Riccati curvature parameters, Wasserstein and
Fisher--Rao gradient-flow PDE operators, and relative Fisher information for `arXiv:2609.18118v1`,
built directly on Mathlib's `gradient` and `InnerProductSpace.laplacian` and `PaperLib`'s
`InformationTheory.jeffreysDiv` and `MeasureTheory.logConcaveMeasure`.

## Main declarations

- **Differential operators and Schrödinger potential**:
  - `Papers.arxiv_2609_18118.hessianPotential`,
    `Papers.arxiv_2609_18118.divVectorField`: Hessian bilinear form $\nabla^2 V(x)$ and
    divergence $\nabla \cdot F(x) = \mathrm{Tr}(DF(x))$ on a finite-dimensional real inner
    product space.
  - `Papers.arxiv_2609_18118.schrodingerKinetic`,
    `Papers.arxiv_2609_18118.schrodingerPotential`: kinetic term
    $R = -\frac{1}{2}\Delta V_\pi + \frac{1}{4}\|\nabla V_\pi\|^2$ and Schrödinger potential
    $\mathcal{H} = R + V_\pi$.
- **Standing regularity and curvature assumptions**:
  - `Papers.arxiv_2609_18118.StrongLogConcaveSmoothPotential`: $\alpha$-strong convexity and
    $L$-smoothness of a $C^2$ potential $V$, with quadratic growth bound
    `Papers.arxiv_2609_18118.StrongLogConcaveSmoothPotential.exists_quad_upper_bound`.
  - `Papers.arxiv_2609_18118.WassersteinLogConcaveAssumptions`: joint curvature and Schrödinger
    potential coercivity conditions on $(V_\pi, V_0)$.
- **WFR curvature parameters**:
  - `Papers.arxiv_2609_18118.wfrCZero`, `Papers.arxiv_2609_18118.wfrRateParam`,
    `Papers.arxiv_2609_18118.wfrAlpha`, `Papers.arxiv_2609_18118.wfrAlphaInfty`: initial
    curvature offset $c_0$, effective curvature rate $r$, continuous WFR modulus $\alpha_t$, and
    asymptotic modulus $\alpha_\infty$.
- **WFR gradient-flow PDEs and relative Fisher information**:
  - `Papers.arxiv_2609_18118.wassersteinFlowOp`,
    `Papers.arxiv_2609_18118.fisherRaoFlowOp`,
    `Papers.arxiv_2609_18118.SolvesWassersteinPDE`,
    `Papers.arxiv_2609_18118.SolvesFisherRaoPDE`,
    `Papers.arxiv_2609_18118.SolvesWFRGradientFlowPDE`: Wasserstein, Fisher--Rao, and combined
    WFR gradient-flow PDE operators and classical solution predicates.
  - `Papers.arxiv_2609_18118.relativeFisherInfo`: relative Fisher information
    $\mathcal{I}(\mu \| \pi) = \int \|\nabla \log(\rho_\mu / \rho_\pi)\|^2\,d\mu$.

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 1 (`Notation`, lines 150–157): $\mathcal{P}_2^{ac}(\mathbb{R}^d)$,
    $\pi \propto e^{-V_\pi}$, and Kullback--Leibler divergence.
  - Section 2 (`\label{eq:WFRpde}`, lines 161–168):
    Wasserstein, Fisher--Rao, and WFR gradient-flow PDEs.
  - Section 3 (`\label{ass:logconcave}`, lines 241–258;
    `\label{theo:logconc}`, lines 317–341): strong log-concavity, $L$-smoothness, Schrödinger
    potential coercivity assumptions, and WFR strong log-concavity modulus $\alpha_t$.
  - Section 4 (`\label{sec:convlogconc}`, lines 494–497): Jeffreys' divergence
    $J(\mu, \pi) = \mathrm{KL}(\mu \| \pi) + \mathrm{KL}(\pi \| \mu)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ODE Set Topology
open scoped ENNReal Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2609_18118

section DifferentialOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second Fréchet derivative bilinear form $\nabla^2 V(x) : E \to_L[ℝ] E \to_L[ℝ] \mathbb{R}$. -/
@[expose] def hessianPotential (V : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ V) x

/-- Definitional unfolding lemma for `hessianPotential`. -/
theorem hessianPotential_def (V : E → ℝ) (x : E) :
    hessianPotential V x = fderiv ℝ (fderiv ℝ V) x :=
  rfl

/-- Pointwise evaluation of `hessianPotential`. -/
@[simp]
theorem hessianPotential_apply (V : E → ℝ) (x u v : E) :
    hessianPotential V x u v = fderiv ℝ (fderiv ℝ V) x u v :=
  rfl

variable [FiniteDimensional ℝ E]

/-- Divergence $\nabla \cdot F(x) = \mathrm{Tr}(DF(x))$ of a vector field $F : E \to E$ on a
finite-dimensional real inner product space. -/
@[expose] def divVectorField (F : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding lemma for `divVectorField`. -/
theorem divVectorField_def (F : E → E) (x : E) :
    divVectorField F x = LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of `divVectorField`. -/
@[simp]
theorem divVectorField_apply (F : E → E) (x : E) :
    divVectorField F x = LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap :=
  rfl

/-- Schrödinger kinetic potential
$R(x) := -\frac{1}{2}\Delta V_\pi(x) + \frac{1}{4}\|\nabla V_\pi(x)\|^2$
arising from Girsanov's theorem along the rescaled Langevin flow. -/
@[expose] def schrodingerKinetic (V_π : E → ℝ) (x : E) : ℝ :=
  -(1 / 2 : ℝ) * Δ V_π x + (1 / 4 : ℝ) * ‖∇ V_π x‖ ^ 2

/-- Definitional unfolding lemma for `schrodingerKinetic`. -/
theorem schrodingerKinetic_def (V_π : E → ℝ) (x : E) :
    schrodingerKinetic V_π x = -(1 / 2 : ℝ) * Δ V_π x + (1 / 4 : ℝ) * ‖∇ V_π x‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `schrodingerKinetic`. -/
@[simp]
theorem schrodingerKinetic_apply (V_π : E → ℝ) (x : E) :
    schrodingerKinetic V_π x = -(1 / 2 : ℝ) * Δ V_π x + (1 / 4 : ℝ) * ‖∇ V_π x‖ ^ 2 :=
  rfl

/-- Full Schrödinger potential $\mathcal{H}(x) := R(x) + V_\pi(x)$ governing path-integral
curvature propagation. -/
@[expose] def schrodingerPotential (V_π : E → ℝ) (x : E) : ℝ :=
  schrodingerKinetic V_π x + V_π x

/-- Definitional unfolding lemma for `schrodingerPotential`. -/
theorem schrodingerPotential_def (V_π : E → ℝ) (x : E) :
    schrodingerPotential V_π x = schrodingerKinetic V_π x + V_π x :=
  rfl

/-- Pointwise evaluation of `schrodingerPotential`. -/
@[simp]
theorem schrodingerPotential_apply (V_π : E → ℝ) (x : E) :
    schrodingerPotential V_π x = schrodingerKinetic V_π x + V_π x :=
  rfl

end DifferentialOperators

section OneDimSpecializations

/-- One-dimensional specialization: `∇ V x = deriv V x` for `V : ℝ → ℝ`. -/
theorem gradient_real_eq_deriv (V : ℝ → ℝ) (x : ℝ) :
    ∇ V x = deriv V x := by
  have h1 : inner ℝ (∇ V x) (1 : ℝ) = fderiv ℝ V x 1 := InnerProductSpace.toDual_symm_apply
  simp only [RCLike.inner_apply, conj_trivial, one_mul] at h1
  exact h1

/-- One-dimensional specialization: `hessianPotential V x 1 1 = deriv (deriv V) x` for
`V : ℝ → ℝ`. -/
theorem hessianPotential_real_one_one (V : ℝ → ℝ) (x : ℝ) :
    hessianPotential V x 1 1 = deriv (deriv V) x := by
  rw [hessianPotential_def]
  have hfn : deriv V = fun y : ℝ ↦ fderiv ℝ V y 1 := by
    ext y; rfl
  rw [hfn]
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ V) x
  · have hcomp :=
      HasFDerivAt.fderiv ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x hd.hasFDerivAt)
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hcomp
    exact h1.symm
  · have hnot : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ fderiv ℝ V y 1) x := by
      intro hdiff
      apply hd
      have heq : fderiv ℝ V =
          fun y : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fderiv ℝ V y 1) := by
        funext y
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [mul_comm]
      rw [heq]
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).differentiableAt.comp x hdiff
    rw [fderiv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnot]
    simp

/-- One-dimensional specialization: `Δ V x = deriv (deriv V) x` for `V : ℝ → ℝ`. -/
theorem laplacian_real_eq_deriv2 (V : ℝ → ℝ) (x : ℝ) :
    Δ V x = deriv (deriv V) x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  have hterm : ∀ i : Fin (Module.finrank ℝ ℝ),
      fderiv ℝ (fderiv ℝ V) x (stdOrthonormalBasis ℝ ℝ i) (stdOrthonormalBasis ℝ ℝ i) =
        deriv (deriv V) x := by
    intro i
    set e : ℝ := stdOrthonormalBasis ℝ ℝ i
    have he_norm : ‖e‖ = 1 := (stdOrthonormalBasis ℝ ℝ).orthonormal.1 i
    have he_sq : e * e = 1 := by
      have h1 : |e| = 1 := by simpa [Real.norm_eq_abs] using he_norm
      nlinarith [sq_abs e]
    have he_eq : e = e • (1 : ℝ) := by simp
    conv_lhs => rw [he_eq]
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, he_sq, one_mul, ← hessianPotential_def, hessianPotential_real_one_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Module.finrank_self, one_nsmul]

end OneDimSpecializations

section StandingAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Assumption 1 (`ass:logconcave`): $V : E \to \mathbb{R}$ is $C^2$, $\alpha$-strongly convex, and
$L$-smooth with $L \ge \alpha > 0$, i.e. $\alpha I \preceq \nabla^2 V(x) \preceq L I$. -/
@[expose] def StrongLogConcaveSmoothPotential (V : E → ℝ) (α L : ℝ) : Prop :=
  0 < α ∧ α ≤ L ∧ ContDiff ℝ 2 V ∧ StrongConvexOn Set.univ α V ∧
    ∀ x v : E, hessianPotential V x v v ≤ L * ‖v‖ ^ 2

/-- Unfolding characterization of `StrongLogConcaveSmoothPotential`. -/
@[simp]
theorem strongLogConcaveSmoothPotential_iff (V : E → ℝ) (α L : ℝ) :
    StrongLogConcaveSmoothPotential V α L ↔
      0 < α ∧ α ≤ L ∧ ContDiff ℝ 2 V ∧ StrongConvexOn Set.univ α V ∧
        ∀ x v : E, hessianPotential V x v v ≤ L * ‖v‖ ^ 2 :=
  Iff.rfl

/-- Construct `StrongLogConcaveSmoothPotential` from two-sided Hessian quadratic bounds
$\alpha \|v\|^2 \le \nabla^2 V(x)[v, v] \le L \|v\|^2$. -/
theorem strongLogConcaveSmoothPotential_of_hessian_bounds {V : E → ℝ} {α L : ℝ}
    (hα : 0 < α) (hαL : α ≤ L) (hV : ContDiff ℝ 2 V)
    (hlower : ∀ x v : E, α * ‖v‖ ^ 2 ≤ hessianPotential V x v v)
    (hupper : ∀ x v : E, hessianPotential V x v v ≤ L * ‖v‖ ^ 2) :
    StrongLogConcaveSmoothPotential V α L :=
  ⟨hα, hαL, hV, MeasureTheory.Measure.strongConvexOn_univ_of_fderiv2_ge hV hlower, hupper⟩

/-- Quadratic upper growth bound $V(x) \le C(1 + \|x\|^2)$ for any $L$-smooth $C^2$ potential. -/
theorem StrongLogConcaveSmoothPotential.exists_quad_upper_bound {V : E → ℝ} {α L : ℝ}
    (hV : StrongLogConcaveSmoothPotential V α L) :
    ∃ C : ℝ, ∀ x : E, V x ≤ C * (1 + ‖x‖ ^ 2) := by
  obtain ⟨hα, hαL, hVc2, _, hupper⟩ := hV
  have hL_nn : 0 ≤ L := le_trans hα.le hαL
  refine ⟨|V 0| + ‖fderiv ℝ V 0‖ + L / 2, fun x ↦ ?_⟩
  have hV1 : Differentiable ℝ V := hVc2.differentiable (by norm_num)
  have hV2 : Differentiable ℝ (fderiv ℝ V) :=
    (hVc2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  let γ : ℝ → E := fun s ↦ s • x
  have hγ (s : ℝ) : HasDerivAt γ x s := by simpa using (hasDerivAt_id s).smul_const x
  let φ : ℝ → ℝ := fun s ↦ V 0 + s * fderiv ℝ V 0 x + (L / 2) * s ^ 2 * ‖x‖ ^ 2 - V (γ s)
  let φ' : ℝ → ℝ := fun s ↦ fderiv ℝ V 0 x + L * s * ‖x‖ ^ 2 - fderiv ℝ V (γ s) x
  let φ'' : ℝ → ℝ := fun s ↦ L * ‖x‖ ^ 2 - hessianPotential V (γ s) x x
  have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ V 0 + r * fderiv ℝ V 0 x) (fderiv ℝ V 0 x) s := by
      simpa using ((hasDerivAt_id s).mul_const (fderiv ℝ V 0 x)).const_add (V 0)
    have hq : HasDerivAt (fun r : ℝ ↦ (L / 2) * r ^ 2 * ‖x‖ ^ 2) (L * s * ‖x‖ ^ 2) s := by
      refine ((((hasDerivAt_id s).pow 2).const_mul (L / 2)).mul_const (‖x‖ ^ 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring
    exact (hlin.add hq).sub ((hV1 (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s))
  have hφ'_deriv (s : ℝ) : HasDerivAt φ' (φ'' s) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ fderiv ℝ V 0 x + L * r * ‖x‖ ^ 2) (L * ‖x‖ ^ 2) s := by
      refine (((hasDerivAt_id s).const_mul L).mul_const (‖x‖ ^ 2) |>.const_add
        (fderiv ℝ V 0 x)).congr_deriv (by simp)
    have hψ' : HasDerivAt (fun r : ℝ ↦ fderiv ℝ V (γ r) x) (hessianPotential V (γ s) x x) s := by
      rw [hessianPotential_def]
      exact (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp_hasDerivAt s
        ((hV2 (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s))
    exact hlin.sub hψ'
  have hφ'_mono : Monotone φ' := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun s _ ↦ (hφ'_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hφ'_deriv s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by rw [(hφ'_deriv s).deriv]; exact sub_nonneg.mpr (hupper (γ s) x)))
        ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  have hφ_mono : MonotoneOn φ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hφ_deriv s).deriv]
        have hs0 : (0 : ℝ) ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        have h0 : φ' 0 = 0 := by simp [φ', γ]
        linarith [hφ'_mono hs0])
  have h1 : φ 0 ≤ φ 1 := hφ_mono self_mem_Ici (zero_le_one : (0 : ℝ) ≤ 1) zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ, γ]
  have hφ1 : φ 1 = V 0 + fderiv ℝ V 0 x + (L / 2) * ‖x‖ ^ 2 - V x := by simp [φ, γ]
  have hfx : fderiv ℝ V 0 x ≤ ‖fderiv ℝ V 0‖ * ‖x‖ :=
    (Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm _ x)
  have hx_le : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
    rcases le_or_gt ‖x‖ 1 with hx1 | hx1
    · linarith [sq_nonneg ‖x‖]
    · nlinarith
  nlinarith [le_abs_self (V 0), abs_nonneg (V 0), norm_nonneg (fderiv ℝ V 0), sq_nonneg ‖x‖]

/-- Assumptions 1 and 2 (`ass:logconcave` and `ass:WLC`): target potential $V_\pi$ is
$\alpha_\pi$-strongly convex and $L_\pi$-smooth, initial potential $V_0$ is $\alpha_0$-strongly
convex and $L_0$-smooth, $V_0 - \frac{1+\delta}{2} V_\pi$ is $\alpha_d$-strongly convex for some
$0 < \delta < 1$, and the Schrödinger potential $\mathcal{H} = R + V_\pi$ is $C^2$ and
$\alpha_h$-strongly convex. -/
@[expose] def WassersteinLogConcaveAssumptions [FiniteDimensional ℝ E] (V_π V_0 : E → ℝ)
    (α_π L_π α_0 L_0 δ α_d α_h : ℝ) : Prop :=
  StrongLogConcaveSmoothPotential V_π α_π L_π ∧
    StrongLogConcaveSmoothPotential V_0 α_0 L_0 ∧
    0 < δ ∧ δ < 1 ∧
    0 < α_d ∧ StrongConvexOn Set.univ α_d (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x) ∧
    0 < α_h ∧ ContDiff ℝ 2 (schrodingerPotential V_π) ∧
      StrongConvexOn Set.univ α_h (schrodingerPotential V_π)

/-- Unfolding characterization of `WassersteinLogConcaveAssumptions`. -/
@[simp]
theorem wassersteinLogConcaveAssumptions_iff [FiniteDimensional ℝ E] (V_π V_0 : E → ℝ)
    (α_π L_π α_0 L_0 δ α_d α_h : ℝ) :
    WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h ↔
      StrongLogConcaveSmoothPotential V_π α_π L_π ∧
        StrongLogConcaveSmoothPotential V_0 α_0 L_0 ∧
        0 < δ ∧ δ < 1 ∧
        0 < α_d ∧ StrongConvexOn Set.univ α_d (fun x ↦ V_0 x - ((1 + δ) / 2) * V_π x) ∧
        0 < α_h ∧ ContDiff ℝ 2 (schrodingerPotential V_π) ∧
          StrongConvexOn Set.univ α_h (schrodingerPotential V_π) :=
  Iff.rfl

end StandingAssumptions

section WFRCurvatureParameters

/-- Initial curvature offset $c_0 = \alpha_d + \frac{\delta}{2}\alpha_\pi$. -/
@[expose] def wfrCZero (α_d δ α_π : ℝ) : ℝ :=
  α_d + (δ / 2) * α_π

/-- Definitional unfolding lemma for `wfrCZero`. -/
theorem wfrCZero_def (α_d δ α_π : ℝ) :
    wfrCZero α_d δ α_π = α_d + (δ / 2) * α_π :=
  rfl

/-- Effective WFR Riccati rate parameter $r = \frac{\alpha_\pi}{2} + (\alpha_h - L_\pi)$. -/
@[expose] def wfrRateParam (α_π α_h L_π : ℝ) : ℝ :=
  α_π / 2 + (α_h - L_π)

/-- Definitional unfolding lemma for `wfrRateParam`. -/
theorem wfrRateParam_def (α_π α_h L_π : ℝ) :
    wfrRateParam α_π α_h L_π = α_π / 2 + (α_h - L_π) :=
  rfl

/-- Positivity of `wfrRateParam` in the negative curvature-deficit regime when
$b^2 = (L_\pi - \alpha_h) / 2 < \alpha_\pi / 4$. -/
theorem wfrRateParam_pos_of_lt {α_π α_h L_π : ℝ} (_hα_π : 0 < α_π) (_hη : α_h - L_π < 0)
    (hb : (L_π - α_h) / 2 < α_π / 4) :
    0 < wfrRateParam α_π α_h L_π := by
  rw [wfrRateParam_def]
  linarith

/-- Positivity of `wfrRateParam` when $\alpha_h - L_\pi \ge 0$ and $\alpha_\pi > 0$. -/
theorem wfrRateParam_pos_of_nonneg {α_π α_h L_π : ℝ} (hα_π : 0 < α_π) (hη : 0 ≤ α_h - L_π) :
    0 < wfrRateParam α_π α_h L_π := by
  rw [wfrRateParam_def]
  linarith

/-- Continuous WFR strong log-concavity modulus $\alpha_t = \frac{\alpha_\pi}{2} + c_t$ at
time $t \ge 0$, where $c_t$ solves $\dot{c}_t = -2c_t^2 - c_t + r$ from $c_0$. -/
@[expose] def wfrAlpha (α_π α_d δ α_h L_π t : ℝ) : ℝ :=
  α_π / 2 + riccatiSplitSol (wfrRateParam α_π α_h L_π) (wfrCZero α_d δ α_π) t

/-- Definitional unfolding lemma for `wfrAlpha`. -/
theorem wfrAlpha_def (α_π α_d δ α_h L_π t : ℝ) :
    wfrAlpha α_π α_d δ α_h L_π t =
      α_π / 2 + riccatiSplitSol (wfrRateParam α_π α_h L_π) (wfrCZero α_d δ α_π) t :=
  rfl

/-- Asymptotic limit $\alpha_\infty = \frac{\alpha_\pi}{2} + c_\infty$ of the WFR strong
log-concavity modulus as $t \to \infty$. -/
@[expose] def wfrAlphaInfty (α_π α_h L_π : ℝ) : ℝ :=
  α_π / 2 + riccatiSplitSolInfty (wfrRateParam α_π α_h L_π)

/-- Definitional unfolding lemma for `wfrAlphaInfty`. -/
theorem wfrAlphaInfty_def (α_π α_h L_π : ℝ) :
    wfrAlphaInfty α_π α_h L_π = α_π / 2 + riccatiSplitSolInfty (wfrRateParam α_π α_h L_π) :=
  rfl

/-- Strict lower bound $\alpha_t > \alpha_\pi / 2$ for all $t \ge 0$ when $c_0 > 0$ and
$r > 0$. -/
theorem half_mul_lt_wfrAlpha {α_π α_d δ α_h L_π t : ℝ} (hc₀ : 0 < wfrCZero α_d δ α_π)
    (hr : 0 < wfrRateParam α_π α_h L_π) (ht : 0 ≤ t) :
    α_π / 2 < wfrAlpha α_π α_d δ α_h L_π t := by
  rw [wfrAlpha_def]
  linarith [riccatiSplitSol_pos hc₀ hr ht]

/-- Strict lower bound $\alpha_\infty > \alpha_\pi / 2$ whenever $r > 0$. -/
theorem half_mul_lt_wfrAlphaInfty {α_π α_h L_π : ℝ} (hr : 0 < wfrRateParam α_π α_h L_π) :
    α_π / 2 < wfrAlphaInfty α_π α_h L_π := by
  rw [wfrAlphaInfty_def]
  linarith [riccatiSplitSolInfty_pos hr]

/-- Asymptotic convergence $\lim_{t \to \infty} \alpha_t = \alpha_\infty$ when $c_0 > 0$ and
$r > 0$. -/
theorem tendsto_wfrAlpha_atTop {α_π α_d δ α_h L_π : ℝ} (hc₀ : 0 < wfrCZero α_d δ α_π)
    (hr : 0 < wfrRateParam α_π α_h L_π) :
    Tendsto (wfrAlpha α_π α_d δ α_h L_π) atTop (𝓝 (wfrAlphaInfty α_π α_h L_π)) := by
  have h1 := tendsto_const_nhds (x := α_π / 2) |>.add
    (tendsto_riccatiSplitSol_atTop hc₀ hr)
  refine (Filter.tendsto_congr fun t ↦ ?_).mp h1
  rfl

/-- Riccati differential equation for `wfrAlpha` on $[0, \infty)$:
$\frac{d}{dt} \alpha_t = -2(\alpha_t - \frac{\alpha_\pi}{2})^2
- (\alpha_t - \frac{\alpha_\pi}{2}) + r$. -/
theorem hasDerivAt_wfrAlpha {α_π α_d δ α_h L_π t : ℝ} (hc₀ : 0 < wfrCZero α_d δ α_π)
    (hr : 0 < wfrRateParam α_π α_h L_π) (ht : 0 ≤ t) :
    HasDerivAt (wfrAlpha α_π α_d δ α_h L_π)
      (-2 * (wfrAlpha α_π α_d δ α_h L_π t - α_π / 2) ^ 2 -
        (wfrAlpha α_π α_d δ α_h L_π t - α_π / 2) + wfrRateParam α_π α_h L_π) t := by
  have hd := (hasDerivAt_riccatiSplitSol hc₀ hr ht).const_add (α_π / 2)
  convert hd using 1
  · ext x; rfl
  · rw [wfrAlpha_def]; ring

/-- Eventual strict positivity of every substep of the sequential Lie--Trotter W--FR curvature
recursion for all sufficiently large $N$. -/
theorem eventually_wfrSplitIter_pos {α_π α_h L_π c₀ t : ℝ} (hα_π : 0 < α_π) (hc₀ : 0 < c₀)
    (ht : 0 ≤ t) (hη : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4) :
    ∀ᶠ N : ℕ in atTop, ∀ k < N,
      0 < riccatiSplitIter (t / (N : ℝ)) α_π (α_h - L_π) c₀ k ∧
      0 < riccatiSplitWSubstep (t / (N : ℝ)) (α_h - L_π)
        (riccatiSplitIter (t / (N : ℝ)) α_π (α_h - L_π) c₀ k) :=
  eventually_riccatiSplitIter_pos hα_π hc₀ ht (fun hlt ↦ by linarith [hη hlt])

/-- Convergence of the $N$-step sequential Lie--Trotter W--FR curvature recursion with step size
$t / N$ to the continuous WFR curvature excess $\alpha_t - \alpha_\pi / 2$. -/
theorem tendsto_wfrSplitIter {α_π α_d δ α_h L_π t : ℝ} (hα_π : 0 < α_π)
    (hc₀ : 0 < wfrCZero α_d δ α_π) (ht : 0 ≤ t)
    (hη : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4) :
    Tendsto (fun N : ℕ ↦ riccatiSplitIter (t / (N : ℝ)) α_π (α_h - L_π) (wfrCZero α_d δ α_π) N)
      atTop (𝓝 (wfrAlpha α_π α_d δ α_h L_π t - α_π / 2)) := by
  have hlim := tendsto_riccatiSplitIter hα_π hc₀ ht (fun hlt ↦ by linarith [hη hlt])
  convert hlim using 2
  rw [wfrAlpha_def, wfrRateParam_def]
  ring

end WFRCurvatureParameters

section WassersteinAndWFRFlows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Wasserstein gradient-flow PDE operator
$f_{\mathrm{W}}(\rho)(x) := \nabla \cdot (\rho(x) \nabla (\log \rho(x) + V_\pi(x)))$,
which equals $\nabla \cdot (\rho \nabla \log(\rho / \pi))$ when $\pi \propto e^{-V_\pi}$. -/
@[expose] def wassersteinFlowOp (V_π : E → ℝ) (ρ : E → ℝ) (x : E) : ℝ :=
  divVectorField (fun y ↦ ρ y • ∇ (fun z ↦ Real.log (ρ z) + V_π z) y) x

/-- Definitional unfolding lemma for `wassersteinFlowOp`. -/
theorem wassersteinFlowOp_def (V_π : E → ℝ) (ρ : E → ℝ) (x : E) :
    wassersteinFlowOp V_π ρ x =
      divVectorField (fun y ↦ ρ y • ∇ (fun z ↦ Real.log (ρ z) + V_π z) y) x :=
  rfl

/-- Classical solution predicate for the Wasserstein gradient-flow PDE
$\partial_t \rho_t(x) = f_{\mathrm{W}}(\rho_t)(x)$ for $t \ge 0$. -/
@[expose] def SolvesWassersteinPDE (V_π : E → ℝ) (ρ : ℝ → E → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : E, HasDerivAt (fun s : ℝ ↦ ρ s x) (wassersteinFlowOp V_π (ρ t) x) t

/-- Unfolding characterization of `SolvesWassersteinPDE`. -/
@[simp]
theorem solvesWassersteinPDE_iff (V_π : E → ℝ) (ρ : ℝ → E → ℝ) :
    SolvesWassersteinPDE V_π ρ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x : E,
        HasDerivAt (fun s : ℝ ↦ ρ s x) (wassersteinFlowOp V_π (ρ t) x) t :=
  Iff.rfl

/-- Relative Fisher information
$\mathcal{I}(\mu \| \pi) := \int \|\nabla \log(\rho_\mu / \rho_\pi)\|^2\,d\mu$. -/
@[expose] def relativeFisherInfo [MeasurableSpace E] (μ : Measure E) (ρ_μ ρ_π : E → ℝ) : ℝ :=
  ∫ x : E, ‖∇ (fun y : E ↦ Real.log (ρ_μ y / ρ_π y)) x‖ ^ 2 ∂μ

/-- Definitional unfolding lemma for `relativeFisherInfo`. -/
theorem relativeFisherInfo_def [MeasurableSpace E] (μ : Measure E) (ρ_μ ρ_π : E → ℝ) :
    relativeFisherInfo μ ρ_μ ρ_π =
      ∫ x : E, ‖∇ (fun y : E ↦ Real.log (ρ_μ y / ρ_π y)) x‖ ^ 2 ∂μ :=
  rfl

end WassersteinAndWFRFlows

section FisherRaoAndCombinedFlows

/-- Fisher--Rao gradient-flow PDE operator
$f_{\mathrm{FR}}(\rho)(x) := -\rho(x) \bigl(\log \frac{\rho(x)}{\pi(x)}
- \mathbb{E}_\rho[\log \frac{\rho}{\pi}]\bigr)$ with $\pi = \mathrm{logConcaveDensity}(V_\pi)$. -/
@[expose] def fisherRaoFlowOp {E : Type*} [MeasureSpace E] (V_π : E → ℝ) (ρ : E → ℝ) (x : E) : ℝ :=
  -ρ x * (Real.log (ρ x / logConcaveDensity V_π x) -
    ∫ y : E, Real.log (ρ y / logConcaveDensity V_π y) * ρ y ∂volume)

/-- Definitional unfolding lemma for `fisherRaoFlowOp`. -/
theorem fisherRaoFlowOp_def {E : Type*} [MeasureSpace E] (V_π : E → ℝ) (ρ : E → ℝ) (x : E) :
    fisherRaoFlowOp V_π ρ x =
      -ρ x * (Real.log (ρ x / logConcaveDensity V_π x) -
        ∫ y : E, Real.log (ρ y / logConcaveDensity V_π y) * ρ y ∂volume) :=
  rfl

/-- Classical solution predicate for the Fisher--Rao gradient-flow PDE
$\partial_t \rho_t(x) = f_{\mathrm{FR}}(\rho_t)(x)$ for $t \ge 0$. -/
@[expose] def SolvesFisherRaoPDE {E : Type*} [MeasureSpace E] (V_π : E → ℝ) (ρ : ℝ → E → ℝ) :
    Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : E, HasDerivAt (fun s : ℝ ↦ ρ s x) (fisherRaoFlowOp V_π (ρ t) x) t

/-- Unfolding characterization of `SolvesFisherRaoPDE`. -/
@[simp]
theorem solvesFisherRaoPDE_iff {E : Type*} [MeasureSpace E] (V_π : E → ℝ) (ρ : ℝ → E → ℝ) :
    SolvesFisherRaoPDE V_π ρ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x : E,
        HasDerivAt (fun s : ℝ ↦ ρ s x) (fisherRaoFlowOp V_π (ρ t) x) t :=
  Iff.rfl

/-- Classical solution predicate for the Wasserstein--Fisher--Rao gradient-flow PDE
$\partial_t \rho_t(x) = f_{\mathrm{W}}(\rho_t)(x) + f_{\mathrm{FR}}(\rho_t)(x)$ for $t \ge 0$. -/
@[expose] def SolvesWFRGradientFlowPDE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] (V_π : E → ℝ) (ρ : ℝ → E → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : E,
    HasDerivAt (fun s : ℝ ↦ ρ s x)
      (wassersteinFlowOp V_π (ρ t) x + fisherRaoFlowOp V_π (ρ t) x) t

/-- Unfolding characterization of `SolvesWFRGradientFlowPDE`. -/
@[simp]
theorem solvesWFRGradientFlowPDE_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] (V_π : E → ℝ) (ρ : ℝ → E → ℝ) :
    SolvesWFRGradientFlowPDE V_π ρ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x : E,
        HasDerivAt (fun s : ℝ ↦ ρ s x)
          (wassersteinFlowOp V_π (ρ t) x + fisherRaoFlowOp V_π (ρ t) x) t :=
  Iff.rfl

/-- Forward Kullback--Leibler divergence is bounded above by canonical
`InformationTheory.jeffreysDiv` whenever Jeffreys' divergence is finite (`≠ ⊤`). -/
theorem toReal_klDiv_le_toReal_jeffreysDiv {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (hJ : InformationTheory.jeffreysDiv μ ν ≠ ⊤) :
    (InformationTheory.klDiv μ ν).toReal ≤ (InformationTheory.jeffreysDiv μ ν).toReal := by
  have h1 : InformationTheory.klDiv μ ν ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (InformationTheory.jeffreysDiv_def μ ν ▸ hJ)).1
  have h2 : InformationTheory.klDiv ν μ ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (InformationTheory.jeffreysDiv_def μ ν ▸ hJ)).2
  rw [InformationTheory.jeffreysDiv_def, ENNReal.toReal_add h1 h2]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

end FisherRaoAndCombinedFlows

end Papers.arxiv_2609_18118

end

end
