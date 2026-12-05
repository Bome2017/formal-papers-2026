module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Irina Tezaur, "On the
   role of relaxation and acceleration in the non-overlapping Schwarz alternating method for
   coupling", arXiv:2603.17143 (v1), https://arxiv.org/abs/2603.17143. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging

/-!
# Non-Overlapping Dirichlet--Neumann Schwarz Coupling and Fixed-Point Reformulation

This module formalizes Section 2.1--2.3 of Giulia Sambataro and Irina Tezaur, *On the role of
relaxation and acceleration in the non-overlapping Schwarz alternating method for coupling*
(`arXiv:2603.17143v1`), under standard Lean axioms: non-conforming and conforming DtN/NtD Schwarz
interface operators, their canonical coercive elliptic variational realization on real Hilbert
spaces, classical Krasnoselskii relaxation and trajectory equivalence between the coupled subdomain
and interface-only schemes, interface stopping criteria, and the additive Schwarz augmented-state
fixed-point formulation.

## Main declarations

* `Papers.«arxiv-2603.17143».nonconfTrace`, `Papers.«arxiv-2603.17143».schwarzInterfaceOp`,
  `Papers.«arxiv-2603.17143».conformingSchwarzOp`,
  `Papers.«arxiv-2603.17143».trace_neuSolve_eq_schwarzInterfaceOp`,
  `Papers.«arxiv-2603.17143».isFixedPt_conformingSchwarzOp_iff_transmission`.
* `Papers.«arxiv-2603.17143».ellipticNeumannSol`, `Papers.«arxiv-2603.17143».ellipticNtD`,
  `Papers.«arxiv-2603.17143».ellipticNtDLinear`, `Papers.«arxiv-2603.17143».ellipticSchwarzOp`,
  `Papers.«arxiv-2603.17143».ellipticSchwarzLinearPart`,
  `Papers.«arxiv-2603.17143».ellipticSchwarzOp_eq_affine`,
  `Papers.«arxiv-2603.17143».isFixedPt_ellipticSchwarzOp_iff_coupled_variational`,
  `Papers.«arxiv-2603.17143».exists_nontrivial_ellipticSchwarzOp_planeL2`,
  `Papers.«arxiv-2603.17143».exists_semicoercive_ellipticSchwarzOp_planeDiffForm`.
* `Papers.«arxiv-2603.17143».relaxedSchwarzOp`,
  `Papers.«arxiv-2603.17143».alg1_trajectory_iff_alg2_trajectory`,
  `Papers.«arxiv-2603.17143».alg2_trajectory_eq_iterate`,
  `Papers.«arxiv-2603.17143».isFixedPt_relaxedSchwarzOp_iff`.
* `Papers.«arxiv-2603.17143».interfaceAbsError`, `Papers.«arxiv-2603.17143».interfaceRelError`,
  `Papers.«arxiv-2603.17143».interfaceAbsError_eq_zero_iff`,
  `Papers.«arxiv-2603.17143».interfaceRelError_eq_zero_iff`,
  `Papers.«arxiv-2603.17143».interfaceAbsError_eq_of_traces`,
  `Papers.«arxiv-2603.17143».interfaceRelError_eq_of_traces`.
* `Papers.«arxiv-2603.17143».additiveSchwarzAugOp`,
  `Papers.«arxiv-2603.17143».two_step_recurrence_iff_additiveSchwarzAugOp`,
  `Papers.«arxiv-2603.17143».isFixedPt_additiveSchwarzAugOp_iff`,
  `Papers.«arxiv-2603.17143».isFixedPt_additiveSchwarzAugOp_iff_of_ne_zero`.

## Source correspondence

* Section 2.1--2.2 (`\label{sec:non_ovl}`, `\label{sec:classic_DirNeu}`, `\eqref{eq:spaces}`,
  `\eqref{eq:loc_pb}`, `Algorithm 1` `\label{alg:DN_relax}`, `\eqref{eq:error_def}`):
  `nonconfTrace`, `coupledStep_transmission`, `ellipticNeumannSol`, `ellipticNtD`,
  `ellipticSchwarzOp`, `interfaceAbsError`, `interfaceRelError`.
* Section 2.3 (`\label{sec:fixed_point}`, `\eqref{eq:DtN_NtD}`, `\eqref{eq:fixed_point_relax}`,
  `\eqref{eq:fixed_point_operator}`, `\eqref{eq:fp_general}`, `Algorithm 2`
  `\label{alg:DN_relax_fixed_point}`, `Remark 3` `\label{remark:additive_fp}`,
  `\eqref{eq:two_step_update}`, `\eqref{eq:augmented_operator}`): `schwarzInterfaceOp`,
  `conformingSchwarzOp`, `relaxedSchwarzOp`, `alg1_trajectory_iff_alg2_trajectory`,
  `additiveSchwarzAugOp`, `two_step_recurrence_iff_additiveSchwarzAugOp`,
  `isFixedPt_additiveSchwarzAugOp_iff`.
-/

public section

namespace Papers.arxiv_2603_17143

open scoped InnerProductSpace

/-! ### Non-conforming and conforming DtN/NtD Schwarz interface operators -/

section GeneralInterfaceOp

/-- Composed non-conforming trace map $\gamma_j^i(u_j) = \Pi_{ij}(\gamma_j(u_j))$ projecting a
subdomain trace from $U_2$ onto $U_1$. -/
def nonconfTrace {V₂ U₁ U₂ : Type*} (P₁₂ : U₂ → U₁) (γ₂ : V₂ → U₂) (u₂ : V₂) : U₁ := P₁₂ (γ₂ u₂)

theorem nonconfTrace_def {V₂ U₁ U₂ : Type*} (P₁₂ : U₂ → U₁) (γ₂ : V₂ → U₂) :
    nonconfTrace P₁₂ γ₂ = fun u₂ ↦ P₁₂ (γ₂ u₂) := by rfl

@[simp, grind =] theorem nonconfTrace_apply {V₂ U₁ U₂ : Type*} (P₁₂ : U₂ → U₁) (γ₂ : V₂ → U₂)
    (u₂ : V₂) : nonconfTrace P₁₂ γ₂ u₂ = P₁₂ (γ₂ u₂) := by rfl

/-- General non-overlapping Dirichlet--Neumann Schwarz interface operator
$T(g) = \Upsilon(-\Pi_{21}(\Lambda(\Pi_{12}(g))))$ coupling a trace transfer
$P_{12} : U_2 \to U_1$, a Dirichlet-to-Neumann map $\Lambda : U_1 \to F_1$, a dual flux transfer
$P_{21} : F_1 \to F_2$, and a Neumann-to-Dirichlet map $\Upsilon : F_2 \to U_2$. -/
def schwarzInterfaceOp {U₁ U₂ F₁ F₂ : Type*} [Neg F₂]
    (P₁₂ : U₂ → U₁) (Λ : U₁ → F₁) (P₂₁ : F₁ → F₂) (Υ : F₂ → U₂) (g : U₂) : U₂ :=
  Υ (-(P₂₁ (Λ (P₁₂ g))))

theorem schwarzInterfaceOp_def {U₁ U₂ F₁ F₂ : Type*} [Neg F₂]
    (P₁₂ : U₂ → U₁) (Λ : U₁ → F₁) (P₂₁ : F₁ → F₂) (Υ : F₂ → U₂) :
    schwarzInterfaceOp P₁₂ Λ P₂₁ Υ = fun g ↦ Υ (-(P₂₁ (Λ (P₁₂ g)))) := by rfl

@[simp, grind =] theorem schwarzInterfaceOp_apply {U₁ U₂ F₁ F₂ : Type*} [Neg F₂]
    (P₁₂ : U₂ → U₁) (Λ : U₁ → F₁) (P₂₁ : F₁ → F₂) (Υ : F₂ → U₂) (g : U₂) :
    schwarzInterfaceOp P₁₂ Λ P₂₁ Υ g = Υ (-(P₂₁ (Λ (P₁₂ g)))) := by rfl

/-- Conforming-interface Dirichlet--Neumann Schwarz operator $T(g) = \Upsilon(-\Lambda(g))$ when
both subdomains share a common trace space $U$ and flux space $F$. -/
def conformingSchwarzOp {U F : Type*} [Neg F] (Λ : U → F) (Υ : F → U) (g : U) : U := Υ (-Λ g)

theorem conformingSchwarzOp_def {U F : Type*} [Neg F] (Λ : U → F) (Υ : F → U) :
    conformingSchwarzOp Λ Υ = fun g ↦ Υ (-Λ g) := by rfl

@[simp, grind =] theorem conformingSchwarzOp_apply {U F : Type*} [Neg F] (Λ : U → F) (Υ : F → U)
    (g : U) : conformingSchwarzOp Λ Υ g = Υ (-Λ g) := by rfl

/-- When both interface transfer maps are `id`, `schwarzInterfaceOp` reduces to
`conformingSchwarzOp`. -/
@[simp] theorem schwarzInterfaceOp_id {U F : Type*} [Neg F] (Λ : U → F) (Υ : F → U) :
    schwarzInterfaceOp id Λ id Υ = conformingSchwarzOp Λ Υ := by rfl

/-- If `Λ` evaluates the normal flux `Ψ₁` of `dirSolve` and `Υ` evaluates the interface trace `γ₂`
of `neuSolve`, then the sequential Dirichlet--Neumann step produces trace
`schwarzInterfaceOp P₁₂ Λ P₂₁ Υ g`. -/
theorem trace_neuSolve_eq_schwarzInterfaceOp {V₁ V₂ U₁ U₂ F₁ F₂ : Type*} [Neg F₂]
    {P₁₂ : U₂ → U₁} {Λ : U₁ → F₁} {P₂₁ : F₁ → F₂} {Υ : F₂ → U₂}
    {Ψ₁ : V₁ → F₁} {γ₂ : V₂ → U₂} {dirSolve : U₁ → V₁} {neuSolve : F₂ → V₂}
    (hΛ : ∀ φ, Λ φ = Ψ₁ (dirSolve φ)) (hΥ : ∀ ψ, Υ ψ = γ₂ (neuSolve ψ)) (g : U₂) :
    γ₂ (neuSolve (-(P₂₁ (Ψ₁ (dirSolve (P₁₂ g)))))) = schwarzInterfaceOp P₁₂ Λ P₂₁ Υ g := by
  rw [schwarzInterfaceOp_apply, hΛ, hΥ]

/-- Transmission properties of one sequential Dirichlet--Neumann subdomain cycle:
`u₁ = dirSolve (P₁₂ g)` matches `P₁₂ g`, `u₂ = neuSolve (-(P₂₁ (Ψ₁ u₁)))` matches
`-(P₂₁ (Ψ₁ u₁))`, and `γ₂ u₂` equals `schwarzInterfaceOp P₁₂ Λ P₂₁ Υ g`. -/
theorem coupledStep_transmission {V₁ V₂ U₁ U₂ F₁ F₂ : Type*} [Neg F₂]
    {P₁₂ : U₂ → U₁} {Λ : U₁ → F₁} {P₂₁ : F₁ → F₂} {Υ : F₂ → U₂}
    {γ₁ : V₁ → U₁} {Ψ₁ : V₁ → F₁} {γ₂ : V₂ → U₂} {Ψ₂ : V₂ → F₂}
    {dirSolve : U₁ → V₁} {neuSolve : F₂ → V₂}
    (hDirTrace : ∀ φ, γ₁ (dirSolve φ) = φ) (hΛ : ∀ φ, Λ φ = Ψ₁ (dirSolve φ))
    (hNeuFlux : ∀ ψ, Ψ₂ (neuSolve ψ) = ψ) (hΥ : ∀ ψ, Υ ψ = γ₂ (neuSolve ψ)) (g : U₂) :
    γ₁ (dirSolve (P₁₂ g)) = P₁₂ g ∧
      Ψ₂ (neuSolve (-(P₂₁ (Ψ₁ (dirSolve (P₁₂ g)))))) = -(P₂₁ (Ψ₁ (dirSolve (P₁₂ g)))) ∧
      γ₂ (neuSolve (-(P₂₁ (Ψ₁ (dirSolve (P₁₂ g)))))) = schwarzInterfaceOp P₁₂ Λ P₂₁ Υ g :=
  ⟨hDirTrace (P₁₂ g), hNeuFlux _, trace_neuSolve_eq_schwarzInterfaceOp hΛ hΥ g⟩

/-- Conforming transmission compatibility characterization: `g : U` is a fixed point of
`conformingSchwarzOp Λ Υ` if and only if `u₁ = dirSolve g` and `u₂ = neuSolve (-Ψ₁ u₁)` satisfy
trace continuity `γ₁ u₁ = g`, `γ₂ u₂ = g`, and normal flux balance `Ψ₂ u₂ = -Ψ₁ u₁`. -/
theorem isFixedPt_conformingSchwarzOp_iff_transmission {V₁ V₂ U F : Type*} [Neg F]
    {Λ : U → F} {Υ : F → U} {γ₁ : V₁ → U} {Ψ₁ : V₁ → F} {γ₂ : V₂ → U} {Ψ₂ : V₂ → F}
    {dirSolve : U → V₁} {neuSolve : F → V₂}
    (hDirTrace : ∀ φ, γ₁ (dirSolve φ) = φ) (hΛ : ∀ φ, Λ φ = Ψ₁ (dirSolve φ))
    (hNeuFlux : ∀ ψ, Ψ₂ (neuSolve ψ) = ψ) (hΥ : ∀ ψ, Υ ψ = γ₂ (neuSolve ψ)) (g : U) :
    Function.IsFixedPt (conformingSchwarzOp Λ Υ) g ↔
      γ₁ (dirSolve g) = g ∧ γ₂ (neuSolve (-Ψ₁ (dirSolve g))) = g ∧
        Ψ₂ (neuSolve (-Ψ₁ (dirSolve g))) = -Ψ₁ (dirSolve g) := by
  have htrace : γ₂ (neuSolve (-Ψ₁ (dirSolve g))) = conformingSchwarzOp Λ Υ g := by
    rw [conformingSchwarzOp_apply, hΛ, hΥ]
  exact ⟨fun hg ↦ ⟨hDirTrace g, htrace.trans hg.eq, hNeuFlux _⟩,
    fun ⟨_, hg₂, _⟩ ↦ htrace.symm.trans hg₂⟩

/-- At any fixed point `g` of `conformingSchwarzOp Λ Υ`, the associated subdomain solutions
`u₁ = dirSolve g` and `u₂ = neuSolve (-Ψ₁ u₁)` have matching interface traces `γ₁ u₁ = γ₂ u₂` and
vanishing net outward normal flux `Ψ₁ u₁ + Ψ₂ u₂ = 0`. -/
theorem conformingSchwarzOp_trace_and_flux_eq_of_isFixedPt {V₁ V₂ U F : Type*} [AddGroup F]
    {Λ : U → F} {Υ : F → U} {γ₁ : V₁ → U} {Ψ₁ : V₁ → F} {γ₂ : V₂ → U} {Ψ₂ : V₂ → F}
    {dirSolve : U → V₁} {neuSolve : F → V₂}
    (hDirTrace : ∀ φ, γ₁ (dirSolve φ) = φ) (hΛ : ∀ φ, Λ φ = Ψ₁ (dirSolve φ))
    (hNeuFlux : ∀ ψ, Ψ₂ (neuSolve ψ) = ψ) (hΥ : ∀ ψ, Υ ψ = γ₂ (neuSolve ψ))
    {g : U} (hg : Function.IsFixedPt (conformingSchwarzOp Λ Υ) g) :
    γ₁ (dirSolve g) = γ₂ (neuSolve (-Ψ₁ (dirSolve g))) ∧
      Ψ₁ (dirSolve g) + Ψ₂ (neuSolve (-Ψ₁ (dirSolve g))) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ :=
    (isFixedPt_conformingSchwarzOp_iff_transmission hDirTrace hΛ hNeuFlux hΥ g).mp hg
  exact ⟨h₁.trans h₂.symm, by rw [h₃, add_neg_cancel]⟩

end GeneralInterfaceOp

/-! ### Canonical coercive elliptic variational realization -/

section EllipticVariational

open ContinuousLinearMap

section NeumannSubproblem

variable {E₂ U₂ : Type*}
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
  {a₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ} (ha₂ : IsCoercive a₂) (γ₂ : E₂ →L[ℝ] U₂)

/-- Lax--Milgram solution `u₂ : E₂` of the inhomogeneous Neumann subdomain variational problem
`∀ v₂ : E₂, a₂ u₂ v₂ = ℓ₂ v₂ + ψ (γ₂ v₂)` for coercive `a₂`, load `ℓ₂`, and flux `ψ`. -/
noncomputable def ellipticNeumannSol (ℓ₂ : StrongDual ℝ E₂) (ψ : StrongDual ℝ U₂) : E₂ :=
  ha₂.solutionOfFunctional (ℓ₂ + ψ.comp γ₂)

theorem ellipticNeumannSol_def (ℓ₂ : StrongDual ℝ E₂) :
    ellipticNeumannSol ha₂ γ₂ ℓ₂ = fun ψ ↦ ha₂.solutionOfFunctional (ℓ₂ + ψ.comp γ₂) := by rfl

@[simp, grind =] theorem ellipticNeumannSol_apply (ℓ₂ : StrongDual ℝ E₂) (ψ : StrongDual ℝ U₂) :
    ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ = ha₂.solutionOfFunctional (ℓ₂ + ψ.comp γ₂) := by rfl

/-- Variational identity satisfied by `ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ` on all `v₂ : E₂`. -/
theorem apply_ellipticNeumannSol (ℓ₂ : StrongDual ℝ E₂) (ψ : StrongDual ℝ U₂) (v₂ : E₂) :
    a₂ (ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ) v₂ = ℓ₂ v₂ + ψ (γ₂ v₂) := by
  rw [ellipticNeumannSol_apply]; exact ha₂.apply_solutionOfFunctional_eq (ℓ₂ + ψ.comp γ₂) v₂

/-- Variational uniqueness characterization of `ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ`. -/
theorem eq_ellipticNeumannSol_iff (ℓ₂ : StrongDual ℝ E₂) (ψ : StrongDual ℝ U₂) {u₂ : E₂} :
    u₂ = ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ ↔ ∀ v₂ : E₂, a₂ u₂ v₂ = ℓ₂ v₂ + ψ (γ₂ v₂) := by
  refine ⟨fun h v₂ ↦ h ▸ apply_ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ v₂, fun h ↦ ?_⟩
  rw [ellipticNeumannSol_apply]; exact ha₂.eq_solutionOfFunctional fun v₂ ↦ h v₂

/-- Unique solvability of the Neumann subdomain variational problem for any `ℓ₂` and `ψ`. -/
theorem existsUnique_ellipticNeumannSol (ha₂ : IsCoercive a₂) (γ₂ : E₂ →L[ℝ] U₂)
    (ℓ₂ : StrongDual ℝ E₂) (ψ : StrongDual ℝ U₂) :
    ∃! u₂ : E₂, ∀ v₂ : E₂, a₂ u₂ v₂ = ℓ₂ v₂ + ψ (γ₂ v₂) :=
  ⟨ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ, apply_ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ,
    fun _ hu₂ ↦ (eq_ellipticNeumannSol_iff ha₂ γ₂ ℓ₂ ψ).mpr hu₂⟩

/-- Affine decomposition of `ellipticNeumannSol` into flux response and interior-load offset. -/
theorem ellipticNeumannSol_eq_add (ℓ₂ : StrongDual ℝ E₂) (ψ : StrongDual ℝ U₂) :
    ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ =
      ha₂.solutionOfFunctional (ψ.comp γ₂) + ha₂.solutionOfFunctional ℓ₂ := by
  rw [ellipticNeumannSol_apply, map_add, add_comm]

/-- Inhomogeneous Neumann-to-Dirichlet (NtD) map sending `ψ` to
`γ₂ (ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ)`. -/
noncomputable def ellipticNtD (ℓ₂ : StrongDual ℝ E₂) (ψ : StrongDual ℝ U₂) : U₂ :=
  γ₂ (ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ)

theorem ellipticNtD_def (ℓ₂ : StrongDual ℝ E₂) :
    ellipticNtD ha₂ γ₂ ℓ₂ = fun ψ ↦ γ₂ (ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ) := by rfl

@[simp, grind =] theorem ellipticNtD_apply (ℓ₂ : StrongDual ℝ E₂) (ψ : StrongDual ℝ U₂) :
    ellipticNtD ha₂ γ₂ ℓ₂ ψ = γ₂ (ellipticNeumannSol ha₂ γ₂ ℓ₂ ψ) := by rfl

/-- Continuous linear homogeneous NtD operator `StrongDual ℝ U₂ →L[ℝ] U₂` for `ℓ₂ = 0`. -/
noncomputable def ellipticNtDLinear : StrongDual ℝ U₂ →L[ℝ] U₂ :=
  (γ₂.comp ha₂.solutionOfFunctional).comp ((compL ℝ E₂ U₂ ℝ).flip γ₂)

theorem ellipticNtDLinear_def :
    ellipticNtDLinear ha₂ γ₂ =
      (γ₂.comp ha₂.solutionOfFunctional).comp ((compL ℝ E₂ U₂ ℝ).flip γ₂) := by rfl

@[simp, grind =] theorem ellipticNtDLinear_apply (ψ : StrongDual ℝ U₂) :
    ellipticNtDLinear ha₂ γ₂ ψ = γ₂ (ha₂.solutionOfFunctional (ψ.comp γ₂)) := by rfl

/-- `ellipticNtD` decomposes into `ellipticNtDLinear` plus `γ₂ (ha₂.solutionOfFunctional ℓ₂)`. -/
theorem ellipticNtD_eq_linear_add (ℓ₂ : StrongDual ℝ E₂) (ψ : StrongDual ℝ U₂) :
    ellipticNtD ha₂ γ₂ ℓ₂ ψ =
      ellipticNtDLinear ha₂ γ₂ ψ + γ₂ (ha₂.solutionOfFunctional ℓ₂) := by
  rw [ellipticNtD_apply, ellipticNeumannSol_eq_add, map_add, ellipticNtDLinear_apply]

end NeumannSubproblem

section CoupledEllipticSchwarz

variable {E₁ E₂ U₁ U₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [CompleteSpace U₁]
  [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
  {a₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℝ} {γ₁ : E₁ →L[ℝ] U₁} {a₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ}
  (ha₁₀ : IsCoercive (zeroTraceForm a₁ γ₁)) (hγ₁ : Function.Surjective γ₁)
  (ha₂ : IsCoercive a₂) (γ₂ : E₂ →L[ℝ] U₂)
  (P₁₂ : U₂ →L[ℝ] U₁) (P₂₁ : StrongDual ℝ U₁ →L[ℝ] StrongDual ℝ U₂)

/-- Canonical coercive elliptic Dirichlet--Neumann Schwarz interface operator on `U₂`, coupling
`ha₁₀.dirichletToNeumann hγ₁` with `ellipticNtD ha₂ γ₂ ℓ₂` across `P₁₂` and `P₂₁`. -/
noncomputable def ellipticSchwarzOp (ℓ₂ : StrongDual ℝ E₂) : U₂ → U₂ :=
  schwarzInterfaceOp P₁₂ (ha₁₀.dirichletToNeumann hγ₁) P₂₁ (ellipticNtD ha₂ γ₂ ℓ₂)

theorem ellipticSchwarzOp_def (ℓ₂ : StrongDual ℝ E₂) :
    ellipticSchwarzOp ha₁₀ hγ₁ ha₂ γ₂ P₁₂ P₂₁ ℓ₂ =
      schwarzInterfaceOp P₁₂ (ha₁₀.dirichletToNeumann hγ₁) P₂₁ (ellipticNtD ha₂ γ₂ ℓ₂) := by rfl

@[simp, grind =] theorem ellipticSchwarzOp_apply (ℓ₂ : StrongDual ℝ E₂) (g : U₂) :
    ellipticSchwarzOp ha₁₀ hγ₁ ha₂ γ₂ P₁₂ P₂₁ ℓ₂ g =
      ellipticNtD ha₂ γ₂ ℓ₂ (-(P₂₁ (ha₁₀.dirichletToNeumann hγ₁ (P₁₂ g)))) := by rfl

/-- Continuous linear part `-Υ₀ ∘ P₂₁ ∘ Λ₁ ∘ P₁₂ : U₂ →L[ℝ] U₂` of `ellipticSchwarzOp`. -/
noncomputable def ellipticSchwarzLinearPart : U₂ →L[ℝ] U₂ :=
  -(ellipticNtDLinear ha₂ γ₂).comp (P₂₁.comp ((ha₁₀.dirichletToNeumann hγ₁).comp P₁₂))

theorem ellipticSchwarzLinearPart_def :
    ellipticSchwarzLinearPart ha₁₀ hγ₁ ha₂ γ₂ P₁₂ P₂₁ =
      -(ellipticNtDLinear ha₂ γ₂).comp (P₂₁.comp ((ha₁₀.dirichletToNeumann hγ₁).comp P₁₂)) := by rfl

@[simp, grind =] theorem ellipticSchwarzLinearPart_apply (g : U₂) :
    ellipticSchwarzLinearPart ha₁₀ hγ₁ ha₂ γ₂ P₁₂ P₂₁ g =
      -ellipticNtDLinear ha₂ γ₂ (P₂₁ (ha₁₀.dirichletToNeumann hγ₁ (P₁₂ g))) := by rfl

/-- Affine decomposition of `ellipticSchwarzOp` into `ellipticSchwarzLinearPart` plus the constant
boundary trace `γ₂ (ha₂.solutionOfFunctional ℓ₂)`. -/
theorem ellipticSchwarzOp_eq_affine (ℓ₂ : StrongDual ℝ E₂) (g : U₂) :
    ellipticSchwarzOp ha₁₀ hγ₁ ha₂ γ₂ P₁₂ P₂₁ ℓ₂ g =
      ellipticSchwarzLinearPart ha₁₀ hγ₁ ha₂ γ₂ P₁₂ P₂₁ g +
        γ₂ (ha₂.solutionOfFunctional ℓ₂) := by
  rw [ellipticSchwarzOp_apply, ellipticNtD_eq_linear_add, map_neg, ellipticSchwarzLinearPart_apply]

/-- Continuity of the affine elliptic Schwarz interface operator `ellipticSchwarzOp`. -/
theorem continuous_ellipticSchwarzOp (ℓ₂ : StrongDual ℝ E₂) :
    Continuous (ellipticSchwarzOp ha₁₀ hγ₁ ha₂ γ₂ P₁₂ P₂₁ ℓ₂) := by
  rw [funext (ellipticSchwarzOp_eq_affine ha₁₀ hγ₁ ha₂ γ₂ P₁₂ P₂₁ ℓ₂)]
  exact (ellipticSchwarzLinearPart ha₁₀ hγ₁ ha₂ γ₂ P₁₂ P₂₁).continuous.add continuous_const

end CoupledEllipticSchwarz

section ConformingEllipticCompatibility

variable {E₁ E₂ U : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  {a₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℝ} {γ₁ : E₁ →L[ℝ] U} {a₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ}
  (ha₁₀ : IsCoercive (zeroTraceForm a₁ γ₁)) (hγ₁ : Function.Surjective γ₁)
  (ha₂ : IsCoercive a₂) (γ₂ : E₂ →L[ℝ] U) (ℓ₂ : StrongDual ℝ E₂)

/-- Conforming coupled variational compatibility at a fixed point `g`: the harmonic lift
`u₁ = ha₁₀.harmonicLift hγ₁ g` and Neumann solution
`u₂ = ellipticNeumannSol ha₂ γ₂ ℓ₂ (-ha₁₀.dirichletToNeumann hγ₁ g)` share trace `g`, annihilate
`γ₁.ker`, and satisfy `a₁ u₁ v₁ + a₂ u₂ v₂ = ℓ₂ v₂` whenever `γ₁ v₁ = γ₂ v₂`. -/
theorem ellipticSchwarzOp_coupled_variational_of_isFixedPt {g : U}
    (hg : Function.IsFixedPt
      (ellipticSchwarzOp ha₁₀ hγ₁ ha₂ γ₂ (.id ℝ U) (.id ℝ (StrongDual ℝ U)) ℓ₂) g) :
    let u₁ := ha₁₀.harmonicLift hγ₁ g
    let u₂ := ellipticNeumannSol ha₂ γ₂ ℓ₂ (-ha₁₀.dirichletToNeumann hγ₁ g)
    γ₁ u₁ = g ∧ γ₂ u₂ = g ∧ (∀ v₁₀ : γ₁.ker, a₁ u₁ v₁₀ = 0) ∧
      ∀ (v₁ : E₁) (v₂ : E₂), γ₁ v₁ = γ₂ v₂ → a₁ u₁ v₁ + a₂ u₂ v₂ = ℓ₂ v₂ := by
  refine ⟨ha₁₀.trace_harmonicLift hγ₁ g, ?_, ha₁₀.apply_harmonicLift_zeroTrace hγ₁ g, ?_⟩
  · simpa [ellipticSchwarzOp_apply, ellipticNtD_apply] using hg.eq
  · intro v₁ v₂ hγv
    have hu₂ := apply_ellipticNeumannSol ha₂ γ₂ ℓ₂ (-ha₁₀.dirichletToNeumann hγ₁ g) v₂
    have hflux : ha₁₀.dirichletToNeumann hγ₁ g (γ₂ v₂) = a₁ (ha₁₀.harmonicLift hγ₁ g) v₁ := by
      rw [← hγv, ha₁₀.dirichletToNeumann_apply_trace]
    rw [neg_apply] at hu₂; linarith

/-- Equivalence between fixed points of the conforming `ellipticSchwarzOp` and coupled
two-subdomain variational solutions `(u₁, u₂)` with common trace `g` on the interface. -/
theorem isFixedPt_ellipticSchwarzOp_iff_coupled_variational (g : U) :
    Function.IsFixedPt
      (ellipticSchwarzOp ha₁₀ hγ₁ ha₂ γ₂ (.id ℝ U) (.id ℝ (StrongDual ℝ U)) ℓ₂) g ↔
      ∃ (u₁ : E₁) (u₂ : E₂), γ₁ u₁ = g ∧ γ₂ u₂ = g ∧ (∀ v₁₀ : γ₁.ker, a₁ u₁ v₁₀ = 0) ∧
        ∀ (v₁ : E₁) (v₂ : E₂), γ₁ v₁ = γ₂ v₂ → a₁ u₁ v₁ + a₂ u₂ v₂ = ℓ₂ v₂ := by
  refine ⟨fun hg ↦ ⟨ha₁₀.harmonicLift hγ₁ g,
    ellipticNeumannSol ha₂ γ₂ ℓ₂ (-ha₁₀.dirichletToNeumann hγ₁ g),
    ellipticSchwarzOp_coupled_variational_of_isFixedPt ha₁₀ hγ₁ ha₂ γ₂ ℓ₂ hg⟩, ?_⟩
  rintro ⟨u₁, u₂, hγu₁, hγu₂, hu₁₀, hcoupled⟩
  have hu₁_eq : u₁ = ha₁₀.harmonicLift hγ₁ g :=
    (ha₁₀.eq_harmonicLift_iff hγ₁).mpr ⟨hγu₁, mem_harmonicSubspace_iff_forall_ker.mpr hu₁₀⟩
  have hu₂_eq : u₂ = ellipticNeumannSol ha₂ γ₂ ℓ₂ (-ha₁₀.dirichletToNeumann hγ₁ g) := by
    rw [eq_ellipticNeumannSol_iff]; intro v₂
    have hc := hcoupled (ha₁₀.harmonicLift hγ₁ (γ₂ v₂)) v₂
      (ha₁₀.trace_harmonicLift hγ₁ (γ₂ v₂))
    rw [hu₁_eq, ← ha₁₀.dirichletToNeumann_apply hγ₁ g (γ₂ v₂)] at hc
    rw [neg_apply]; linarith
  change ellipticSchwarzOp ha₁₀ hγ₁ ha₂ γ₂ (.id ℝ U) (.id ℝ (StrongDual ℝ U)) ℓ₂ g = g
  rw [ellipticSchwarzOp_apply, id_apply, id_apply, ellipticNtD_apply, ← hu₂_eq, hγu₂]

end ConformingEllipticCompatibility

section PlanarSanityWitnesses

/-- Non-degenerate sanity witness on `WithLp 2 (ℝ × ℝ)` instantiating `ellipticSchwarzOp` with
`a₁ = innerSL ℝ`, `a₂ = (2 : ℝ) • innerSL ℝ`, `γ₁ = γ₂ = planeFstTrace`, and
`ℓ₂ = planeFstTrace`: the linear part has nonzero slope `-1 / 2`, the affine operator is
`g ↦ -(1 / 2) * g + 1 / 2`, and `g = 1 / 3` is its unique fixed point. -/
theorem exists_nontrivial_ellipticSchwarzOp_planeL2 :
    ∃ (a₁ a₂ : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)
      (ha₁₀ : IsCoercive (zeroTraceForm a₁ planeFstTrace)) (ha₂ : IsCoercive a₂)
      (ℓ₂ : StrongDual ℝ (WithLp 2 (ℝ × ℝ))),
      ellipticSchwarzLinearPart ha₁₀ planeFstTrace_surjective ha₂ planeFstTrace
        (.id ℝ ℝ) (.id ℝ (StrongDual ℝ ℝ)) 1 = -(1 / 2 : ℝ) ∧
      (∀ g : ℝ, ellipticSchwarzOp ha₁₀ planeFstTrace_surjective ha₂ planeFstTrace
        (.id ℝ ℝ) (.id ℝ (StrongDual ℝ ℝ)) ℓ₂ g = -(1 / 2 : ℝ) * g + 1 / 2) ∧
      (∀ g : ℝ, Function.IsFixedPt (ellipticSchwarzOp ha₁₀ planeFstTrace_surjective ha₂
        planeFstTrace (.id ℝ ℝ) (.id ℝ (StrongDual ℝ ℝ)) ℓ₂) g ↔ g = 1 / 3) := by
  let a₁ : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := innerSL ℝ
  let a₂ : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  have ha₁ : IsCoercive a₁ := ⟨1, one_pos, fun u ↦ by
    rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, sq]⟩
  have ha₁₀ := ha₁.zeroTraceForm_of_coercive planeFstTrace
  have ha₂ : IsCoercive a₂ := ⟨2, two_pos, fun u ↦ by
    change 2 * ‖u‖ * ‖u‖ ≤ ((2 : ℝ) • (innerSL ℝ : _ →L[ℝ] _ →L[ℝ] ℝ)) u u
    rw [_root_.smul_apply, _root_.smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul]
    exact le_of_eq (by ring)⟩
  have hlift : ∀ φ : ℝ, ha₁₀.harmonicLift planeFstTrace_surjective φ = WithLp.toLp 2 (φ, 0) := by
    intro φ; symm; rw [ha₁₀.eq_harmonicLift_iff planeFstTrace_surjective]
    refine ⟨rfl, mem_harmonicSubspace_iff_forall_ker.mpr fun v₀ ↦ ?_⟩
    have hv₀ : (v₀ : WithLp 2 (ℝ × ℝ)).fst = 0 := v₀.2
    change innerSL ℝ (WithLp.toLp 2 (φ, 0)) (v₀ : WithLp 2 (ℝ × ℝ)) = 0
    rw [innerSL_apply_apply, WithLp.prod_inner_apply]; simp [hv₀]
  have hdtn : ∀ φ ψ : ℝ, ha₁₀.dirichletToNeumann planeFstTrace_surjective φ ψ = φ * ψ := by
    intro φ ψ; rw [ha₁₀.dirichletToNeumann_apply, hlift φ, hlift ψ]
    change innerSL ℝ (WithLp.toLp 2 (φ, 0)) (WithLp.toLp 2 (ψ, 0)) = φ * ψ
    rw [innerSL_apply_apply, WithLp.prod_inner_apply]; simp [mul_comm]
  have hsol₂ : ∀ c : ℝ,
      ha₂.solutionOfFunctional (c • planeFstTrace) = WithLp.toLp 2 (c / 2, 0) := by
    intro c; symm; refine ha₂.eq_solutionOfFunctional fun v ↦ ?_
    change ((2 : ℝ) • (innerSL ℝ : _ →L[ℝ] _ →L[ℝ] ℝ)) (WithLp.toLp 2 (c / 2, 0)) v =
      (c • planeFstTrace) v
    rw [_root_.smul_apply, _root_.smul_apply, innerSL_apply_apply, WithLp.prod_inner_apply]
    simp; ring
  have hop : ∀ g : ℝ, ellipticSchwarzOp ha₁₀ planeFstTrace_surjective ha₂ planeFstTrace
      (.id ℝ ℝ) (.id ℝ (StrongDual ℝ ℝ)) planeFstTrace g = -(1 / 2 : ℝ) * g + 1 / 2 := by
    intro g
    have hfunc : planeFstTrace + (-ha₁₀.dirichletToNeumann planeFstTrace_surjective g).comp
        planeFstTrace = (1 - g) • planeFstTrace := by ext v; simp [hdtn g]; ring
    rw [ellipticSchwarzOp_apply, id_apply, id_apply, ellipticNtD_apply, ellipticNeumannSol_apply,
      hfunc, hsol₂ (1 - g), planeFstTrace_apply]
    simp; ring
  refine ⟨a₁, a₂, ha₁₀, ha₂, planeFstTrace, ?_, hop, fun g ↦ ?_⟩
  · have h0 := ellipticSchwarzOp_eq_affine ha₁₀ planeFstTrace_surjective ha₂ planeFstTrace
      (.id ℝ ℝ) (.id ℝ (StrongDual ℝ ℝ)) planeFstTrace 0
    have h1 := ellipticSchwarzOp_eq_affine ha₁₀ planeFstTrace_surjective ha₂ planeFstTrace
      (.id ℝ ℝ) (.id ℝ (StrongDual ℝ ℝ)) planeFstTrace 1
    rw [map_zero, zero_add, hop 0] at h0; rw [hop 1, ← h0] at h1; linarith
  · change ellipticSchwarzOp ha₁₀ planeFstTrace_surjective ha₂ planeFstTrace
      (.id ℝ ℝ) (.id ℝ (StrongDual ℝ ℝ)) planeFstTrace g = g ↔ g = 1 / 3
    rw [hop g]; constructor <;> intro h <;> linarith

/-- Semi-coercive planar sanity witness instantiating `ellipticSchwarzOp` with
`a₁ = planeDiffForm` (`¬ IsCoercive planeDiffForm`, while `zeroTraceForm planeDiffForm
planeFstTrace` is coercive) and `a₂ = innerSL ℝ` on `WithLp 2 (ℝ × ℝ)`. -/
theorem exists_semicoercive_ellipticSchwarzOp_planeDiffForm :
    ∃ (ha₁₀ : IsCoercive (zeroTraceForm planeDiffForm planeFstTrace))
      (ha₂ : IsCoercive (innerSL ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)),
      ¬ IsCoercive planeDiffForm ∧
      (∀ g : ℝ, ellipticSchwarzOp ha₁₀ planeFstTrace_surjective ha₂ planeFstTrace
        (.id ℝ ℝ) (.id ℝ (StrongDual ℝ ℝ)) planeFstTrace g = 1) ∧
      Function.IsFixedPt (ellipticSchwarzOp ha₁₀ planeFstTrace_surjective ha₂ planeFstTrace
        (.id ℝ ℝ) (.id ℝ (StrongDual ℝ ℝ)) planeFstTrace) 1 := by
  have ha₂ : IsCoercive (innerSL ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :=
    ⟨1, one_pos, fun u ↦ by rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, sq]⟩
  have hsol : ha₂.solutionOfFunctional planeFstTrace = WithLp.toLp 2 (1, 0) := by
    symm; refine ha₂.eq_solutionOfFunctional fun v ↦ ?_
    rw [innerSL_apply_apply, WithLp.prod_inner_apply]; simp
  have hop : ∀ g : ℝ,
      ellipticSchwarzOp IsCoercive.isCoercive_zeroTraceForm_planeDiffForm planeFstTrace_surjective
        ha₂ planeFstTrace (.id ℝ ℝ) (.id ℝ (StrongDual ℝ ℝ)) planeFstTrace g = 1 := by
    intro g
    rw [ellipticSchwarzOp_apply, id_apply, id_apply,
      IsCoercive.dirichletToNeumann_planeDiffForm_eq_zero, zero_apply, neg_zero,
      ellipticNtD_apply, ellipticNeumannSol_apply, zero_comp, add_zero, hsol, planeFstTrace_apply]
    simp
  exact ⟨IsCoercive.isCoercive_zeroTraceForm_planeDiffForm, ha₂,
    IsCoercive.not_isCoercive_planeDiffForm, hop, hop 1⟩

end PlanarSanityWitnesses

end EllipticVariational

/-! ### Classical relaxation and equivalence of the subdomain and interface-only schemes -/

section ClassicalRelaxation

variable {U₁ U₂ F₁ F₂ : Type*} [AddCommGroup U₂] [Module ℝ U₂] [Neg F₂]

/-- Relaxed Dirichlet--Neumann Schwarz interface operator
$T^{\mathrm{r}}_\rho(g) = (1 - \rho) g + \rho \Upsilon(-\Pi_{21}(\Lambda(\Pi_{12}(g))))$, realized
via `krasnoselskiiAvg`. -/
def relaxedSchwarzOp (ρ : ℝ) (P₁₂ : U₂ → U₁) (Λ : U₁ → F₁) (P₂₁ : F₁ → F₂) (Υ : F₂ → U₂) :
    U₂ → U₂ :=
  krasnoselskiiAvg ρ (schwarzInterfaceOp P₁₂ Λ P₂₁ Υ)

theorem relaxedSchwarzOp_def (ρ : ℝ) (P₁₂ : U₂ → U₁) (Λ : U₁ → F₁) (P₂₁ : F₁ → F₂)
    (Υ : F₂ → U₂) :
    relaxedSchwarzOp ρ P₁₂ Λ P₂₁ Υ = krasnoselskiiAvg ρ (schwarzInterfaceOp P₁₂ Λ P₂₁ Υ) := by rfl

@[simp, grind =] theorem relaxedSchwarzOp_apply (ρ : ℝ) (P₁₂ : U₂ → U₁) (Λ : U₁ → F₁)
    (P₂₁ : F₁ → F₂) (Υ : F₂ → U₂) (g : U₂) :
    relaxedSchwarzOp ρ P₁₂ Λ P₂₁ Υ g = (1 - ρ) • g + ρ • Υ (-(P₂₁ (Λ (P₁₂ g)))) := by rfl

theorem relaxedSchwarzOp_eq_krasnoselskiiAvg (ρ : ℝ) (P₁₂ : U₂ → U₁) (Λ : U₁ → F₁)
    (P₂₁ : F₁ → F₂) (Υ : F₂ → U₂) (g : U₂) :
    relaxedSchwarzOp ρ P₁₂ Λ P₂₁ Υ g =
      krasnoselskiiAvg ρ (schwarzInterfaceOp P₁₂ Λ P₂₁ Υ) g := by rfl

@[simp] theorem relaxedSchwarzOp_zero (P₁₂ : U₂ → U₁) (Λ : U₁ → F₁) (P₂₁ : F₁ → F₂)
    (Υ : F₂ → U₂) : relaxedSchwarzOp 0 P₁₂ Λ P₂₁ Υ = id := krasnoselskiiAvg_zero _

@[simp] theorem relaxedSchwarzOp_one (P₁₂ : U₂ → U₁) (Λ : U₁ → F₁) (P₂₁ : F₁ → F₂)
    (Υ : F₂ → U₂) : relaxedSchwarzOp 1 P₁₂ Λ P₂₁ Υ = schwarzInterfaceOp P₁₂ Λ P₂₁ Υ :=
  krasnoselskiiAvg_one _

/-- One-step equivalence between the relaxed coupled subdomain update `(1 - ρ) • g + ρ • γ₂ u₂`
and `krasnoselskiiAvg ρ (schwarzInterfaceOp P₁₂ Λ P₂₁ Υ) g`. -/
theorem alg1_step_eq_relaxedSchwarzOp {V₁ V₂ : Type*}
    {P₁₂ : U₂ → U₁} {Λ : U₁ → F₁} {P₂₁ : F₁ → F₂} {Υ : F₂ → U₂}
    {Ψ₁ : V₁ → F₁} {γ₂ : V₂ → U₂} {dirSolve : U₁ → V₁} {neuSolve : F₂ → V₂}
    (hΛ : ∀ φ, Λ φ = Ψ₁ (dirSolve φ)) (hΥ : ∀ ψ, Υ ψ = γ₂ (neuSolve ψ)) (ρ : ℝ) (g : U₂) :
    (1 - ρ) • g + ρ • γ₂ (neuSolve (-(P₂₁ (Ψ₁ (dirSolve (P₁₂ g)))))) =
      krasnoselskiiAvg ρ (schwarzInterfaceOp P₁₂ Λ P₂₁ Υ) g := by
  rw [trace_neuSolve_eq_schwarzInterfaceOp hΛ hΥ, krasnoselskiiAvg_apply]

/-- Multi-step trajectory equivalence between the coupled Dirichlet--Neumann subdomain iteration
and the interface-only Krasnoselskii fixed-point iteration. -/
theorem alg1_trajectory_iff_alg2_trajectory {V₁ V₂ : Type*}
    {P₁₂ : U₂ → U₁} {Λ : U₁ → F₁} {P₂₁ : F₁ → F₂} {Υ : F₂ → U₂}
    {Ψ₁ : V₁ → F₁} {γ₂ : V₂ → U₂} {dirSolve : U₁ → V₁} {neuSolve : F₂ → V₂}
    (hΛ : ∀ φ, Λ φ = Ψ₁ (dirSolve φ)) (hΥ : ∀ ψ, Υ ψ = γ₂ (neuSolve ψ))
    {ρ : ℝ} {g : ℕ → U₂} {u₁ : ℕ → V₁} {u₂ : ℕ → V₂}
    (hu₁ : ∀ k ≥ 1, u₁ k = dirSolve (P₁₂ (g k)))
    (hu₂ : ∀ k ≥ 1, u₂ k = neuSolve (-(P₂₁ (Ψ₁ (u₁ k))))) :
    (∀ k ≥ 1, g (k + 1) = (1 - ρ) • g k + ρ • γ₂ (u₂ k)) ↔
      (∀ k ≥ 1, g (k + 1) = krasnoselskiiAvg ρ (schwarzInterfaceOp P₁₂ Λ P₂₁ Υ) (g k)) := by
  refine forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
  rw [hu₂ k hk, hu₁ k hk, alg1_step_eq_relaxedSchwarzOp hΛ hΥ]

/-- Closed-form Picard iterate representation `g (n + 1) = (relaxedSchwarzOp ...)^[n] (g 1)` for
any `1`-indexed relaxed Schwarz interface trajectory. -/
theorem alg2_trajectory_eq_iterate {ρ : ℝ} {P₁₂ : U₂ → U₁} {Λ : U₁ → F₁} {P₂₁ : F₁ → F₂}
    {Υ : F₂ → U₂} {g : ℕ → U₂}
    (hg : ∀ k ≥ 1, g (k + 1) = krasnoselskiiAvg ρ (schwarzInterfaceOp P₁₂ Λ P₂₁ Υ) (g k))
    (n : ℕ) : g (n + 1) = (relaxedSchwarzOp ρ P₁₂ Λ P₂₁ Υ)^[n] (g 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, relaxedSchwarzOp_eq_krasnoselskiiAvg]
    exact hg (n + 1) (Nat.succ_le_succ (Nat.zero_le n))

/-- For `ρ ≠ 0`, fixed points of `relaxedSchwarzOp` coincide with those of `schwarzInterfaceOp`. -/
theorem isFixedPt_relaxedSchwarzOp_iff {ρ : ℝ} (hρ : ρ ≠ 0)
    {P₁₂ : U₂ → U₁} {Λ : U₁ → F₁} {P₂₁ : F₁ → F₂} {Υ : F₂ → U₂} {g : U₂} :
    Function.IsFixedPt (relaxedSchwarzOp ρ P₁₂ Λ P₂₁ Υ) g ↔
      Function.IsFixedPt (schwarzInterfaceOp P₁₂ Λ P₂₁ Υ) g :=
  isFixedPt_krasnoselskiiAvg_iff hρ

/-- Equality of fixed-point sets between `relaxedSchwarzOp` and `schwarzInterfaceOp` for `ρ ≠ 0`. -/
theorem fixedPoints_relaxedSchwarzOp {ρ : ℝ} (hρ : ρ ≠ 0)
    (P₁₂ : U₂ → U₁) (Λ : U₁ → F₁) (P₂₁ : F₁ → F₂) (Υ : F₂ → U₂) :
    Function.fixedPoints (relaxedSchwarzOp ρ P₁₂ Λ P₂₁ Υ) =
      Function.fixedPoints (schwarzInterfaceOp P₁₂ Λ P₂₁ Υ) :=
  fixedPoints_krasnoselskiiAvg hρ _

/-- Fixed-point equivalence for relaxation parameters in `Set.Ioc 0 1`. -/
theorem isFixedPt_relaxedSchwarzOp_iff_of_mem_Ioc {ρ : ℝ} (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    {P₁₂ : U₂ → U₁} {Λ : U₁ → F₁} {P₂₁ : F₁ → F₂} {Υ : F₂ → U₂} {g : U₂} :
    Function.IsFixedPt (relaxedSchwarzOp ρ P₁₂ Λ P₂₁ Υ) g ↔
      Function.IsFixedPt (schwarzInterfaceOp P₁₂ Λ P₂₁ Υ) g :=
  isFixedPt_relaxedSchwarzOp_iff hρ.1.ne'

end ClassicalRelaxation

/-! ### Interface absolute and relative stopping criteria -/

section StoppingCriteria

variable {U₁ U₂ : Type*} [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]

/-- Combined absolute interface step error
$\sqrt{\|y_1^{\mathrm{curr}} - y_1^{\mathrm{prev}}\|^2 +
\|y_2^{\mathrm{curr}} - y_2^{\mathrm{prev}}\|^2}$ across two successive interface trace pairs. -/
noncomputable def interfaceAbsError (y₁Prev y₁Curr : U₁) (y₂Prev y₂Curr : U₂) : ℝ :=
  Real.sqrt (‖y₁Curr - y₁Prev‖ ^ 2 + ‖y₂Curr - y₂Prev‖ ^ 2)

theorem interfaceAbsError_def :
    interfaceAbsError (U₁ := U₁) (U₂ := U₂) = fun y₁Prev y₁Curr y₂Prev y₂Curr ↦
      Real.sqrt (‖y₁Curr - y₁Prev‖ ^ 2 + ‖y₂Curr - y₂Prev‖ ^ 2) := by rfl

@[simp, grind =] theorem interfaceAbsError_apply (y₁Prev y₁Curr : U₁) (y₂Prev y₂Curr : U₂) :
    interfaceAbsError y₁Prev y₁Curr y₂Prev y₂Curr =
      Real.sqrt (‖y₁Curr - y₁Prev‖ ^ 2 + ‖y₂Curr - y₂Prev‖ ^ 2) := by rfl

/-- Combined relative interface step error
$\sqrt{\|y_1^{\mathrm{curr}} - y_1^{\mathrm{prev}}\|^2 / \|y_1^{\mathrm{curr}}\|^2 +
\|y_2^{\mathrm{curr}} - y_2^{\mathrm{prev}}\|^2 / \|y_2^{\mathrm{curr}}\|^2}$. -/
noncomputable def interfaceRelError (y₁Prev y₁Curr : U₁) (y₂Prev y₂Curr : U₂) : ℝ :=
  Real.sqrt (‖y₁Curr - y₁Prev‖ ^ 2 / ‖y₁Curr‖ ^ 2 + ‖y₂Curr - y₂Prev‖ ^ 2 / ‖y₂Curr‖ ^ 2)

theorem interfaceRelError_def :
    interfaceRelError (U₁ := U₁) (U₂ := U₂) = fun y₁Prev y₁Curr y₂Prev y₂Curr ↦
      Real.sqrt (‖y₁Curr - y₁Prev‖ ^ 2 / ‖y₁Curr‖ ^ 2 + ‖y₂Curr - y₂Prev‖ ^ 2 / ‖y₂Curr‖ ^ 2) :=
  by rfl

@[simp, grind =] theorem interfaceRelError_apply (y₁Prev y₁Curr : U₁) (y₂Prev y₂Curr : U₂) :
    interfaceRelError y₁Prev y₁Curr y₂Prev y₂Curr =
      Real.sqrt (‖y₁Curr - y₁Prev‖ ^ 2 / ‖y₁Curr‖ ^ 2 + ‖y₂Curr - y₂Prev‖ ^ 2 / ‖y₂Curr‖ ^ 2) :=
  by rfl

/-- Nonnegativity of `interfaceAbsError`. -/
theorem interfaceAbsError_nonneg (y₁Prev y₁Curr : U₁) (y₂Prev y₂Curr : U₂) :
    0 ≤ interfaceAbsError y₁Prev y₁Curr y₂Prev y₂Curr := Real.sqrt_nonneg _

/-- Nonnegativity of `interfaceRelError`. -/
theorem interfaceRelError_nonneg (y₁Prev y₁Curr : U₁) (y₂Prev y₂Curr : U₂) :
    0 ≤ interfaceRelError y₁Prev y₁Curr y₂Prev y₂Curr := Real.sqrt_nonneg _

/-- `interfaceAbsError` vanishes if and only if both subdomain interface traces are stationary. -/
theorem interfaceAbsError_eq_zero_iff {y₁Prev y₁Curr : U₁} {y₂Prev y₂Curr : U₂} :
    interfaceAbsError y₁Prev y₁Curr y₂Prev y₂Curr = 0 ↔ y₁Curr = y₁Prev ∧ y₂Curr = y₂Prev := by
  rw [interfaceAbsError_apply, Real.sqrt_eq_zero (by positivity)]
  have h₁ : 0 ≤ ‖y₁Curr - y₁Prev‖ ^ 2 := sq_nonneg _
  have h₂ : 0 ≤ ‖y₂Curr - y₂Prev‖ ^ 2 := sq_nonneg _
  refine ⟨fun h ↦ ?_, fun ⟨e₁, e₂⟩ ↦ by simp [e₁, e₂]⟩
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))⟩

/-- For nonzero current interface traces `y₁Curr ≠ 0` and `y₂Curr ≠ 0`, `interfaceRelError`
vanishes if and only if both interface traces are stationary. -/
theorem interfaceRelError_eq_zero_iff {y₁Prev y₁Curr : U₁} {y₂Prev y₂Curr : U₂}
    (hy₁ : y₁Curr ≠ 0) (hy₂ : y₂Curr ≠ 0) :
    interfaceRelError y₁Prev y₁Curr y₂Prev y₂Curr = 0 ↔ y₁Curr = y₁Prev ∧ y₂Curr = y₂Prev := by
  rw [interfaceRelError_apply, Real.sqrt_eq_zero (by positivity)]
  have hd₁ : 0 < ‖y₁Curr‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy₁)
  have hd₂ : 0 < ‖y₂Curr‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy₂)
  have hq₁ : 0 ≤ ‖y₁Curr - y₁Prev‖ ^ 2 / ‖y₁Curr‖ ^ 2 := div_nonneg (sq_nonneg _) hd₁.le
  have hq₂ : 0 ≤ ‖y₂Curr - y₂Prev‖ ^ 2 / ‖y₂Curr‖ ^ 2 := div_nonneg (sq_nonneg _) hd₂.le
  refine ⟨fun h ↦ ?_, fun ⟨e₁, e₂⟩ ↦ by simp [e₁, e₂]⟩
  have hn₁ : ‖y₁Curr - y₁Prev‖ ^ 2 = 0 := (div_eq_zero_iff.mp (by linarith)).resolve_right hd₁.ne'
  have hn₂ : ‖y₂Curr - y₂Prev‖ ^ 2 = 0 := (div_eq_zero_iff.mp (by linarith)).resolve_right hd₂.ne'
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn₁)),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn₂))⟩

/-- Interface-only trace substitution for `interfaceAbsError` when `γ₁ (u₁ j) = P₁₂ (g j)` and
`γ₂ (u₂ j) = T (g j)`. -/
theorem interfaceAbsError_eq_of_traces {V₁ V₂ : Type*}
    {γ₁ : V₁ → U₁} {γ₂ : V₂ → U₂} {P₁₂ : U₂ → U₁} {T : U₂ → U₂}
    {u₁ : ℕ → V₁} {u₂ : ℕ → V₂} {g : ℕ → U₂}
    (hγ₁ : ∀ j, γ₁ (u₁ j) = P₁₂ (g j)) (hγ₂ : ∀ j, γ₂ (u₂ j) = T (g j)) (k : ℕ) :
    interfaceAbsError (γ₁ (u₁ (k - 1))) (γ₁ (u₁ k)) (γ₂ (u₂ (k - 1))) (γ₂ (u₂ k)) =
      interfaceAbsError (P₁₂ (g (k - 1))) (P₁₂ (g k)) (T (g (k - 1))) (T (g k)) := by
  rw [hγ₁ (k - 1), hγ₁ k, hγ₂ (k - 1), hγ₂ k]

/-- Interface-only trace substitution for `interfaceRelError` when `γ₁ (u₁ j) = P₁₂ (g j)` and
`γ₂ (u₂ j) = T (g j)`. -/
theorem interfaceRelError_eq_of_traces {V₁ V₂ : Type*}
    {γ₁ : V₁ → U₁} {γ₂ : V₂ → U₂} {P₁₂ : U₂ → U₁} {T : U₂ → U₂}
    {u₁ : ℕ → V₁} {u₂ : ℕ → V₂} {g : ℕ → U₂}
    (hγ₁ : ∀ j, γ₁ (u₁ j) = P₁₂ (g j)) (hγ₂ : ∀ j, γ₂ (u₂ j) = T (g j)) (k : ℕ) :
    interfaceRelError (γ₁ (u₁ (k - 1))) (γ₁ (u₁ k)) (γ₂ (u₂ (k - 1))) (γ₂ (u₂ k)) =
      interfaceRelError (P₁₂ (g (k - 1))) (P₁₂ (g k)) (T (g (k - 1))) (T (g k)) := by
  rw [hγ₁ (k - 1), hγ₁ k, hγ₂ (k - 1), hγ₂ k]

end StoppingCriteria

/-! ### Additive Schwarz two-step recurrence and augmented fixed-point operator -/

section AdditiveSchwarz

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Augmented state-space operator $\bar{T}(v_1, v_2) = ((1 - \rho) v_1 + \rho T(v_2), v_1)$ on
$U \times U$ recasting the parallel additive Schwarz two-step recurrence as a one-step fixed-point
iteration. -/
def additiveSchwarzAugOp (ρ : ℝ) (T : U → U) (v : U × U) : U × U :=
  ((1 - ρ) • v.1 + ρ • T v.2, v.1)

theorem additiveSchwarzAugOp_def (ρ : ℝ) (T : U → U) :
    additiveSchwarzAugOp ρ T = fun v ↦ ((1 - ρ) • v.1 + ρ • T v.2, v.1) := by rfl

@[simp, grind =] theorem additiveSchwarzAugOp_apply (ρ : ℝ) (T : U → U) (v : U × U) :
    additiveSchwarzAugOp ρ T v = ((1 - ρ) • v.1 + ρ • T v.2, v.1) := by rfl

theorem fst_additiveSchwarzAugOp (ρ : ℝ) (T : U → U) (v : U × U) :
    (additiveSchwarzAugOp ρ T v).1 = (1 - ρ) • v.1 + ρ • T v.2 := by rfl

theorem snd_additiveSchwarzAugOp (ρ : ℝ) (T : U → U) (v : U × U) :
    (additiveSchwarzAugOp ρ T v).2 = v.1 := by rfl

/-- Parallel additive Schwarz step derivation: when the Neumann solve uses the lagged Dirichlet
state `u₁ (k - 1) = dirSolve (P₁₂ gPrev)`, the relaxed update equals
`(1 - ρ) • gCurr + ρ • schwarzInterfaceOp P₁₂ Λ P₂₁ Υ gPrev`. -/
theorem additiveSchwarz_step_eq_two_step {V₁ V₂ U₁ F₁ F₂ : Type*} [Neg F₂]
    {P₁₂ : U → U₁} {Λ : U₁ → F₁} {P₂₁ : F₁ → F₂} {Υ : F₂ → U}
    {Ψ₁ : V₁ → F₁} {γ₂ : V₂ → U} {dirSolve : U₁ → V₁} {neuSolve : F₂ → V₂}
    (hΛ : ∀ φ, Λ φ = Ψ₁ (dirSolve φ)) (hΥ : ∀ ψ, Υ ψ = γ₂ (neuSolve ψ))
    (ρ : ℝ) (gPrev gCurr : U) :
    (1 - ρ) • gCurr + ρ • γ₂ (neuSolve (-(P₂₁ (Ψ₁ (dirSolve (P₁₂ gPrev)))))) =
      (1 - ρ) • gCurr + ρ • schwarzInterfaceOp P₁₂ Λ P₂₁ Υ gPrev := by
  rw [trace_neuSolve_eq_schwarzInterfaceOp hΛ hΥ]

/-- Exact equivalence between the additive Schwarz two-step recurrence
`g (k + 1) = (1 - ρ) • g k + ρ • T (g (k - 1))` and the one-step iteration of
`additiveSchwarzAugOp ρ T` on `(g k, g (k - 1))`. -/
theorem two_step_recurrence_iff_additiveSchwarzAugOp (ρ : ℝ) (T : U → U) (g : ℕ → U) :
    (∀ k ≥ 1, g (k + 1) = (1 - ρ) • g k + ρ • T (g (k - 1))) ↔
      (∀ k ≥ 1, (g (k + 1), g k) = additiveSchwarzAugOp ρ T (g k, g (k - 1))) := by
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  rw [additiveSchwarzAugOp_apply, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

/-- Closed-form Picard iterate representation
`(g (n + 1), g n) = (additiveSchwarzAugOp ρ T)^[n] (g 1, g 0)` for the two-step recurrence. -/
theorem additiveSchwarzAugOp_trajectory_eq_iterate {ρ : ℝ} {T : U → U} {g : ℕ → U}
    (hg : ∀ k ≥ 1, g (k + 1) = (1 - ρ) • g k + ρ • T (g (k - 1))) (n : ℕ) :
    (g (n + 1), g n) = (additiveSchwarzAugOp ρ T)^[n] (g 1, g 0) := by
  have haug := (two_step_recurrence_iff_additiveSchwarzAugOp ρ T g).mp hg
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact haug (n + 1) (Nat.succ_le_succ (Nat.zero_le n))

/-- General fixed-point characterization for `additiveSchwarzAugOp ρ T`: an augmented pair
`v = (v.1, v.2)` is fixed if and only if `v.1 = v.2` and `ρ • (T v.1 - v.1) = 0`. -/
theorem isFixedPt_additiveSchwarzAugOp_iff (ρ : ℝ) (T : U → U) (v : U × U) :
    Function.IsFixedPt (additiveSchwarzAugOp ρ T) v ↔ v.1 = v.2 ∧ ρ • (T v.1 - v.1) = 0 := by
  change additiveSchwarzAugOp ρ T v = v ↔ v.1 = v.2 ∧ ρ • (T v.1 - v.1) = 0
  rw [additiveSchwarzAugOp_apply, Prod.ext_iff]
  have hid : (1 - ρ) • v.1 + ρ • T v.1 - v.1 = ρ • (T v.1 - v.1) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, ?_⟩, fun ⟨h₂, hρ⟩ ↦ ⟨?_, h₂⟩⟩
  · rw [← h₂] at h₁; exact hid ▸ sub_eq_zero.mpr h₁
  · rw [← h₂]; exact sub_eq_zero.mp (hid.trans hρ)

/-- For `ρ ≠ 0`, `v` is a fixed point of `additiveSchwarzAugOp ρ T` if and only if `v.1 = v.2` and
`v.1` is a fixed point of `T`. -/
theorem isFixedPt_additiveSchwarzAugOp_iff_of_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0)
    (T : U → U) (v : U × U) :
    Function.IsFixedPt (additiveSchwarzAugOp ρ T) v ↔ v.1 = v.2 ∧ Function.IsFixedPt T v.1 := by
  rw [isFixedPt_additiveSchwarzAugOp_iff, smul_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ Or.inr (sub_eq_zero.mpr h.eq)⟩
  exact sub_eq_zero.mp (h.resolve_left hρ)

/-- Fixed-point characterization of `additiveSchwarzAugOp ρ T` for `ρ ∈ Set.Ioc 0 1`. -/
theorem isFixedPt_additiveSchwarzAugOp_iff_of_mem_Ioc {ρ : ℝ} (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    (T : U → U) (v : U × U) :
    Function.IsFixedPt (additiveSchwarzAugOp ρ T) v ↔ v.1 = v.2 ∧ Function.IsFixedPt T v.1 :=
  isFixedPt_additiveSchwarzAugOp_iff_of_ne_zero hρ.1.ne' T v

/-- For `ρ ≠ 0`, projecting `Function.fixedPoints (additiveSchwarzAugOp ρ T)` onto the first
coordinate recovers `Function.fixedPoints T`. -/
theorem fst_fixedPoints_additiveSchwarzAugOp {ρ : ℝ} (hρ : ρ ≠ 0) (T : U → U) :
    Prod.fst '' Function.fixedPoints (additiveSchwarzAugOp ρ T) = Function.fixedPoints T := by
  ext g; simp only [Set.mem_image, Function.mem_fixedPoints, Prod.exists]
  refine ⟨fun ⟨v₁, v₂, hv, hg⟩ ↦ ?_, fun hg ↦ ⟨g, g, ?_, rfl⟩⟩
  · subst hg; exact ((isFixedPt_additiveSchwarzAugOp_iff_of_ne_zero hρ T (v₁, v₂)).mp hv).2
  · exact (isFixedPt_additiveSchwarzAugOp_iff_of_ne_zero hρ T (g, g)).mpr ⟨rfl, hg⟩

end AdditiveSchwarz

end Papers.arxiv_2603_17143
