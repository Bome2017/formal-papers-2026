module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2606_30487.MatrixBridge

import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Autonomous Flows, Koopman Operator, Generator, Eigenfunctions, and KMD

Formalization of Subsection II-A (*Spectral Theory of Koopman Operator*) of Umesh Vaidya,
*"Discovering the Kalman-Bucy-Koopman Filter"* (`arXiv:2606.30487v1`): autonomous flows, the
continuous-time Koopman composition semigroup bridged to `Dynamics.Semigroup.koopmanOp`, the
infinitesimal Koopman generator and advection PDE, Koopman operator vs. generator eigenfunctions
along flows, positive real-power and multi-index monomial closure (`koopmanMonomial`), and finite
Koopman mode decomposition (`kmdExpansion`).

## Main declarations

* `IsFlowOn`, `IsFlowOf`, `IsFlowOf.isSemiflow`, `isFlowOf_linear_matCLM`: autonomous flow
  predicates on invariant subsets and `ℝⁿ`, semiflow bridge, and linear matrix exponential flow
  witness.
* `koopmanU`, `koopmanGen`, `koopmanGen_eq_inner_gradient`, `hasDerivAt_koopmanU_zero`,
  `IsFlowOf.hasKoopmanGenerator`, `hasDerivAt_koopmanU_eval`, `IsFlowOn.fderiv_flow_apply_eq`,
  `hasDerivAt_koopmanU_advection`: Koopman operator, infinitesimal generator, and trajectory and
  spatial advection PDEs.
* `IsKoopmanEigenfunctionOn`, `IsKoopmanGenEigenfunctionOn`,
  `isKoopmanEigenfunctionOn_iff_isKoopmanGenEigenfunctionOn`: Koopman operator and generator
  eigenfunction definitions over `[RCLike 𝕜]` and their exact equivalence along flows.
* `isKoopmanEigenfunctionOn_rpow_mul`, `isKoopmanGenEigenfunctionOn_rpow_mul`,
  `koopmanMonomial`, `isKoopmanEigenfunctionOn_koopmanMonomial`,
  `isKoopmanGenEigenfunctionOn_koopmanMonomial`: positive real-power and multi-index monomial
  eigenfunction algebra properties.
* `kmdExpansion`, `koopmanOp_kmdExpansion`, `koopmanU_kmdExpansion`, `koopmanGen_kmdExpansion`:
  finite Koopman mode decomposition and exact modal time and generator evolution.

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Section II-A
(lines 322–424):
* ODE system & flows (`\label{odesys}`, lines 325–334): `IsFlowOn`, `IsFlowOf`,
  `IsFlowOf.isSemiflow`, `isFlowOf_linear_matCLM`.
* Definition 1 (`\label{koopman_operator}`,
  lines 344–355): `koopmanU`, `koopmanGen`, `hasDerivAt_koopmanU_zero`,
  `IsFlowOf.hasKoopmanGenerator`, `hasDerivAt_koopmanU_eval`, `IsFlowOn.fderiv_flow_apply_eq`,
  `hasDerivAt_koopmanU_advection`.
* Definition 2 (`\label{definition_koopmanspectrum}`,
  lines 357–365): `IsKoopmanEigenfunctionOn`, `IsKoopmanGenEigenfunctionOn`,
  `isKoopmanEigenfunctionOn_iff_isKoopmanGenEigenfunctionOn`.
* Property 1 (`\label{property1}`, lines 367–374): `isKoopmanEigenfunctionOn_rpow_mul`,
  `isKoopmanGenEigenfunctionOn_rpow_mul`, `koopmanMonomial`,
  `isKoopmanEigenfunctionOn_koopmanMonomial`, `isKoopmanGenEigenfunctionOn_koopmanMonomial`.
* Definition 3 (`\label{definition_kmd}`, lines 376–385):
  `kmdExpansion`, `koopmanOp_kmdExpansion`, `koopmanU_kmdExpansion`, `koopmanGen_kmdExpansion`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2606_30487

section KoopmanSpectral

/-- A family `s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is an autonomous flow
of `ẋ = f(x)` on an invariant subset `Ω` if `Ω` is preserved by `s t`, `s 0` is the identity on
`Ω`, `s (t₁ + t₂) x = s t₁ (s t₂ x)` on `Ω`, and `τ ↦ s τ x` solves `ẋ = f(x)` for `x ∈ Ω`. -/
def IsFlowOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t : ℝ, ∀ x ∈ Ω, s t x ∈ Ω) ∧
  (∀ x ∈ Ω, s 0 x = x) ∧
  (∀ t₁ t₂ : ℝ, ∀ x ∈ Ω, s (t₁ + t₂) x = s t₁ (s t₂ x)) ∧
  (∀ t : ℝ, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ s τ x) (f (s t x)) t)

/-- Definitional unfolding of `IsFlowOn`. -/
theorem isFlowOn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsFlowOn f Ω s =
      ((∀ t : ℝ, ∀ x ∈ Ω, s t x ∈ Ω) ∧
       (∀ x ∈ Ω, s 0 x = x) ∧
       (∀ t₁ t₂ : ℝ, ∀ x ∈ Ω, s (t₁ + t₂) x = s t₁ (s t₂ x)) ∧
       (∀ t : ℝ, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ s τ x) (f (s t x)) t)) := rfl

/-- Characterization of `IsFlowOn`. -/
@[simp, grind =]
theorem isFlowOn_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsFlowOn f Ω s ↔
      (∀ t : ℝ, ∀ x ∈ Ω, s t x ∈ Ω) ∧
      (∀ x ∈ Ω, s 0 x = x) ∧
      (∀ t₁ t₂ : ℝ, ∀ x ∈ Ω, s (t₁ + t₂) x = s t₁ (s t₂ x)) ∧
      (∀ t : ℝ, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ s τ x) (f (s t x)) t) := Iff.rfl

theorem IsFlowOn.mem {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    s t x ∈ Ω := hs.1 t x hx

theorem IsFlowOn.map_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    s 0 x = x := hs.2.1 x hx

theorem IsFlowOn.map_add {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) (t₁ t₂ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    s (t₁ + t₂) x = s t₁ (s t₂ x) := hs.2.2.1 t₁ t₂ x hx

theorem IsFlowOn.hasDerivAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    HasDerivAt (fun τ ↦ s τ x) (f (s t x)) t := hs.2.2.2 t x hx

/-- Global autonomous flow of `ẋ = f(x)` on all of `EuclideanSpace ℝ (Fin n)`. -/
def IsFlowOf {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsFlowOn f Set.univ s

/-- Definitional unfolding of `IsFlowOf`. -/
theorem isFlowOf_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsFlowOf f s = IsFlowOn f Set.univ s := rfl

/-- Global characterization of `IsFlowOf` without `Set.univ` membership boilerplate. -/
@[simp, grind =]
theorem isFlowOf_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsFlowOf f s ↔
      (∀ x, s 0 x = x) ∧
      (∀ t₁ t₂ x, s (t₁ + t₂) x = s t₁ (s t₂ x)) ∧
      (∀ t x, HasDerivAt (fun τ ↦ s τ x) (f (s t x)) t) := by
  simp [IsFlowOf]

/-- Every global flow `IsFlowOf f s` induces a `Dynamics.Semigroup.IsSemiflow`. -/
theorem IsFlowOf.isSemiflow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hs : IsFlowOf f s) :
    Dynamics.Semigroup.IsSemiflow s := by
  rw [isFlowOf_iff] at hs
  exact ⟨hs.1, fun t₁ t₂ _ _ x ↦ hs.2.1 t₁ t₂ x⟩

/-- Non-vacuity witness: the matrix exponential propagator `t ↦ NormedSpace.exp (t • matCLM A)` is
a global autonomous flow of the linear system `ẋ = A x`. -/
theorem isFlowOf_linear_matCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsFlowOf (fun x ↦ matCLM A x) (fun t x ↦ NormedSpace.exp (t • matCLM A) x) := by
  rw [isFlowOf_iff]
  refine ⟨fun x ↦ by simp [ContinuousLinearMap.one_def],
    fun t₁ t₂ x ↦ by
      rw [ContinuousLinearMap.exp_add_smul, ContinuousLinearMap.comp_apply],
    fun t x ↦ ?_⟩
  have hd := (hasDerivAt_exp_smul_const (matCLM A) t).clm_apply (hasDerivAt_const t x)
  rw [ContinuousLinearMap.map_zero, add_zero] at hd
  have hcomm : (NormedSpace.exp (t • matCLM A) * matCLM A) x =
      matCLM A (NormedSpace.exp (t • matCLM A) x) := by
    have hc : Commute (t • matCLM A) (matCLM A) := (Commute.refl (matCLM A)).smul_left t
    rw [hc.exp_left.eq]
    rfl
  exact hd.congr_deriv hcomm

/-- Continuous-time Koopman composition operator `[𝕌_t ψ](x) = ψ(s_t(x))`, bridging directly to
`Dynamics.Semigroup.koopmanOp`. -/
def koopmanU {X F : Type*} (s : ℝ → X → X) (t : ℝ) (ψ : X → F) : X → F :=
  Dynamics.Semigroup.koopmanOp s t ψ

/-- Definitional bridge `koopmanU = Dynamics.Semigroup.koopmanOp`. -/
theorem koopmanU_def {X F : Type*} (s : ℝ → X → X) (t : ℝ) (ψ : X → F) :
    koopmanU s t ψ = Dynamics.Semigroup.koopmanOp s t ψ := rfl

@[simp, grind =]
theorem koopmanU_apply {X F : Type*} (s : ℝ → X → X) (t : ℝ) (ψ : X → F) (x : X) :
    koopmanU s t ψ x = ψ (s t x) := rfl

/-- At `t = 0`, `koopmanU s 0 ψ x = ψ x` on an invariant set `Ω` of `IsFlowOn`. -/
theorem IsFlowOn.koopmanU_zero {n : ℕ} {F : Type*}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) (ψ : EuclideanSpace ℝ (Fin n) → F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    koopmanU s 0 ψ x = ψ x := by
  rw [koopmanU_apply, hs.map_zero hx]

/-- Cocycle identity `koopmanU s (t₁ + t₂) ψ x = koopmanU s t₂ (koopmanU s t₁ ψ) x` on `Ω`. -/
theorem IsFlowOn.koopmanU_add {n : ℕ} {F : Type*}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) (t₁ t₂ : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    koopmanU s (t₁ + t₂) ψ x = koopmanU s t₂ (koopmanU s t₁ ψ) x := by
  rw [koopmanU_apply, koopmanU_apply, koopmanU_apply, hs.map_add t₁ t₂ hx]

/-- Infinitesimal Koopman generator `(𝓚_f ψ)(x) = Dψ(x)(f(x))` associated with the vector field
`f` over `[RCLike 𝕜]` (`ℝ` or `ℂ`). -/
noncomputable def koopmanGen {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) : 𝕜 :=
  fderiv ℝ ψ x (f x)

/-- Definitional unfolding of `koopmanGen`. -/
theorem koopmanGen_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → 𝕜) :
    koopmanGen f ψ = fun x ↦ fderiv ℝ ψ x (f x) := rfl

@[simp, grind =]
theorem koopmanGen_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → 𝕜) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGen f ψ x = fderiv ℝ ψ x (f x) := rfl

/-- For real-valued observables, `koopmanGen f ψ x = ⟪∇ ψ x, f x⟫_ℝ`. -/
theorem koopmanGen_eq_inner_gradient {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGen f ψ x = ⟪∇ ψ x, f x⟫_ℝ := by
  rw [koopmanGen_apply, inner_gradient_left]

/-- Infinitesimal generator limit at `t = 0`: if `IsFlowOn f Ω s`, `x ∈ Ω`, and `ψ` is
differentiable at `x`, then `t ↦ ψ(s_t(x))` has derivative `koopmanGen f ψ x` at `0`. -/
theorem hasDerivAt_koopmanU_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → 𝕜} (hψ : DifferentiableAt ℝ ψ x) :
    HasDerivAt (fun t ↦ koopmanU s t ψ x) (koopmanGen f ψ x) 0 := by
  have htraj : HasDerivAt (fun t ↦ s t x) (f x) 0 := by
    have h0 := hs.hasDerivAt 0 hx
    rw [hs.map_zero hx] at h0
    exact h0
  have hψ0 : HasFDerivAt ψ (fderiv ℝ ψ x) (s 0 x) := by
    rw [hs.map_zero hx]
    exact hψ.hasFDerivAt
  exact hψ0.comp_hasDerivAt 0 htraj

/-- Bridge to `Dynamics.Semigroup.HasKoopmanGenerator` for differentiable observables along a
global flow `IsFlowOf f s`. -/
theorem IsFlowOf.hasKoopmanGenerator {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOf f s) {ψ : EuclideanSpace ℝ (Fin n) → 𝕜} (hψ : Differentiable ℝ ψ) :
    Dynamics.Semigroup.HasKoopmanGenerator s ψ (koopmanGen f ψ) :=
  fun x ↦ (hasDerivAt_koopmanU_zero hs (mem_univ x) (hψ x)).hasDerivWithinAt

/-- Trajectory form of the Koopman evolution equation: `τ ↦ [𝕌_τ ψ](x)` has derivative
`koopmanGen f ψ (s t x)` at `t`. -/
theorem hasDerivAt_koopmanU_eval {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (t : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → 𝕜} (hψ : DifferentiableAt ℝ ψ (s t x)) :
    HasDerivAt (fun τ ↦ koopmanU s τ ψ x) (koopmanGen f ψ (s t x)) t :=
  hψ.hasFDerivAt.comp_hasDerivAt t (hs.hasDerivAt t hx)

/-- Flow pushforward invariance of the vector field: `D(s_t)(x)(f(x)) = f(s_t(x))` whenever `s t`
is differentiable at `x ∈ Ω`. -/
theorem IsFlowOn.fderiv_flow_apply_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (t : ℝ)
    (hst : DifferentiableAt ℝ (s t) x) :
    fderiv ℝ (s t) x (f x) = f (s t x) := by
  have h1 : HasDerivAt (fun h : ℝ ↦ s (t + h) x) (f (s t x)) 0 := by
    have hshift : HasDerivAt (fun h : ℝ ↦ t + h) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add t
    have hd : HasDerivAt (fun τ ↦ s τ x) (f (s t x)) (t + 0) := by
      rw [add_zero]
      exact hs.hasDerivAt t hx
    have hcomp : HasDerivAt (fun h : ℝ ↦ s (t + h) x) ((1 : ℝ) • f (s t x)) 0 := by
      convert hd.scomp (0 : ℝ) hshift
      simp only [Function.comp_apply]
    simpa only [one_smul] using hcomp
  have h2 : HasDerivAt (fun h : ℝ ↦ s t (s h x)) (fderiv ℝ (s t) x (f x)) 0 := by
    have h0 : HasDerivAt (fun h : ℝ ↦ s h x) (f x) 0 := by
      have ht0 := hs.hasDerivAt 0 hx
      rw [hs.map_zero hx] at ht0
      exact ht0
    have hst' : HasFDerivAt (s t) (fderiv ℝ (s t) x) (s 0 x) := by
      rw [hs.map_zero hx]
      exact hst.hasFDerivAt
    exact hst'.comp_hasDerivAt 0 h0
  have heq : (fun h : ℝ ↦ s t (s h x)) = (fun h : ℝ ↦ s (t + h) x) :=
    funext fun h ↦ (hs.map_add t h hx).symm
  exact (heq ▸ h2).unique h1

/-- Spatial Koopman advection PDE: for `φ(x, t) = koopmanU s t ψ x = ψ(s_t(x))`, when `s t` is
differentiable at `x ∈ Ω` and `ψ` is differentiable at `s t x`, `∂_t φ(x, t) = (𝓚_f φ(·, t))(x)`
with initial condition `φ(x, 0) = ψ(x)`. -/
theorem hasDerivAt_koopmanU_advection {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (t : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → 𝕜} (hψ : DifferentiableAt ℝ ψ (s t x))
    (hst : DifferentiableAt ℝ (s t) x) :
    HasDerivAt (fun τ ↦ koopmanU s τ ψ x) (koopmanGen f (koopmanU s t ψ) x) t ∧
      koopmanU s 0 ψ x = ψ x := by
  refine ⟨?_, hs.koopmanU_zero ψ hx⟩
  have hcomp : HasFDerivAt (koopmanU s t ψ) ((fderiv ℝ ψ (s t x)).comp (fderiv ℝ (s t) x)) x :=
    hψ.hasFDerivAt.comp x hst.hasFDerivAt
  have hgen : koopmanGen f (koopmanU s t ψ) x = koopmanGen f ψ (s t x) := by
    rw [koopmanGen_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      hs.fderiv_flow_apply_eq hx t hst, koopmanGen_apply]
  rw [hgen]
  exact hasDerivAt_koopmanU_eval hs hx t hψ

/-- Koopman operator eigenfunction on `Ω` over `[RCLike 𝕜]`:
`ϕ(s_t(x)) = exp(λ t) ϕ(x)` for all `t ∈ ℝ` and `x ∈ Ω`. -/
def IsKoopmanEigenfunctionOn {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : 𝕜)
    (ϕ : EuclideanSpace ℝ (Fin n) → 𝕜) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Ω, ϕ (s t x) = NormedSpace.exp (lam * (t : 𝕜)) * ϕ x

/-- Definitional unfolding of `IsKoopmanEigenfunctionOn`. -/
theorem isKoopmanEigenfunctionOn_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : 𝕜)
    (ϕ : EuclideanSpace ℝ (Fin n) → 𝕜) :
    IsKoopmanEigenfunctionOn s Ω lam ϕ =
      (∀ t : ℝ, ∀ x ∈ Ω, ϕ (s t x) = NormedSpace.exp (lam * (t : 𝕜)) * ϕ x) := rfl

@[simp, grind =]
theorem isKoopmanEigenfunctionOn_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : 𝕜}
    {ϕ : EuclideanSpace ℝ (Fin n) → 𝕜} :
    IsKoopmanEigenfunctionOn s Ω lam ϕ ↔
      ∀ t : ℝ, ∀ x ∈ Ω, ϕ (s t x) = NormedSpace.exp (lam * (t : 𝕜)) * ϕ x := Iff.rfl

/-- Real specialization of `IsKoopmanEigenfunctionOn` in terms of `Real.exp`. -/
theorem isKoopmanEigenfunctionOn_real_iff {n : ℕ}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsKoopmanEigenfunctionOn s Ω lam ϕ ↔
      ∀ t : ℝ, ∀ x ∈ Ω, ϕ (s t x) = Real.exp (lam * t) * ϕ x := by
  simp [IsKoopmanEigenfunctionOn, Real.exp_eq_exp_ℝ]

/-- Complex specialization of `IsKoopmanEigenfunctionOn` in terms of `Complex.exp`. -/
theorem isKoopmanEigenfunctionOn_complex_iff {n : ℕ}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℂ}
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} :
    IsKoopmanEigenfunctionOn s Ω lam ϕ ↔
      ∀ t : ℝ, ∀ x ∈ Ω, ϕ (s t x) = Complex.exp (lam * (t : ℂ)) * ϕ x := by
  simp [IsKoopmanEigenfunctionOn, Complex.exp_eq_exp_ℂ]

/-- Koopman infinitesimal generator eigenfunction on `Ω` over `[RCLike 𝕜]`:
`ϕ` is differentiable at every `x ∈ Ω` and `(𝓚_f ϕ)(x) = λ ϕ(x)`. -/
def IsKoopmanGenEigenfunctionOn {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : 𝕜)
    (ϕ : EuclideanSpace ℝ (Fin n) → 𝕜) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ ϕ x ∧ koopmanGen f ϕ x = lam * ϕ x

/-- Definitional unfolding of `IsKoopmanGenEigenfunctionOn`. -/
theorem isKoopmanGenEigenfunctionOn_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : 𝕜)
    (ϕ : EuclideanSpace ℝ (Fin n) → 𝕜) :
    IsKoopmanGenEigenfunctionOn f Ω lam ϕ =
      (∀ x ∈ Ω, DifferentiableAt ℝ ϕ x ∧ koopmanGen f ϕ x = lam * ϕ x) := rfl

@[simp, grind =]
theorem isKoopmanGenEigenfunctionOn_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : 𝕜}
    {ϕ : EuclideanSpace ℝ (Fin n) → 𝕜} :
    IsKoopmanGenEigenfunctionOn f Ω lam ϕ ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ ϕ x ∧ koopmanGen f ϕ x = lam * ϕ x := Iff.rfl

private lemma real_smul_eq_mul_comm {𝕜 : Type*} [RCLike 𝕜] (t : ℝ) (lam : 𝕜) :
    t • lam = lam * (t : 𝕜) := by
  rw [Algebra.smul_def, RCLike.algebraMap_eq_ofReal, mul_comm]

/-- Differentiating `IsKoopmanEigenfunctionOn` at `t = 0` yields `IsKoopmanGenEigenfunctionOn`. -/
theorem IsKoopmanEigenfunctionOn.isKoopmanGenEigenfunctionOn {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) {lam : 𝕜} {ϕ : EuclideanSpace ℝ (Fin n) → 𝕜}
    (heig : IsKoopmanEigenfunctionOn s Ω lam ϕ)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ ϕ x) :
    IsKoopmanGenEigenfunctionOn f Ω lam ϕ := by
  intro x hx
  refine ⟨hdiff x hx, ?_⟩
  have hd_left : HasDerivAt (fun t : ℝ ↦ ϕ (s t x)) (koopmanGen f ϕ x) 0 :=
    hasDerivAt_koopmanU_zero hs hx (hdiff x hx)
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • lam)) lam 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const lam (0 : ℝ)
  have hd_right : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (lam * (t : 𝕜)) * ϕ x)
      (lam * ϕ x) 0 := by
    have hm := hexp.mul_const (ϕ x)
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [real_smul_eq_mul_comm])
  have heq : (fun t : ℝ ↦ ϕ (s t x)) = fun t : ℝ ↦ NormedSpace.exp (lam * (t : 𝕜)) * ϕ x :=
    funext fun t ↦ heig t x hx
  exact hd_left.unique (heq ▸ hd_right)

/-- Integrating `IsKoopmanGenEigenfunctionOn` along trajectories of `IsFlowOn` yields
`IsKoopmanEigenfunctionOn` for all `t ∈ ℝ`. -/
theorem IsKoopmanGenEigenfunctionOn.isKoopmanEigenfunctionOn {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) {lam : 𝕜} {ϕ : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hgen : IsKoopmanGenEigenfunctionOn f Ω lam ϕ) :
    IsKoopmanEigenfunctionOn s Ω lam ϕ := by
  intro t x hx
  let g : ℝ → 𝕜 := fun τ ↦ NormedSpace.exp ((-τ) • lam) * ϕ (s τ x)
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g 0 τ := by
    intro τ
    have hsτ : s τ x ∈ Ω := hs.mem τ hx
    obtain ⟨hdiff_τ, hgen_τ⟩ := hgen (s τ x) hsτ
    have hd_ϕ : HasDerivAt (fun u : ℝ ↦ ϕ (s u x)) (lam * ϕ (s τ x)) τ := by
      rw [← hgen_τ]
      exact hasDerivAt_koopmanU_eval hs hx τ hdiff_τ
    have hd_exp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • lam))
        (NormedSpace.exp ((-τ) • lam) * (-lam)) τ := by
      have h1 := hasDerivAt_exp_smul_const (-lam) τ
      have heq_fn : (fun u : ℝ ↦ NormedSpace.exp (u • (-lam))) =
          fun u : ℝ ↦ NormedSpace.exp ((-u) • lam) := by
        funext u
        rw [smul_neg, neg_smul]
      rw [heq_fn, smul_neg, ← neg_smul] at h1
      exact h1
    refine (hd_exp.mul hd_ϕ).congr_deriv ?_
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hg_deriv τ).differentiableAt)
      (fun τ ↦ (hg_deriv τ).deriv) t 0
  have hg0 : g 0 = ϕ x := by
    simp [g, hs.map_zero hx]
  rw [hg0] at hconst
  calc ϕ (s t x)
      = (NormedSpace.exp (t • lam) * NormedSpace.exp ((-t) • lam)) * ϕ (s t x) := by
          rw [← NormedSpace.exp_add_of_commute (Commute.all _ _), ← add_smul, add_neg_cancel,
            zero_smul, NormedSpace.exp_zero, one_mul]
    _ = NormedSpace.exp (t • lam) * g t := by simp only [g, mul_assoc]
    _ = NormedSpace.exp (lam * (t : 𝕜)) * ϕ x := by
          rw [hconst, real_smul_eq_mul_comm]

/-- Exact equivalence between Koopman operator eigenfunctions and Koopman generator eigenfunctions
along an autonomous flow `IsFlowOn f Ω s` when `ϕ` is differentiable on `Ω`. -/
theorem isKoopmanEigenfunctionOn_iff_isKoopmanGenEigenfunctionOn {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) {lam : 𝕜} {ϕ : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ ϕ x) :
    IsKoopmanEigenfunctionOn s Ω lam ϕ ↔ IsKoopmanGenEigenfunctionOn f Ω lam ϕ :=
  ⟨fun heig ↦ heig.isKoopmanGenEigenfunctionOn hs hdiff,
   fun hgen ↦ hgen.isKoopmanEigenfunctionOn hs⟩

/-- Nonnegative real eigenfunctions are closed under real powers `ϕ₁ ^ k₁ * ϕ₂ ^ k₂` for
`IsKoopmanEigenfunctionOn` with eigenvalue `k₁ * λ₁ + k₂ * λ₂` (generalizing `k₁, k₂ > 0`). -/
theorem isKoopmanEigenfunctionOn_rpow_mul {n : ℕ}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam₁ lam₂ : ℝ} (k₁ k₂ : ℝ)
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ₁_nn : ∀ x ∈ Ω, 0 ≤ ϕ₁ x) (hϕ₂_nn : ∀ x ∈ Ω, 0 ≤ ϕ₂ x)
    (hϕ₁ : IsKoopmanEigenfunctionOn s Ω lam₁ ϕ₁)
    (hϕ₂ : IsKoopmanEigenfunctionOn s Ω lam₂ ϕ₂) :
    IsKoopmanEigenfunctionOn s Ω (k₁ * lam₁ + k₂ * lam₂)
      (fun x ↦ ϕ₁ x ^ k₁ * ϕ₂ x ^ k₂) := by
  rw [isKoopmanEigenfunctionOn_real_iff] at hϕ₁ hϕ₂ ⊢
  intro t x hx
  rw [hϕ₁ t x hx, hϕ₂ t x hx,
    Real.mul_rpow (Real.exp_nonneg _) (hϕ₁_nn x hx),
    Real.mul_rpow (Real.exp_nonneg _) (hϕ₂_nn x hx),
    ← Real.exp_mul, ← Real.exp_mul]
  calc (Real.exp (lam₁ * t * k₁) * ϕ₁ x ^ k₁) * (Real.exp (lam₂ * t * k₂) * ϕ₂ x ^ k₂)
      = (Real.exp (lam₁ * t * k₁) * Real.exp (lam₂ * t * k₂)) * (ϕ₁ x ^ k₁ * ϕ₂ x ^ k₂) := by ring
    _ = Real.exp ((k₁ * lam₁ + k₂ * lam₂) * t) * (ϕ₁ x ^ k₁ * ϕ₂ x ^ k₂) := by
          rw [← Real.exp_add]
          congr 2
          ring

/-- When `ϕ₁ ^ k₁ * ϕ₂ ^ k₂` is differentiable on `Ω` along `IsFlowOn f Ω s`, nonnegative real
Koopman eigenfunctions satisfy both `IsKoopmanEigenfunctionOn` and `IsKoopmanGenEigenfunctionOn`
with eigenvalue `k₁ * λ₁ + k₂ * λ₂` (generalizing `k₁, k₂ > 0`). -/
theorem isKoopmanGenEigenfunctionOn_rpow_mul {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsFlowOn f Ω s) {lam₁ lam₂ : ℝ} (k₁ k₂ : ℝ)
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ₁_nn : ∀ x ∈ Ω, 0 ≤ ϕ₁ x) (hϕ₂_nn : ∀ x ∈ Ω, 0 ≤ ϕ₂ x)
    (hϕ₁ : IsKoopmanEigenfunctionOn s Ω lam₁ ϕ₁)
    (hϕ₂ : IsKoopmanEigenfunctionOn s Ω lam₂ ϕ₂)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ ϕ₁ y ^ k₁ * ϕ₂ y ^ k₂) x) :
    IsKoopmanEigenfunctionOn s Ω (k₁ * lam₁ + k₂ * lam₂) (fun x ↦ ϕ₁ x ^ k₁ * ϕ₂ x ^ k₂) ∧
      IsKoopmanGenEigenfunctionOn f Ω (k₁ * lam₁ + k₂ * lam₂)
        (fun x ↦ ϕ₁ x ^ k₁ * ϕ₂ x ^ k₂) := by
  have heig := isKoopmanEigenfunctionOn_rpow_mul k₁ k₂ hϕ₁_nn hϕ₂_nn hϕ₁ hϕ₂
  exact ⟨heig, heig.isKoopmanGenEigenfunctionOn hs hdiff⟩

/-- Multi-index Koopman eigenfunction monomial `ϕ^α(x) = ∏ i, ϕ_i(x)^(α_i)` over `[RCLike 𝕜]`. -/
def koopmanMonomial {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : 𝕜 :=
  ∏ i : Fin m, ϕ i x ^ α i

/-- Definitional unfolding of `koopmanMonomial`. -/
theorem koopmanMonomial_def {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜) (α : Fin m → ℕ) :
    koopmanMonomial ϕ α = fun x ↦ ∏ i : Fin m, ϕ i x ^ α i := rfl

@[simp, grind =]
theorem koopmanMonomial_apply {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    koopmanMonomial ϕ α x = ∏ i : Fin m, ϕ i x ^ α i := rfl

private lemma exp_pow_nat_rclike {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) (k : ℕ) :
    (NormedSpace.exp z) ^ k = NormedSpace.exp ((k : 𝕜) * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← NormedSpace.exp_add_of_commute (Commute.all _ _)]
    push_cast
    ring_nf

private lemma prod_exp_eq_exp_sum_rclike {ι 𝕜 : Type*} [RCLike 𝕜] (S : Finset ι) (z : ι → 𝕜) :
    (∏ i ∈ S, NormedSpace.exp (z i)) = NormedSpace.exp (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      NormedSpace.exp_add_of_commute (Commute.all _ _)]

/-- Multi-index monomial closure for `IsKoopmanEigenfunctionOn` over `[RCLike 𝕜]` (unconditional,
requiring zero sign restrictions): if each `ϕ i` has eigenvalue `lam i`, then `koopmanMonomial ϕ α`
has eigenvalue `∑ i, (α i : 𝕜) * lam i`. -/
theorem isKoopmanEigenfunctionOn_koopmanMonomial {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {lam : Fin m → 𝕜} {ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜}
    (hϕ : ∀ i, IsKoopmanEigenfunctionOn s Ω (lam i) (ϕ i)) (α : Fin m → ℕ) :
    IsKoopmanEigenfunctionOn s Ω (∑ i : Fin m, (α i : 𝕜) * lam i) (koopmanMonomial ϕ α) := by
  intro t x hx
  simp only [koopmanMonomial_apply]
  have hterm : ∀ i : Fin m,
      ϕ i (s t x) ^ α i =
        NormedSpace.exp ((α i : 𝕜) * lam i * (t : 𝕜)) * (ϕ i x ^ α i) := by
    intro i
    rw [hϕ i t x hx, mul_pow, exp_pow_nat_rclike, mul_assoc]
  calc (∏ i : Fin m, ϕ i (s t x) ^ α i)
      = ∏ i : Fin m, (NormedSpace.exp ((α i : 𝕜) * lam i * (t : 𝕜)) * (ϕ i x ^ α i)) :=
          Finset.prod_congr rfl fun i _ ↦ hterm i
    _ = (∏ i : Fin m, NormedSpace.exp ((α i : 𝕜) * lam i * (t : 𝕜))) *
          ∏ i : Fin m, ϕ i x ^ α i := Finset.prod_mul_distrib
    _ = NormedSpace.exp ((∑ i : Fin m, (α i : 𝕜) * lam i) * (t : 𝕜)) *
          ∏ i : Fin m, ϕ i x ^ α i := by
          rw [prod_exp_eq_exp_sum_rclike, Finset.sum_mul]

/-- Leibniz product closure for `IsKoopmanGenEigenfunctionOn` over `[RCLike 𝕜]`. -/
theorem IsKoopmanGenEigenfunctionOn.mul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam₁ lam₂ : 𝕜}
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin n) → 𝕜}
    (h₁ : IsKoopmanGenEigenfunctionOn f Ω lam₁ ϕ₁)
    (h₂ : IsKoopmanGenEigenfunctionOn f Ω lam₂ ϕ₂) :
    IsKoopmanGenEigenfunctionOn f Ω (lam₁ + lam₂) (fun x ↦ ϕ₁ x * ϕ₂ x) := by
  intro x hx
  obtain ⟨hd₁, hg₁⟩ := h₁ x hx
  obtain ⟨hd₂, hg₂⟩ := h₂ x hx
  refine ⟨hd₁.mul hd₂, ?_⟩
  have hfd : fderiv ℝ (fun y ↦ ϕ₁ y * ϕ₂ y) x =
      ϕ₁ x • fderiv ℝ ϕ₂ x + ϕ₂ x • fderiv ℝ ϕ₁ x :=
    (hd₁.hasFDerivAt.mul hd₂.hasFDerivAt).fderiv
  rw [koopmanGen_apply, hfd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [koopmanGen_apply] at hg₁ hg₂
  rw [hg₁, hg₂]
  ring

private lemma isKoopmanGenEigenfunctionOn_pow {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : 𝕜}
    {ϕ : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hϕ : IsKoopmanGenEigenfunctionOn f Ω lam ϕ) (k : ℕ) :
    IsKoopmanGenEigenfunctionOn f Ω ((k : 𝕜) * lam) (fun x ↦ ϕ x ^ k) := by
  induction k with
  | zero =>
    intro x _
    simp only [pow_zero]
    exact ⟨differentiableAt_const (1 : 𝕜), by simp [koopmanGen_apply]⟩
  | succ k ih =>
    have hmul := ih.mul hϕ
    have heq : (k : 𝕜) * lam + lam = ((k + 1 : ℕ) : 𝕜) * lam := by
      push_cast
      ring
    simpa only [pow_succ, heq] using hmul

/-- Multi-index monomial closure for `IsKoopmanGenEigenfunctionOn` over `[RCLike 𝕜]`
(unconditional, with automatic differentiability and zero flow or sign assumptions). -/
theorem isKoopmanGenEigenfunctionOn_koopmanMonomial {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {lam : Fin m → 𝕜} {ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜}
    (hϕ : ∀ i, IsKoopmanGenEigenfunctionOn f Ω (lam i) (ϕ i)) (α : Fin m → ℕ) :
    IsKoopmanGenEigenfunctionOn f Ω (∑ i : Fin m, (α i : 𝕜) * lam i) (koopmanMonomial ϕ α) := by
  suffices hfin : ∀ S : Finset (Fin m),
      IsKoopmanGenEigenfunctionOn f Ω (∑ i ∈ S, (α i : 𝕜) * lam i)
        (fun x ↦ ∏ i ∈ S, ϕ i x ^ α i) by
    exact hfin Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    intro x _
    exact ⟨differentiableAt_const _, by simp [koopmanGen_apply]⟩
  | @insert a S ha ih =>
    have hpow := isKoopmanGenEigenfunctionOn_pow (hϕ a) (α a)
    have hmul := hpow.mul ih
    simpa only [Finset.sum_insert ha, Finset.prod_insert ha] using hmul

/-- Finite Koopman mode decomposition (KMD) expansion
`g(x) = ∑ α ∈ 𝒜, gBar α * ∏ i, ϕ_i(x)^(α_i)` over a finite multi-index dictionary `𝒜`. -/
def kmdExpansion {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (𝒜 : Finset (Fin m → ℕ)) (gBar : (Fin m → ℕ) → 𝕜)
    (ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) : 𝕜 :=
  ∑ α ∈ 𝒜, gBar α * koopmanMonomial ϕ α x

/-- Definitional unfolding of `kmdExpansion`. -/
theorem kmdExpansion_def {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (𝒜 : Finset (Fin m → ℕ)) (gBar : (Fin m → ℕ) → 𝕜)
    (ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜) :
    kmdExpansion 𝒜 gBar ϕ = fun x ↦ ∑ α ∈ 𝒜, gBar α * koopmanMonomial ϕ α x := rfl

@[simp, grind =]
theorem kmdExpansion_apply {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (𝒜 : Finset (Fin m → ℕ)) (gBar : (Fin m → ℕ) → 𝕜)
    (ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) :
    kmdExpansion 𝒜 gBar ϕ x = ∑ α ∈ 𝒜, gBar α * koopmanMonomial ϕ α x := rfl

/-- Exact modal time-evolution of `kmdExpansion` under `Dynamics.Semigroup.koopmanOp`. -/
theorem koopmanOp_kmdExpansion {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {lam : Fin m → 𝕜} {ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜}
    (hϕ : ∀ i, IsKoopmanEigenfunctionOn s Ω (lam i) (ϕ i))
    (𝒜 : Finset (Fin m → ℕ)) (gBar : (Fin m → ℕ) → 𝕜)
    (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    Dynamics.Semigroup.koopmanOp s t (kmdExpansion 𝒜 gBar ϕ) x =
      ∑ α ∈ 𝒜, gBar α * NormedSpace.exp ((∑ i : Fin m, (α i : 𝕜) * lam i) * (t : 𝕜)) *
        koopmanMonomial ϕ α x := by
  simp only [Dynamics.Semigroup.koopmanOp_apply, kmdExpansion_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [isKoopmanEigenfunctionOn_koopmanMonomial hϕ α t x hx, mul_assoc]

/-- Exact modal time-evolution of `kmdExpansion` under `koopmanU`. -/
theorem koopmanU_kmdExpansion {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {lam : Fin m → 𝕜} {ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜}
    (hϕ : ∀ i, IsKoopmanEigenfunctionOn s Ω (lam i) (ϕ i))
    (𝒜 : Finset (Fin m → ℕ)) (gBar : (Fin m → ℕ) → 𝕜)
    (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    koopmanU s t (kmdExpansion 𝒜 gBar ϕ) x =
      ∑ α ∈ 𝒜, gBar α * NormedSpace.exp ((∑ i : Fin m, (α i : 𝕜) * lam i) * (t : 𝕜)) *
        koopmanMonomial ϕ α x :=
  koopmanOp_kmdExpansion hϕ 𝒜 gBar t hx

/-- Infinitesimal generator action on a finite KMD expansion `kmdExpansion 𝒜 gBar ϕ`. -/
theorem koopmanGen_kmdExpansion {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {lam : Fin m → 𝕜} {ϕ : Fin m → EuclideanSpace ℝ (Fin n) → 𝕜}
    (hϕ : ∀ i, IsKoopmanGenEigenfunctionOn f Ω (lam i) (ϕ i))
    (𝒜 : Finset (Fin m → ℕ)) (gBar : (Fin m → ℕ) → 𝕜)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (kmdExpansion 𝒜 gBar ϕ) x ∧
      koopmanGen f (kmdExpansion 𝒜 gBar ϕ) x =
        ∑ α ∈ 𝒜, gBar α * (∑ i : Fin m, (α i : 𝕜) * lam i) * koopmanMonomial ϕ α x := by
  have hmono : ∀ α : Fin m → ℕ,
      DifferentiableAt ℝ (koopmanMonomial ϕ α) x ∧
        koopmanGen f (koopmanMonomial ϕ α) x =
          (∑ i : Fin m, (α i : 𝕜) * lam i) * koopmanMonomial ϕ α x :=
    fun α ↦ isKoopmanGenEigenfunctionOn_koopmanMonomial hϕ α x hx
  have hdiff_sum : DifferentiableAt ℝ (kmdExpansion 𝒜 gBar ϕ) x := by
    rw [kmdExpansion_def]
    exact DifferentiableAt.fun_sum fun α _ ↦ (differentiableAt_const (gBar α)).mul (hmono α).1
  refine ⟨hdiff_sum, ?_⟩
  have hhas : HasFDerivAt (kmdExpansion 𝒜 gBar ϕ)
      (∑ α ∈ 𝒜, gBar α • fderiv ℝ (koopmanMonomial ϕ α) x) x := by
    rw [kmdExpansion_def]
    exact HasFDerivAt.fun_sum fun α _ ↦ (hmono α).1.hasFDerivAt.const_mul (gBar α)
  rw [koopmanGen_apply, hhas.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]
  have hα := (hmono α).2
  rw [koopmanGen_apply] at hα
  rw [hα, mul_assoc]

end KoopmanSpectral

end Papers.arxiv_2606_30487
