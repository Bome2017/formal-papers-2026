module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Ávila, Manuel Castro, Victor
   Michel-Dansac, José M. Gallardo, "Well-Balanced Schemes for Hyperbolic Kinetic Relaxation",
   arXiv:2605.25887, https://arxiv.org/abs/2605.25887. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Hyperbolic Balance Laws and Two-Velocity Kinetic Representation

This module formalizes one-dimensional hyperbolic systems of balance laws on open convex subsets of
`EuclideanSpace ℝ (Fin m)`, stationary solutions `∂_x F(u^e) = S(u^e, x)`, the two-velocity
(`D1Q2`) kinetic equilibrium functions `m_±(u) = u / 2 ± F(u) / (2 λ)`, Chapman-Enskog kinetic
source terms `g_±(u, x) = (∇_u m_±(u)) S(u, x)`, the subcharacteristic stability condition, and
macroscopic moment recovery from Sections 1 and 2.1 of Ávila León, Castro Díaz, Gallardo, and
Michel-Dansac (`arXiv:2605.25887v2`).

## Main declarations

- `Papers.«arxiv-2605.25887».BalanceLaw`: one-dimensional hyperbolic system of `m` balance laws on
  an open convex state domain `Ω ⊆ EuclideanSpace ℝ (Fin m)`.
- `Papers.«arxiv-2605.25887».BalanceLaw.IsClassicalSolution`,
  `Papers.«arxiv-2605.25887».BalanceLaw.IsStationarySolution`: classical space-time solutions and
  smooth stationary profiles satisfying `∂_x F(u^e) = S(u^e, x)`.
- `Papers.«arxiv-2605.25887».kineticEqPos`, `Papers.«arxiv-2605.25887».kineticEqNeg`: kinetic
  equilibrium functions `m_±(u) = u / 2 ± F(u) / (2 λ)` and their `iff` characterization.
- `Papers.«arxiv-2605.25887».kineticSourcePos`, `Papers.«arxiv-2605.25887».kineticSourceNeg`:
  Chapman-Enskog kinetic source terms `g_±(u, x) = (∇_u m_±(u)) S(u, x)` and source consistency.
- `Papers.«arxiv-2605.25887».SatisfiesSubcharacteristic`: subcharacteristic condition
  `λ ≥ max_k |λ_k|`.
- `Papers.«arxiv-2605.25887».IsKineticRelaxationSol`,
  `Papers.«arxiv-2605.25887».IsKineticRelaxationSol.summed_balance_eq`,
  `Papers.«arxiv-2605.25887».isClassicalSolution_of_kineticEquilibrium`: continuous two-velocity
  kinetic relaxation system and macroscopic balance recovery in the zero-relaxation limit.

## Source correspondence

- `arXiv:2605.25887v2`, Section 1, eq. (1.1): `BalanceLaw`, `BalanceLaw.IsClassicalSolution`.
- Section 2.1, eqs. (2.1)–(2.7): `kineticEqPos`, `kineticEqNeg`,
  `kineticEqPos_add_kineticEqNeg`, `lam_smul_kineticEqPos_sub_kineticEqNeg`,
  `eq_kineticEqPos_and_kineticEqNeg_iff`, `kineticSourcePos`, `kineticSourceNeg`,
  `kineticSourceNeg_add_kineticSourcePos`, `SatisfiesSubcharacteristic`, `IsKineticRelaxationSol`,
  `IsKineticRelaxationSol.summed_balance_eq`, `isClassicalSolution_of_kineticEquilibrium`.
- Section 2.2, eq. (2.11): `BalanceLaw.IsStationarySolution`.
-/

public section

namespace Papers.arxiv_2605_25887

/-! ### One-Dimensional Hyperbolic Systems of Balance Laws -/

/-- A one-dimensional hyperbolic system of `m` balance laws `∂_t u + ∂_x F(u) = S(u, x)` on an
open convex state domain `Ω ⊆ EuclideanSpace ℝ (Fin m)`, where at each `u ∈ Ω` the flux Fréchet
derivative `∇_u F(u)` admits a basis of eigenvectors in `ℝ^m` with real eigenvalues. -/
@[ext]
structure BalanceLaw (m : ℕ) where
  /-- Open convex set `Ω ⊆ ℝ^m` of admissible physical states. -/
  domain : Set (EuclideanSpace ℝ (Fin m))
  /-- Openness of the admissible state domain `Ω`. -/
  isOpen_domain : IsOpen domain
  /-- Convexity of the admissible state domain `Ω`. -/
  convex_domain : Convex ℝ domain
  /-- Physical flux map `F : ℝ^m → ℝ^m`. -/
  flux : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  /-- Differentiability of the physical flux on `Ω`. -/
  differentiableOn_flux : DifferentiableOn ℝ flux domain
  /-- Hyperbolicity on `Ω`: at every admissible state `u ∈ Ω`, `fderiv ℝ flux u` admits an
  `ℝ`-basis of eigenvectors with real characteristic speeds. -/
  hyperbolic : ∀ u ∈ domain,
    ∃ (basis : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (eigenvalues : Fin m → ℝ),
      ∀ k : Fin m, fderiv ℝ flux u (basis k) = eigenvalues k • basis k
  /-- Physical source term `S(u, x)` evaluated on state `u` and spatial coordinate `x`. -/
  source : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)

/-- At any state `u` in the open domain `B.domain`, the physical flux `B.flux` is Fréchet
differentiable over `ℝ`. -/
theorem BalanceLaw.differentiableAt_flux {m : ℕ} (B : BalanceLaw m)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ B.domain) :
    DifferentiableAt ℝ B.flux u :=
  B.differentiableOn_flux.differentiableAt (B.isOpen_domain.mem_nhds hu)

/-- Classical space-time solution predicate for `∂_t u + ∂_x F(u) = S(u, x)` on `ℝ × ℝ`:
`u(x, t) ∈ Ω` everywhere, `t ↦ u(x, t)` and `x ↦ F(u(x, t))` are differentiable, and their
derivatives sum to `S(u(x, t), x)`. -/
def BalanceLaw.IsClassicalSolution {m : ℕ} (B : BalanceLaw m)
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ x t : ℝ, u x t ∈ B.domain ∧
    ∃ ut fx : EuclideanSpace ℝ (Fin m),
      HasDerivAt (fun s ↦ u x s) ut t ∧
      HasDerivAt (fun y ↦ B.flux (u y t)) fx x ∧
      ut + fx = B.source (u x t) x

lemma BalanceLaw.isClassicalSolution_def {m : ℕ} (B : BalanceLaw m)
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)) :
    B.IsClassicalSolution u =
      ∀ x t : ℝ, u x t ∈ B.domain ∧
        ∃ ut fx : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun s ↦ u x s) ut t ∧
          HasDerivAt (fun y ↦ B.flux (u y t)) fx x ∧
          ut + fx = B.source (u x t) x := by rfl

@[simp]
lemma BalanceLaw.isClassicalSolution_iff {m : ℕ} {B : BalanceLaw m}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)} :
    B.IsClassicalSolution u ↔
      ∀ x t : ℝ, u x t ∈ B.domain ∧
        ∃ ut fx : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun s ↦ u x s) ut t ∧
          HasDerivAt (fun y ↦ B.flux (u y t)) fx x ∧
          ut + fx = B.source (u x t) x := by rfl

/-- A spatial profile `uEq : ℝ → ℝ^m` is a smooth stationary solution of the balance law `B` if
`uEq(x) ∈ Ω` for all `x`, `uEq` is differentiable on `ℝ`, and `∂_x F(uEq(x)) = S(uEq(x), x)`
for every `x ∈ ℝ`. -/
def BalanceLaw.IsStationarySolution {m : ℕ} (B : BalanceLaw m)
    (uEq : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ x : ℝ, uEq x ∈ B.domain) ∧ Differentiable ℝ uEq ∧
    ∀ x : ℝ, HasDerivAt (fun y ↦ B.flux (uEq y)) (B.source (uEq x) x) x

lemma BalanceLaw.isStationarySolution_def {m : ℕ} (B : BalanceLaw m)
    (uEq : ℝ → EuclideanSpace ℝ (Fin m)) :
    B.IsStationarySolution uEq =
      ((∀ x : ℝ, uEq x ∈ B.domain) ∧ Differentiable ℝ uEq ∧
        ∀ x : ℝ, HasDerivAt (fun y ↦ B.flux (uEq y)) (B.source (uEq x) x) x) := by rfl

@[simp]
lemma BalanceLaw.isStationarySolution_iff {m : ℕ} {B : BalanceLaw m}
    {uEq : ℝ → EuclideanSpace ℝ (Fin m)} :
    B.IsStationarySolution uEq ↔
      (∀ x : ℝ, uEq x ∈ B.domain) ∧ Differentiable ℝ uEq ∧
        ∀ x : ℝ, HasDerivAt (fun y ↦ B.flux (uEq y)) (B.source (uEq x) x) x := by rfl

/-- Every stationary solution takes values in the admissible state domain `Ω`. -/
theorem BalanceLaw.IsStationarySolution.mem_domain {m : ℕ} {B : BalanceLaw m}
    {uEq : ℝ → EuclideanSpace ℝ (Fin m)} (h : B.IsStationarySolution uEq) (x : ℝ) :
    uEq x ∈ B.domain :=
  h.1 x

/-- Every stationary solution is differentiable on `ℝ`. -/
theorem BalanceLaw.IsStationarySolution.differentiable {m : ℕ} {B : BalanceLaw m}
    {uEq : ℝ → EuclideanSpace ℝ (Fin m)} (h : B.IsStationarySolution uEq) :
    Differentiable ℝ uEq :=
  h.2.1

/-- Every stationary solution satisfies `HasDerivAt (F ∘ uEq) (S(uEq x, x)) x`. -/
theorem BalanceLaw.IsStationarySolution.hasDerivAt_flux {m : ℕ} {B : BalanceLaw m}
    {uEq : ℝ → EuclideanSpace ℝ (Fin m)} (h : B.IsStationarySolution uEq) (x : ℝ) :
    HasDerivAt (fun y ↦ B.flux (uEq y)) (B.source (uEq x) x) x :=
  h.2.2 x

/-- Pointwise derivative form `deriv (F ∘ uEq) x = S(uEq x, x)` for stationary solutions. -/
theorem BalanceLaw.IsStationarySolution.deriv_flux_eq {m : ℕ} {B : BalanceLaw m}
    {uEq : ℝ → EuclideanSpace ℝ (Fin m)} (h : B.IsStationarySolution uEq) (x : ℝ) :
    deriv (fun y ↦ B.flux (uEq y)) x = B.source (uEq x) x :=
  (h.hasDerivAt_flux x).deriv

/-- Chain-rule quasilinear form `(∇_u F(uEq x)) (uEq'(x)) = S(uEq x, x)` for stationary
solutions. -/
theorem BalanceLaw.IsStationarySolution.fderiv_flux_deriv_eq {m : ℕ} {B : BalanceLaw m}
    {uEq : ℝ → EuclideanSpace ℝ (Fin m)} (h : B.IsStationarySolution uEq) (x : ℝ) :
    fderiv ℝ B.flux (uEq x) (deriv uEq x) = B.source (uEq x) x := by
  have hchain : HasDerivAt (fun y ↦ B.flux (uEq y))
      (fderiv ℝ B.flux (uEq x) (deriv uEq x)) x :=
    (B.differentiableAt_flux (h.mem_domain x)).hasFDerivAt.comp_hasDerivAt x
      (h.differentiable x).hasDerivAt
  exact hchain.unique (h.hasDerivAt_flux x)

/-- Any stationary solution `uEq` defines a time-independent classical solution
`(x, t) ↦ uEq x` of the hyperbolic balance law. -/
theorem BalanceLaw.IsStationarySolution.isClassicalSolution_const_time {m : ℕ} {B : BalanceLaw m}
    {uEq : ℝ → EuclideanSpace ℝ (Fin m)} (h : B.IsStationarySolution uEq) :
    B.IsClassicalSolution (fun x _ ↦ uEq x) := by
  intro x t
  exact ⟨h.mem_domain x, 0, B.source (uEq x) x, hasDerivAt_const t (uEq x),
    h.hasDerivAt_flux x, zero_add (B.source (uEq x) x)⟩

/-! ### Two-Velocity (`D1Q2`) Kinetic Equilibrium and Source Functions -/

section KineticEquilibrium

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-moving kinetic equilibrium function `m_+(u) = (1 / 2) • u + (2 * λ)⁻¹ • F(u)`. -/
noncomputable def kineticEqPos (flux : E → E) (lam : ℝ) (u : E) : E :=
  (2⁻¹ : ℝ) • u + (2 * lam)⁻¹ • flux u

/-- Left-moving kinetic equilibrium function `m_-(u) = (1 / 2) • u - (2 * λ)⁻¹ • F(u)`. -/
noncomputable def kineticEqNeg (flux : E → E) (lam : ℝ) (u : E) : E :=
  (2⁻¹ : ℝ) • u - (2 * lam)⁻¹ • flux u

lemma kineticEqPos_def (flux : E → E) (lam : ℝ) :
    kineticEqPos flux lam = fun u ↦ (2⁻¹ : ℝ) • u + (2 * lam)⁻¹ • flux u := by rfl

lemma kineticEqNeg_def (flux : E → E) (lam : ℝ) :
    kineticEqNeg flux lam = fun u ↦ (2⁻¹ : ℝ) • u - (2 * lam)⁻¹ • flux u := by rfl

lemma kineticEqPos_apply (flux : E → E) (lam : ℝ) (u : E) :
    kineticEqPos flux lam u = (2⁻¹ : ℝ) • u + (2 * lam)⁻¹ • flux u := by rfl

lemma kineticEqNeg_apply (flux : E → E) (lam : ℝ) (u : E) :
    kineticEqNeg flux lam u = (2⁻¹ : ℝ) • u - (2 * lam)⁻¹ • flux u := by rfl

/-- Zero-th moment consistency `m_+(u) + m_-(u) = u`. -/
@[simp]
theorem kineticEqPos_add_kineticEqNeg (flux : E → E) (lam : ℝ) (u : E) :
    kineticEqPos flux lam u + kineticEqNeg flux lam u = u := by
  rw [kineticEqPos_apply, kineticEqNeg_apply]
  module

/-- Commuted zero-th moment consistency `m_-(u) + m_+(u) = u`. -/
@[simp]
theorem kineticEqNeg_add_kineticEqPos (flux : E → E) (lam : ℝ) (u : E) :
    kineticEqNeg flux lam u + kineticEqPos flux lam u = u := by
  rw [add_comm, kineticEqPos_add_kineticEqNeg]

/-- Difference of kinetic equilibrium functions `m_+(u) - m_-(u) = λ⁻¹ • F(u)`. -/
theorem kineticEqPos_sub_kineticEqNeg (flux : E → E) (lam : ℝ) (u : E) :
    kineticEqPos flux lam u - kineticEqNeg flux lam u = lam⁻¹ • flux u := by
  rw [kineticEqPos_apply, kineticEqNeg_apply]
  have h2 : (2 * lam)⁻¹ + (2 * lam)⁻¹ = lam⁻¹ := by
    rw [mul_inv_rev]
    ring
  calc
    ((2⁻¹ : ℝ) • u + (2 * lam)⁻¹ • flux u) - ((2⁻¹ : ℝ) • u - (2 * lam)⁻¹ • flux u)
        = ((2 * lam)⁻¹ + (2 * lam)⁻¹) • flux u := by module
    _ = lam⁻¹ • flux u := by rw [h2]

/-- First-moment flux consistency `λ • m_+(u) - λ • m_-(u) = F(u)` for `λ ≠ 0`. -/
theorem lam_smul_kineticEqPos_sub_kineticEqNeg (flux : E → E) {lam : ℝ} (hlam : lam ≠ 0)
    (u : E) :
    lam • kineticEqPos flux lam u - lam • kineticEqNeg flux lam u = flux u := by
  rw [← smul_sub, kineticEqPos_sub_kineticEqNeg, smul_smul, mul_inv_cancel₀ hlam, one_smul]

/-- Factored first-moment flux consistency `λ • (m_+(u) - m_-(u)) = F(u)` for `λ ≠ 0`. -/
theorem lam_smul_sub_kineticEq (flux : E → E) {lam : ℝ} (hlam : lam ≠ 0) (u : E) :
    lam • (kineticEqPos flux lam u - kineticEqNeg flux lam u) = flux u := by
  rw [smul_sub, lam_smul_kineticEqPos_sub_kineticEqNeg flux hlam u]

/-- Algebraic characterization of `m_+` and `m_-`: for `λ ≠ 0`, a pair `(mPlus, mMinus)` satisfies
`mPlus + mMinus = u` and `λ • mPlus - λ • mMinus = F(u)` if and only if
`mPlus = m_+(u)` and `mMinus = m_-(u)`. -/
theorem eq_kineticEqPos_and_kineticEqNeg_iff (flux : E → E) {lam : ℝ} (hlam : lam ≠ 0)
    (u mPlus mMinus : E) :
    (mPlus + mMinus = u ∧ lam • mPlus - lam • mMinus = flux u) ↔
      (mPlus = kineticEqPos flux lam u ∧ mMinus = kineticEqNeg flux lam u) := by
  constructor
  · rintro ⟨hsum, hflux⟩
    have hdiff : mPlus - mMinus = lam⁻¹ • flux u := by
      calc
        mPlus - mMinus = lam⁻¹ • (lam • (mPlus - mMinus)) := by
          rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
        _ = lam⁻¹ • flux u := by rw [smul_sub, hflux]
    constructor
    · calc
        mPlus = (2⁻¹ : ℝ) • (mPlus + mMinus) + (2⁻¹ : ℝ) • (mPlus - mMinus) := by
          module
        _ = (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • (lam⁻¹ • flux u) := by rw [hsum, hdiff]
        _ = kineticEqPos flux lam u := by
          rw [kineticEqPos_apply, smul_smul, ← mul_inv]
    · calc
        mMinus = (2⁻¹ : ℝ) • (mPlus + mMinus) - (2⁻¹ : ℝ) • (mPlus - mMinus) := by
          module
        _ = (2⁻¹ : ℝ) • u - (2⁻¹ : ℝ) • (lam⁻¹ • flux u) := by rw [hsum, hdiff]
        _ = kineticEqNeg flux lam u := by
          rw [kineticEqNeg_apply, smul_smul, ← mul_inv]
  · rintro ⟨rfl, rfl⟩
    exact ⟨kineticEqPos_add_kineticEqNeg flux lam u,
      lam_smul_kineticEqPos_sub_kineticEqNeg flux hlam u⟩

/-- Fréchet derivative of `m_+`: `∇_u m_+(u) = (1 / 2) I + (2 λ)⁻¹ ∇_u F(u)`. -/
theorem hasFDerivAt_kineticEqPos {flux : E → E} {u : E} {f' : E →L[ℝ] E} (lam : ℝ)
    (hf : HasFDerivAt flux f' u) :
    HasFDerivAt (kineticEqPos flux lam)
      ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E + (2 * lam)⁻¹ • f') u :=
  ((hasFDerivAt_id u).const_smul (2⁻¹ : ℝ)).add (hf.const_smul (2 * lam)⁻¹)

/-- Fréchet derivative of `m_-`: `∇_u m_-(u) = (1 / 2) I - (2 λ)⁻¹ ∇_u F(u)`. -/
theorem hasFDerivAt_kineticEqNeg {flux : E → E} {u : E} {f' : E →L[ℝ] E} (lam : ℝ)
    (hf : HasFDerivAt flux f' u) :
    HasFDerivAt (kineticEqNeg flux lam)
      ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E - (2 * lam)⁻¹ • f') u :=
  ((hasFDerivAt_id u).const_smul (2⁻¹ : ℝ)).sub (hf.const_smul (2 * lam)⁻¹)

/-- Right-moving Chapman-Enskog kinetic source term `g_+(u, x) = (∇_u m_+(u)) S(u, x)`. -/
noncomputable def kineticSourcePos (flux : E → E) (source : E → ℝ → E) (lam : ℝ)
    (u : E) (x : ℝ) : E :=
  fderiv ℝ (kineticEqPos flux lam) u (source u x)

/-- Left-moving Chapman-Enskog kinetic source term `g_-(u, x) = (∇_u m_-(u)) S(u, x)`. -/
noncomputable def kineticSourceNeg (flux : E → E) (source : E → ℝ → E) (lam : ℝ)
    (u : E) (x : ℝ) : E :=
  fderiv ℝ (kineticEqNeg flux lam) u (source u x)

lemma kineticSourcePos_def (flux : E → E) (source : E → ℝ → E) (lam : ℝ) :
    kineticSourcePos flux source lam =
      fun u x ↦ fderiv ℝ (kineticEqPos flux lam) u (source u x) := by rfl

lemma kineticSourceNeg_def (flux : E → E) (source : E → ℝ → E) (lam : ℝ) :
    kineticSourceNeg flux source lam =
      fun u x ↦ fderiv ℝ (kineticEqNeg flux lam) u (source u x) := by rfl

lemma kineticSourcePos_apply (flux : E → E) (source : E → ℝ → E) (lam : ℝ) (u : E) (x : ℝ) :
    kineticSourcePos flux source lam u x =
      fderiv ℝ (kineticEqPos flux lam) u (source u x) := by rfl

lemma kineticSourceNeg_apply (flux : E → E) (source : E → ℝ → E) (lam : ℝ) (u : E) (x : ℝ) :
    kineticSourceNeg flux source lam u x =
      fderiv ℝ (kineticEqNeg flux lam) u (source u x) := by rfl

/-- Explicit expansion `g_+(u, x) = (1 / 2) • S(u, x) + (2 λ)⁻¹ • (∇_u F(u)) S(u, x)` when `F`
is differentiable at `u`. -/
theorem kineticSourcePos_eq_of_differentiableAt {flux : E → E} (source : E → ℝ → E) (lam : ℝ)
    {u : E} (hf : DifferentiableAt ℝ flux u) (x : ℝ) :
    kineticSourcePos flux source lam u x =
      (2⁻¹ : ℝ) • source u x + (2 * lam)⁻¹ • fderiv ℝ flux u (source u x) := by
  rw [kineticSourcePos_apply, (hasFDerivAt_kineticEqPos lam hf.hasFDerivAt).fderiv]
  simp

/-- Explicit expansion `g_-(u, x) = (1 / 2) • S(u, x) - (2 λ)⁻¹ • (∇_u F(u)) S(u, x)` when `F`
is differentiable at `u`. -/
theorem kineticSourceNeg_eq_of_differentiableAt {flux : E → E} (source : E → ℝ → E) (lam : ℝ)
    {u : E} (hf : DifferentiableAt ℝ flux u) (x : ℝ) :
    kineticSourceNeg flux source lam u x =
      (2⁻¹ : ℝ) • source u x - (2 * lam)⁻¹ • fderiv ℝ flux u (source u x) := by
  rw [kineticSourceNeg_apply, (hasFDerivAt_kineticEqNeg lam hf.hasFDerivAt).fderiv]
  simp

/-- Source consistency `g_-(u, x) + g_+(u, x) = S(u, x)` whenever `F` is differentiable at `u`. -/
theorem kineticSourceNeg_add_kineticSourcePos {flux : E → E} (source : E → ℝ → E) (lam : ℝ)
    {u : E} (hf : DifferentiableAt ℝ flux u) (x : ℝ) :
    kineticSourceNeg flux source lam u x + kineticSourcePos flux source lam u x = source u x := by
  rw [kineticSourceNeg_eq_of_differentiableAt source lam hf x,
    kineticSourcePos_eq_of_differentiableAt source lam hf x]
  module

/-- Commuted source consistency `g_+(u, x) + g_-(u, x) = S(u, x)` whenever `F` is differentiable
at `u`. -/
theorem kineticSourcePos_add_kineticSourceNeg {flux : E → E} (source : E → ℝ → E) (lam : ℝ)
    {u : E} (hf : DifferentiableAt ℝ flux u) (x : ℝ) :
    kineticSourcePos flux source lam u x + kineticSourceNeg flux source lam u x = source u x := by
  rw [add_comm, kineticSourceNeg_add_kineticSourcePos source lam hf x]

end KineticEquilibrium

/-! ### Subcharacteristic Condition and Continuous Kinetic Relaxation System -/

/-- The subcharacteristic stability condition `0 < λ` and `|λ_k| ≤ λ` for every characteristic
speed `λ_k` (`k : Fin m`). -/
def SatisfiesSubcharacteristic {m : ℕ} (eigenvalues : Fin m → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ k : Fin m, |eigenvalues k| ≤ lam

lemma satisfiesSubcharacteristic_def {m : ℕ} (eigenvalues : Fin m → ℝ) (lam : ℝ) :
    SatisfiesSubcharacteristic eigenvalues lam =
      (0 < lam ∧ ∀ k : Fin m, |eigenvalues k| ≤ lam) := by rfl

@[simp]
lemma satisfiesSubcharacteristic_iff {m : ℕ} {eigenvalues : Fin m → ℝ} {lam : ℝ} :
    SatisfiesSubcharacteristic eigenvalues lam ↔
      0 < lam ∧ ∀ k : Fin m, |eigenvalues k| ≤ lam := by rfl

theorem SatisfiesSubcharacteristic.lam_pos {m : ℕ} {eigenvalues : Fin m → ℝ} {lam : ℝ}
    (h : SatisfiesSubcharacteristic eigenvalues lam) : 0 < lam :=
  h.1

theorem SatisfiesSubcharacteristic.lam_ne_zero {m : ℕ} {eigenvalues : Fin m → ℝ} {lam : ℝ}
    (h : SatisfiesSubcharacteristic eigenvalues lam) : lam ≠ 0 :=
  h.1.ne'

/-- Classical solution predicate for the continuous two-velocity kinetic relaxation system
`∂_t f_+ + λ ∂_x f_+ = g_+(u, x) + τ⁻¹ • (m_+(u) - f_+)`,
`∂_t f_- - λ ∂_x f_- = g_-(u, x) + τ⁻¹ • (m_-(u) - f_-)` with `u = f_+ + f_-`. -/
def IsKineticRelaxationSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (flux : E → E) (source : E → ℝ → E) (lam tau : ℝ)
    (fPos fNeg : ℝ → ℝ → E) : Prop :=
  ∀ x t : ℝ,
    let u := fPos x t + fNeg x t
    ∃ dtPos dxPos dtNeg dxNeg : E,
      HasDerivAt (fun s ↦ fPos x s) dtPos t ∧
      HasDerivAt (fun y ↦ fPos y t) dxPos x ∧
      HasDerivAt (fun s ↦ fNeg x s) dtNeg t ∧
      HasDerivAt (fun y ↦ fNeg y t) dxNeg x ∧
      dtPos + lam • dxPos =
        kineticSourcePos flux source lam u x + tau⁻¹ • (kineticEqPos flux lam u - fPos x t) ∧
      dtNeg - lam • dxNeg =
        kineticSourceNeg flux source lam u x + tau⁻¹ • (kineticEqNeg flux lam u - fNeg x t)

lemma isKineticRelaxationSol_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (flux : E → E) (source : E → ℝ → E) (lam tau : ℝ) (fPos fNeg : ℝ → ℝ → E) :
    IsKineticRelaxationSol flux source lam tau fPos fNeg =
      ∀ x t : ℝ,
        let u := fPos x t + fNeg x t
        ∃ dtPos dxPos dtNeg dxNeg : E,
          HasDerivAt (fun s ↦ fPos x s) dtPos t ∧
          HasDerivAt (fun y ↦ fPos y t) dxPos x ∧
          HasDerivAt (fun s ↦ fNeg x s) dtNeg t ∧
          HasDerivAt (fun y ↦ fNeg y t) dxNeg x ∧
          dtPos + lam • dxPos =
            kineticSourcePos flux source lam u x +
              tau⁻¹ • (kineticEqPos flux lam u - fPos x t) ∧
          dtNeg - lam • dxNeg =
            kineticSourceNeg flux source lam u x +
              tau⁻¹ • (kineticEqNeg flux lam u - fNeg x t) := by rfl

/-- Summing the two kinetic equations cancels the stiff relaxation term `τ⁻¹(m_+(u) + m_-(u) - u)`
and recovers `∂_t u + λ ∂_x (f_+ - f_-) = S(u, x)`. -/
theorem IsKineticRelaxationSol.summed_balance_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {flux : E → E} {source : E → ℝ → E} {lam tau : ℝ}
    {fPos fNeg : ℝ → ℝ → E} (hsol : IsKineticRelaxationSol flux source lam tau fPos fNeg)
    (x t : ℝ) (hf : DifferentiableAt ℝ flux (fPos x t + fNeg x t)) :
    ∃ ut dxDiff : E,
      HasDerivAt (fun s ↦ fPos x s + fNeg x s) ut t ∧
      HasDerivAt (fun y ↦ fPos y t - fNeg y t) dxDiff x ∧
      ut + lam • dxDiff = source (fPos x t + fNeg x t) x := by
  rcases hsol x t with ⟨dtPos, dxPos, dtNeg, dxNeg, hdtP, hdxP, hdtN, hdxN, heqP, heqN⟩
  refine ⟨dtPos + dtNeg, dxPos - dxNeg, hdtP.add hdtN, hdxP.sub hdxN, ?_⟩
  set u := fPos x t + fNeg x t
  have hrel : (kineticEqPos flux lam u - fPos x t) + (kineticEqNeg flux lam u - fNeg x t) = 0 := by
    calc
      (kineticEqPos flux lam u - fPos x t) + (kineticEqNeg flux lam u - fNeg x t)
          = (kineticEqPos flux lam u + kineticEqNeg flux lam u) - (fPos x t + fNeg x t) := by abel
      _ = u - u := by rw [kineticEqPos_add_kineticEqNeg]
      _ = 0 := sub_self u
  calc
    (dtPos + dtNeg) + lam • (dxPos - dxNeg)
        = (dtPos + lam • dxPos) + (dtNeg - lam • dxNeg) := by
          rw [smul_sub]
          abel
    _ = (kineticSourcePos flux source lam u x + kineticSourceNeg flux source lam u x) +
          tau⁻¹ • ((kineticEqPos flux lam u - fPos x t) +
            (kineticEqNeg flux lam u - fNeg x t)) := by
          rw [heqP, heqN, smul_add]
          abel
    _ = source u x := by
          rw [hrel, smul_zero, add_zero,
            kineticSourcePos_add_kineticSourceNeg source lam hf x]

/-- On the local kinetic equilibrium manifold `f_+(x, t) = m_+(u(x, t))`,
`f_-(x, t) = m_-(u(x, t))` (`λ ≠ 0`), any solution of the two-velocity kinetic relaxation system
with values in `B.domain` is a classical solution of the macroscopic balance law `B`. -/
theorem isClassicalSolution_of_kineticEquilibrium {m : ℕ} (B : BalanceLaw m) {lam : ℝ}
    (hlam : lam ≠ 0) (tau : ℝ) {u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)}
    (hdom : ∀ x t : ℝ, u x t ∈ B.domain)
    (hsol : IsKineticRelaxationSol B.flux B.source lam tau
      (fun x t ↦ kineticEqPos B.flux lam (u x t))
      (fun x t ↦ kineticEqNeg B.flux lam (u x t))) :
    B.IsClassicalSolution u := by
  intro x t
  have hu_eq : ∀ y s : ℝ,
      kineticEqPos B.flux lam (u y s) + kineticEqNeg B.flux lam (u y s) = u y s := fun y s ↦
    kineticEqPos_add_kineticEqNeg B.flux lam (u y s)
  have hf : DifferentiableAt ℝ B.flux (kineticEqPos B.flux lam (u x t) +
      kineticEqNeg B.flux lam (u x t)) := by
    rw [hu_eq x t]
    exact B.differentiableAt_flux (hdom x t)
  rcases hsol.summed_balance_eq x t hf with ⟨ut, dxDiff, hut, hdx, hbal⟩
  refine ⟨hdom x t, ut, lam • dxDiff, ?_, ?_, ?_⟩
  · simpa only [hu_eq x] using hut
  · have hflux : (fun y ↦ B.flux (u y t)) =
        fun y ↦ lam • (kineticEqPos B.flux lam (u y t) - kineticEqNeg B.flux lam (u y t)) :=
      funext fun y ↦ (lam_smul_sub_kineticEq B.flux hlam (u y t)).symm
    rw [hflux]
    exact hdx.const_smul lam
  · simpa only [hu_eq x t] using hbal

end Papers.arxiv_2605_25887
