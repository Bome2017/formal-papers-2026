module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "Singularities of the
   Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane",
   arXiv:2609.14653, https://arxiv.org/abs/2609.14653. Original paper copyright (c) 2026
   Michał Zwierzyński, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Definitions for Frontals, the Wigner Caustic, and the Centre Symmetry Set

Core planar frontal, Frenet frame, extended signed radius of curvature, cuspidal curvature,
parallel-pair, Wigner caustic, affine equidistant, centre symmetry set (CSS), projective CSS,
and non-front parallel-pair definitions for `arXiv:2609.14653`.

## Main declarations
- `det2`, `unitTangent`, `unitNormal`, and planar Frenet derivatives.
- `IsCoorientedFrontalAt`, `HasLegendreDataAt`, `IsFrontAt`, `IsAngularlyRegularAt`,
  `extendedRadius`, `HasAngularParamAt`, and local lifting / angular reparametrization theorems.
- `IsATypeAt`, `cuspidalCurvature`, and reparametrization transformation laws.
- `IsParallelPairAt`, `HasCommonAnglePairAt`, `radiusDiff`, `radiusSum`, `chordVec`,
  `radiusWronskian`, `wignerCaustic`, `affineEquidistant`, `chordFamily`, `cssCurve`,
  `IsTransverseChordAt`, projective maps (`projPoint`, `affineToRP2`, `infToRP2`, `projCSSVec`,
  `projCSS`, `projRatio`), and non-front parallel-pair definitions.

## Source correspondence
- `Z_WC_CSS_for_frontals.tex` (`arXiv:2609.14653`):
  `\label{eq:Legendre-data}`, and `\label{rem:bias-resonance}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_14653

open Filter Topology
open scoped ContDiff LinearAlgebra.Projectivization

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Planar Determinant and Frenet Frame -/

/-- Oriented 2D determinant `u 0 * v 1 - u 1 * v 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

theorem det2_apply (u v : ℝ²) : det2 u v = u 0 * v 1 - u 1 * v 0 := by rfl
@[simp] theorem det2_self (u : ℝ²) : det2 u u = 0 := by rw [det2_apply]; ring
theorem det2_antisymm (u v : ℝ²) : det2 u v = -det2 v u := by rw [det2_apply, det2_apply]; ring
theorem det2_add_left (u₁ u₂ v : ℝ²) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp only [det2_apply, PiLp.add_apply]; ring
theorem det2_add_right (u v₁ v₂ : ℝ²) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp only [det2_apply, PiLp.add_apply]; ring
theorem det2_sub_left (u₁ u₂ v : ℝ²) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp only [det2_apply, PiLp.sub_apply]; ring
theorem det2_sub_right (u v₁ v₂ : ℝ²) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp only [det2_apply, PiLp.sub_apply]; ring
theorem det2_smul_left (c : ℝ) (u v : ℝ²) : det2 (c • u) v = c * det2 u v := by
  simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring
theorem det2_smul_right (c : ℝ) (u v : ℝ²) : det2 u (c • v) = c * det2 u v := by
  simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring
theorem det2_neg_left (u v : ℝ²) : det2 (-u) v = -det2 u v := by
  simp only [det2_apply, PiLp.neg_apply]; ring
theorem det2_neg_right (u v : ℝ²) : det2 u (-v) = -det2 u v := by
  simp only [det2_apply, PiLp.neg_apply]; ring
@[simp] theorem det2_zero_left (v : ℝ²) : det2 0 v = 0 := by simp [det2_apply]
@[simp] theorem det2_zero_right (u : ℝ²) : det2 u 0 = 0 := by simp [det2_apply]
@[simp] theorem det2_toLp (a b c d : ℝ) :
    det2 (WithLp.toLp 2 ![a, b]) (WithLp.toLp 2 ![c, d]) = a * d - b * c := by rfl
theorem det2_eq_zero_of_eq_smul {u v : ℝ²} {c : ℝ} (h : u = c • v) : det2 u v = 0 := by
  rw [h, det2_smul_left, det2_self, mul_zero]

/-- Two planar vectors with the second nonzero have zero determinant iff the first is a scalar
multiple of the second. -/
theorem det2_eq_zero_iff_exists_smul {u v : ℝ²} (hv : v ≠ 0) :
    det2 u v = 0 ↔ ∃ c : ℝ, u = c • v := by
  constructor
  · intro h
    rw [det2_apply, sub_eq_zero] at h
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by intro h1; apply hv; ext i; fin_cases i <;> assumption
      refine ⟨u 1 / v 1, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, h0, mul_zero]
        rw [h0, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h1
      · simp [div_mul_cancel₀ _ h1]
    · refine ⟨u 0 / v 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ h0]
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        field_simp [h0]; linarith
  · rintro ⟨c, rfl⟩; exact det2_eq_zero_of_eq_smul rfl

/-- Unit tangent vector `(cos θ, sin θ)` at angle `θ`. -/
noncomputable def unitTangent (θ : ℝ) : ℝ² := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Positively oriented unit normal vector `(-sin θ, cos θ)` at angle `θ`. -/
noncomputable def unitNormal (θ : ℝ) : ℝ² := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

theorem unitTangent_def (θ : ℝ) :
    unitTangent θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl
theorem unitNormal_def (θ : ℝ) :
    unitNormal θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by rfl
@[simp] theorem unitTangent_apply_zero (θ : ℝ) : unitTangent θ 0 = Real.cos θ := by rfl
@[simp] theorem unitTangent_apply_one (θ : ℝ) : unitTangent θ 1 = Real.sin θ := by rfl
@[simp] theorem unitNormal_apply_zero (θ : ℝ) : unitNormal θ 0 = -Real.sin θ := by rfl
@[simp] theorem unitNormal_apply_one (θ : ℝ) : unitNormal θ 1 = Real.cos θ := by rfl

@[simp] theorem norm_unitTangent (θ : ℝ) : ‖unitTangent θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
@[simp] theorem norm_unitNormal (θ : ℝ) : ‖unitNormal θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sin_sq_add_cos_sq]
@[simp] theorem unitTangent_ne_zero (θ : ℝ) : unitTangent θ ≠ 0 := by
  intro h; have := norm_unitTangent θ; simp [h] at this
@[simp] theorem unitNormal_ne_zero (θ : ℝ) : unitNormal θ ≠ 0 := by
  intro h; have := norm_unitNormal θ; simp [h] at this
@[simp] theorem inner_unitTangent_unitNormal (θ : ℝ) :
    inner ℝ (unitTangent θ) (unitNormal θ) = 0 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two]; ring
@[simp] theorem inner_unitNormal_unitTangent (θ : ℝ) :
    inner ℝ (unitNormal θ) (unitTangent θ) = 0 := by
  rw [real_inner_comm, inner_unitTangent_unitNormal]
theorem inner_unitTangent_self (θ : ℝ) :
    inner ℝ (unitTangent θ) (unitTangent θ) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitTangent, one_pow]
theorem inner_unitNormal_self (θ : ℝ) :
    inner ℝ (unitNormal θ) (unitNormal θ) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitNormal, one_pow]
@[simp] theorem det2_unitTangent_unitNormal (θ : ℝ) :
    det2 (unitTangent θ) (unitNormal θ) = 1 := by
  rw [det2_apply]; simp; nlinarith [Real.cos_sq_add_sin_sq θ]
@[simp] theorem det2_unitNormal_unitTangent (θ : ℝ) :
    det2 (unitNormal θ) (unitTangent θ) = -1 := by
  rw [det2_antisymm, det2_unitTangent_unitNormal]
theorem unitTangent_add_pi (θ : ℝ) : unitTangent (θ + Real.pi) = -unitTangent θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
theorem unitNormal_add_pi (θ : ℝ) : unitNormal (θ + Real.pi) = -unitNormal θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
theorem unitTangent_add_two_pi (θ : ℝ) : unitTangent (θ + 2 * Real.pi) = unitTangent θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
theorem unitNormal_add_two_pi (θ : ℝ) : unitNormal (θ + 2 * Real.pi) = unitNormal θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Orthonormal frame decomposition of any planar vector along `(unitTangent θ, unitNormal θ)`. -/
theorem eq_add_smul_unitTangent_unitNormal (v : ℝ²) (θ : ℝ) :
    v = inner ℝ v (unitTangent θ) • unitTangent θ + inner ℝ v (unitNormal θ) • unitNormal θ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, RCLike.inner_apply,
    conj_trivial, unitTangent_apply_zero, unitTangent_apply_one, unitNormal_apply_zero,
    unitNormal_apply_one]
  · linear_combination -v 0 * hcs
  · linear_combination -v 1 * hcs

private lemma toLp_eq_basis_comb (a b : ℝ) :
    WithLp.toLp 2 ![a, b] =
      a • WithLp.toLp 2 ![(1 : ℝ), 0] + b • WithLp.toLp 2 ![(0 : ℝ), 1] := by
  ext i; fin_cases i <;> simp

/-- Smoothness of `unitTangent` for every regularity order `n`. -/
theorem contDiff_unitTangent {n : WithTop ℕ∞} : ContDiff ℝ n unitTangent := by
  have h : unitTangent = fun θ ↦
      Real.cos θ • WithLp.toLp 2 ![(1 : ℝ), 0] + Real.sin θ • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    funext θ; exact toLp_eq_basis_comb (Real.cos θ) (Real.sin θ)
  rw [h]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- Smoothness of `unitNormal` for every regularity order `n`. -/
theorem contDiff_unitNormal {n : WithTop ℕ∞} : ContDiff ℝ n unitNormal := by
  have h : unitNormal = fun θ ↦
      (-Real.sin θ) • WithLp.toLp 2 ![(1 : ℝ), 0] + Real.cos θ • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    funext θ; exact toLp_eq_basis_comb (-Real.sin θ) (Real.cos θ)
  rw [h]
  exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)

/-- Derivative of the unit tangent vector with respect to angle: `e'(θ) = n(θ)`. -/
theorem hasDerivAt_unitTangent (θ : ℝ) : HasDerivAt unitTangent (unitNormal θ) θ := by
  have h : unitTangent = fun t ↦
      Real.cos t • WithLp.toLp 2 ![(1 : ℝ), 0] + Real.sin t • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    funext t; exact toLp_eq_basis_comb (Real.cos t) (Real.sin t)
  have hn : unitNormal θ =
      (-Real.sin θ) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        Real.cos θ • WithLp.toLp 2 ![(0 : ℝ), 1] :=
    toLp_eq_basis_comb (-Real.sin θ) (Real.cos θ)
  rw [h, hn]
  exact ((Real.hasDerivAt_cos θ).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])).fun_add
    ((Real.hasDerivAt_sin θ).smul_const (WithLp.toLp 2 ![(0 : ℝ), 1]))

/-- Derivative of the unit normal vector with respect to angle: `n'(θ) = -e(θ)`. -/
theorem hasDerivAt_unitNormal (θ : ℝ) : HasDerivAt unitNormal (-unitTangent θ) θ := by
  have h : unitNormal = fun t ↦
      (-Real.sin t) • WithLp.toLp 2 ![(1 : ℝ), 0] + Real.cos t • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    funext t; exact toLp_eq_basis_comb (-Real.sin t) (Real.cos t)
  have hneg : -unitTangent θ =
      (-Real.cos θ) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        (-Real.sin θ) • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp
  rw [h, hneg]
  exact (((Real.hasDerivAt_sin θ).neg).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])).fun_add
    ((Real.hasDerivAt_cos θ).smul_const (WithLp.toLp 2 ![(0 : ℝ), 1]))

@[simp] theorem deriv_unitTangent (θ : ℝ) : deriv unitTangent θ = unitNormal θ :=
  (hasDerivAt_unitTangent θ).deriv
@[simp] theorem deriv_unitNormal (θ : ℝ) : deriv unitNormal θ = -unitTangent θ :=
  (hasDerivAt_unitNormal θ).deriv

/-- Planar Frenet equation `(e ∘ θ)'(t) = θ'(t) • n(θ(t))`. -/
theorem hasDerivAt_unitTangent_comp {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t) :
    HasDerivAt (fun s ↦ unitTangent (θ s)) (deriv θ t • unitNormal (θ t)) t :=
  (hasDerivAt_unitTangent (θ t)).scomp t hθ.hasDerivAt

/-- Planar Frenet equation `(n ∘ θ)'(t) = -θ'(t) • e(θ(t))`. -/
theorem hasDerivAt_unitNormal_comp {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t) :
    HasDerivAt (fun s ↦ unitNormal (θ s)) (-deriv θ t • unitTangent (θ t)) t := by
  rw [neg_smul, ← smul_neg]
  exact (hasDerivAt_unitNormal (θ t)).scomp t hθ.hasDerivAt

/-- Formula for `deriv (unitTangent ∘ θ) t`. -/
theorem deriv_unitTangent_comp {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t) :
    deriv (fun s ↦ unitTangent (θ s)) t = deriv θ t • unitNormal (θ t) :=
  (hasDerivAt_unitTangent_comp hθ).deriv

/-- Formula for `deriv (unitNormal ∘ θ) t`. -/
theorem deriv_unitNormal_comp {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t) :
    deriv (fun s ↦ unitNormal (θ s)) t = -deriv θ t • unitTangent (θ t) :=
  (hasDerivAt_unitNormal_comp hθ).deriv

/-! ### Cooriented Frontals, Legendre Data, Fronts, and Extended Radius -/

/-- A smooth planar curve germ `γ` with smooth unit normal `n` orthogonal to `γ'` near `t₀`. -/
def IsCoorientedFrontalAt (γ n : ℝ → ℝ²) (t₀ : ℝ) : Prop :=
  ContDiffAt ℝ ∞ γ t₀ ∧ ContDiffAt ℝ ∞ n t₀ ∧
    ∀ᶠ t in 𝓝 t₀, ‖n t‖ = 1 ∧ inner ℝ (deriv γ t) (n t) = 0

@[simp]
theorem isCoorientedFrontalAt_iff {γ n : ℝ → ℝ²} {t₀ : ℝ} :
    IsCoorientedFrontalAt γ n t₀ ↔
      ContDiffAt ℝ ∞ γ t₀ ∧ ContDiffAt ℝ ∞ n t₀ ∧
        ∀ᶠ t in 𝓝 t₀, ‖n t‖ = 1 ∧ inner ℝ (deriv γ t) (n t) = 0 := by rfl

/-- Local Legendre data `(ℓ, θ)` for a smooth planar frontal germ `γ` near `t₀`, satisfying
`γ'(t) = ℓ(t) • unitTangent (θ t)`. -/
def HasLegendreDataAt (γ : ℝ → ℝ²) (ℓ θ : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ContDiffAt ℝ ∞ γ t₀ ∧ ContDiffAt ℝ ∞ ℓ t₀ ∧ ContDiffAt ℝ ∞ θ t₀ ∧
    ∀ᶠ t in 𝓝 t₀, deriv γ t = ℓ t • unitTangent (θ t)

@[simp]
theorem hasLegendreDataAt_iff {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ} :
    HasLegendreDataAt γ ℓ θ t₀ ↔
      ContDiffAt ℝ ∞ γ t₀ ∧ ContDiffAt ℝ ∞ ℓ t₀ ∧ ContDiffAt ℝ ∞ θ t₀ ∧
        ∀ᶠ t in 𝓝 t₀, deriv γ t = ℓ t • unitTangent (θ t) := by rfl

/-- A curve germ with Legendre data `(ℓ, θ)` is a cooriented frontal with unit normal
`unitNormal ∘ θ`. -/
theorem HasLegendreDataAt.isCoorientedFrontalAt {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    IsCoorientedFrontalAt γ (unitNormal ∘ θ) t₀ := by
  rw [hasLegendreDataAt_iff] at h
  rcases h with ⟨hγ, _, hθ, hderiv⟩
  refine ⟨hγ, contDiff_unitNormal.contDiffAt.comp t₀ hθ, ?_⟩
  filter_upwards [hderiv] with t ht
  exact ⟨norm_unitNormal (θ t), by simp [ht, inner_smul_left]⟩

private lemma exists_angle_unitNormal (v : ℝ²) (hv : ‖v‖ = 1) : ∃ θ₀ : ℝ, unitNormal θ₀ = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hv
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
  let z : ℂ := ⟨v 1, -v 0⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z]
    rw [show v 1 * v 1 + -v 0 * -v 0 = 1 by nlinarith, Real.sqrt_one]
  refine ⟨Complex.arg z, ?_⟩
  have hcos : Real.cos (Complex.arg z) = v 1 := by
    have := Complex.cos_arg (by intro h0; simp [h0] at hz : z ≠ 0)
    simpa [z, hz] using this
  have hsin : Real.sin (Complex.arg z) = -v 0 := by
    have := Complex.sin_arg z; simpa [z, hz] using this
  ext i; fin_cases i <;> simp [hsin, hcos]

/-- Every cooriented frontal germ locally admits smooth Legendre data `(ℓ, θ)` whose unit normal
agrees with the prescribed unit normal field near `t₀`. -/
theorem IsCoorientedFrontalAt.exists_legendreDataAt {γ n : ℝ → ℝ²} {t₀ : ℝ}
    (h : IsCoorientedFrontalAt γ n t₀) :
    ∃ ℓ θ : ℝ → ℝ, HasLegendreDataAt γ ℓ θ t₀ ∧ ∀ᶠ t in 𝓝 t₀, unitNormal (θ t) = n t := by
  rw [isCoorientedFrontalAt_iff] at h
  rcases h with ⟨hγ, hn, hev⟩
  have hn0 : ‖n t₀‖ = 1 := (hev.self_of_nhds).1
  obtain ⟨θ₀, hθ₀⟩ := exists_angle_unitNormal (n t₀) hn0
  let c : ℝ → ℝ := fun t ↦ inner ℝ (n t) (unitNormal θ₀)
  let s : ℝ → ℝ := fun t ↦ -inner ℝ (n t) (unitTangent θ₀)
  let θ : ℝ → ℝ := fun t ↦ θ₀ + Real.arctan (s t / c t)
  let ℓ : ℝ → ℝ := fun t ↦ inner ℝ (deriv γ t) (unitTangent (θ t))
  have hc_smooth : ContDiffAt ℝ ∞ c t₀ := hn.inner ℝ contDiffAt_const
  have hs_smooth : ContDiffAt ℝ ∞ s t₀ := (hn.inner ℝ contDiffAt_const).neg
  have hc0 : c t₀ = 1 := by simp [c, hθ₀, hn0]
  have hθ_smooth : ContDiffAt ℝ ∞ θ t₀ :=
    contDiffAt_const.add
      (Real.contDiff_arctan.contDiffAt.comp t₀
        (hs_smooth.div hc_smooth (by rw [hc0]; exact one_ne_zero)))
  have hc_pos : ∀ᶠ t in 𝓝 t₀, 0 < c t :=
    hc_smooth.continuousAt.eventually (lt_mem_nhds (by rw [hc0]; exact zero_lt_one))
  have hunit : ∀ᶠ t in 𝓝 t₀, unitNormal (θ t) = n t := by
    filter_upwards [hev, hc_pos] with t ⟨hnt, _⟩ hct
    have hdecomp := eq_add_smul_unitTangent_unitNormal (n t) θ₀
    have hnorm_sq : s t ^ 2 + c t ^ 2 = 1 := by
      have h1 : inner ℝ (n t) (n t) = 1 := by rw [real_inner_self_eq_norm_sq, hnt, one_pow]
      have hd : n t = (-s t) • unitTangent θ₀ + c t • unitNormal θ₀ := by
        simpa [c, s] using hdecomp
      rw [hd, inner_add_left, inner_add_right, inner_add_right] at h1
      simp only [real_inner_smul_left, real_inner_smul_right, inner_unitTangent_self,
        inner_unitTangent_unitNormal, inner_unitNormal_unitTangent, inner_unitNormal_self] at h1
      nlinarith
    have hdenom : Real.sqrt (1 + (s t / c t) ^ 2) = (c t)⁻¹ := by
      have hne : c t ≠ 0 := ne_of_gt hct
      rw [show 1 + (s t / c t) ^ 2 = ((c t)⁻¹) ^ 2 by field_simp [hne]; linarith]
      exact Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hct))
    have hcos_at : Real.cos (Real.arctan (s t / c t)) = c t := by
      rw [Real.cos_arctan, hdenom, one_div, inv_inv]
    have hsin_at : Real.sin (Real.arctan (s t / c t)) = s t := by
      rw [Real.sin_arctan, hdenom, div_inv_eq_mul, div_mul_cancel₀ _ (ne_of_gt hct)]
    have hrot : unitNormal (θ t) = c t • unitNormal θ₀ + (-s t) • unitTangent θ₀ := by
      ext i; fin_cases i
      · simp [θ, Real.sin_add, hcos_at, hsin_at]; ring
      · simp [θ, Real.cos_add, hcos_at, hsin_at]; ring
    rw [hrot]; conv_rhs => rw [hdecomp]
    simp only [c, s, neg_neg]; abel
  have hℓ_smooth : ContDiffAt ℝ ∞ ℓ t₀ :=
    (hγ.derivWithin (by simp)).inner ℝ (contDiff_unitTangent.contDiffAt.comp t₀ hθ_smooth)
  refine ⟨ℓ, θ, ?_, hunit⟩
  rw [hasLegendreDataAt_iff]
  refine ⟨hγ, hℓ_smooth, hθ_smooth, ?_⟩
  filter_upwards [hev, hunit] with t ⟨_, horth⟩ hnt
  have hdecomp := eq_add_smul_unitTangent_unitNormal (deriv γ t) (θ t)
  rw [hnt, horth, zero_smul, add_zero] at hdecomp
  exact hdecomp

/-- A cooriented frontal germ `(γ, n)` is a front at `t₀` if `(γ, n)` is an immersion at `t₀`,
i.e., `γ'(t₀) ≠ 0` or `n'(t₀) ≠ 0`. -/
def IsFrontAt (γ n : ℝ → ℝ²) (t₀ : ℝ) : Prop :=
  IsCoorientedFrontalAt γ n t₀ ∧ (deriv γ t₀ ≠ 0 ∨ deriv n t₀ ≠ 0)

@[simp]
theorem isFrontAt_iff {γ n : ℝ → ℝ²} {t₀ : ℝ} :
    IsFrontAt γ n t₀ ↔
      IsCoorientedFrontalAt γ n t₀ ∧ (deriv γ t₀ ≠ 0 ∨ deriv n t₀ ≠ 0) := by rfl

/-- Front criterion in Legendre data: `(γ, unitNormal ∘ θ)` is a front at `t₀` iff
`(ℓ(t₀), θ'(t₀)) ≠ (0, 0)`. -/
theorem HasLegendreDataAt.isFrontAt_iff {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    IsFrontAt γ (unitNormal ∘ θ) t₀ ↔ ℓ t₀ ≠ 0 ∨ deriv θ t₀ ≠ 0 := by
  have hfr := h.isCoorientedFrontalAt
  rw [hasLegendreDataAt_iff] at h
  rcases h with ⟨_, _, hθ, hderiv⟩
  have hdγ : deriv γ t₀ = ℓ t₀ • unitTangent (θ t₀) := hderiv.self_of_nhds
  have hdn : deriv (unitNormal ∘ θ) t₀ = -deriv θ t₀ • unitTangent (θ t₀) :=
    deriv_unitNormal_comp (hθ.differentiableAt (by simp))
  rw [Papers.arxiv_2609_14653.isFrontAt_iff, and_iff_right hfr, hdγ, hdn]
  simp [smul_eq_zero]

/-- Angular regularity of a tangent angle map `θ` at `t₀`: `θ'(t₀) ≠ 0`. -/
def IsAngularlyRegularAt (θ : ℝ → ℝ) (t₀ : ℝ) : Prop := deriv θ t₀ ≠ 0

@[simp]
theorem isAngularlyRegularAt_iff {θ : ℝ → ℝ} {t₀ : ℝ} :
    IsAngularlyRegularAt θ t₀ ↔ deriv θ t₀ ≠ 0 := by rfl

/-- Extended signed radius of curvature `ρ(u) = ℓ(τ(u)) / θ'(τ(u))` in an angular parameter. -/
noncomputable def extendedRadius (ℓ θ τ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ℓ (τ u) / deriv θ (τ u)

theorem extendedRadius_def (ℓ θ τ : ℝ → ℝ) :
    extendedRadius ℓ θ τ = fun u ↦ ℓ (τ u) / deriv θ (τ u) := by rfl

@[simp] theorem extendedRadius_apply (ℓ θ τ : ℝ → ℝ) (u : ℝ) :
    extendedRadius ℓ θ τ u = ℓ (τ u) / deriv θ (τ u) := by rfl

/-- Angular parametrization of a planar frontal germ `γ` near `u₀` with base angle `θ₀` and
extended signed radius of curvature `ρ`: `γ'(u) = ρ(u) • unitTangent (u + θ₀)`. -/
def HasAngularParamAt (γ : ℝ → ℝ²) (ρ : ℝ → ℝ) (θ₀ : ℝ) (u₀ : ℝ) : Prop :=
  ContDiffAt ℝ ∞ γ u₀ ∧ ContDiffAt ℝ ∞ ρ u₀ ∧
    ∀ᶠ u in 𝓝 u₀, deriv γ u = ρ u • unitTangent (u + θ₀)

@[simp]
theorem hasAngularParamAt_iff {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ u₀ : ℝ} :
    HasAngularParamAt γ ρ θ₀ u₀ ↔
      ContDiffAt ℝ ∞ γ u₀ ∧ ContDiffAt ℝ ∞ ρ u₀ ∧
        ∀ᶠ u in 𝓝 u₀, deriv γ u = ρ u • unitTangent (u + θ₀) := by rfl

/-- Existence of a local smooth angular reparametrization `τ` at an angularly regular point `0`,
expressing the curve germ in terms of its extended signed radius of curvature. -/
theorem HasLegendreDataAt.exists_angularParamAt {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ}
    (h : HasLegendreDataAt γ ℓ θ 0) (hθreg : IsAngularlyRegularAt θ 0) :
    ∃ τ : OpenPartialHomeomorph ℝ ℝ,
      0 ∈ τ.source ∧ τ 0 = 0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ ContDiffAt ℝ ∞ τ.symm 0 ∧
      (∀ᶠ u in 𝓝 0, θ (τ u) = u + θ 0) ∧
      HasAngularParamAt (γ ∘ τ) (extendedRadius ℓ θ τ) (θ 0) 0 := by
  rw [hasLegendreDataAt_iff] at h
  rw [isAngularlyRegularAt_iff] at hθreg
  rcases h with ⟨hγ, hℓ, hθ, hderiv⟩
  let g : ℝ → ℝ := fun t ↦ θ t - θ 0
  have hg_smooth : ContDiffAt ℝ ∞ g 0 := hθ.sub contDiffAt_const
  have hg0 : g 0 = 0 := sub_self (θ 0)
  have hg' : HasDerivAt g (deriv θ 0) 0 := by
    simpa [g] using (hθ.differentiableAt (by simp)).hasDerivAt.sub_const (θ 0)
  let L : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.equivOfInverse
      (deriv θ 0 • ContinuousLinearMap.id ℝ ℝ)
      ((deriv θ 0)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun x ↦ by simp [inv_mul_cancel_left₀ hθreg])
      (fun x ↦ by simp [mul_inv_cancel_left₀ hθreg])
  have hg_fderiv : HasFDerivAt g (L : ℝ →L[ℝ] ℝ) 0 := by
    convert hg'.hasFDerivAt using 1
    ext; simp [L]
  let Φ : OpenPartialHomeomorph ℝ ℝ := hg_smooth.toOpenPartialHomeomorph g hg_fderiv (by simp)
  let τ : OpenPartialHomeomorph ℝ ℝ := Φ.symm
  have hcoe : (Φ : ℝ → ℝ) = g := hg_smooth.toOpenPartialHomeomorph_coe hg_fderiv (by simp)
  have h0_Φsrc : 0 ∈ Φ.source := hg_smooth.mem_toOpenPartialHomeomorph_source hg_fderiv (by simp)
  have h0_src : 0 ∈ τ.source := by
    simpa [τ, Φ, hg0] using hg_smooth.image_mem_toOpenPartialHomeomorph_target hg_fderiv (by simp)
  have hτ0 : τ 0 = 0 := by
    have hli := Φ.left_inv h0_Φsrc
    rw [hcoe, hg0] at hli
    exact hli
  have hτ_smooth : ContDiffAt ℝ ∞ τ 0 :=
    Φ.contDiffAt_symm h0_src
      (by rw [hcoe]; simpa [τ, hτ0] using hg_fderiv)
      (by rw [hcoe]; simpa [τ, hτ0] using hg_smooth)
  have hτ_symm_smooth : ContDiffAt ℝ ∞ τ.symm 0 := by
    have hc : (τ.symm : ℝ → ℝ) = g := hcoe
    rw [hc]; exact hg_smooth
  have hθτ : ∀ᶠ u in 𝓝 0, θ (τ u) = u + θ 0 := by
    filter_upwards [τ.open_source.mem_nhds h0_src] with u hu
    have hri := Φ.right_inv hu
    rw [hcoe] at hri; dsimp only [g, τ] at hri ⊢; linarith
  have hγτ_smooth : ContDiffAt ℝ ∞ (γ ∘ τ) 0 := (hτ0.symm ▸ hγ).comp 0 hτ_smooth
  have hdθ_smooth : ContDiffAt ℝ ∞ (deriv θ) 0 := hθ.derivWithin (by simp)
  have hρ_smooth : ContDiffAt ℝ ∞ (extendedRadius ℓ θ τ) 0 :=
    ((hτ0.symm ▸ hℓ).comp 0 hτ_smooth).div
      ((hτ0.symm ▸ hdθ_smooth).comp 0 hτ_smooth) (by simpa [hτ0] using hθreg)
  have hτ_tendsto : Tendsto τ (𝓝 0) (𝓝 0) := by simpa [hτ0] using hτ_smooth.continuousAt.tendsto
  have hθ_diff_ev : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ θ t :=
    ((hθ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun t ht ↦ ht.differentiableAt (by simp)
  have hγ_diff_ev : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ γ t :=
    ((hγ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun t ht ↦ ht.differentiableAt (by simp)
  have hτ_diff_ev : ∀ᶠ u in 𝓝 0, DifferentiableAt ℝ τ u :=
    ((hτ_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun u hu ↦ hu.differentiableAt (by simp)
  have hcomp_deriv :
      ∀ᶠ u in 𝓝 0, deriv (γ ∘ τ) u = extendedRadius ℓ θ τ u • unitTangent (u + θ 0) := by
    filter_upwards [hθτ.eventually_nhds, hτ_tendsto.eventually hderiv,
      hτ_tendsto.eventually hθ_diff_ev, hτ_tendsto.eventually hγ_diff_ev, hτ_diff_ev] with
      u hu_eq hγd hθd hγdiff hτdiff
    have hcomp_id : deriv (fun s ↦ θ (τ s)) u = 1 := by
      rw [Filter.EventuallyEq.deriv_eq hu_eq]
      exact ((hasDerivAt_id u).add_const (θ 0)).deriv
    have hderiv_τ : deriv τ u = (deriv θ (τ u))⁻¹ :=
      eq_inv_of_mul_eq_one_right
        ((hθd.hasDerivAt.comp u hτdiff.hasDerivAt).deriv.symm.trans hcomp_id)
    have hchain_γ : deriv (γ ∘ τ) u = deriv τ u • deriv γ (τ u) :=
      (hγdiff.hasDerivAt.scomp u hτdiff.hasDerivAt).deriv
    rw [hchain_γ, hderiv_τ, hγd, hu_eq.self_of_nhds, smul_smul, extendedRadius_apply,
      div_eq_inv_mul]
  exact ⟨τ, h0_src, hτ0, hτ_smooth, hτ_symm_smooth, hθτ,
    hasAngularParamAt_iff.mpr ⟨hγτ_smooth, hρ_smooth, hcomp_deriv⟩⟩

/-! ### Cuspidal Curvature -/

/-- A smooth planar curve germ `f` is of A-type at `t₀` if `f'(t₀) = 0` and `f''(t₀) ≠ 0`. -/
def IsATypeAt (f : ℝ → ℝ²) (t₀ : ℝ) : Prop :=
  ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ ≠ 0

@[simp]
theorem isATypeAt_iff {f : ℝ → ℝ²} {t₀ : ℝ} :
    IsATypeAt f t₀ ↔ ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ ≠ 0 := by rfl

/-- Cuspidal curvature `ω_f = det(f''(t₀), f'''(t₀)) / ‖f''(t₀)‖^(5/2)` of an A-type germ. -/
noncomputable def cuspidalCurvature (f : ℝ → ℝ²) (t₀ : ℝ) : ℝ :=
  det2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) / ‖iteratedDeriv 2 f t₀‖ ^ ((5 : ℝ) / 2)

theorem cuspidalCurvature_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    cuspidalCurvature f t₀ =
      det2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) /
        ‖iteratedDeriv 2 f t₀‖ ^ ((5 : ℝ) / 2) := by rfl

/-- At an A-type point, cuspidal curvature is nonzero iff `det(f''(t₀), f'''(t₀)) ≠ 0`. -/
theorem cuspidalCurvature_ne_zero_iff {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsATypeAt f t₀) :
    cuspidalCurvature f t₀ ≠ 0 ↔ det2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) ≠ 0 := by
  rw [isATypeAt_iff] at h
  rw [cuspidalCurvature_def, div_ne_zero_iff]
  exact and_iff_left (ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr h.2.2) _))

private lemma iteratedDeriv_two_comp_at_crit {f : ℝ → ℝ²} {φ : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f (φ t₀)) (hφ : ContDiffAt ℝ ∞ φ t₀) (hcrit : deriv f (φ t₀) = 0) :
    iteratedDeriv 2 (f ∘ φ) t₀ = (deriv φ t₀) ^ 2 • iteratedDeriv 2 f (φ t₀) := by
  have hφ_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ φ t :=
    ((hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun t ht ↦ ht.differentiableAt (by simp)
  have hf_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ f (φ t) :=
    hφ.continuousAt.eventually
      (((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun y hy ↦ hy.differentiableAt (by simp))
  have h1 : deriv (f ∘ φ) =ᶠ[𝓝 t₀] fun t ↦ deriv φ t • deriv f (φ t) := by
    filter_upwards [hφ_ev, hf_ev] with t htφ htf
    exact (htf.hasDerivAt.scomp t htφ.hasDerivAt).deriv
  have hdφ : HasDerivAt (deriv φ) (iteratedDeriv 2 φ t₀) t₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hφ.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hdf : HasDerivAt (fun t ↦ deriv f (φ t)) (deriv φ t₀ • iteratedDeriv 2 f (φ t₀)) t₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hf.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt).scomp t₀
      (hφ.differentiableAt (by simp)).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, (hdφ.fun_smul hdf).deriv, hcrit,
    smul_zero, add_zero, smul_smul, sq]

private lemma iteratedDeriv_three_comp_at_crit {f : ℝ → ℝ²} {φ : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f (φ t₀)) (hφ : ContDiffAt ℝ ∞ φ t₀) (hcrit : deriv f (φ t₀) = 0) :
    iteratedDeriv 3 (f ∘ φ) t₀ =
      (3 * deriv φ t₀ * iteratedDeriv 2 φ t₀) • iteratedDeriv 2 f (φ t₀) +
        (deriv φ t₀) ^ 3 • iteratedDeriv 3 f (φ t₀) := by
  have hφ_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 3 φ t :=
    (hφ.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hf_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 3 f (φ t) :=
    hφ.continuousAt.eventually ((hf.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  have h1 : deriv (f ∘ φ) =ᶠ[𝓝 t₀] fun t ↦ deriv φ t • deriv f (φ t) := by
    filter_upwards [hφ_ev, hf_ev] with t htφ htf
    exact ((htf.differentiableAt (by simp)).hasDerivAt.scomp t
      (htφ.differentiableAt (by simp)).hasDerivAt).deriv
  have h2 : iteratedDeriv 2 (f ∘ φ) =ᶠ[𝓝 t₀]
      fun t ↦ iteratedDeriv 2 φ t • deriv f (φ t) +
        (deriv φ t) ^ 2 • iteratedDeriv 2 f (φ t) := by
    filter_upwards [h1.eventually_nhds, hφ_ev, hf_ev] with t ht1 htφ htf
    have h21 : (2 : WithTop ℕ∞) + 1 ≤ 3 := by exact_mod_cast le_rfl
    have hdφ : HasDerivAt (deriv φ) (iteratedDeriv 2 φ t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((htφ.derivWithin h21).differentiableAt (by simp)).hasDerivAt
    have hdf : HasDerivAt (fun s ↦ deriv f (φ s)) (deriv φ t • iteratedDeriv 2 f (φ t)) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (((htf.derivWithin h21).differentiableAt (by simp)).hasDerivAt).scomp t
        (htφ.differentiableAt (by simp)).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq ht1,
      (hdφ.fun_smul hdf).deriv, smul_smul, sq, add_comm]
  have hd2φ : HasDerivAt (iteratedDeriv 2 φ) (iteratedDeriv 3 φ t₀) t₀ := by
    have hc : ContDiffAt ℝ ∞ (iteratedDeriv 2 φ) t₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hφ.derivWithin (m := ∞) (by simp)).derivWithin (by simp)
    rw [iteratedDeriv_succ (n := 2)]
    exact (hc.differentiableAt (by simp)).hasDerivAt
  have hdf : HasDerivAt (fun t ↦ deriv f (φ t)) (deriv φ t₀ • iteratedDeriv 2 f (φ t₀)) t₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hf.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt).scomp t₀
      (hφ.differentiableAt (by simp)).hasDerivAt
  have hsqφ : HasDerivAt (fun t ↦ (deriv φ t) ^ 2) (2 * deriv φ t₀ * iteratedDeriv 2 φ t₀) t₀ := by
    have hd1 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ t₀) t₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hφ.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
    convert hd1.fun_pow 2 using 1
    ring
  have hd2f : HasDerivAt (fun t ↦ iteratedDeriv 2 f (φ t))
      (deriv φ t₀ • iteratedDeriv 3 f (φ t₀)) t₀ := by
    have hc : ContDiffAt ℝ ∞ (iteratedDeriv 2 f) (φ t₀) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hf.derivWithin (m := ∞) (by simp)).derivWithin (by simp)
    rw [iteratedDeriv_succ (n := 2)]
    exact ((hc.differentiableAt (by simp)).hasDerivAt).scomp t₀
      (hφ.differentiableAt (by simp)).hasDerivAt
  rw [iteratedDeriv_succ, h2.deriv_eq, ((hd2φ.fun_smul hdf).fun_add (hsqφ.fun_smul hd2f)).deriv,
    hcrit, smul_zero, add_zero]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- An A-type point is preserved under smooth regular reparametrization. -/
theorem isATypeAt_comp_reparam {f : ℝ → ℝ²} {φ : ℝ → ℝ} {t₀ : ℝ}
    (hf : IsATypeAt f (φ t₀)) (hφ : ContDiffAt ℝ ∞ φ t₀) (hφ' : deriv φ t₀ ≠ 0) :
    IsATypeAt (f ∘ φ) t₀ := by
  rw [isATypeAt_iff] at hf ⊢
  refine ⟨hf.1.comp t₀ hφ, ?_, ?_⟩
  · have h1 : deriv (f ∘ φ) t₀ = deriv φ t₀ • deriv f (φ t₀) :=
      ((hf.1.differentiableAt (by simp)).hasDerivAt.scomp t₀
        (hφ.differentiableAt (by simp)).hasDerivAt).deriv
    rw [h1, hf.2.1, smul_zero]
  · rw [iteratedDeriv_two_comp_at_crit hf.1 hφ hf.2.1]
    exact smul_ne_zero (pow_ne_zero 2 hφ') hf.2.2

/-- Cuspidal curvature is invariant under orientation-preserving smooth reparametrization. -/
theorem cuspidalCurvature_comp_reparam {f : ℝ → ℝ²} {φ : ℝ → ℝ} {t₀ : ℝ}
    (hf : IsATypeAt f (φ t₀)) (hφ : ContDiffAt ℝ ∞ φ t₀) (hφ' : 0 < deriv φ t₀) :
    cuspidalCurvature (f ∘ φ) t₀ = cuspidalCurvature f (φ t₀) := by
  rw [isATypeAt_iff] at hf
  rw [cuspidalCurvature_def, cuspidalCurvature_def,
    iteratedDeriv_two_comp_at_crit hf.1 hφ hf.2.1,
    iteratedDeriv_three_comp_at_crit hf.1 hφ hf.2.1,
    det2_add_right, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero, zero_add,
    det2_smul_left, det2_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hφ' 2), Real.mul_rpow (le_of_lt (pow_pos hφ' 2)) (norm_nonneg _)]
  have hrpow : ((deriv φ t₀) ^ 2) ^ ((5 : ℝ) / 2) = (deriv φ t₀) ^ 5 := by
    rw [← Real.rpow_natCast (deriv φ t₀) 2, ← Real.rpow_mul (le_of_lt hφ')]; norm_num
  rw [hrpow]
  have ha : (deriv φ t₀) ^ 5 ≠ 0 := pow_ne_zero 5 (ne_of_gt hφ')
  have hnum : (deriv φ t₀) ^ 2 * ((deriv φ t₀) ^ 3 *
      det2 (iteratedDeriv 2 f (φ t₀)) (iteratedDeriv 3 f (φ t₀))) =
      (deriv φ t₀) ^ 5 * det2 (iteratedDeriv 2 f (φ t₀)) (iteratedDeriv 3 f (φ t₀)) := by ring
  rw [hnum, mul_div_mul_left _ _ ha]

/-- Cuspidal curvature reverses sign under orientation-reversing smooth reparametrization. -/
theorem cuspidalCurvature_comp_reparam_neg {f : ℝ → ℝ²} {φ : ℝ → ℝ} {t₀ : ℝ}
    (hf : IsATypeAt f (φ t₀)) (hφ : ContDiffAt ℝ ∞ φ t₀) (hφ' : deriv φ t₀ < 0) :
    cuspidalCurvature (f ∘ φ) t₀ = -cuspidalCurvature f (φ t₀) := by
  rw [isATypeAt_iff] at hf
  rw [cuspidalCurvature_def, cuspidalCurvature_def,
    iteratedDeriv_two_comp_at_crit hf.1 hφ hf.2.1,
    iteratedDeriv_three_comp_at_crit hf.1 hφ hf.2.1,
    det2_add_right, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero, zero_add,
    det2_smul_left, det2_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_neg hφ'), Real.mul_rpow (le_of_lt (sq_pos_of_neg hφ')) (norm_nonneg _)]
  have hpos : 0 < -deriv φ t₀ := neg_pos.mpr hφ'
  have hrpow : ((deriv φ t₀) ^ 2) ^ ((5 : ℝ) / 2) = (-deriv φ t₀) ^ 5 := by
    rw [show (deriv φ t₀) ^ 2 = (-deriv φ t₀) ^ 2 by ring,
      ← Real.rpow_natCast (-deriv φ t₀) 2, ← Real.rpow_mul (le_of_lt hpos)]; norm_num
  rw [hrpow]
  have ha : (-deriv φ t₀) ^ 5 ≠ 0 := pow_ne_zero 5 (ne_of_gt hpos)
  have hnum : (deriv φ t₀) ^ 2 * ((deriv φ t₀) ^ 3 *
      det2 (iteratedDeriv 2 f (φ t₀)) (iteratedDeriv 3 f (φ t₀))) =
      (-deriv φ t₀) ^ 5 * (-det2 (iteratedDeriv 2 f (φ t₀)) (iteratedDeriv 3 f (φ t₀))) := by ring
  rw [hnum, mul_div_mul_left _ _ ha, neg_div]

/-! ### Parallel Pairs, Wigner Caustic, Affine Equidistants, and CSS -/

/-- Two cooriented frontal germs form a parallel pair at `0` when their chosen unit tangents are
opposite at the base point: `e_+(0) = -e_-(0)`. -/
def IsParallelPairAt (γp γm : ℝ → ℝ²) (ℓp θp ℓm θm : ℝ → ℝ) : Prop :=
  HasLegendreDataAt γp ℓp θp 0 ∧ HasLegendreDataAt γm ℓm θm 0 ∧
    unitTangent (θp 0) = -unitTangent (θm 0)

@[simp]
theorem isParallelPairAt_iff {γp γm : ℝ → ℝ²} {ℓp θp ℓm θm : ℝ → ℝ} :
    IsParallelPairAt γp γm ℓp θp ℓm θm ↔
      HasLegendreDataAt γp ℓp θp 0 ∧ HasLegendreDataAt γm ℓm θm 0 ∧
        unitTangent (θp 0) = -unitTangent (θm 0) := by rfl

/-- A parallel pair parametrized by a common tangent angle `u` near `0` with base angle `θ₀` and
extended signed radii of curvature `(ρp, ρm)`. -/
def HasCommonAnglePairAt (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ : ℝ) : Prop :=
  ContDiffAt ℝ ∞ γp 0 ∧ ContDiffAt ℝ ∞ γm 0 ∧ ContDiffAt ℝ ∞ ρp 0 ∧ ContDiffAt ℝ ∞ ρm 0 ∧
    (∀ᶠ u in 𝓝 0, deriv γp u = ρp u • unitTangent (u + θ₀)) ∧
    (∀ᶠ u in 𝓝 0, deriv γm u = -ρm u • unitTangent (u + θ₀))

@[simp]
theorem hasCommonAnglePairAt_iff {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} :
    HasCommonAnglePairAt γp γm ρp ρm θ₀ ↔
      ContDiffAt ℝ ∞ γp 0 ∧ ContDiffAt ℝ ∞ γm 0 ∧ ContDiffAt ℝ ∞ ρp 0 ∧ ContDiffAt ℝ ∞ ρm 0 ∧
        (∀ᶠ u in 𝓝 0, deriv γp u = ρp u • unitTangent (u + θ₀)) ∧
        (∀ᶠ u in 𝓝 0, deriv γm u = -ρm u • unitTangent (u + θ₀)) := by rfl

private lemma unitTangent_add_neg_of_eq_neg {a b : ℝ} (h : unitTangent a = -unitTangent b)
    (u : ℝ) : unitTangent (u + b) = -unitTangent (u + a) := by
  have hcos : Real.cos a = -Real.cos b := by
    have := congrArg (fun v : ℝ² ↦ v 0) h; simpa using this
  have hsin : Real.sin a = -Real.sin b := by
    have := congrArg (fun v : ℝ² ↦ v 1) h; simpa using this
  ext i; fin_cases i
  · simp [Real.cos_add, hcos, hsin]; ring
  · simp [Real.sin_add, hcos, hsin]; ring

/-- Any angularly regular parallel pair admits local smooth reparametrizations `τp`, `τm` putting
both germs into a common angular parameter `u`. -/
theorem IsParallelPairAt.exists_commonAnglePairAt {γp γm : ℝ → ℝ²} {ℓp θp ℓm θm : ℝ → ℝ}
    (h : IsParallelPairAt γp γm ℓp θp ℓm θm)
    (hp : IsAngularlyRegularAt θp 0) (hm : IsAngularlyRegularAt θm 0) :
    ∃ τp τm : OpenPartialHomeomorph ℝ ℝ,
      0 ∈ τp.source ∧ τp 0 = 0 ∧ ContDiffAt ℝ ∞ τp 0 ∧ ContDiffAt ℝ ∞ τp.symm 0 ∧
      0 ∈ τm.source ∧ τm 0 = 0 ∧ ContDiffAt ℝ ∞ τm 0 ∧ ContDiffAt ℝ ∞ τm.symm 0 ∧
      HasCommonAnglePairAt (γp ∘ τp) (γm ∘ τm)
        (extendedRadius ℓp θp τp) (extendedRadius ℓm θm τm) (θp 0) := by
  rw [isParallelPairAt_iff] at h
  obtain ⟨τp, hps, hp0, hpc, hpcs, _, hpa⟩ := h.1.exists_angularParamAt hp
  obtain ⟨τm, hms, hm0, hmc, hmcs, _, hma⟩ := h.2.1.exists_angularParamAt hm
  rw [hasAngularParamAt_iff] at hpa hma
  refine ⟨τp, τm, hps, hp0, hpc, hpcs, hms, hm0, hmc, hmcs, ?_⟩
  rw [hasCommonAnglePairAt_iff]
  refine ⟨hpa.1, hma.1, hpa.2.1, hma.2.1, hpa.2.2, ?_⟩
  filter_upwards [hma.2.2] with u hu
  rw [hu, unitTangent_add_neg_of_eq_neg h.2.2 u, smul_neg, neg_smul]

/-- Difference of extended signed radii of curvature `Δ_ρ(u) = ρ_+(u) - ρ_-(u)`. -/
def radiusDiff (ρp ρm : ℝ → ℝ) (u : ℝ) : ℝ := ρp u - ρm u
theorem radiusDiff_def (ρp ρm : ℝ → ℝ) : radiusDiff ρp ρm = fun u ↦ ρp u - ρm u := by rfl
@[simp] theorem radiusDiff_apply (ρp ρm : ℝ → ℝ) (u : ℝ) :
    radiusDiff ρp ρm u = ρp u - ρm u := by rfl

/-- Sum of extended signed radii of curvature `Σ_ρ(u) = ρ_+(u) + ρ_-(u)`. -/
def radiusSum (ρp ρm : ℝ → ℝ) (u : ℝ) : ℝ := ρp u + ρm u
theorem radiusSum_def (ρp ρm : ℝ → ℝ) : radiusSum ρp ρm = fun u ↦ ρp u + ρm u := by rfl
@[simp] theorem radiusSum_apply (ρp ρm : ℝ → ℝ) (u : ℝ) :
    radiusSum ρp ρm u = ρp u + ρm u := by rfl

/-- Chord vector `Δ_γ(u) = γ_+(u) - γ_-(u)` joining a parallel pair. -/
def chordVec (γp γm : ℝ → ℝ²) (u : ℝ) : ℝ² := γp u - γm u
theorem chordVec_def (γp γm : ℝ → ℝ²) : chordVec γp γm = fun u ↦ γp u - γm u := by rfl
@[simp] theorem chordVec_apply (γp γm : ℝ → ℝ²) (u : ℝ) :
    chordVec γp γm u = γp u - γm u := by rfl

/-- Wronskian `J_ρ(u) = ρ_+(u) ρ_-'(u) - ρ_-(u) ρ_+'(u)` of the extended signed radii. -/
noncomputable def radiusWronskian (ρp ρm : ℝ → ℝ) (u : ℝ) : ℝ :=
  ρp u * deriv ρm u - ρm u * deriv ρp u
theorem radiusWronskian_def (ρp ρm : ℝ → ℝ) :
    radiusWronskian ρp ρm = fun u ↦ ρp u * deriv ρm u - ρm u * deriv ρp u := by rfl
@[simp] theorem radiusWronskian_apply (ρp ρm : ℝ → ℝ) (u : ℝ) :
    radiusWronskian ρp ρm u = ρp u * deriv ρm u - ρm u * deriv ρp u := by rfl

/-- Local Wigner caustic branch `E_{1/2}(u) = (1/2) • (γ_+(u) + γ_-(u))`. -/
noncomputable def wignerCaustic (γp γm : ℝ → ℝ²) (u : ℝ) : ℝ² :=
  ((1 : ℝ) / 2) • (γp u + γm u)
theorem wignerCaustic_def (γp γm : ℝ → ℝ²) :
    wignerCaustic γp γm = fun u ↦ ((1 : ℝ) / 2) • (γp u + γm u) := by rfl
@[simp] theorem wignerCaustic_apply (γp γm : ℝ → ℝ²) (u : ℝ) :
    wignerCaustic γp γm u = ((1 : ℝ) / 2) • (γp u + γm u) := by rfl

/-- Local affine `lam`-equidistant `E_lam(u) = lam • γ_+(u) + (1 - lam) • γ_-(u)`. -/
def affineEquidistant (γp γm : ℝ → ℝ²) (lam : ℝ) (u : ℝ) : ℝ² :=
  lam • γp u + (1 - lam) • γm u
theorem affineEquidistant_def (γp γm : ℝ → ℝ²) (lam : ℝ) :
    affineEquidistant γp γm lam = fun u ↦ lam • γp u + (1 - lam) • γm u := by rfl
@[simp] theorem affineEquidistant_apply (γp γm : ℝ → ℝ²) (lam : ℝ) (u : ℝ) :
    affineEquidistant γp γm lam u = lam • γp u + (1 - lam) • γm u := by rfl

/-- The affine `(1/2)`-equidistant coincides with the Wigner caustic. -/
theorem affineEquidistant_half (γp γm : ℝ → ℝ²) (u : ℝ) :
    affineEquidistant γp γm (1 / 2) u = wignerCaustic γp γm u := by
  rw [affineEquidistant_apply, wignerCaustic_apply, smul_add]; norm_num

/-- Two-parameter family of affine chord lines `L(u, λ) = γ_-(u) + λ • Δ_γ(u)`. -/
def chordFamily (γp γm : ℝ → ℝ²) (p : ℝ × ℝ) : ℝ² :=
  γm p.1 + p.2 • chordVec γp γm p.1
theorem chordFamily_def (γp γm : ℝ → ℝ²) :
    chordFamily γp γm = fun p ↦ γm p.1 + p.2 • chordVec γp γm p.1 := by rfl
@[simp] theorem chordFamily_apply (γp γm : ℝ → ℝ²) (p : ℝ × ℝ) :
    chordFamily γp γm p = γm p.1 + p.2 • chordVec γp γm p.1 := by rfl

/-- The affine `lam`-equidistant equals the chord-family slice `L(u, lam)`. -/
theorem affineEquidistant_eq_chordFamily (γp γm : ℝ → ℝ²) (lam u : ℝ) :
    affineEquidistant γp γm lam u = chordFamily γp γm (u, lam) := by
  simp only [affineEquidistant_apply, chordFamily_apply, chordVec_apply, smul_sub, sub_smul,
    one_smul]; abel

/-- Local finite centre symmetry set branch `S(u) = γ_-(u) + (ρ_-(u) / Σ_ρ(u)) • Δ_γ(u)`. -/
noncomputable def cssCurve (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (u : ℝ) : ℝ² :=
  γm u + (ρm u / radiusSum ρp ρm u) • chordVec γp γm u
theorem cssCurve_def (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) :
    cssCurve γp γm ρp ρm = fun u ↦ γm u + (ρm u / radiusSum ρp ρm u) • chordVec γp γm u := by rfl
@[simp] theorem cssCurve_apply (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (u : ℝ) :
    cssCurve γp γm ρp ρm u = γm u + (ρm u / radiusSum ρp ρm u) • chordVec γp γm u := by rfl

/-- Transversality of the chord vector `Δ_γ(u₀)` to the common tangent `unitTangent (u₀ + θ₀)`. -/
def IsTransverseChordAt (γp γm : ℝ → ℝ²) (θ₀ : ℝ) (u₀ : ℝ) : Prop :=
  det2 (chordVec γp γm u₀) (unitTangent (u₀ + θ₀)) ≠ 0
@[simp] theorem isTransverseChordAt_iff {γp γm : ℝ → ℝ²} {θ₀ u₀ : ℝ} :
    IsTransverseChordAt γp γm θ₀ u₀ ↔
      det2 (chordVec γp γm u₀) (unitTangent (u₀ + θ₀)) ≠ 0 := by rfl

/-! ### Projective Completion of the CSS and Projective Radius Ratio -/

/-- Homogeneous coordinate triple `(x 0, x 1, w) : Fin 3 → ℝ` representing `[x : w]` in `ℝP²`. -/
def projPoint (x : ℝ²) (w : ℝ) : Fin 3 → ℝ := ![x 0, x 1, w]
theorem projPoint_def (x : ℝ²) (w : ℝ) : projPoint x w = ![x 0, x 1, w] := by rfl
@[simp] theorem projPoint_zero (x : ℝ²) (w : ℝ) : projPoint x w 0 = x 0 := by rfl
@[simp] theorem projPoint_one (x : ℝ²) (w : ℝ) : projPoint x w 1 = x 1 := by rfl
@[simp] theorem projPoint_two (x : ℝ²) (w : ℝ) : projPoint x w 2 = w := by rfl

theorem projPoint_smul (c : ℝ) (x : ℝ²) (w : ℝ) :
    c • projPoint x w = projPoint (c • x) (c * w) := by
  ext i; fin_cases i <;> simp

theorem projPoint_eq_zero_iff (x : ℝ²) (w : ℝ) : projPoint x w = 0 ↔ x = 0 ∧ w = 0 := by
  constructor
  · intro h
    refine ⟨?_, by simpa using congrFun h 2⟩
    ext i; fin_cases i
    · simpa using congrFun h 0
    · simpa using congrFun h 1
  · rintro ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp

theorem projPoint_ne_zero_of_ne_zero (x : ℝ²) {w : ℝ} (hw : w ≠ 0) : projPoint x w ≠ 0 :=
  fun h ↦ hw ((projPoint_eq_zero_iff x w).mp h).2

theorem projPoint_ne_zero_of_vec_ne_zero {x : ℝ²} (hx : x ≠ 0) (w : ℝ) : projPoint x w ≠ 0 :=
  fun h ↦ hx ((projPoint_eq_zero_iff x w).mp h).1

/-- Continuity of the homogeneous coordinate triple map `(x, w) ↦ projPoint x w`. -/
theorem continuous_projPoint : Continuous (fun p : ℝ² × ℝ ↦ projPoint p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
  · exact continuous_snd

/-- Continuity of `a ↦ projPoint (f a) (g a)` from continuity of `f` and `g`. -/
theorem continuous_projPoint_comp {α : Type*} [TopologicalSpace α] {f : α → ℝ²} {g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a ↦ projPoint (f a) (g a)) :=
  continuous_projPoint.comp (hf.prodMk hg)

/-- Standard affine embedding `x ↦ [x : 1]` of `ℝ²` into `ℙ ℝ (Fin 3 → ℝ)`. -/
noncomputable def affineToRP2 (x : ℝ²) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (projPoint x 1) (projPoint_ne_zero_of_ne_zero x one_ne_zero)
theorem affineToRP2_def (x : ℝ²) :
    affineToRP2 x =
      Projectivization.mk ℝ (projPoint x 1) (projPoint_ne_zero_of_ne_zero x one_ne_zero) := by rfl

/-- Continuity of the standard affine chart `affineToRP2 : ℝ² → ℙ ℝ (Fin 3 → ℝ)`. -/
theorem continuous_affineToRP2 : Continuous affineToRP2 :=
  Projectivization.continuous_mk (continuous_projPoint_comp continuous_id continuous_const)
    fun x ↦ projPoint_ne_zero_of_ne_zero x one_ne_zero

/-- Injectivity of the standard affine chart `affineToRP2`. -/
theorem affineToRP2_injective : Function.Injective affineToRP2 := by
  intro x y h
  rw [affineToRP2_def, affineToRP2_def, Projectivization.mk_eq_mk_iff'] at h
  rcases h with ⟨c, hc⟩
  have hc1 : c = 1 := by simpa using congrFun hc 2
  subst hc1
  rw [one_smul] at hc
  ext i; fin_cases i
  · exact (congrFun hc 0).symm
  · exact (congrFun hc 1).symm

@[simp] theorem affineToRP2_inj {x y : ℝ²} : affineToRP2 x = affineToRP2 y ↔ x = y :=
  affineToRP2_injective.eq_iff

/-- Point at infinity `[v : 0]` in `ℙ ℝ (Fin 3 → ℝ)` determined by a nonzero direction `v : ℝ²`. -/
noncomputable def infToRP2 (v : ℝ²) (hv : v ≠ 0) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (projPoint v 0) (projPoint_ne_zero_of_vec_ne_zero hv 0)
theorem infToRP2_def (v : ℝ²) (hv : v ≠ 0) :
    infToRP2 v hv =
      Projectivization.mk ℝ (projPoint v 0) (projPoint_ne_zero_of_vec_ne_zero hv 0) := by rfl

/-- Affine points `[x : 1]` and points at infinity `[v : 0]` are disjoint in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem affineToRP2_ne_infToRP2 (x v : ℝ²) (hv : v ≠ 0) :
    affineToRP2 x ≠ infToRP2 v hv := by
  rw [affineToRP2_def, infToRP2_def, ne_eq, Projectivization.mk_eq_mk_iff']
  rintro ⟨c, hc⟩
  have h2 := congrFun hc 2
  simp at h2

/-- Two points at infinity `[u : 0]` and `[v : 0]` coincide iff `u` is a nonzero multiple of `v`. -/
theorem infToRP2_eq_iff {u v : ℝ²} (hu : u ≠ 0) (hv : v ≠ 0) :
    infToRP2 u hu = infToRP2 v hv ↔ ∃ c : ℝ, c ≠ 0 ∧ c • v = u := by
  rw [infToRP2_def, infToRP2_def, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(c : ℝ), Units.ne_zero c, ?_⟩
    ext i; fin_cases i
    · simpa [Units.smul_def] using congrFun hc 0
    · simpa [Units.smul_def] using congrFun hc 1
  · rintro ⟨c, hc0, hcv⟩
    refine ⟨Units.mk0 c hc0, ?_⟩
    ext i; fin_cases i <;> simp [Units.smul_def, ← hcv]

/-- Dehomogenization of `[x : w]` with `w ≠ 0` as `affineToRP2 (w⁻¹ • x)`. -/
theorem mk_projPoint_eq_affineToRP2 {x : ℝ²} {w : ℝ} (hw : w ≠ 0) (h : projPoint x w ≠ 0) :
    Projectivization.mk ℝ (projPoint x w) h = affineToRP2 (w⁻¹ • x) := by
  rw [affineToRP2_def, Projectivization.mk_eq_mk_iff']
  exact ⟨w, by rw [projPoint_smul, smul_inv_smul₀ hw, mul_one]⟩

/-- Identification of `[v : 0]` with `infToRP2 v hv`. -/
theorem mk_projPoint_zero_eq_infToRP2 {v : ℝ²} (hv : v ≠ 0) (h : projPoint v 0 ≠ 0) :
    Projectivization.mk ℝ (projPoint v 0) h = infToRP2 v hv := by rfl

/-- Homogeneous coordinate lift `(ρ_-(u) • γ_+(u) + ρ_+(u) • γ_-(u), Σ_ρ(u))` of the projective
centre symmetry set. -/
def projCSSVec (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  projPoint (ρm u • γp u + ρp u • γm u) (radiusSum ρp ρm u)
theorem projCSSVec_def (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) :
    projCSSVec γp γm ρp ρm =
      fun u ↦ projPoint (ρm u • γp u + ρp u • γm u) (radiusSum ρp ρm u) := by rfl
@[simp] theorem projCSSVec_apply (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (u : ℝ) :
    projCSSVec γp γm ρp ρm u =
      projPoint (ρm u • γp u + ρp u • γm u) (radiusSum ρp ρm u) := by rfl

/-- Projective centre symmetry set point `S̃(u) ∈ ℙ ℝ (Fin 3 → ℝ)`. -/
noncomputable def projCSS (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (u : ℝ)
    (h : projCSSVec γp γm ρp ρm u ≠ 0) :
    ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (projCSSVec γp γm ρp ρm u) h
theorem projCSS_def (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (u : ℝ)
    (h : projCSSVec γp γm ρp ρm u ≠ 0) :
    projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (projCSSVec γp γm ρp ρm u) h := by rfl

/-- Projective ratio `[ρ_+(u) : ρ_-(u)] ∈ ℙ ℝ (Fin 2 → ℝ)` of the extended signed radii. -/
noncomputable def projRatio (ρp ρm : ℝ → ℝ) (u : ℝ) (h : ![ρp u, ρm u] ≠ 0) : ℙ ℝ (Fin 2 → ℝ) :=
  Projectivization.mk ℝ ![ρp u, ρm u] h
theorem projRatio_def (ρp ρm : ℝ → ℝ) (u : ℝ) (h : ![ρp u, ρm u] ≠ 0) :
    projRatio ρp ρm u h = Projectivization.mk ℝ ![ρp u, ρm u] h := by rfl

/-! ### Non-Front Parallel Pairs -/

/-- A parallel pair where `γp` is a general cooriented frontal with Legendre data `(ℓ, θ)` at `0`
and `γm` is an angularly regular frontal parametrized by its tangent angle near `θ 0` with opposite
tangent lift. -/
def HasNonFrontPairAt (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ) : Prop :=
  HasLegendreDataAt γp ℓ θ 0 ∧ ContDiffAt ℝ ∞ γm (θ 0) ∧ ContDiffAt ℝ ∞ ρm (θ 0) ∧
    ∀ᶠ u in 𝓝 (θ 0), deriv γm u = -ρm u • unitTangent u
@[simp] theorem hasNonFrontPairAt_iff {γp γm : ℝ → ℝ²} {ℓ θ ρm : ℝ → ℝ} :
    HasNonFrontPairAt γp γm ℓ θ ρm ↔
      HasLegendreDataAt γp ℓ θ 0 ∧ ContDiffAt ℝ ∞ γm (θ 0) ∧ ContDiffAt ℝ ∞ ρm (θ 0) ∧
        ∀ᶠ u in 𝓝 (θ 0), deriv γm u = -ρm u • unitTangent u := by rfl

/-- Chord vector `Δ_γ(t) = γ_+(t) - γ_-(θ(t))` for a non-front parallel pair. -/
def nonFrontChord (γp γm : ℝ → ℝ²) (θ : ℝ → ℝ) (t : ℝ) : ℝ² := γp t - γm (θ t)
theorem nonFrontChord_def (γp γm : ℝ → ℝ²) (θ : ℝ → ℝ) :
    nonFrontChord γp γm θ = fun t ↦ γp t - γm (θ t) := by rfl
@[simp] theorem nonFrontChord_apply (γp γm : ℝ → ℝ²) (θ : ℝ → ℝ) (t : ℝ) :
    nonFrontChord γp γm θ t = γp t - γm (θ t) := by rfl

/-- Wigner caustic `E_{1/2}(t) = (1/2) • (γ_+(t) + γ_-(θ(t)))` for a non-front parallel pair. -/
noncomputable def nonFrontWigner (γp γm : ℝ → ℝ²) (θ : ℝ → ℝ) (t : ℝ) : ℝ² :=
  ((1 : ℝ) / 2) • (γp t + γm (θ t))
theorem nonFrontWigner_def (γp γm : ℝ → ℝ²) (θ : ℝ → ℝ) :
    nonFrontWigner γp γm θ = fun t ↦ ((1 : ℝ) / 2) • (γp t + γm (θ t)) := by rfl
@[simp] theorem nonFrontWigner_apply (γp γm : ℝ → ℝ²) (θ : ℝ → ℝ) (t : ℝ) :
    nonFrontWigner γp γm θ t = ((1 : ℝ) / 2) • (γp t + γm (θ t)) := by rfl

/-- Signed speed `ℓ_{E_{1/2}}(t) = (1/2) * (ℓ(t) - ρ_-(θ(t)) θ'(t))` of the non-front Wigner
caustic. -/
noncomputable def nonFrontWignerSpeed (ℓ θ ρm : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((1 : ℝ) / 2) * (ℓ t - ρm (θ t) * deriv θ t)
theorem nonFrontWignerSpeed_def (ℓ θ ρm : ℝ → ℝ) :
    nonFrontWignerSpeed ℓ θ ρm = fun t ↦ ((1 : ℝ) / 2) * (ℓ t - ρm (θ t) * deriv θ t) := by rfl
@[simp] theorem nonFrontWignerSpeed_apply (ℓ θ ρm : ℝ → ℝ) (t : ℝ) :
    nonFrontWignerSpeed ℓ θ ρm t = ((1 : ℝ) / 2) * (ℓ t - ρm (θ t) * deriv θ t) := by rfl

/-- Auxiliary quantity `η(t) = ρ_-(θ(t)) θ'(t)` for a non-front parallel pair. -/
noncomputable def nonFrontEta (θ ρm : ℝ → ℝ) (t : ℝ) : ℝ := ρm (θ t) * deriv θ t
theorem nonFrontEta_def (θ ρm : ℝ → ℝ) :
    nonFrontEta θ ρm = fun t ↦ ρm (θ t) * deriv θ t := by rfl
@[simp] theorem nonFrontEta_apply (θ ρm : ℝ → ℝ) (t : ℝ) :
    nonFrontEta θ ρm t = ρm (θ t) * deriv θ t := by rfl

/-- Affine division parameter `Λ(t) = η(t) / (ℓ(t) + η(t))` of the non-front CSS branch. -/
noncomputable def nonFrontLambda (ℓ θ ρm : ℝ → ℝ) (t : ℝ) : ℝ :=
  nonFrontEta θ ρm t / (ℓ t + nonFrontEta θ ρm t)
theorem nonFrontLambda_def (ℓ θ ρm : ℝ → ℝ) :
    nonFrontLambda ℓ θ ρm = fun t ↦ nonFrontEta θ ρm t / (ℓ t + nonFrontEta θ ρm t) := by rfl
@[simp] theorem nonFrontLambda_apply (ℓ θ ρm : ℝ → ℝ) (t : ℝ) :
    nonFrontLambda ℓ θ ρm t = nonFrontEta θ ρm t / (ℓ t + nonFrontEta θ ρm t) := by rfl

/-- Finite centre symmetry set branch `S(t) = γ_-(θ(t)) + Λ(t) • Δ_γ(t)` for a non-front parallel
pair. -/
noncomputable def nonFrontCSS (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ) (t : ℝ) : ℝ² :=
  γm (θ t) + nonFrontLambda ℓ θ ρm t • nonFrontChord γp γm θ t
theorem nonFrontCSS_def (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ) :
    nonFrontCSS γp γm ℓ θ ρm =
      fun t ↦ γm (θ t) + nonFrontLambda ℓ θ ρm t • nonFrontChord γp γm θ t := by rfl
@[simp] theorem nonFrontCSS_apply (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ) (t : ℝ) :
    nonFrontCSS γp γm ℓ θ ρm t =
      γm (θ t) + nonFrontLambda ℓ θ ρm t • nonFrontChord γp γm θ t := by rfl

/-- Homogeneous coordinate lift `(η(t) • γ_+(t) + ℓ(t) • γ_-(θ(t)), ℓ(t) + η(t))` of the
projective non-front CSS branch. -/
noncomputable def nonFrontProjCSSVec (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  projPoint (nonFrontEta θ ρm t • γp t + ℓ t • γm (θ t)) (ℓ t + nonFrontEta θ ρm t)
theorem nonFrontProjCSSVec_def (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ) :
    nonFrontProjCSSVec γp γm ℓ θ ρm = fun t ↦
      projPoint (nonFrontEta θ ρm t • γp t + ℓ t • γm (θ t)) (ℓ t + nonFrontEta θ ρm t) := by rfl
@[simp] theorem nonFrontProjCSSVec_apply (γp γm : ℝ → ℝ²) (ℓ θ ρm : ℝ → ℝ) (t : ℝ) :
    nonFrontProjCSSVec γp γm ℓ θ ρm t =
      projPoint (nonFrontEta θ ρm t • γp t + ℓ t • γm (θ t)) (ℓ t + nonFrontEta θ ρm t) := by rfl

/-- Bias `b_{γ_+} = 3 θ''(0) / |ℓ'(0)|` of a `5/2`-cusp in Legendre data `(ℓ, θ)`. -/
noncomputable def cusp52Bias (ℓ θ : ℝ → ℝ) : ℝ := 3 * iteratedDeriv 2 θ 0 / |deriv ℓ 0|
theorem cusp52Bias_def (ℓ θ : ℝ → ℝ) :
    cusp52Bias ℓ θ = 3 * iteratedDeriv 2 θ 0 / |deriv ℓ 0| := by rfl

end Papers.arxiv_2609_14653
