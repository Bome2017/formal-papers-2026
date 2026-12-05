module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural
   Network Potentials", arXiv:2610.07236 (v1), https://arxiv.org/abs/2610.07236v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07236.FrameIndifference
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Convex Dissipation Potentials and Sufficient Structure-Preserving Conditions

Formalization of Sections 2.1 and 2.3 (`L213-224`, `L251-259`, `L284-330`) of
arXiv:2610.07236v1 under standard Lean axioms:
- Invariant half-plane $\mathbb{R} \times \mathbb{R}_{\ge 0}$, partial derivatives
  $\partial_\alpha j, \partial_\beta j$, potential-derived viscous stress tensor
  $\mathcal{C}(\mathbf{D}\mathbf{u})$ (`eq:viscous_stresses_j`), and effective bulk and shear
  viscosities (`eq:relationship_j_viscosity_2`).
- Convex subgradient inequality and gradient monotonicity on $\mathbb{R} \times \mathbb{R}_{\ge 0}$,
  proving pointwise energy dissipativity
  $\mathcal{C}(\mathbf{D}\mathbf{u}) : \nabla\mathbf{u} \ge 0$
  when $\nabla_\iota j(0, 0) = \mathbf{0}$.
- Sobolev strain-rate tensor $\mathbf{D}\mathbf{u}$ and invariant fields $(\alpha(\mathbf{u}),
  \beta(\mathbf{u}))$ on `TauCeti.PDE.SobolevH1Vec Ω`, integral dissipation potential
  $\mathcal{J}(\mathbf{u}) = \int_\Omega j(\alpha(\mathbf{u}), \beta(\mathbf{u}))\,\mathrm{d}x$
  (`eq:dissipation_potential`), integrability under quadratic growth, integral convexity of
  $\mathcal{J}$, and Theorem 2.2 (`thm:properties_j`).

## Main declarations

- `Papers.arxiv_2610_07236.invariantHalfPlane`: $\mathbb{R} \times \mathbb{R}_{\ge 0}$.
- `Papers.arxiv_2610_07236.partialAlpha`, `partialBeta`: partial derivatives $\partial_\alpha j$
  and $\partial_\beta j$.
- `Papers.arxiv_2610_07236.potentialStress`, `potentialBulkViscosity`,
  `potentialShearViscosity`: constitutive stress (`eq:viscous_stresses_j`) and effective
  viscosities (`eq:relationship_j_viscosity_2`).
- `Papers.arxiv_2610_07236.gradient_monotone_invariantHalfPlane`,
  `Papers.arxiv_2610_07236.dissipative_potentialStress`: gradient monotonicity and pointwise
  dissipativity.
- `Papers.arxiv_2610_07236.strainMatAt`, `alphaField`, `betaField`,
  `Papers.arxiv_2610_07236.dissipationPotential`: Sobolev strain-rate invariants and integral
  dissipation potential $\mathcal{J}$ (`eq:dissipation_potential`).
- `Papers.arxiv_2610_07236.integrable_dissipation_of_quadratic_growth`,
  `Papers.arxiv_2610_07236.convexOn_dissipationPotential`,
  `Papers.arxiv_2610_07236.thm_properties_j`: Theorem 2.2 (`thm:properties_j`).

## Source correspondence

- `main.tex` (`arXiv:2610.07236v1`):
  `subsec:constutitive-law` (`eq:dissipation_potential`, `L213-218`),
  `eq:relationship_j_viscosity_2` (`L251-253`), `eq:viscous_stresses_j` (`L257-259`),
  and `thm:properties_j` (`L288-330`).

## Formalization notes

- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07236

open Elasticity Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "μΩ" => fun Ω : Opens R2 ↦ volume.restrict (Ω : Set R2)
local notation "H1V" => fun Ω : Opens R2 ↦ TauCeti.PDE.SobolevH1Vec Ω

/-! ### 1. Invariant Half-Plane, Viscous Stress, and Effective Viscosities -/

/-- The invariant half-plane $\mathbb{R} \times \mathbb{R}_{\ge 0}$. -/
def invariantHalfPlane : Set (ℝ × ℝ) := {p | 0 ≤ p.2}

theorem invariantHalfPlane_def : invariantHalfPlane = {p : ℝ × ℝ | 0 ≤ p.2} := by rfl

@[simp, grind =]
theorem mem_invariantHalfPlane {p : ℝ × ℝ} : p ∈ invariantHalfPlane ↔ 0 ≤ p.2 := by rfl

theorem zero_mem_invariantHalfPlane : (0 : ℝ × ℝ) ∈ invariantHalfPlane := by simp

theorem invariants_mem_invariantHalfPlane (A : M2) :
    (alphaInv A, betaInv A) ∈ invariantHalfPlane := betaInv_nonneg A

theorem convex_invariantHalfPlane : Convex ℝ invariantHalfPlane :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)

/-- Partial derivative $\partial_\alpha j(\alpha, \beta)$ with respect to the first invariant. -/
def partialAlpha (j : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun a ↦ j (a, p.2)) p.1

theorem partialAlpha_def (j : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialAlpha j p = deriv (fun a ↦ j (a, p.2)) p.1 := by rfl

/-- Partial derivative $\partial_\beta j(\alpha, \beta)$ with respect to the second invariant. -/
def partialBeta (j : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun b ↦ j (p.1, b)) p.2

theorem partialBeta_def (j : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialBeta j p = deriv (fun b ↦ j (p.1, b)) p.2 := by rfl

theorem partialAlpha_eq_fderiv {j : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hj : DifferentiableAt ℝ j p) :
    partialAlpha j p = (fderiv ℝ j p) (1, 0) :=
  (hj.hasFDerivAt.comp_hasDerivAt p.1 (hasFDerivAt_prodMk_left p.1 p.2).hasDerivAt).deriv

theorem partialBeta_eq_fderiv {j : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hj : DifferentiableAt ℝ j p) :
    partialBeta j p = (fderiv ℝ j p) (0, 1) :=
  (hj.hasFDerivAt.comp_hasDerivAt p.2 (hasFDerivAt_prodMk_right p.1 p.2).hasDerivAt).deriv

theorem fderiv_apply_eq_partialAlpha_partialBeta {j : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hj : DifferentiableAt ℝ j p) (v : ℝ × ℝ) :
    (fderiv ℝ j p) v = partialAlpha j p * v.1 + partialBeta j p * v.2 := by
  conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialAlpha_eq_fderiv hj, ← partialBeta_eq_fderiv hj]
  ring

theorem fderiv_eq_zero_iff_partial_eq_zero {j : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hj : DifferentiableAt ℝ j p) :
    fderiv ℝ j p = 0 ↔ partialAlpha j p = 0 ∧ partialBeta j p = 0 :=
  ⟨fun h0 ↦ ⟨by rw [partialAlpha_eq_fderiv hj, h0]; rfl,
      by rw [partialBeta_eq_fderiv hj, h0]; rfl⟩,
    fun ⟨hα, hβ⟩ ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [fderiv_apply_eq_partialAlpha_partialBeta hj v, hα, hβ]; simp⟩

/-- Potential-derived viscous stress (`eq:viscous_stresses_j`):
$$\mathcal{C}(\mathbf{A}) = \frac{\partial j}{\partial \alpha}(\alpha, \beta)\,\mathbf{I} +
\frac{1}{2\beta}\frac{\partial j}{\partial \beta}(\alpha, \beta)\,\mathrm{dev}\,\mathbf{A}.$$ -/
def potentialStress (j : ℝ × ℝ → ℝ) (A : M2) : M2 :=
  partialAlpha j (alphaInv A, betaInv A) • (1 : M2) +
    (partialBeta j (alphaInv A, betaInv A) / (2 * betaInv A)) • deviatoric A

theorem potentialStress_def (j : ℝ × ℝ → ℝ) (A : M2) : potentialStress j A =
    partialAlpha j (alphaInv A, betaInv A) • (1 : M2) +
      (partialBeta j (alphaInv A, betaInv A) / (2 * betaInv A)) • deviatoric A := by rfl

@[simp, grind =]
theorem potentialStress_of_betaInv_eq_zero (j : ℝ × ℝ → ℝ) {A : M2}
    (hβ : betaInv A = 0) : potentialStress j A = partialAlpha j (alphaInv A, 0) • (1 : M2) := by
  rw [potentialStress_def, hβ, betaInv_eq_zero_iff.mp hβ, smul_zero, add_zero]

theorem isSymm_potentialStress (j : ℝ × ℝ → ℝ) {A : M2} (hA : A.IsSymm) :
    (potentialStress j A).IsSymm := by
  rw [potentialStress_def]; exact (isSymm_one.smul _).add ((isSymm_deviatoric hA).smul _)

theorem isRotationallyInvariant_potentialStress (j : ℝ × ℝ → ℝ) :
    IsRotationallyInvariant (potentialStress j) := by
  rw [isRotationallyInvariant_iff]
  refine ⟨fun _ hA ↦ isSymm_potentialStress j hA, fun Q hQ A _ ↦ ?_⟩
  have hQQ : Q * Qᵀ = 1 := by simpa only [star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using Matrix.mem_unitaryGroup_iff.mp hQ
  rw [potentialStress_def, potentialStress_def, alphaInv_conj_orthogonal hQ,
    betaInv_conj_orthogonal hQ, deviatoric_conj_orthogonal hQ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]

/-- Effective bulk viscosity $\zeta(\alpha, \beta) := \frac{1}{\alpha}\partial_\alpha j(\alpha,
\beta)$ derived from $j$ (`eq:relationship_j_viscosity_2`). -/
def potentialBulkViscosity (j : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialAlpha j p / p.1

theorem potentialBulkViscosity_def (j : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    potentialBulkViscosity j p = partialAlpha j p / p.1 := by rfl

/-- Effective shear viscosity $\eta(\alpha, \beta) := \frac{1}{4\beta}\partial_\beta j(\alpha,
\beta)$ derived from $j$ (`eq:relationship_j_viscosity_2`). -/
def potentialShearViscosity (j : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialBeta j p / (4 * p.2)

theorem potentialShearViscosity_def (j : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    potentialShearViscosity j p = partialBeta j p / (4 * p.2) := by rfl

theorem potentialBulkViscosity_mul_alpha (j : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (h0 : p.1 = 0 → partialAlpha j p = 0) :
    potentialBulkViscosity j p * p.1 = partialAlpha j p := by
  by_cases hα : p.1 = 0
  · rw [potentialBulkViscosity_def, h0 hα, hα, zero_div, zero_mul]
  · rw [potentialBulkViscosity_def, div_mul_cancel₀ _ hα]

theorem potentialShearViscosity_mul_four_beta (j : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (h0 : p.2 = 0 → partialBeta j p = 0) :
    4 * potentialShearViscosity j p * p.2 = partialBeta j p := by
  by_cases hβ : p.2 = 0
  · rw [potentialShearViscosity_def, h0 hβ, hβ]; simp
  · rw [potentialShearViscosity_def]; field_simp [hβ]

theorem potentialStress_eq_viscosityStress (j : ℝ × ℝ → ℝ) {A : M2}
    (h0 : alphaInv A = 0 → partialAlpha j (0, betaInv A) = 0) : potentialStress j A =
      viscosityStress (potentialBulkViscosity j) (potentialShearViscosity j) A := by
  rw [potentialStress_def, viscosityStress_def, potentialBulkViscosity_mul_alpha j (fun hα ↦ by
    dsimp only at hα; rw [hα]; exact h0 hα), potentialShearViscosity_def, add_comm]
  congr 1; congr 1; ring

theorem potentialStress_sub_viscosityStress_of_alphaInv_eq_zero (j : ℝ × ℝ → ℝ) {A : M2}
    (hα : alphaInv A = 0) : potentialStress j A - viscosityStress (potentialBulkViscosity j)
      (potentialShearViscosity j) A = partialAlpha j (0, betaInv A) • (1 : M2) := by
  have hsh : (2 * potentialShearViscosity j (alphaInv A, betaInv A)) • deviatoric A =
      (partialBeta j (alphaInv A, betaInv A) / (2 * betaInv A)) • deviatoric A := by
    rw [potentialShearViscosity_def]; congr 1; ring
  rw [potentialStress_def, viscosityStress_def, hsh, hα, mul_zero, zero_smul, add_zero,
    add_sub_cancel_right]

/-! ### 2. Gradient Monotonicity, Pointwise Dissipativity, and Theorem 2.2 -/

private lemma hasDerivAt_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s • b) b t :=
  ((hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const b)).congr_deriv (by simp)

/-- Convex subgradient inequality for Fréchet-differentiable convex functions on
$\mathbb{R} \times \mathbb{R}_{\ge 0}$. -/
theorem fderiv_sub_le_of_convexOn_invariantHalfPlane {j : ℝ × ℝ → ℝ}
    (hconv : ConvexOn ℝ invariantHalfPlane j) {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ invariantHalfPlane)
    (hp₂ : p₂ ∈ invariantHalfPlane) (hd₂ : DifferentiableAt ℝ j p₂) :
    (fderiv ℝ j p₂) (p₁ - p₂) ≤ j p₁ - j p₂ := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • p₂ + t • p₁
  have hφ_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (j ∘ γ) :=
    ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ by
      have hlin : γ (a * s + b * t) = a • γ s + b • γ t := by
        have hb' := eq_sub_of_add_eq' hab; dsimp only [γ]; subst hb'; ext <;> simp <;> ring
      change j (γ (a * s + b * t)) ≤ a * j (γ s) + b * j (γ t); rw [hlin]
      exact hconv.2
        (convex_invariantHalfPlane hp₂ hp₁ (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))
        (convex_invariantHalfPlane hp₂ hp₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
        ha hb hab⟩
  have hγ_deriv : HasDerivAt γ (p₁ - p₂) 0 := (hasDerivAt_seg p₂ (p₁ - p₂) 0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by dsimp only [γ]; ext <;> simp <;> ring)
  have hφ_deriv : HasDerivAt (j ∘ γ) ((fderiv ℝ j p₂) (p₁ - p₂)) 0 :=
    (show HasFDerivAt j (fderiv ℝ j p₂) (γ 0) from (by simp [γ] : γ 0 = p₂) ▸
      hd₂.hasFDerivAt).comp_hasDerivAt 0 hγ_deriv
  have hle := hφ_conv.deriv_le_slope (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hφ_deriv.differentiableAt
  rw [hφ_deriv.deriv, slope_def_field, sub_zero, div_one] at hle
  simpa only [Function.comp_apply, show γ 0 = p₂ by simp [γ], show γ 1 = p₁ by simp [γ]] using hle

/-- Monotonicity of $\nabla_\iota j$ on $\mathbb{R} \times \mathbb{R}_{\ge 0}$ for convex
differentiable $j$. -/
theorem gradient_monotone_invariantHalfPlane {j : ℝ × ℝ → ℝ}
    (hconv : ConvexOn ℝ invariantHalfPlane j) {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ invariantHalfPlane)
    (hp₂ : p₂ ∈ invariantHalfPlane) (hd₁ : DifferentiableAt ℝ j p₁)
    (hd₂ : DifferentiableAt ℝ j p₂) :
    0 ≤ (partialAlpha j p₁ - partialAlpha j p₂) * (p₁.1 - p₂.1) +
      (partialBeta j p₁ - partialBeta j p₂) * (p₁.2 - p₂.2) := by
  have h1 := fderiv_sub_le_of_convexOn_invariantHalfPlane hconv hp₁ hp₂ hd₂
  have h2 := fderiv_sub_le_of_convexOn_invariantHalfPlane hconv hp₂ hp₁ hd₁
  rw [show p₂ - p₁ = -(p₁ - p₂) from (neg_sub p₁ p₂).symm, map_neg] at h2
  have hsum : 0 ≤ (fderiv ℝ j p₁) (p₁ - p₂) - (fderiv ℝ j p₂) (p₁ - p₂) := by linarith
  rw [fderiv_apply_eq_partialAlpha_partialBeta hd₁, fderiv_apply_eq_partialAlpha_partialBeta hd₂]
    at hsum
  dsimp only [Prod.fst_sub, Prod.snd_sub] at hsum; linarith

/-- Dissipativity in invariant coordinates (`eq:dissipative_visc_j`):
$\partial_\alpha j(\alpha, \beta)\alpha + \partial_\beta j(\alpha, \beta)\beta \ge 0$. -/
theorem dissipative_invariants_of_convexOn {j : ℝ × ℝ → ℝ}
    (hconv : ConvexOn ℝ invariantHalfPlane j)
    (hd : ∀ p ∈ invariantHalfPlane, DifferentiableAt ℝ j p)
    (h0 : partialAlpha j (0, 0) = 0 ∧ partialBeta j (0, 0) = 0) :
    ∀ p ∈ invariantHalfPlane, 0 ≤ partialAlpha j p * p.1 + partialBeta j p * p.2 := fun p hp ↦ by
  have hm := gradient_monotone_invariantHalfPlane hconv hp zero_mem_invariantHalfPlane
    (hd p hp) (hd (0, 0) zero_mem_invariantHalfPlane)
  change 0 ≤ (partialAlpha j p - partialAlpha j (0, 0)) * (p.1 - 0) +
    (partialBeta j p - partialBeta j (0, 0)) * (p.2 - 0) at hm
  rw [h0.1, h0.2] at hm; linarith

theorem potentialStress_inner_right (j : ℝ × ℝ → ℝ) (A B : M2) :
    ⟪potentialStress j A, B⟫_ℝ = partialAlpha j (alphaInv A, betaInv A) * alphaInv B +
      (partialBeta j (alphaInv A, betaInv A) / (2 * betaInv A)) *
        ⟪deviatoric A, deviatoric B⟫_ℝ := by
  rw [potentialStress_def, inner_add_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, ← frobenius_inner_deviatoric_left,
    show ⟪(1 : M2), B⟫_ℝ = alphaInv B by
      rw [frobenius_real_inner_eq_sum_mul, alphaInv_def, trace_fin_two]; simp [Fin.sum_univ_two]]

theorem potentialStress_inner_symm (j : ℝ × ℝ → ℝ) (A B : M2) :
    ⟪potentialStress j A, infinitesimalStrain B⟫_ℝ =
      partialAlpha j (alphaInv A, betaInv A) * alphaInv (infinitesimalStrain B) +
      (partialBeta j (alphaInv A, betaInv A) / (2 * betaInv A)) *
        ⟪deviatoric A, deviatoric (infinitesimalStrain B)⟫_ℝ :=
  potentialStress_inner_right j A (infinitesimalStrain B)

theorem potentialStress_inner_symmGrad (j : ℝ × ℝ → ℝ) (M : M2) :
    ⟪potentialStress j (infinitesimalStrain M), M⟫_ℝ =
      partialAlpha j (alphaInv (infinitesimalStrain M), betaInv (infinitesimalStrain M)) *
        alphaInv (infinitesimalStrain M) +
      partialBeta j (alphaInv (infinitesimalStrain M), betaInv (infinitesimalStrain M)) *
        betaInv (infinitesimalStrain M) := by
  let A := infinitesimalStrain M
  have horth : ⟪potentialStress j A, infinitesimalRotation M⟫_ℝ = 0 := by
    rw [frobenius_real_inner_eq_sum_mul]; simp only [Fin.sum_univ_two]
    have hs01 : potentialStress j A 1 0 = potentialStress j A 0 1 := by
      simpa only [A] using (isSymm_potentialStress j (isSymm_infinitesimalStrain M)).apply 0 1
    simp only [infinitesimalRotation_apply, hs01]; ring
  have hsplit : ⟪potentialStress j A, M⟫_ℝ = ⟪potentialStress j A, A⟫_ℝ := by
    conv_lhs => rhs; rw [← infinitesimalStrain_add_infinitesimalRotation M]
    rw [inner_add_right, horth, add_zero]
  change ⟪potentialStress j A, M⟫_ℝ = partialAlpha j (alphaInv A, betaInv A) * alphaInv A +
    partialBeta j (alphaInv A, betaInv A) * betaInv A
  rw [hsplit, potentialStress_inner_right, real_inner_self_eq_norm_sq]
  by_cases hβ : betaInv A = 0
  · rw [hβ, betaInv_eq_zero_iff.mp hβ, norm_zero]; ring
  · rw [show ‖deviatoric A‖ ^ 2 = 2 * betaInv A ^ 2 by linarith [betaInv_sq A]]; field_simp [hβ]

/-- Pointwise energy dissipativity $\mathcal{C}(\mathbf{D}\mathbf{u}) : \nabla\mathbf{u} \ge 0$
for convex differentiable local potentials with $\nabla_\iota j(0, 0) = \mathbf{0}$. -/
theorem dissipative_potentialStress {j : ℝ × ℝ → ℝ} (hconv : ConvexOn ℝ invariantHalfPlane j)
    (hd : ∀ p ∈ invariantHalfPlane, DifferentiableAt ℝ j p)
    (h0 : partialAlpha j (0, 0) = 0 ∧ partialBeta j (0, 0) = 0) (M : M2) :
    0 ≤ ⟪potentialStress j (infinitesimalStrain M), M⟫_ℝ := by
  rw [potentialStress_inner_symmGrad]
  exact dissipative_invariants_of_convexOn hconv hd h0 _ (betaInv_nonneg _)

/-- Pointwise symmetric strain-rate matrix $\mathbf{D}\mathbf{u}(x) \in \mathbb{S}_2$ of
$\mathbf{u} \in H^1(\Omega; \mathbb{R}^2)$. -/
def strainMatAt {Ω : Opens R2} (u : H1V Ω) (x : R2) : M2 :=
  Matrix.of fun i k ↦ TauCeti.PDE.sobolevSymmStrainL u i k x

theorem strainMatAt_def {Ω : Opens R2} (u : H1V Ω) (x : R2) :
    strainMatAt u x = Matrix.of fun i k ↦ TauCeti.PDE.sobolevSymmStrainL u i k x := by rfl

@[simp, grind =]
theorem strainMatAt_apply {Ω : Opens R2} (u : H1V Ω) (x : R2) (i k : Fin 2) :
    strainMatAt u x i k = TauCeti.PDE.sobolevSymmStrainL u i k x := by rfl

theorem isSymm_strainMatAt {Ω : Opens R2} (u : H1V Ω) (x : R2) : (strainMatAt u x).IsSymm := by
  ext i k; rw [transpose_apply, strainMatAt_apply, strainMatAt_apply,
    TauCeti.PDE.sobolevSymmStrainL_symm u k i]

/-- Pointwise first strain-rate invariant
$\alpha(\mathbf{u})(x) := \mathrm{tr}\,\mathbf{D}\mathbf{u}(x)$. -/
def alphaField {Ω : Opens R2} (u : H1V Ω) (x : R2) : ℝ := alphaInv (strainMatAt u x)

theorem alphaField_def {Ω : Opens R2} (u : H1V Ω) (x : R2) :
    alphaField u x = alphaInv (strainMatAt u x) := by rfl

/-- Pointwise second strain-rate invariant
$\beta(\mathbf{u})(x) := |\mathrm{dev}\,\mathbf{D}\mathbf{u}(x)|$. -/
def betaField {Ω : Opens R2} (u : H1V Ω) (x : R2) : ℝ := betaInv (strainMatAt u x)

theorem betaField_def {Ω : Opens R2} (u : H1V Ω) (x : R2) :
    betaField u x = betaInv (strainMatAt u x) := by rfl

theorem betaField_nonneg {Ω : Opens R2} (u : H1V Ω) (x : R2) : 0 ≤ betaField u x :=
  betaInv_nonneg _

theorem strainMatAt_add_ae {Ω : Opens R2} (u v : H1V Ω) :
    ∀ᵐ x ∂μΩ Ω, strainMatAt (u + v) x = strainMatAt u x + strainMatAt v x := by
  have h : ∀ᵐ x ∂μΩ Ω, ∀ i k : Fin 2, TauCeti.PDE.sobolevSymmStrainL (u + v) i k x =
      TauCeti.PDE.sobolevSymmStrainL u i k x + TauCeti.PDE.sobolevSymmStrainL v i k x :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun k ↦ by
      have heq : TauCeti.PDE.sobolevSymmStrainL (u + v) i k =
          TauCeti.PDE.sobolevSymmStrainL u i k + TauCeti.PDE.sobolevSymmStrainL v i k := by
        rw [map_add]; rfl
      filter_upwards [Lp.coeFn_add (TauCeti.PDE.sobolevSymmStrainL u i k)
        (TauCeti.PDE.sobolevSymmStrainL v i k)] with x hx; rw [heq]; exact hx
  filter_upwards [h] with x hx; ext i k; exact hx i k

theorem strainMatAt_smul_ae {Ω : Opens R2} (c : ℝ) (u : H1V Ω) :
    ∀ᵐ x ∂μΩ Ω, strainMatAt (c • u) x = c • strainMatAt u x := by
  have h : ∀ᵐ x ∂μΩ Ω, ∀ i k : Fin 2, TauCeti.PDE.sobolevSymmStrainL (c • u) i k x =
      c * TauCeti.PDE.sobolevSymmStrainL u i k x :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun k ↦ by
      have heq : TauCeti.PDE.sobolevSymmStrainL (c • u) i k =
          c • TauCeti.PDE.sobolevSymmStrainL u i k := by rw [map_smul]; rfl
      filter_upwards [Lp.coeFn_smul c (TauCeti.PDE.sobolevSymmStrainL u i k)] with x hx
      rw [heq]; exact hx
  filter_upwards [h] with x hx; ext i k; exact hx i k

theorem alphaField_ae_eq_sobolevDivL {Ω : Opens R2} (u : H1V Ω) :
    alphaField u =ᵐ[μΩ Ω] TauCeti.PDE.sobolevDivL u := by
  let f0 := TauCeti.PDE.sobolevSymmStrainL u 0 0
  let f1 := TauCeti.PDE.sobolevSymmStrainL u 1 1
  have hdiv : TauCeti.PDE.sobolevDivL u = f0 + f1 := by
    rw [TauCeti.PDE.sobolevDivL_apply, Fin.sum_univ_two,
      ← TauCeti.PDE.sobolevSymmStrainL_diag, ← TauCeti.PDE.sobolevSymmStrainL_diag]
  filter_upwards [Lp.coeFn_add f0 f1] with x hx
  rw [alphaField_def, alphaInv_def, trace_fin_two, strainMatAt_apply, strainMatAt_apply, hdiv]
  exact hx.symm

private abbrev Mat2L2 := PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 (fun _ : Fin 2 ↦ ℝ))

private def matToL2 (A : M2) : Mat2L2 := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun k ↦ A i k

private lemma inner_matToL2 (A B : M2) : ⟪matToL2 A, matToL2 B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [matToL2]; ring

private lemma norm_matToL2 (A : M2) : ‖matToL2 A‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_matToL2])

private lemma cont_to_matL2 : Continuous (fun f : Fin 2 → Fin 2 → ℝ ↦ matToL2 (Matrix.of f)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k ↦ (continuous_apply k).comp (continuous_apply i)))

private lemma aestronglyMeasurable_strainMatAt {Ω : Opens R2} (u : H1V Ω) :
    AEStronglyMeasurable (strainMatAt u) (μΩ Ω) :=
  (continuous_matrix fun i k ↦ ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).comp
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))).comp_aestronglyMeasurable
    (aestronglyMeasurable_iff_aemeasurable.mpr (cont_to_matL2.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun k ↦
        (Lp.aestronglyMeasurable (TauCeti.PDE.sobolevSymmStrainL u i k)).aemeasurable)))

private lemma continuous_alphaInv : Continuous alphaInv := by
  rw [show alphaInv = fun A : M2 ↦ A 0 0 + A 1 1 by ext A; rw [alphaInv_def, trace_fin_two]]
  exact (continuous_id.matrix_elem 0 0).add (continuous_id.matrix_elem 1 1)

private lemma continuous_deviatoric2 : Continuous (deviatoric : M2 → M2) := by
  refine continuous_matrix fun i k ↦ ?_
  rw [show (fun A : M2 ↦ deviatoric A i k) = fun A ↦ A i k - (1 / 2 : ℝ) * (A 0 0 + A 1 1) *
      (1 : M2) i k by ext A; rw [deviatoric_apply, trace_fin_two]; norm_num]
  exact (continuous_id.matrix_elem i k).sub ((continuous_const.mul
    ((continuous_id.matrix_elem 0 0).add (continuous_id.matrix_elem 1 1))).mul continuous_const)

private lemma continuous_betaInv : Continuous betaInv := by
  rw [show betaInv = fun A : M2 ↦ Real.sqrt (1 / 2) * ‖deviatoric A‖ by
    ext A; rw [betaInv_def, matHalfFrobNorm_eq_inv_sqrt_two_mul]]
  exact continuous_const.mul (continuous_norm.comp continuous_deviatoric2)

private lemma alphaInv_sq_le (A : M2) : alphaInv A ^ 2 ≤ 2 * ‖A‖ ^ 2 := by
  rw [alphaInv_def, trace_fin_two, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two]; nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1),
    sq_nonneg (A 1 0)]

private lemma betaInv_sq_le (A : M2) : betaInv A ^ 2 ≤ (1 / 2 : ℝ) * ‖A‖ ^ 2 := by
  rw [betaInv_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, deviatoric_apply, trace_fin_two]; norm_num
  nlinarith [sq_nonneg (A 0 0 + A 1 1)]

private lemma norm_strainMatAt_sq_eq {Ω : Opens R2} (u : H1V Ω) (x : R2) : ‖strainMatAt u x‖ ^ 2 =
    (‖TauCeti.PDE.sobolevSymmStrainL u 0 0 x‖ ^ 2 +
      ‖TauCeti.PDE.sobolevSymmStrainL u 0 1 x‖ ^ 2) +
    (‖TauCeti.PDE.sobolevSymmStrainL u 1 0 x‖ ^ 2 +
      ‖TauCeti.PDE.sobolevSymmStrainL u 1 1 x‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, strainMatAt_apply, Real.norm_eq_abs, sq_abs]; ring

private lemma integrable_symmEntry_sq {Ω : Opens R2} (u : H1V Ω) (i k : Fin 2) :
    Integrable (fun x ↦ ‖TauCeti.PDE.sobolevSymmStrainL u i k x‖ ^ 2) (μΩ Ω) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (Lp.memLp (TauCeti.PDE.sobolevSymmStrainL u i k)).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top

theorem integrable_norm_strainMatAt_sq {Ω : Opens R2} (u : H1V Ω) :
    Integrable (fun x ↦ ‖strainMatAt u x‖ ^ 2) (μΩ Ω) := by
  rw [show (fun x ↦ ‖strainMatAt u x‖ ^ 2) = _ from funext (norm_strainMatAt_sq_eq u)]
  exact ((integrable_symmEntry_sq u 0 0).add (integrable_symmEntry_sq u 0 1)).add
    ((integrable_symmEntry_sq u 1 0).add (integrable_symmEntry_sq u 1 1))

theorem integral_norm_strainMatAt_sq {Ω : Opens R2} (u : H1V Ω) :
    ∫ x in (Ω : Set R2), ‖strainMatAt u x‖ ^ 2 = ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 := by
  let f00 := fun x ↦ ‖TauCeti.PDE.sobolevSymmStrainL u 0 0 x‖ ^ 2
  let f01 := fun x ↦ ‖TauCeti.PDE.sobolevSymmStrainL u 0 1 x‖ ^ 2
  let f10 := fun x ↦ ‖TauCeti.PDE.sobolevSymmStrainL u 1 0 x‖ ^ 2
  let f11 := fun x ↦ ‖TauCeti.PDE.sobolevSymmStrainL u 1 1 x‖ ^ 2
  change ∫ x, ‖strainMatAt u x‖ ^ 2 ∂(μΩ Ω) = _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ norm_strainMatAt_sq_eq u x)]
  have hA := integral_add ((integrable_symmEntry_sq u 0 0).add (integrable_symmEntry_sq u 0 1))
    ((integrable_symmEntry_sq u 1 0).add (integrable_symmEntry_sq u 1 1))
  have hB := integral_add (integrable_symmEntry_sq u 0 0) (integrable_symmEntry_sq u 0 1)
  have hC := integral_add (integrable_symmEntry_sq u 1 0) (integrable_symmEntry_sq u 1 1)
  change ∫ x, ((f00 x + f01 x) + (f10 x + f11 x)) ∂(μΩ Ω) =
    (∫ x, (f00 x + f01 x) ∂(μΩ Ω)) + (∫ x, (f10 x + f11 x) ∂(μΩ Ω)) at hA
  change ∫ x, (f00 x + f01 x) ∂(μΩ Ω) = (∫ x, f00 x ∂(μΩ Ω)) + (∫ x, f01 x ∂(μΩ Ω)) at hB
  change ∫ x, (f10 x + f11 x) ∂(μΩ Ω) = (∫ x, f10 x ∂(μΩ Ω)) + (∫ x, f11 x ∂(μΩ Ω)) at hC
  change ∫ x, ((f00 x + f01 x) + (f10 x + f11 x)) ∂(μΩ Ω) = _
  rw [hA, hB, hC]; simp only [f00, f01, f10, f11, Lp.integral_norm_sq_eq_norm_sq,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- Integral dissipation potential $\mathcal{J}(\mathbf{u}) :=
\int_\Omega j(\alpha(\mathbf{u}), \beta(\mathbf{u}))\,\mathrm{d}x$ (`eq:dissipation_potential`). -/
def dissipationPotential (Ω : Opens R2) (j : ℝ × ℝ → ℝ) (u : H1V Ω) : ℝ :=
  ∫ x in (Ω : Set R2), j (alphaField u x, betaField u x)

theorem dissipationPotential_def (Ω : Opens R2) (j : ℝ × ℝ → ℝ) (u : H1V Ω) :
    dissipationPotential Ω j u = ∫ x in (Ω : Set R2), j (alphaField u x, betaField u x) := by rfl

theorem integrable_dissipation_of_quadratic_growth {Ω : Opens R2} (hfin : volume (Ω : Set R2) < ⊤)
    {j : ℝ × ℝ → ℝ} (hj_cont : ContinuousOn j invariantHalfPlane) {C₀ C₁ : ℝ}
    (hgrowth : ∀ p ∈ invariantHalfPlane, |j p| ≤ C₀ + C₁ * (p.1 ^ 2 + p.2 ^ 2))
    (u : H1V Ω) : Integrable (fun x ↦ j (alphaField u x, betaField u x)) (μΩ Ω) := by
  have hμ : IsFiniteMeasure (μΩ Ω) := isFiniteMeasure_restrict.mpr hfin.ne
  have hjr : Continuous (j ∘ fun p : ℝ × ℝ ↦ (p.1, max 0 p.2)) := hj_cont.comp_continuous
    (continuous_fst.prodMk (continuous_const.max continuous_snd)) fun p ↦ le_max_left 0 p.2
  have hmeas : AEStronglyMeasurable (fun x ↦ j (alphaField u x, betaField u x)) (μΩ Ω) := by
    rw [show (fun x ↦ j (alphaField u x, betaField u x)) =
        fun x ↦ (j ∘ fun p : ℝ × ℝ ↦ (p.1, max 0 p.2)) (alphaField u x, betaField u x) by
      ext x; dsimp only [Function.comp_apply]; rw [max_eq_right (betaField_nonneg u x)]]
    exact hjr.comp_aestronglyMeasurable ((continuous_alphaInv.comp_aestronglyMeasurable
      (aestronglyMeasurable_strainMatAt u)).prodMk (continuous_betaInv.comp_aestronglyMeasurable
        (aestronglyMeasurable_strainMatAt u)))
  refine ((integrable_const (max 0 C₀)).add ((integrable_norm_strainMatAt_sq u).const_mul
    (3 * max 0 C₁))).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  have h1 := hgrowth (alphaField u x, betaField u x) (betaField_nonneg u x)
  have hsq : alphaField u x ^ 2 + betaField u x ^ 2 ≤ 3 * ‖strainMatAt u x‖ ^ 2 := by
    rw [alphaField_def, betaField_def]; linarith [alphaInv_sq_le (strainMatAt u x),
      betaInv_sq_le (strainMatAt u x), sq_nonneg ‖strainMatAt u x‖]
  nlinarith [le_max_left 0 C₀, le_max_right 0 C₀, le_max_left 0 C₁, le_max_right 0 C₁,
    sq_nonneg (alphaField u x), sq_nonneg (betaField u x)]

theorem convexOn_dissipationPotential {Ω : Opens R2} {j : ℝ × ℝ → ℝ} {S : Set (H1V Ω)}
    (hS : Convex ℝ S) (hconv : ConvexOn ℝ invariantHalfPlane j)
    (hmono : ∀ α : ℝ, MonotoneOn (fun β ↦ j (α, β)) (Ici 0))
    (hint : ∀ u ∈ S, Integrable (fun x ↦ j (alphaField u x, betaField u x)) (μΩ Ω)) :
    ConvexOn ℝ S (dissipationPotential Ω j) := by
  refine ⟨hS, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hae : ∀ᵐ x ∂μΩ Ω, j (alphaField (a • u + b • v) x, betaField (a • u + b • v) x) ≤
      a * j (alphaField u x, betaField u x) + b * j (alphaField v x, betaField v x) := by
    filter_upwards [strainMatAt_add_ae (a • u) (b • v), strainMatAt_smul_ae a u,
      strainMatAt_smul_ae b v] with x hadd has hbs
    have hx : strainMatAt (a • u + b • v) x = a • strainMatAt u x + b • strainMatAt v x := by
      rw [hadd, has, hbs]
    have hα : alphaField (a • u + b • v) x = a * alphaField u x + b * alphaField v x := by
      rw [alphaField_def, hx, alphaInv_add, alphaInv_smul, alphaInv_smul, alphaField_def,
        alphaField_def]
    have h1 := hmono (a * alphaField u x + b * alphaField v x)
      (betaField_nonneg (a • u + b • v) x) (add_nonneg (mul_nonneg ha (betaField_nonneg u x))
        (mul_nonneg hb (betaField_nonneg v x))) (by
          rw [betaField_def, hx, betaField_def, betaField_def]
          exact convexOn_betaInv.2 trivial trivial ha hb hab)
    have hum : (alphaField u x, betaField u x) ∈ invariantHalfPlane :=
      mem_invariantHalfPlane.mpr (betaField_nonneg u x)
    have hvm : (alphaField v x, betaField v x) ∈ invariantHalfPlane :=
      mem_invariantHalfPlane.mpr (betaField_nonneg v x)
    have h2 : j (a * alphaField u x + b * alphaField v x, a * betaField u x + b * betaField v x) ≤
        a * j (alphaField u x, betaField u x) + b * j (alphaField v x, betaField v x) := by
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hconv.2 hum hvm ha hb hab
    rw [hα]; exact h1.trans h2
  rw [dissipationPotential_def, dissipationPotential_def, dissipationPotential_def]
  let fu := fun x ↦ a * j (alphaField u x, betaField u x)
  let fv := fun x ↦ b * j (alphaField v x, betaField v x)
  have hadd := integral_add ((hint u hu).const_mul a) ((hint v hv).const_mul b)
  change ∫ x, (fu x + fv x) ∂(μΩ Ω) = (∫ x, fu x ∂(μΩ Ω)) + (∫ x, fv x ∂(μΩ Ω)) at hadd
  calc ∫ x, j (alphaField (a • u + b • v) x, betaField (a • u + b • v) x) ∂(μΩ Ω)
      ≤ ∫ x, (fu x + fv x) ∂(μΩ Ω) :=
        integral_mono_ae (hint _ (hS hu hv ha hb hab))
          (((hint u hu).const_mul a).add ((hint v hv).const_mul b)) hae
    _ = a * ∫ x, j (alphaField u x, betaField u x) ∂(μΩ Ω) +
          b * ∫ x, j (alphaField v x, betaField v x) ∂(μΩ Ω) := by
        rw [hadd, integral_const_mul, integral_const_mul]

/-- **Theorem 2.2 (`thm:properties_j`)**: if $j : \mathbb{R} \times \mathbb{R}_{\ge 0} \to
\mathbb{R}$ is convex, increasing in $\beta \ge 0$, differentiable, and satisfies $\nabla_\iota
j(0, 0) = \mathbf{0}$, then the constitutive law `potentialStress j` is frame-indifferent
(`IsRotationallyInvariant`), dissipative, and derived from the convex integral dissipation
potential $\mathcal{J}$ (`dissipationPotential Ω j`). -/
theorem thm_properties_j {Ω : Opens R2} {j : ℝ × ℝ → ℝ} {S : Set (H1V Ω)} (hS : Convex ℝ S)
    (hconv : ConvexOn ℝ invariantHalfPlane j)
    (hmono : ∀ α : ℝ, MonotoneOn (fun β ↦ j (α, β)) (Ici 0))
    (hd : ∀ p ∈ invariantHalfPlane, DifferentiableAt ℝ j p)
    (h0 : partialAlpha j (0, 0) = 0 ∧ partialBeta j (0, 0) = 0)
    (hint : ∀ u ∈ S, Integrable (fun x ↦ j (alphaField u x, betaField u x)) (μΩ Ω)) :
    IsRotationallyInvariant (potentialStress j) ∧
      (∀ M : M2, 0 ≤ ⟪potentialStress j (infinitesimalStrain M), M⟫_ℝ) ∧
      ConvexOn ℝ S (dissipationPotential Ω j) :=
  ⟨isRotationallyInvariant_potentialStress j, dissipative_potentialStress hconv hd h0,
    convexOn_dissipationPotential hS hconv hmono hint⟩

end Papers.arxiv_2610_07236
