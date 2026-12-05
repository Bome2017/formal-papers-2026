module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Wang, Gideon Simpson, Jaroslaw Knap,
   "Optimal Recovery for Solving Variational Problems", arXiv:2609.30049 (v1),
   https://arxiv.org/abs/2609.30049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Optimal Recovery for Linear PDEs and Gaussian Process Equivalence

This module formalizes the abstract duality framework for optimal recovery in normed spaces,
the representer theorem via Gram matrix inversion, the RKHS and Fredholm integral operator
specializations, the interior-boundary collocation block structure for linear PDEs, radial
kernel symmetry, and the equivalence with conditional Gaussian process regression.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_30049

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Matrix

noncomputable section

/-! ## Abstract Duality Framework for Optimal Recovery -/

section Duality

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Symmetry of a linear bijection `KOp : StrongDual ℝ U ≃ₗ[ℝ] U` with respect to the canonical
duality pairing: `φ₁ (KOp φ₂) = φ₂ (KOp φ₁)` for all `φ₁, φ₂ ∈ U*`. -/
def IsSymmetricDualityOp (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) : Prop :=
  ∀ φ₁ φ₂ : StrongDual ℝ U, φ₁ (KOp φ₂) = φ₂ (KOp φ₁)

/-- Definitional characterization of `IsSymmetricDualityOp`. -/
theorem isSymmetricDualityOp_def (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) :
    IsSymmetricDualityOp KOp ↔ ∀ φ₁ φ₂ : StrongDual ℝ U, φ₁ (KOp φ₂) = φ₂ (KOp φ₁) := by
  unfold IsSymmetricDualityOp; rfl

/-- Simp characterization of `IsSymmetricDualityOp`. -/
@[simp]
theorem isSymmetricDualityOp_iff {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} :
    IsSymmetricDualityOp KOp ↔ ∀ φ₁ φ₂ : StrongDual ℝ U, φ₁ (KOp φ₂) = φ₂ (KOp φ₁) := by
  unfold IsSymmetricDualityOp; rfl

/-- Strict positivity of a linear bijection `KOp : StrongDual ℝ U ≃ₗ[ℝ] U`:
`0 < φ (KOp φ)` for every nonzero `φ ∈ U*`. -/
def IsPosDefDualityOp (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) : Prop :=
  ∀ φ : StrongDual ℝ U, φ ≠ 0 → 0 < φ (KOp φ)

/-- Definitional characterization of `IsPosDefDualityOp`. -/
theorem isPosDefDualityOp_def (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) :
    IsPosDefDualityOp KOp ↔ ∀ φ : StrongDual ℝ U, φ ≠ 0 → 0 < φ (KOp φ) := by
  unfold IsPosDefDualityOp; rfl

/-- Simp characterization of `IsPosDefDualityOp`. -/
@[simp]
theorem isPosDefDualityOp_iff {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} :
    IsPosDefDualityOp KOp ↔ ∀ φ : StrongDual ℝ U, φ ≠ 0 → 0 < φ (KOp φ) := by
  unfold IsPosDefDualityOp; rfl

/-- The inner product on `U` induced by a duality bijection `KOp : StrongDual ℝ U ≃ₗ[ℝ] U`:
`⟪u₁, u₂⟫_U := [KOp⁻¹ u₁, u₂]`. -/
def dualityInner (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u₁ u₂ : U) : ℝ :=
  KOp.symm u₁ u₂

/-- Definitional unfolding of `dualityInner`. -/
theorem dualityInner_def (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) :
    dualityInner KOp = fun u₁ u₂ ↦ KOp.symm u₁ u₂ := by
  unfold dualityInner; rfl

/-- Evaluation of `dualityInner`. -/
@[simp]
theorem dualityInner_apply (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u₁ u₂ : U) :
    dualityInner KOp u₁ u₂ = KOp.symm u₁ u₂ := by
  unfold dualityInner; rfl

/-- The squared quadratic norm on `U` induced by `KOp`: `‖u‖_U² := [KOp⁻¹ u, u]`. -/
def dualityNormSq (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u : U) : ℝ :=
  KOp.symm u u

/-- Definitional unfolding of `dualityNormSq`. -/
theorem dualityNormSq_def (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) :
    dualityNormSq KOp = fun u ↦ KOp.symm u u := by
  unfold dualityNormSq; rfl

/-- Evaluation of `dualityNormSq`. -/
@[simp]
theorem dualityNormSq_apply (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u : U) :
    dualityNormSq KOp u = KOp.symm u u := by
  unfold dualityNormSq; rfl

theorem dualityNormSq_eq_dualityInner (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u : U) :
    dualityNormSq KOp u = dualityInner KOp u u := by
  simp only [dualityNormSq_apply, dualityInner_apply]

/-- Symmetry of the induced pairing `dualityInner` when `KOp` is symmetric. -/
theorem dualityInner_symm {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} (hSymm : IsSymmetricDualityOp KOp)
    (u₁ u₂ : U) :
    dualityInner KOp u₁ u₂ = dualityInner KOp u₂ u₁ := by
  simp only [dualityInner_apply]
  conv_lhs => rw [← KOp.apply_symm_apply u₂]
  conv_rhs => rw [← KOp.apply_symm_apply u₁]
  exact hSymm (KOp.symm u₁) (KOp.symm u₂)

theorem dualityInner_add_left (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u₁ u₂ v : U) :
    dualityInner KOp (u₁ + u₂) v = dualityInner KOp u₁ v + dualityInner KOp u₂ v := by
  simp [dualityInner_apply]

theorem dualityInner_smul_left (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (c : ℝ) (u v : U) :
    dualityInner KOp (c • u) v = c * dualityInner KOp u v := by
  simp [dualityInner_apply]

theorem dualityInner_zero_left (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (v : U) :
    dualityInner KOp 0 v = 0 := by
  simp [dualityInner_apply]

theorem dualityInner_sub_left (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u₁ u₂ v : U) :
    dualityInner KOp (u₁ - u₂) v = dualityInner KOp u₁ v - dualityInner KOp u₂ v := by
  simp [dualityInner_apply]

theorem dualityInner_neg_left (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u v : U) :
    dualityInner KOp (-u) v = -dualityInner KOp u v := by
  simp [dualityInner_apply]

theorem dualityInner_add_right (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u v₁ v₂ : U) :
    dualityInner KOp u (v₁ + v₂) = dualityInner KOp u v₁ + dualityInner KOp u v₂ := by
  simp [dualityInner_apply]

theorem dualityInner_smul_right (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (c : ℝ) (u v : U) :
    dualityInner KOp u (c • v) = c * dualityInner KOp u v := by
  simp [dualityInner_apply]

theorem dualityInner_zero_right (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u : U) :
    dualityInner KOp u 0 = 0 := by
  simp [dualityInner_apply]

theorem dualityInner_sub_right (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u v₁ v₂ : U) :
    dualityInner KOp u (v₁ - v₂) = dualityInner KOp u v₁ - dualityInner KOp u v₂ := by
  simp [dualityInner_apply]

theorem dualityInner_neg_right (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u v : U) :
    dualityInner KOp u (-v) = -dualityInner KOp u v := by
  simp [dualityInner_apply]

theorem dualityInner_sum_left {ι : Type*} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (s : Finset ι)
    (u : ι → U) (v : U) :
    dualityInner KOp (∑ i ∈ s, u i) v = ∑ i ∈ s, dualityInner KOp (u i) v := by
  simp [dualityInner_apply]

theorem dualityInner_sum_right {ι : Type*} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (u : U)
    (s : Finset ι) (v : ι → U) :
    dualityInner KOp u (∑ i ∈ s, v i) = ∑ i ∈ s, dualityInner KOp u (v i) := by
  simp [dualityInner_apply]

/-- Strict positivity of `dualityNormSq KOp u` for nonzero `u` when `KOp` is positive definite. -/
theorem dualityNormSq_pos {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} (hPos : IsPosDefDualityOp KOp)
    {u : U} (hu : u ≠ 0) :
    0 < dualityNormSq KOp u := by
  have hφ : KOp.symm u ≠ 0 := fun h ↦ hu (KOp.symm.injective (h.trans (map_zero KOp.symm).symm))
  have hval := hPos (KOp.symm u) hφ
  rwa [KOp.apply_symm_apply] at hval

/-- Nonnegativity of `dualityNormSq KOp u`. -/
theorem dualityNormSq_nonneg {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} (hPos : IsPosDefDualityOp KOp)
    (u : U) :
    0 ≤ dualityNormSq KOp u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · exact (dualityNormSq_pos hPos hu).le

/-- Definiteness of `dualityNormSq KOp`: `dualityNormSq KOp u = 0` iff `u = 0`. -/
theorem dualityNormSq_eq_zero_iff {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} (hPos : IsPosDefDualityOp KOp)
    (u : U) :
    dualityNormSq KOp u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hu
  exact (dualityNormSq_pos hPos hu).ne' h

/-- Quadratic expansion of `dualityNormSq KOp (u₁ + u₂)`. -/
theorem dualityNormSq_add {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} (hSymm : IsSymmetricDualityOp KOp)
    (u₁ u₂ : U) :
    dualityNormSq KOp (u₁ + u₂) =
      dualityNormSq KOp u₁ + 2 * dualityInner KOp u₁ u₂ + dualityNormSq KOp u₂ := by
  simp only [dualityNormSq_eq_dualityInner, dualityInner_add_left, dualityInner_add_right]
  rw [dualityInner_symm hSymm u₂ u₁]
  ring

/-- Quadratic expansion of `dualityNormSq KOp (u₁ - u₂)`. -/
theorem dualityNormSq_sub {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} (hSymm : IsSymmetricDualityOp KOp)
    (u₁ u₂ : U) :
    dualityNormSq KOp (u₁ - u₂) =
      dualityNormSq KOp u₁ - 2 * dualityInner KOp u₁ u₂ + dualityNormSq KOp u₂ := by
  simp only [dualityNormSq_eq_dualityInner, dualityInner_sub_left, dualityInner_sub_right]
  rw [dualityInner_symm hSymm u₂ u₁]
  ring

/-- Cauchy-Schwarz inequality for the induced duality pairing `dualityInner KOp`. -/
theorem dualityInner_sq_le {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} (hSymm : IsSymmetricDualityOp KOp)
    (hPos : IsPosDefDualityOp KOp) (u₁ u₂ : U) :
    (dualityInner KOp u₁ u₂) ^ 2 ≤ dualityNormSq KOp u₁ * dualityNormSq KOp u₂ := by
  rcases eq_or_ne u₂ 0 with rfl | hu₂
  · simp
  · have h₂ : 0 < dualityNormSq KOp u₂ := dualityNormSq_pos hPos hu₂
    set a := dualityNormSq KOp u₂
    set b := dualityInner KOp u₁ u₂
    have hnonneg : 0 ≤ dualityNormSq KOp (a • u₁ - b • u₂) := dualityNormSq_nonneg hPos _
    have hexp : dualityNormSq KOp (a • u₁ - b • u₂) =
        a * (dualityNormSq KOp u₁ * a - b ^ 2) := by
      simp only [dualityNormSq_eq_dualityInner, dualityInner_sub_left, dualityInner_sub_right,
        dualityInner_smul_left, dualityInner_smul_right]
      rw [dualityInner_symm hSymm u₂ u₁]
      have hb : dualityInner KOp u₁ u₂ = b := rfl
      have ha : dualityInner KOp u₂ u₂ = a := rfl
      rw [hb, ha]
      ring
    rw [hexp] at hnonneg
    have hdiff : 0 ≤ dualityNormSq KOp u₁ * a - b ^ 2 :=
      nonneg_of_mul_nonneg_right hnonneg h₂
    linarith

end Duality

/-! ## RKHS Riesz Representation and Fredholm Integral Specialization -/

section KernelAndFredholm

/-- The Riesz representation linear equivalence `(InnerProductSpace.toDual ℝ H).symm` on a real
Hilbert space `H`, realizing the abstract duality operator `KOp : StrongDual ℝ H ≃ₗ[ℝ] H`. -/
def rieszDualityOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : StrongDual ℝ H ≃ₗ[ℝ] H where
  toFun := (InnerProductSpace.toDual ℝ H).symm
  invFun := InnerProductSpace.toDual ℝ H
  left_inv := (InnerProductSpace.toDual ℝ H).right_inv
  right_inv := (InnerProductSpace.toDual ℝ H).left_inv
  map_add' := (InnerProductSpace.toDual ℝ H).symm.map_add'
  map_smul' c φ := by
    rw [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, star_trivial]

/-- Definitional characterization of `rieszDualityOp`. -/
theorem rieszDualityOp_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (φ : StrongDual ℝ H) :
    rieszDualityOp H φ = (InnerProductSpace.toDual ℝ H).symm φ := by
  unfold rieszDualityOp; rfl

/-- Evaluation of `rieszDualityOp`. -/
@[simp]
theorem rieszDualityOp_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (φ : StrongDual ℝ H) :
    rieszDualityOp H φ = (InnerProductSpace.toDual ℝ H).symm φ := by
  unfold rieszDualityOp; rfl

/-- Inverse evaluation of `rieszDualityOp`. -/
@[simp]
theorem rieszDualityOp_symm_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : H) :
    (rieszDualityOp H).symm u = InnerProductSpace.toDual ℝ H u := by
  unfold rieszDualityOp; rfl

/-- Riesz inner-product identity for `rieszDualityOp H`. -/
theorem inner_rieszDualityOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (φ : StrongDual ℝ H) (u : H) :
    ⟪rieszDualityOp H φ, u⟫_ℝ = φ u := by
  simp [rieszDualityOp_apply]

/-- `rieszDualityOp H` is symmetric on `StrongDual ℝ H`. -/
theorem isSymmetricDualityOp_rieszDualityOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsSymmetricDualityOp (rieszDualityOp H) := by
  intro φ₁ φ₂
  rw [← inner_rieszDualityOp φ₁ (rieszDualityOp H φ₂),
    ← inner_rieszDualityOp φ₂ (rieszDualityOp H φ₁), real_inner_comm]

/-- `rieszDualityOp H` is strictly positive on `StrongDual ℝ H`. -/
theorem isPosDefDualityOp_rieszDualityOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsPosDefDualityOp (rieszDualityOp H) := by
  intro φ hφ
  rw [← inner_rieszDualityOp φ (rieszDualityOp H φ), real_inner_self_eq_norm_sq]
  have hne : rieszDualityOp H φ ≠ 0 := fun h ↦
    hφ ((rieszDualityOp H).injective (h.trans (map_zero (rieszDualityOp H)).symm))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- The duality pairing induced by `rieszDualityOp H` coincides with the Hilbert inner product. -/
theorem dualityInner_rieszDualityOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u₁ u₂ : H) :
    dualityInner (rieszDualityOp H) u₁ u₂ = ⟪u₁, u₂⟫_ℝ := by
  simp [dualityInner_apply, rieszDualityOp_symm_apply]

/-- The quadratic norm squared induced by `rieszDualityOp H` coincides with `‖u‖ ^ 2`. -/
theorem dualityNormSq_rieszDualityOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : H) :
    dualityNormSq (rieszDualityOp H) u = ‖u‖ ^ 2 := by
  simp [dualityNormSq_apply, rieszDualityOp_symm_apply]

/-- In a reproducing kernel Hilbert space `H` over `X`, point evaluation `RKHS.eval H x` applied
to `rieszDualityOp H φ` equals `φ (RKHS.kerFun H x 1)`, realizing `(K φ)(x) = [φ, K(x, ·)]`. -/
theorem rkhs_eval_rieszDualityOp {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x : X) (φ : StrongDual ℝ H) :
    RKHS.eval H x (rieszDualityOp H φ) = φ (RKHS.kerFun H x 1) := by
  have h1 : ⟪(1 : ℝ), (rieszDualityOp H φ) x⟫_ℝ = (rieszDualityOp H φ) x := by simp
  rw [RKHS.eval_apply, ← h1,
    ← RKHS.kerFun_inner (x := x) (v := (1 : ℝ)) (f := rieszDualityOp H φ),
    real_inner_comm, inner_rieszDualityOp]

/-- The Fredholm integral operator `(K φ)(x) = ∫ x', K x x' * φ x' ∂μ`. -/
def fredholmIntegralOp {X : Type*} [MeasurableSpace X] (K : X → X → ℝ) (μ : Measure X)
    (φ : X → ℝ) (x : X) : ℝ :=
  ∫ x', K x x' * φ x' ∂μ

/-- Definitional unfolding of `fredholmIntegralOp`. -/
theorem fredholmIntegralOp_def {X : Type*} [MeasurableSpace X] (K : X → X → ℝ) (μ : Measure X) :
    fredholmIntegralOp K μ = fun φ x ↦ ∫ x', K x x' * φ x' ∂μ := by
  unfold fredholmIntegralOp; rfl

/-- Evaluation of `fredholmIntegralOp`. -/
@[simp]
theorem fredholmIntegralOp_apply {X : Type*} [MeasurableSpace X] (K : X → X → ℝ) (μ : Measure X)
    (φ : X → ℝ) (x : X) :
    fredholmIntegralOp K μ φ x = ∫ x', K x x' * φ x' ∂μ := by
  unfold fredholmIntegralOp; rfl

theorem fredholmIntegralOp_add {X : Type*} [MeasurableSpace X] (K : X → X → ℝ) (μ : Measure X)
    {φ₁ φ₂ : X → ℝ} (h₁ : ∀ x, Integrable (fun x' ↦ K x x' * φ₁ x') μ)
    (h₂ : ∀ x, Integrable (fun x' ↦ K x x' * φ₂ x') μ) (x : X) :
    fredholmIntegralOp K μ (φ₁ + φ₂) x =
      fredholmIntegralOp K μ φ₁ x + fredholmIntegralOp K μ φ₂ x := by
  simp only [fredholmIntegralOp_apply, Pi.add_apply, mul_add]
  exact integral_add (h₁ x) (h₂ x)

theorem fredholmIntegralOp_smul {X : Type*} [MeasurableSpace X] (K : X → X → ℝ) (μ : Measure X)
    (c : ℝ) (φ : X → ℝ) (x : X) :
    fredholmIntegralOp K μ (c • φ) x = c * fredholmIntegralOp K μ φ x := by
  simp only [fredholmIntegralOp_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (fun x' ↦ K x x' * (c * φ x')) = fun x' ↦ c * (K x x' * φ x') := by
    ext x'; ring
  rw [hmul, integral_const_mul]

theorem fredholmIntegralOp_zero {X : Type*} [MeasurableSpace X] (K : X → X → ℝ) (μ : Measure X)
    (x : X) :
    fredholmIntegralOp K μ 0 x = 0 := by
  simp [fredholmIntegralOp_apply]

end KernelAndFredholm

/-! ## Optimal Recovery Problem and Representer Theorem -/

section Representer

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- `IsOptimalRecoveryMin KOp φ z u` states that `u ∈ U` satisfies the linear observation
constraints `∀ i, φ i u = z i` and minimizes the induced quadratic norm `dualityNormSq KOp`
among all elements satisfying those constraints. -/
def IsOptimalRecoveryMin {ι : Type*} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φ : ι → StrongDual ℝ U) (z : ι → ℝ) (u : U) : Prop :=
  (∀ i, φ i u = z i) ∧ ∀ v : U, (∀ i, φ i v = z i) → dualityNormSq KOp u ≤ dualityNormSq KOp v

/-- Definitional characterization of `IsOptimalRecoveryMin`. -/
theorem isOptimalRecoveryMin_def {ι : Type*} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φ : ι → StrongDual ℝ U) (z : ι → ℝ) (u : U) :
    IsOptimalRecoveryMin KOp φ z u ↔
      (∀ i, φ i u = z i) ∧
        ∀ v : U, (∀ i, φ i v = z i) → dualityNormSq KOp u ≤ dualityNormSq KOp v := by
  unfold IsOptimalRecoveryMin; rfl

/-- Simp characterization of `IsOptimalRecoveryMin`. -/
@[simp]
theorem isOptimalRecoveryMin_iff {ι : Type*} {KOp : StrongDual ℝ U ≃ₗ[ℝ] U}
    {φ : ι → StrongDual ℝ U} {z : ι → ℝ} {u : U} :
    IsOptimalRecoveryMin KOp φ z u ↔
      (∀ i, φ i u = z i) ∧
        ∀ v : U, (∀ i, φ i v = z i) → dualityNormSq KOp u ≤ dualityNormSq KOp v := by
  unfold IsOptimalRecoveryMin; rfl

/-- The Gram matrix `K(φ, φ)` with entries `K(φᵢ, φⱼ) := [φᵢ, KOp φⱼ]`. -/
def obsGramMatrix {ι : Type*} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φ : ι → StrongDual ℝ U) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ φ i (KOp (φ j))

/-- Definitional unfolding of `obsGramMatrix`. -/
theorem obsGramMatrix_def {ι : Type*} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φ : ι → StrongDual ℝ U) :
    obsGramMatrix KOp φ = Matrix.of fun i j ↦ φ i (KOp (φ j)) := by
  unfold obsGramMatrix; rfl

/-- Entrywise evaluation of `obsGramMatrix`. -/
@[simp]
theorem obsGramMatrix_apply {ι : Type*} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φ : ι → StrongDual ℝ U) (i j : ι) :
    obsGramMatrix KOp φ i j = φ i (KOp (φ j)) := by
  unfold obsGramMatrix; rfl

/-- The cross-evaluation vector `K(u_eval, φ)` with entries `u_eval (KOp (φ i))`
(for point evaluation `u_eval = δ_x`, `K(x, φᵢ) = [δ_x, KOp φᵢ]`). -/
def obsEvalVec {ι : Type*} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φ : ι → StrongDual ℝ U) (u_eval : StrongDual ℝ U) : ι → ℝ :=
  fun i ↦ u_eval (KOp (φ i))

/-- Definitional unfolding of `obsEvalVec`. -/
theorem obsEvalVec_def {ι : Type*} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φ : ι → StrongDual ℝ U) (u_eval : StrongDual ℝ U) :
    obsEvalVec KOp φ u_eval = fun i ↦ u_eval (KOp (φ i)) := by
  unfold obsEvalVec; rfl

/-- Entrywise evaluation of `obsEvalVec`. -/
@[simp]
theorem obsEvalVec_apply {ι : Type*} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φ : ι → StrongDual ℝ U) (u_eval : StrongDual ℝ U) (i : ι) :
    obsEvalVec KOp φ u_eval i = u_eval (KOp (φ i)) := by
  unfold obsEvalVec; rfl

/-- When `KOp` is symmetric and positive definite and `φ` is linearly independent, the Gram
matrix `obsGramMatrix KOp φ` is positive definite. -/
theorem obsGramMatrix_posDef {ι : Type*} [Finite ι] {KOp : StrongDual ℝ U ≃ₗ[ℝ] U}
    (hSymm : IsSymmetricDualityOp KOp) (hPos : IsPosDefDualityOp KOp)
    {φ : ι → StrongDual ℝ U} (hli : LinearIndependent ℝ φ) :
    (obsGramMatrix KOp φ).PosDef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, obsGramMatrix_apply]
    exact hSymm (φ j) (φ i)
  · set ψ : StrongDual ℝ U := ∑ i, c i • φ i
    have hψ : ψ ≠ 0 := by
      intro h0
      exact hc (funext fun i ↦ Fintype.linearIndependent_iff.mp hli c h0 i)
    have hquad : star c ⬝ᵥ (obsGramMatrix KOp φ *ᵥ c) = ψ (KOp ψ) := by
      simp only [ψ, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, dotProduct,
        Matrix.mulVec, obsGramMatrix_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hSymm (φ i) (φ j)]
      ring
    rw [hquad]
    exact hPos ψ hψ

/-- The closed-form optimal recovery representer `u_M = ∑ j, (K(φ, φ)⁻¹ z)_j • KOp (φ j)`. -/
def optimalRecoveryRepresenter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φ : ι → StrongDual ℝ U) (z : ι → ℝ) : U :=
  ∑ j, ((obsGramMatrix KOp φ)⁻¹ *ᵥ z) j • KOp (φ j)

/-- Definitional unfolding of `optimalRecoveryRepresenter`. -/
theorem optimalRecoveryRepresenter_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φ : ι → StrongDual ℝ U) (z : ι → ℝ) :
    optimalRecoveryRepresenter KOp φ z = ∑ j, ((obsGramMatrix KOp φ)⁻¹ *ᵥ z) j • KOp (φ j) := by
  unfold optimalRecoveryRepresenter; rfl

/-- The representer satisfies all observation constraints `φ i u_M = z i` whenever the Gram
matrix `obsGramMatrix KOp φ` is positive definite. -/
theorem optimalRecoveryRepresenter_constraint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} {φ : ι → StrongDual ℝ U}
    (hG : (obsGramMatrix KOp φ).PosDef) (z : ι → ℝ) (i : ι) :
    φ i (optimalRecoveryRepresenter KOp φ z) = z i := by
  have hdet : IsUnit (obsGramMatrix KOp φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hvec : obsGramMatrix KOp φ *ᵥ ((obsGramMatrix KOp φ)⁻¹ *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have heval : φ i (optimalRecoveryRepresenter KOp φ z) =
      (obsGramMatrix KOp φ *ᵥ ((obsGramMatrix KOp φ)⁻¹ *ᵥ z)) i := by
    simp [optimalRecoveryRepresenter, map_sum, map_smul, Matrix.mulVec, dotProduct,
      obsGramMatrix_apply, mul_comm]
  rw [heval, hvec]

/-- Orthogonal projection property: for any `v` matching the observation constraints, the
representer `u_M` is `dualityInner`-orthogonal to the residual `v - u_M`. -/
theorem dualityInner_representer_sub_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} {φ : ι → StrongDual ℝ U}
    (hG : (obsGramMatrix KOp φ).PosDef) (z : ι → ℝ) {v : U} (hv : ∀ i, φ i v = z i) :
    dualityInner KOp (optimalRecoveryRepresenter KOp φ z)
      (v - optimalRecoveryRepresenter KOp φ z) = 0 := by
  rw [optimalRecoveryRepresenter_def, dualityInner_sum_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [dualityInner_smul_left, dualityInner_apply, LinearEquiv.symm_apply_apply, map_sub,
    ← optimalRecoveryRepresenter_def]
  have hj := optimalRecoveryRepresenter_constraint hG z j
  rw [hv j, hj, sub_self, mul_zero]

/-- **Representer Theorem (Optimality)**: when `KOp` is symmetric and positive definite and
`obsGramMatrix KOp φ` is positive definite, `optimalRecoveryRepresenter KOp φ z` solves the
optimal recovery minimization problem. -/
theorem optimalRecoveryRepresenter_isOptimalRecoveryMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} (hSymm : IsSymmetricDualityOp KOp)
    (hPos : IsPosDefDualityOp KOp) {φ : ι → StrongDual ℝ U}
    (hG : (obsGramMatrix KOp φ).PosDef) (z : ι → ℝ) :
    IsOptimalRecoveryMin KOp φ z (optimalRecoveryRepresenter KOp φ z) := by
  refine ⟨optimalRecoveryRepresenter_constraint hG z, fun v hv ↦ ?_⟩
  set uStar := optimalRecoveryRepresenter KOp φ z
  have hsplit : v = uStar + (v - uStar) := (add_sub_cancel uStar v).symm
  have horth : dualityInner KOp uStar (v - uStar) = 0 :=
    dualityInner_representer_sub_eq_zero hG z hv
  have hpyth : dualityNormSq KOp v =
      dualityNormSq KOp uStar + dualityNormSq KOp (v - uStar) := by
    conv_lhs => rw [hsplit]
    rw [dualityNormSq_add hSymm, horth]
    ring
  linarith [dualityNormSq_nonneg hPos (v - uStar)]

/-- **Representer Theorem (Uniqueness)**: `optimalRecoveryRepresenter KOp φ z` is the unique
minimizer of `dualityNormSq KOp` subject to `∀ i, φ i u = z i`. -/
theorem optimalRecoveryRepresenter_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} (hSymm : IsSymmetricDualityOp KOp)
    (hPos : IsPosDefDualityOp KOp) {φ : ι → StrongDual ℝ U}
    (hG : (obsGramMatrix KOp φ).PosDef) (z : ι → ℝ) {v : U}
    (hv : IsOptimalRecoveryMin KOp φ z v) :
    v = optimalRecoveryRepresenter KOp φ z := by
  set uStar := optimalRecoveryRepresenter KOp φ z
  have horth : dualityInner KOp uStar (v - uStar) = 0 :=
    dualityInner_representer_sub_eq_zero hG z hv.1
  have hpyth : dualityNormSq KOp v =
      dualityNormSq KOp uStar + dualityNormSq KOp (v - uStar) := by
    conv_lhs => rw [← add_sub_cancel uStar v]
    rw [dualityNormSq_add hSymm, horth]
    ring
  have hle : dualityNormSq KOp (v - uStar) ≤ 0 := by
    linarith [hv.2 uStar (optimalRecoveryRepresenter_constraint hG z)]
  have hzero : dualityNormSq KOp (v - uStar) = 0 :=
    le_antisymm hle (dualityNormSq_nonneg hPos (v - uStar))
  exact sub_eq_zero.mp ((dualityNormSq_eq_zero_iff hPos (v - uStar)).mp hzero)

/-- Linearly independent observation functionals yield a unique optimal recovery minimizer. -/
theorem optimalRecoveryRepresenter_unique_of_linearIndependent {ι : Type*} [Fintype ι]
    [DecidableEq ι] {KOp : StrongDual ℝ U ≃ₗ[ℝ] U} (hSymm : IsSymmetricDualityOp KOp)
    (hPos : IsPosDefDualityOp KOp) {φ : ι → StrongDual ℝ U}
    (hli : LinearIndependent ℝ φ) (z : ι → ℝ) :
    IsOptimalRecoveryMin KOp φ z (optimalRecoveryRepresenter KOp φ z) ∧
      ∀ v : U, IsOptimalRecoveryMin KOp φ z v → v = optimalRecoveryRepresenter KOp φ z := by
  have hG := obsGramMatrix_posDef hSymm hPos hli
  exact ⟨optimalRecoveryRepresenter_isOptimalRecoveryMin hSymm hPos hG z,
    fun _ hv ↦ optimalRecoveryRepresenter_unique hSymm hPos hG z hv⟩

/-- **Evaluation Formula (`eq:representer-Banach-space`)**: applying any evaluation functional
`u_eval` (such as point evaluation `δ_x`) to `optimalRecoveryRepresenter KOp φ z` yields
`K(x, φ) K(φ, φ)⁻¹ z`. -/
theorem eval_optimalRecoveryRepresenter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φ : ι → StrongDual ℝ U) (z : ι → ℝ)
    (u_eval : StrongDual ℝ U) :
    u_eval (optimalRecoveryRepresenter KOp φ z) =
      obsEvalVec KOp φ u_eval ⬝ᵥ ((obsGramMatrix KOp φ)⁻¹ *ᵥ z) := by
  simp [optimalRecoveryRepresenter, obsEvalVec_apply, map_sum, map_smul, dotProduct, mul_comm]

/-- RKHS specialization of the evaluation formula: at any point `x : X`,
`u_M(x) = K(x, φ) K(φ, φ)⁻¹ z`. -/
theorem rkhs_eval_optimalRecoveryRepresenter {X H ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (φ : ι → StrongDual ℝ H) (z : ι → ℝ) (x : X) :
    (optimalRecoveryRepresenter (rieszDualityOp H) φ z) x =
      obsEvalVec (rieszDualityOp H) φ (RKHS.eval H x) ⬝ᵥ
        ((obsGramMatrix (rieszDualityOp H) φ)⁻¹ *ᵥ z) := by
  rw [← RKHS.eval_apply]
  exact eval_optimalRecoveryRepresenter (rieszDualityOp H) φ z (RKHS.eval H x)

end Representer

/-! ## Application to Linear PDEs and Radial Kernels -/

section LinearPDE

variable {X U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Collocation observation functionals indexed by `Fin MΩ ⊕ Fin Mb`:
`δ_{x_i} ∘ L` at interior points `xΩ i` (`Sum.inl i`) and `δ_{x_j} ∘ B` at boundary points
`xb j` (`Sum.inr j`). -/
def pdeObsFunctional {MΩ Mb : ℕ} (L B : U →L[ℝ] W) (evalPt : X → StrongDual ℝ W)
    (xΩ : Fin MΩ → X) (xb : Fin Mb → X) : Fin MΩ ⊕ Fin Mb → StrongDual ℝ U :=
  Sum.elim (fun i ↦ (evalPt (xΩ i)).comp L) (fun j ↦ (evalPt (xb j)).comp B)

/-- Definitional unfolding of `pdeObsFunctional`. -/
theorem pdeObsFunctional_def {MΩ Mb : ℕ} (L B : U →L[ℝ] W) (evalPt : X → StrongDual ℝ W)
    (xΩ : Fin MΩ → X) (xb : Fin Mb → X) :
    pdeObsFunctional L B evalPt xΩ xb =
      Sum.elim (fun i ↦ (evalPt (xΩ i)).comp L) (fun j ↦ (evalPt (xb j)).comp B) := by
  unfold pdeObsFunctional; rfl

@[simp]
theorem pdeObsFunctional_inl {MΩ Mb : ℕ} (L B : U →L[ℝ] W) (evalPt : X → StrongDual ℝ W)
    (xΩ : Fin MΩ → X) (xb : Fin Mb → X) (i : Fin MΩ) :
    pdeObsFunctional L B evalPt xΩ xb (Sum.inl i) = (evalPt (xΩ i)).comp L := by
  unfold pdeObsFunctional; rfl

@[simp]
theorem pdeObsFunctional_inr {MΩ Mb : ℕ} (L B : U →L[ℝ] W) (evalPt : X → StrongDual ℝ W)
    (xΩ : Fin MΩ → X) (xb : Fin Mb → X) (j : Fin Mb) :
    pdeObsFunctional L B evalPt xΩ xb (Sum.inr j) = (evalPt (xb j)).comp B := by
  unfold pdeObsFunctional; rfl

/-- Stacked interior/boundary PDE right-hand side vector `(f(x_Ω), b(x_{∂Ω}))ᵀ`. -/
def pdeCollocationData {MΩ Mb : ℕ} (f b : X → ℝ) (xΩ : Fin MΩ → X) (xb : Fin Mb → X) :
    Fin MΩ ⊕ Fin Mb → ℝ :=
  Sum.elim (fun i ↦ f (xΩ i)) (fun j ↦ b (xb j))

/-- Definitional unfolding of `pdeCollocationData`. -/
theorem pdeCollocationData_def {MΩ Mb : ℕ} (f b : X → ℝ) (xΩ : Fin MΩ → X) (xb : Fin Mb → X) :
    pdeCollocationData f b xΩ xb = Sum.elim (fun i ↦ f (xΩ i)) (fun j ↦ b (xb j)) := by
  unfold pdeCollocationData; rfl

@[simp]
theorem pdeCollocationData_inl {MΩ Mb : ℕ} (f b : X → ℝ) (xΩ : Fin MΩ → X) (xb : Fin Mb → X)
    (i : Fin MΩ) :
    pdeCollocationData f b xΩ xb (Sum.inl i) = f (xΩ i) := by
  unfold pdeCollocationData; rfl

@[simp]
theorem pdeCollocationData_inr {MΩ Mb : ℕ} (f b : X → ℝ) (xΩ : Fin MΩ → X) (xb : Fin Mb → X)
    (j : Fin Mb) :
    pdeCollocationData f b xΩ xb (Sum.inr j) = b (xb j) := by
  unfold pdeCollocationData; rfl

/-- Equivalence between the combined collocation constraints on `Fin MΩ ⊕ Fin Mb` and
separate interior (`L u (xΩ i) = f (xΩ i)`) and boundary (`B u (xb j) = b (xb j)`) equations. -/
theorem pdeCollocation_constraint_iff {MΩ Mb : ℕ} (L B : U →L[ℝ] W) (evalPt : X → StrongDual ℝ W)
    (f b : X → ℝ) (xΩ : Fin MΩ → X) (xb : Fin Mb → X) (u : U) :
    (∀ k, pdeObsFunctional L B evalPt xΩ xb k u = pdeCollocationData f b xΩ xb k) ↔
      (∀ i : Fin MΩ, evalPt (xΩ i) (L u) = f (xΩ i)) ∧
        (∀ j : Fin Mb, evalPt (xb j) (B u) = b (xb j)) := by
  refine ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩, ?_⟩
  rintro ⟨hΩ, hb⟩ (i | j)
  · exact hΩ i
  · exact hb j

/-- Explicit `2 × 2` block entries of the PDE collocation Gram matrix `K(φ, φ)` corresponding to
`L L' K(x_i, x_j)`, `L B' K(x_i, x_j)`, `B L' K(x_i, x_j)`, and `B B' K(x_i, x_j)`. -/
theorem pdeGramMatrix_blocks {MΩ Mb : ℕ} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (L B : U →L[ℝ] W)
    (evalPt : X → StrongDual ℝ W) (xΩ : Fin MΩ → X) (xb : Fin Mb → X) :
    let φ := pdeObsFunctional L B evalPt xΩ xb
    (∀ i₁ i₂, obsGramMatrix KOp φ (Sum.inl i₁) (Sum.inl i₂) =
        evalPt (xΩ i₁) (L (KOp ((evalPt (xΩ i₂)).comp L)))) ∧
      (∀ i₁ j₂, obsGramMatrix KOp φ (Sum.inl i₁) (Sum.inr j₂) =
        evalPt (xΩ i₁) (L (KOp ((evalPt (xb j₂)).comp B)))) ∧
      (∀ j₁ i₂, obsGramMatrix KOp φ (Sum.inr j₁) (Sum.inl i₂) =
        evalPt (xb j₁) (B (KOp ((evalPt (xΩ i₂)).comp L)))) ∧
      (∀ j₁ j₂, obsGramMatrix KOp φ (Sum.inr j₁) (Sum.inr j₂) =
        evalPt (xb j₁) (B (KOp ((evalPt (xb j₂)).comp B)))) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Explicit interior and boundary entries of `K(x, φᵢ)`. -/
theorem pdeEvalVec_blocks {MΩ Mb : ℕ} (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (L B : U →L[ℝ] W)
    (evalPt : X → StrongDual ℝ W) (xΩ : Fin MΩ → X) (xb : Fin Mb → X)
    (u_eval : StrongDual ℝ U) :
    let φ := pdeObsFunctional L B evalPt xΩ xb
    (∀ i, obsEvalVec KOp φ u_eval (Sum.inl i) = u_eval (KOp ((evalPt (xΩ i)).comp L))) ∧
      (∀ j, obsEvalVec KOp φ u_eval (Sum.inr j) = u_eval (KOp ((evalPt (xb j)).comp B))) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Radial kernel `K(x, y) = ψ(x - y)` induced by a function `ψ : E → ℝ`. -/
def radialKernel {E : Type*} [Sub E] (ψ : E → ℝ) (x y : E) : ℝ :=
  ψ (x - y)

/-- Definitional unfolding of `radialKernel`. -/
theorem radialKernel_def {E : Type*} [Sub E] (ψ : E → ℝ) :
    radialKernel ψ = fun x y ↦ ψ (x - y) := by
  unfold radialKernel; rfl

/-- Evaluation of `radialKernel`. -/
@[simp]
theorem radialKernel_apply {E : Type*} [Sub E] (ψ : E → ℝ) (x y : E) :
    radialKernel ψ x y = ψ (x - y) := by
  unfold radialKernel; rfl

/-- A radial kernel `K(x, y) = ψ(x - y)` is symmetric whenever `ψ` is even (`ψ (-r) = ψ r`). -/
theorem radialKernel_symm {E : Type*} [AddCommGroup E] {ψ : E → ℝ} (hψ : ∀ r, ψ (-r) = ψ r)
    (x y : E) :
    radialKernel ψ x y = radialKernel ψ y x := by
  simp only [radialKernel_apply]
  rw [← neg_sub y x, hψ]

end LinearPDE

/-! ## Gaussian Process Regression Equivalence -/

section GPEquivalence

/-- Joint block covariance matrix `[[K(x, x), K(x, φ)], [K(φ, x), K(φ, φ)]]` on `Unit ⊕ κ`
for a test evaluation variance `kxx : ℝ`, cross-covariance vector `kxφ : κ → ℝ`, and
observation Gram matrix `Kφφ : Matrix κ κ ℝ`. -/
def gpJointCov {κ : Type*} (kxx : ℝ) (kxφ : κ → ℝ) (Kφφ : Matrix κ κ ℝ) :
    Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ :=
  Matrix.fromBlocks (fun _ _ ↦ kxx) (fun _ j ↦ kxφ j) (fun i _ ↦ kxφ i) Kφφ

/-- Definitional unfolding of `gpJointCov`. -/
theorem gpJointCov_def {κ : Type*} (kxx : ℝ) (kxφ : κ → ℝ) (Kφφ : Matrix κ κ ℝ) :
    gpJointCov kxx kxφ Kφφ =
      Matrix.fromBlocks (fun _ _ ↦ kxx) (fun _ j ↦ kxφ j) (fun i _ ↦ kxφ i) Kφφ := by
  unfold gpJointCov; rfl

@[simp]
theorem gpJointCov_inl_inl {κ : Type*} (kxx : ℝ) (kxφ : κ → ℝ) (Kφφ : Matrix κ κ ℝ) :
    (gpJointCov kxx kxφ Kφφ).submatrix Sum.inl Sum.inl = fun _ _ ↦ kxx := by
  unfold gpJointCov; rfl

@[simp]
theorem gpJointCov_inl_inr {κ : Type*} (kxx : ℝ) (kxφ : κ → ℝ) (Kφφ : Matrix κ κ ℝ) :
    (gpJointCov kxx kxφ Kφφ).submatrix Sum.inl Sum.inr = fun _ j ↦ kxφ j := by
  unfold gpJointCov; rfl

@[simp]
theorem gpJointCov_inr_inl {κ : Type*} (kxx : ℝ) (kxφ : κ → ℝ) (Kφφ : Matrix κ κ ℝ) :
    (gpJointCov kxx kxφ Kφφ).submatrix Sum.inr Sum.inl = fun i _ ↦ kxφ i := by
  unfold gpJointCov; rfl

@[simp]
theorem gpJointCov_inr_inr {κ : Type*} (kxx : ℝ) (kxφ : κ → ℝ) (Kφφ : Matrix κ κ ℝ) :
    (gpJointCov kxx kxφ Kφφ).submatrix Sum.inr Sum.inr = Kφφ := by
  unfold gpJointCov; rfl

/-- Posterior covariance `Σ_M(x) = gaussianCondCov (gpJointCov kxx kxφ Kφφ)`. -/
def gpPosteriorCov {κ : Type*} [Fintype κ] [DecidableEq κ]
    (kxx : ℝ) (kxφ : κ → ℝ) (Kφφ : Matrix κ κ ℝ) : Matrix Unit Unit ℝ :=
  (gpJointCov kxx kxφ Kφφ).gaussianCondCov

/-- Definitional unfolding of `gpPosteriorCov`. -/
theorem gpPosteriorCov_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (kxx : ℝ) (kxφ : κ → ℝ) (Kφφ : Matrix κ κ ℝ) :
    gpPosteriorCov kxx kxφ Kφφ = (gpJointCov kxx kxφ Kφφ).gaussianCondCov := by
  unfold gpPosteriorCov; rfl

/-- Explicit Schur-complement formula for the GP posterior variance when `Kφφ` is positive
definite: `Σ_M(x) = K(x, x) - K(x, φ) K(φ, φ)⁻¹ K(x, φ)ᵀ`. -/
theorem gpPosteriorCov_apply_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {kxx : ℝ} {kxφ : κ → ℝ} {Kφφ : Matrix κ κ ℝ} (hKφφ : Kφφ.PosDef) :
    gpPosteriorCov kxx kxφ Kφφ () () = kxx - kxφ ⬝ᵥ (Kφφ⁻¹ *ᵥ kxφ) := by
  have hsub : ((gpJointCov kxx kxφ Kφφ).submatrix Sum.inr Sum.inr).PosDef := hKφφ
  rw [gpPosteriorCov_def, Matrix.gaussianCondCov_of_posDef hsub]
  simp only [gpJointCov_inl_inl, gpJointCov_inl_inr, gpJointCov_inr_inl, gpJointCov_inr_inr]
  change kxx - ∑ x, (∑ y, kxφ y * Kφφ⁻¹ y x) * kxφ x = kxx - ∑ x, kxφ x * ∑ y, Kφφ⁻¹ x y * kxφ y
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg (kxx - ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

/-- Nonnegativity of the GP posterior variance `0 ≤ Σ_M(x)` when the joint covariance is
positive semidefinite. -/
theorem gpPosteriorCov_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {kxx : ℝ} {kxφ : κ → ℝ} {Kφφ : Matrix κ κ ℝ}
    (hS : (gpJointCov kxx kxφ Kφφ).PosSemidef) :
    0 ≤ gpPosteriorCov kxx kxφ Kφφ () () :=
  hS.gaussianCondCov.diag_nonneg

/-- Conditioning reduces variance: when `Kφφ` is positive definite, `Σ_M(x) ≤ K(x, x)`. -/
theorem gpPosteriorCov_le_prior {κ : Type*} [Fintype κ] [DecidableEq κ]
    {kxx : ℝ} {kxφ : κ → ℝ} {Kφφ : Matrix κ κ ℝ} (hKφφ : Kφφ.PosDef) :
    gpPosteriorCov kxx kxφ Kφφ () () ≤ kxx := by
  rw [gpPosteriorCov_apply_of_posDef hKφφ]
  have hquad : 0 ≤ kxφ ⬝ᵥ (Kφφ⁻¹ *ᵥ kxφ) := by
    simpa [star_trivial] using hKφφ.inv.posSemidef.dotProduct_mulVec_nonneg kxφ
  linarith

/-- Explicit formula for the centered GP conditional mean `μ_M(x) = K(x, φ) K(φ, φ)⁻¹ y` when
`Kφφ` is positive definite. -/
theorem gpCondMean_apply_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {kxx : ℝ} {kxφ : κ → ℝ} {Kφφ : Matrix κ κ ℝ} (hKφφ : Kφφ.PosDef)
    (y : EuclideanSpace ℝ κ) :
    ((0 : EuclideanSpace ℝ (Unit ⊕ κ)).gaussianCondMean (gpJointCov kxx kxφ Kφφ) y) () =
      kxφ ⬝ᵥ (Kφφ⁻¹ *ᵥ y) := by
  have hsub : ((gpJointCov kxx kxφ Kφφ).submatrix Sum.inr Sum.inr).PosDef := hKφφ
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hsub]
  simp only [gpJointCov_inl_inr, gpJointCov_inr_inr, Matrix.mulVec, dotProduct, Finset.mul_sum]
  change 0 + ∑ j, (∑ k, kxφ k * Kφφ⁻¹ k j) * (y j - 0) = _
  simp only [zero_add, sub_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Equivalence of GP Conditional Mean and Optimal Recovery Representer**: for centered prior
covariance `S = gpJointCov (u_eval (KOp u_eval)) (obsEvalVec KOp φ u_eval) (obsGramMatrix KOp φ)`
with positive-definite Gram matrix `K(φ, φ)`, the GP posterior mean `μ_M(x)` given observations `y`
coincides identically with the optimal recovery representer
`u_eval (optimalRecoveryRepresenter KOp φ y)`. -/
theorem gpCondMean_eq_optimalRecoveryRepresenter {U κ : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [Fintype κ] [DecidableEq κ] (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φ : κ → StrongDual ℝ U) (hG : (obsGramMatrix KOp φ).PosDef)
    (u_eval : StrongDual ℝ U) (y : EuclideanSpace ℝ κ) :
    let S := gpJointCov (u_eval (KOp u_eval)) (obsEvalVec KOp φ u_eval) (obsGramMatrix KOp φ)
    ((0 : EuclideanSpace ℝ (Unit ⊕ κ)).gaussianCondMean S y) () =
      u_eval (optimalRecoveryRepresenter KOp φ y) := by
  intro S
  rw [gpCondMean_apply_of_posDef hG y, eval_optimalRecoveryRepresenter]

/-- **Full Gaussian Process Conditioning and Optimal Recovery Equivalence**: for a centered
jointly Gaussian vector `X = (g(x), φ(g))` with positive-semidefinite block covariance
`S = gpJointCov (u_eval (KOp u_eval)) (obsEvalVec KOp φ u_eval) (obsGramMatrix KOp φ)` and
positive-definite Gram block `K(φ, φ)`:
1. the regular conditional distribution of `g(x)` given `φ(g) = y` is
   `multivariateGaussian (μ_M y) covPost` almost everywhere under the marginal law of `φ(g)`;
2. at every observation vector `y`, the posterior mean `(μ_M y) ()` equals the optimal recovery
   representer `u_eval (optimalRecoveryRepresenter KOp φ y)`;
3. the posterior variance `covPost () ()` satisfies `0 ≤ covPost () () ≤ u_eval (KOp u_eval)`. -/
theorem condDistrib_gp_eq_optimalRecovery {Ω U κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype κ] [DecidableEq κ]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φ : κ → StrongDual ℝ U)
    (hG : (obsGramMatrix KOp φ).PosDef) (u_eval : StrongDual ℝ U)
    (X : Ω → EuclideanSpace ℝ (Unit ⊕ κ))
    (hS : (gpJointCov (u_eval (KOp u_eval)) (obsEvalVec KOp φ u_eval)
      (obsGramMatrix KOp φ)).PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0
      (gpJointCov (u_eval (KOp u_eval)) (obsEvalVec KOp φ u_eval) (obsGramMatrix KOp φ))) P) :
    let S := gpJointCov (u_eval (KOp u_eval)) (obsEvalVec KOp φ u_eval) (obsGramMatrix KOp φ)
    let covPost :=
      gpPosteriorCov (u_eval (KOp u_eval)) (obsEvalVec KOp φ u_eval) (obsGramMatrix KOp φ)
    (condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
      (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P =ᵐ[
        P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)]
      fun y ↦ multivariateGaussian ((0 : EuclideanSpace ℝ (Unit ⊕ κ)).gaussianCondMean S y)
        covPost) ∧
      (∀ y : EuclideanSpace ℝ κ,
        ((0 : EuclideanSpace ℝ (Unit ⊕ κ)).gaussianCondMean S y) () =
          u_eval (optimalRecoveryRepresenter KOp φ y)) ∧
      (0 ≤ covPost () () ∧ covPost () () ≤ u_eval (KOp u_eval)) := by
  intro S covPost
  refine ⟨?_, ?_, gpPosteriorCov_nonneg hS, gpPosteriorCov_le_prior hG⟩
  · filter_upwards [TauCeti.Probability.condDistrib_multivariateGaussian X 0 hX hS] with y hy
    rw [hy, EuclideanSpace.gaussianCondKernel_apply]
    rfl
  · intro y
    exact gpCondMean_eq_optimalRecoveryRepresenter KOp φ hG u_eval y

end GPEquivalence

end

end Papers.arxiv_2609_30049
