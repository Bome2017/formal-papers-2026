module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Lorena Bociu, Birgit Jacob
   and Kirsten Morris, "On Solvability of Irregular Infinite-Dimensional Differential-Algebraic
   Equations", arXiv:2611.12721 (v1), https://arxiv.org/abs/2611.12721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2611_12721.Defs
public import Papers.arxiv_2611_12721.DirichletLaplacian
public import Papers.arxiv_2611_12721.IrregularWellposedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dirichlet Laplacian Counterexample to `E`-Radiality (Example 2)

This module formalizes Example 2 of `arXiv:2611.12721v1` on
`X = L²(0, 1) × L²(0, 1)`, showing that the hypotheses of Theorem 1 (contractivity of the reduced
operator `A_r = 2 A_d` on `X₁`) hold while `¬ IsERadial E A` because
`1 / 2 ≤ ‖(s E - A)⁻¹ E‖` for every `s > 0`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2611.12721v1`), lines 674--728.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set

open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2611_12721

/-! ### Normalized Dirichlet eigenfunctions `e_k(ξ) = √2 sin((k + 1) π ξ)` -/

section Eigenfunctions

private def eigenFunRaw (k : ℕ) (ξ : ℝ) : ℂ :=
  ((Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * ξ) : ℝ) : ℂ)

private def eigenFunDerivRaw (k : ℕ) (ξ : ℝ) : ℂ :=
  ((Real.sqrt 2 * (((k + 1 : ℕ) : ℝ) * Real.pi) *
    Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * ξ) : ℝ) : ℂ)

/-- Dirichlet eigenvalue `μ_k = ((k + 1) π)² > 0` for `-A_d e_k = μ_k e_k`. -/
def dirichletEigenval (k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2

theorem dirichletEigenval_pos (k : ℕ) : 0 < dirichletEigenval k := by
  unfold dirichletEigenval
  positivity

theorem tendsto_dirichletEigenval :
    Tendsto dirichletEigenval atTop atTop := by
  have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * Real.pi) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const
      Real.pi_pos
  exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1

private lemma eigenFunRaw_continuous (k : ℕ) : Continuous (eigenFunRaw k) :=
  Complex.continuous_ofReal.comp
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

/-- Normalized eigenfunction `e_k(ξ) = √2 sin((k + 1) π ξ)` in `L²(0, 1)`. -/
def dirichletEigenfun (k : ℕ) : L2UnitInterval :=
  (memLp_two_of_continuousOn (eigenFunRaw_continuous k).continuousOn).toLp (eigenFunRaw k)

private lemma dirichletEigenfun_ae (k : ℕ) :
    ∀ᵐ ξ ∂unitIntervalMeasure, ((dirichletEigenfun k : L2UnitInterval) : ℝ → ℂ) ξ =
      eigenFunRaw k ξ :=
  MemLp.coeFn_toLp (memLp_two_of_continuousOn (eigenFunRaw_continuous k).continuousOn)

private lemma eigenFunRaw_hasDerivAt (k : ℕ) (ξ : ℝ) :
    HasDerivAt (eigenFunRaw k) (eigenFunDerivRaw k ξ) ξ := by
  let α : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α ξ := by
    simpa using (hasDerivAt_id ξ).const_mul α
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sqrt 2 * Real.sin (α * t))
      (Real.sqrt 2 * (Real.cos (α * ξ) * α)) ξ :=
    (hlin.sin).const_mul (Real.sqrt 2)
  refine hsin.ofReal_comp.congr_deriv ?_
  simp only [eigenFunDerivRaw, Complex.ofReal_mul, Complex.ofReal_natCast, α]
  ring

private lemma eigenFunDerivRaw_hasDerivAt (k : ℕ) (ξ : ℝ) :
    HasDerivAt (eigenFunDerivRaw k)
      ((-(dirichletEigenval k : ℝ) : ℂ) * eigenFunRaw k ξ) ξ := by
  let α : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α ξ := by
    simpa using (hasDerivAt_id ξ).const_mul α
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.sqrt 2 * α * Real.cos (α * t))
      (Real.sqrt 2 * α * (-Real.sin (α * ξ) * α)) ξ :=
    (hlin.cos).const_mul (Real.sqrt 2 * α)
  refine hcos.ofReal_comp.congr_deriv ?_
  simp only [eigenFunRaw, dirichletEigenval, α]
  push_cast
  ring

theorem dirichletEigenfun_norm (k : ℕ) : ‖dirichletEigenfun k‖ = 1 := by
  have hsq : ‖dirichletEigenfun k‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, RCLike.re_to_complex, L2.inner_def]
    change (∫ ξ in Ioo (0 : ℝ) 1, ⟪(dirichletEigenfun k : ℝ → ℂ) ξ,
        (dirichletEigenfun k : ℝ → ℂ) ξ⟫_ℂ).re = 1
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr :
        ∫ ξ in (0 : ℝ)..1,
            ⟪(dirichletEigenfun k : ℝ → ℂ) ξ, (dirichletEigenfun k : ℝ → ℂ) ξ⟫_ℂ =
          ∫ ξ in (0 : ℝ)..1, ((1 - Real.cos (2 * (((k + 1 : ℕ) : ℝ) * Real.pi) * ξ) : ℝ) : ℂ) := by
      refine intervalIntegral_congr_of_ae_unitInterval (by simp) (by simp) ?_
      filter_upwards [dirichletEigenfun_ae k] with ξ hξ
      rw [hξ, eigenFunRaw]
      have hid : (⟪((Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * ξ) : ℝ) : ℂ),
          ((Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * ξ) : ℝ) : ℂ)⟫_ℂ) =
          (((Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.inner_apply, Complex.conj_ofReal]
        push_cast
        ring
      rw [hid]
      congr 1
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hcos := Real.cos_two_mul' (((k + 1 : ℕ) : ℝ) * Real.pi * ξ)
      rw [← mul_assoc 2] at hcos
      linarith [Real.sin_sq_add_cos_sq (((k + 1 : ℕ) : ℝ) * Real.pi * ξ)]
    rw [hcongr]
    let α : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
    have hα : α ≠ 0 := mul_ne_zero (Nat.cast_pos.mpr (Nat.succ_pos k)).ne' Real.pi_ne_zero
    let F : ℝ → ℝ := fun ξ ↦ ξ - Real.sin (2 * α * ξ) / (2 * α)
    have hF : ∀ ξ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (1 - Real.cos (2 * α * ξ)) ξ := by
      intro ξ _
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * α * t) (2 * α) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (2 * α)
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * α * t) / (2 * α))
          ((Real.cos (2 * α * ξ) * (2 * α)) / (2 * α)) ξ :=
        (hlin.sin).div_const (2 * α)
      have hsimp : (Real.cos (2 * α * ξ) * (2 * α)) / (2 * α) = Real.cos (2 * α * ξ) :=
        mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hα)
      rw [hsimp] at hsin
      exact (hasDerivAt_id ξ).sub hsin
    have hintR : IntervalIntegrable (fun ξ ↦ 1 - Real.cos (2 * α * ξ)) volume 0 1 :=
      (continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hintR
    have hofReal := Complex.ofRealCLM.intervalIntegral_comp_comm hintR
    simp only [Complex.ofRealCLM_apply] at hofReal
    change ∫ ξ in (0 : ℝ)..1, ((1 - Real.cos (2 * α * ξ) : ℝ) : ℂ) =
      ((∫ ξ in (0 : ℝ)..1, (1 - Real.cos (2 * α * ξ)) : ℝ) : ℂ) at hofReal
    rw [hofReal, Complex.ofReal_re, hftc]
    have hsin1 : Real.sin (2 * α) = 0 := by
      have heq : 2 * α = (((2 * (k + 1) : ℕ) : ℝ) * Real.pi) := by
        simp [α]
        ring
      rw [heq, Real.sin_nat_mul_pi]
    simp [F, hsin1]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)

theorem dirichletEigenfun_mem_domain (k : ℕ) :
    dirichletEigenfun k ∈ dirichletLaplacian.domain := by
  rw [mem_dirichletLaplacian_domain_iff]
  refine ⟨(-(dirichletEigenval k : ℝ) : ℂ) • dirichletEigenfun k, ?_⟩
  rw [isDirichletLaplacianPair_iff]
  refine ⟨eigenFunRaw k, eigenFunDerivRaw k, dirichletEigenfun_ae k, ?_, ?_,
    fun ξ _ ↦ eigenFunRaw_hasDerivAt k ξ, fun a ha b hb ↦ ?_⟩
  · simp [eigenFunRaw]
  · rw [eigenFunRaw]
    simp only [mul_one, Real.sin_nat_mul_pi, mul_zero, Complex.ofReal_zero]
  · have hint1 : IntervalIntegrable
        (fun ξ ↦ (-(dirichletEigenval k : ℝ) : ℂ) * eigenFunRaw k ξ) volume a b :=
      (continuous_const.mul (eigenFunRaw_continuous k)).intervalIntegrable a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ _ ↦ eigenFunDerivRaw_hasDerivAt k ξ) hint1
    have hae :
        ∀ᵐ ξ ∂unitIntervalMeasure,
          (((-(dirichletEigenval k : ℝ) : ℂ) • dirichletEigenfun k : L2UnitInterval) : ℝ → ℂ) ξ =
            (-(dirichletEigenval k : ℝ) : ℂ) * eigenFunRaw k ξ := by
      filter_upwards [dirichletEigenfun_ae k,
        Lp.coeFn_smul (-(dirichletEigenval k : ℝ) : ℂ) (dirichletEigenfun k)] with ξ hξ hsmul
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hξ]
    rw [intervalIntegral_congr_of_ae_unitInterval ha hb hae, hftc]

theorem dirichletLaplacian_eigenfun (k : ℕ) :
    dirichletLaplacian ⟨dirichletEigenfun k, dirichletEigenfun_mem_domain k⟩ =
      (-(dirichletEigenval k : ℝ) : ℂ) • dirichletEigenfun k := by
  refine dirichletLaplacian_apply_eq ((isDirichletLaplacianPair_iff _ _).mpr ?_)
  refine ⟨eigenFunRaw k, eigenFunDerivRaw k, dirichletEigenfun_ae k, ?_, ?_,
    fun ξ _ ↦ eigenFunRaw_hasDerivAt k ξ, fun a ha b hb ↦ ?_⟩
  · simp [eigenFunRaw]
  · rw [eigenFunRaw]
    simp only [mul_one, Real.sin_nat_mul_pi, mul_zero, Complex.ofReal_zero]
  · have hint1 : IntervalIntegrable
        (fun ξ ↦ (-(dirichletEigenval k : ℝ) : ℂ) * eigenFunRaw k ξ) volume a b :=
      (continuous_const.mul (eigenFunRaw_continuous k)).intervalIntegrable a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ _ ↦ eigenFunDerivRaw_hasDerivAt k ξ) hint1
    have hae :
        ∀ᵐ ξ ∂unitIntervalMeasure,
          (((-(dirichletEigenval k : ℝ) : ℂ) • dirichletEigenfun k : L2UnitInterval) : ℝ → ℂ) ξ =
            (-(dirichletEigenval k : ℝ) : ℂ) * eigenFunRaw k ξ := by
      filter_upwards [dirichletEigenfun_ae k,
        Lp.coeFn_smul (-(dirichletEigenval k : ℝ) : ℂ) (dirichletEigenfun k)] with ξ hξ hsmul
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hξ]
    rw [intervalIntegral_congr_of_ae_unitInterval ha hb hae, hftc]

end Eigenfunctions

/-! ### Example 2: Theorem 1 holds, yet `¬ IsERadial E A` -/

section Counterexample

/-- State space `L²(0, 1) × L²(0, 1)` for Example 2. -/
abbrev ExampleState := WithLp 2 (L2UnitInterval × L2UnitInterval)

/-- The block operator `A(x₁, x₂) = (A_d x₁ + x₂, -A_d x₁ + x₂)` with domain `D(A_d) × L²(0, 1)`. -/
def exampleNoRadOp : ExampleState →ₗ.[ℂ] ExampleState where
  domain :=
    dirichletLaplacian.domain.comap (WithLp.fstL 2 ℂ L2UnitInterval L2UnitInterval).toLinearMap
  toFun :=
    { toFun := fun x ↦
        WithLp.toLp 2
          (dirichletLaplacian ⟨x.1.fst, x.2⟩ + x.1.snd,
           -dirichletLaplacian ⟨x.1.fst, x.2⟩ + x.1.snd)
      map_add' := fun x y ↦ by
        apply (WithLp.prodContinuousLinearEquiv 2 ℂ L2UnitInterval L2UnitInterval).injective
        have hdom' :
            (⟨(x + y).1.fst, (x + y).2⟩ : dirichletLaplacian.domain) =
              ⟨x.1.fst, x.2⟩ + ⟨y.1.fst, y.2⟩ := rfl
        have hs : (x + y).1.snd = x.1.snd + y.1.snd := rfl
        rw [WithLp.prodContinuousLinearEquiv_apply, WithLp.prodContinuousLinearEquiv_apply]
        refine Prod.ext ?_ ?_
        · change dirichletLaplacian ⟨(x + y).1.fst, (x + y).2⟩ + (x + y).1.snd =
            (dirichletLaplacian ⟨x.1.fst, x.2⟩ + x.1.snd) +
              (dirichletLaplacian ⟨y.1.fst, y.2⟩ + y.1.snd)
          rw [hdom', dirichletLaplacian.map_add, hs]
          abel
        · change -dirichletLaplacian ⟨(x + y).1.fst, (x + y).2⟩ + (x + y).1.snd =
            (-dirichletLaplacian ⟨x.1.fst, x.2⟩ + x.1.snd) +
              (-dirichletLaplacian ⟨y.1.fst, y.2⟩ + y.1.snd)
          rw [hdom', dirichletLaplacian.map_add, hs]
          abel
      map_smul' := fun c x ↦ by
        apply (WithLp.prodContinuousLinearEquiv 2 ℂ L2UnitInterval L2UnitInterval).injective
        have hdom' :
            (⟨(c • x).1.fst, (c • x).2⟩ : dirichletLaplacian.domain) =
              c • ⟨x.1.fst, x.2⟩ := rfl
        have hs : (c • x).1.snd = c • x.1.snd := rfl
        rw [WithLp.prodContinuousLinearEquiv_apply, WithLp.prodContinuousLinearEquiv_apply]
        refine Prod.ext ?_ ?_
        · change dirichletLaplacian ⟨(c • x).1.fst, (c • x).2⟩ + (c • x).1.snd =
            c • (dirichletLaplacian ⟨x.1.fst, x.2⟩ + x.1.snd)
          rw [hdom', dirichletLaplacian.map_smul, hs, smul_add]
        · change -dirichletLaplacian ⟨(c • x).1.fst, (c • x).2⟩ + (c • x).1.snd =
            c • (-dirichletLaplacian ⟨x.1.fst, x.2⟩ + x.1.snd)
          rw [hdom', dirichletLaplacian.map_smul, hs, smul_add, smul_neg] }

@[simp]
theorem mem_exampleNoRadOp_domain_iff (x : ExampleState) :
    x ∈ exampleNoRadOp.domain ↔ x.fst ∈ dirichletLaplacian.domain := by
  rfl

@[simp]
theorem exampleNoRadOp_apply (x : exampleNoRadOp.domain)
    (hx : (x : ExampleState).fst ∈ dirichletLaplacian.domain) :
    exampleNoRadOp x =
      WithLp.toLp 2
        (dirichletLaplacian ⟨(x : ExampleState).fst, hx⟩ + (x : ExampleState).snd,
         -dirichletLaplacian ⟨(x : ExampleState).fst, hx⟩ + (x : ExampleState).snd) := by
  rfl

lemma isClosed_range_blockE_id :
    IsClosed (LinearMap.range
      (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) :
        ExampleState →ₗ[ℂ] ExampleState) :
      Set ExampleState) :=
  isClosed_range_blockE isUnit_one

lemma isPositive_refl_comp_blockE_id :
    ((ContinuousLinearEquiv.refl ℂ ExampleState : ExampleState →L[ℂ] ExampleState).adjoint ∘L
      blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval)).IsPositive := by
  rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.isPositive_iff]
  have hf : ∀ z : ExampleState,
      (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) z).ofLp.1 =
        z.ofLp.1 := fun z ↦ by
    change (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) z).fst = z.fst
    exact blockE_fst _ z
  have hs : ∀ z : ExampleState,
      (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) z).ofLp.2 =
        0 := fun z ↦ by
    change (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) z).snd = 0
    exact blockE_snd _ z
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) x).fst,
        y.fst⟫_ℂ +
      ⟪(blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) x).snd,
        y.snd⟫_ℂ =
      ⟪x.fst, (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) y).fst⟫_ℂ +
      ⟪x.snd, (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) y).snd⟫_ℂ
    rw [blockE_fst, blockE_snd, blockE_fst, blockE_snd, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, inner_zero_left, inner_zero_right]
  · change (0 : ℂ) ≤ ⟪blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) x,
      x⟫_ℂ
    rw [WithLp.prod_inner_apply]
    have hx1 : (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) x).ofLp.1 =
        x.ofLp.1 := by
      change (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) x).fst = x.fst
      exact blockE_fst _ x
    have hx2 : (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) x).ofLp.2 =
        0 := by
      change (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval) x).snd = 0
      exact blockE_snd _ x
    rw [hx1, hx2, inner_zero_left, add_zero, Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [Complex.zero_re, ← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
      exact sq_nonneg _
    · have him : (@inner ℂ _ _ x.ofLp.1 x.ofLp.1).im = 0 := by
        simpa [RCLike.im_to_complex] using inner_self_im (𝕜 := ℂ) x.ofLp.1
      rw [Complex.zero_im, him]

private lemma mem_dynSubspace_id_iff (x : ExampleState) :
    x ∈ dynSubspace (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval))
      (ContinuousLinearEquiv.refl ℂ ExampleState) ↔ x.snd = 0 := by
  let Q₀ := ContinuousLinearEquiv.refl ℂ L2UnitInterval
  have hQ : ContinuousLinearEquiv.refl ℂ ExampleState = blockQ Q₀ Q₀ := by
    ext z
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ L2UnitInterval L2UnitInterval).injective
    rw [WithLp.prodContinuousLinearEquiv_apply, WithLp.prodContinuousLinearEquiv_apply]
    refine Prod.ext ?_ ?_
    · change z.fst = (blockQ Q₀ Q₀ z).fst
      rw [blockQ_fst]
      rfl
    · change z.snd = (blockQ Q₀ Q₀ z).snd
      rw [blockQ_snd]
      rfl
  rw [hQ]
  exact mem_dynSubspace_block_iff isUnit_one Q₀ Q₀ x

private lemma mem_algSubspace_id_iff (x : ExampleState) :
    x ∈ algSubspace (blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval)) ↔
      x.fst = 0 :=
  mem_algSubspace_block_iff isUnit_one x

private noncomputable def exampleResolvent (s : ℝ) (hs : 0 < s) : ExampleState →L[ℂ] ExampleState :=
  let Rs := dirichletResolvent s hs
  let fstL := WithLp.fstL 2 ℂ L2UnitInterval L2UnitInterval
  let sndL := WithLp.sndL 2 ℂ L2UnitInterval L2UnitInterval
  let diffL := fstL - sndL
  let comp1 : ExampleState →L[ℂ] L2UnitInterval := Rs.comp diffL
  let comp2 : ExampleState →L[ℂ] L2UnitInterval :=
    (1 / 2 : ℂ) • ((s : ℂ) • comp1 - diffL) - sndL
  let eqv :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ L2UnitInterval L2UnitInterval).symm.toContinuousLinearMap
  eqv.comp (comp1.prod comp2)

private lemma exampleResolvent_fst (s : ℝ) (hs : 0 < s) (z : ExampleState) :
    (exampleResolvent s hs z).fst = dirichletResolvent s hs (z.fst - z.snd) := by
  rfl

private lemma exampleResolvent_snd (s : ℝ) (hs : 0 < s) (z : ExampleState) :
    (exampleResolvent s hs z).snd =
      (1 / 2 : ℂ) • ((s : ℂ) • dirichletResolvent s hs (z.fst - z.snd) - (z.fst - z.snd)) -
        z.snd := by
  rfl

/-- **Example 2**: On `X = L²(0, 1) × L²(0, 1)` with `E = diag(I, 0)`,
`Q = I`, and `A = [[A_d, I], [-A_d, I]]`:
1. `D = { (x₁, A_d x₁) : x₁ ∈ D(A_d) }`, `A|_D` is dissipative, `X₂ ∩ D = {0}`, and
   `ran(E) ⊆ ran(E - A)`, so Theorem 1 holds and `A_r` generates a contraction semigroup on `X₁`.
2. Every `s > 0` lies in the `E`-resolvent set of `A`, yet `1 / 2 ≤ ‖(s E - A)⁻¹ E‖` for all
   `s > 0` (via `e_k`), so `¬ IsERadial E A`. -/
theorem example_no_rad :
    let E := blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval)
    let Q := ContinuousLinearEquiv.refl ℂ ExampleState
    let A := exampleNoRadOp
    (∀ (x : ExampleState) (hx : x ∈ constrainedDom E Q A),
      (⟪(Q : ExampleState →L[ℂ] ExampleState).adjoint
        (A ⟨Q x, ((mem_constrainedDom_iff E Q A x).mp hx).1⟩), x⟫_ℂ).re ≤ 0) ∧
      (algSubspace E ⊓ constrainedDom E Q A = ⊥) ∧
      (∀ y : ExampleState, ∃ x : ExampleState, ∃ hx : x ∈ A.domain, E x - A ⟨x, hx⟩ = E y) ∧
      (∃ hker : algSubspace E ⊓ constrainedDom E Q A = ⊥,
        GeneratesContractionSemigroup
          (reducedOp E Q A isClosed_range_blockE_id isPositive_refl_comp_blockE_id hker)) ∧
      (∀ s : ℝ, 0 < s →
        (s : ℂ) ∈ eResolventSet E A ∧ (1 / 2 : ℝ) ≤ ‖rightEResolvent E A (s : ℂ)‖) ∧
      ¬ IsERadial E A := by
  let E := blockE (X₂ := L2UnitInterval) (ContinuousLinearMap.id ℂ L2UnitInterval)
  let Q := ContinuousLinearEquiv.refl ℂ ExampleState
  let A := exampleNoRadOp
  have hQid : ∀ w : ExampleState,
      (Q : ExampleState →L[ℂ] ExampleState).adjoint w = w := fun w ↦ by
    dsimp only [Q]
    rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply]
  have hD_char : ∀ x : ExampleState,
      x ∈ constrainedDom E Q A ↔
        ∃ hx₁ : x.fst ∈ dirichletLaplacian.domain,
          x.snd = dirichletLaplacian ⟨x.fst, hx₁⟩ := by
    intro x
    rw [mem_constrainedDom_iff]
    constructor
    · rintro ⟨hx, hdyn⟩
      have hx₁ : x.fst ∈ dirichletLaplacian.domain := hx
      refine ⟨hx₁, ?_⟩
      change (Q : ExampleState →L[ℂ] ExampleState).adjoint (A ⟨Q x, hx⟩) ∈ dynSubspace E Q at hdyn
      rw [hQid] at hdyn
      dsimp only [E, Q] at hdyn
      rw [mem_dynSubspace_id_iff] at hdyn
      change -dirichletLaplacian ⟨x.fst, hx₁⟩ + x.snd = 0 at hdyn
      exact (neg_add_eq_zero.mp hdyn).symm
    · rintro ⟨hx₁, hx₂⟩
      refine ⟨hx₁, ?_⟩
      change (Q : ExampleState →L[ℂ] ExampleState).adjoint (A ⟨Q x, hx₁⟩) ∈ dynSubspace E Q
      rw [hQid]
      dsimp only [E, Q]
      rw [mem_dynSubspace_id_iff]
      change -dirichletLaplacian ⟨x.fst, hx₁⟩ + x.snd = 0
      rw [hx₂, neg_add_cancel]
  have hdiss : ∀ (x : ExampleState) (hx : x ∈ constrainedDom E Q A),
      (⟪(Q : ExampleState →L[ℂ] ExampleState).adjoint
        (A ⟨Q x, ((mem_constrainedDom_iff E Q A x).mp hx).1⟩), x⟫_ℂ).re ≤ 0 := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := (hD_char x).mp hx
    rw [hQid]
    have hdom : (⟨Q x, ((mem_constrainedDom_iff E Q A x).mp hx).1⟩ : A.domain) = ⟨x, hx₁⟩ := rfl
    rw [hdom, exampleNoRadOp_apply ⟨x, hx₁⟩ hx₁, WithLp.prod_inner_apply]
    have hA_fst : (WithLp.toLp 2 (dirichletLaplacian ⟨x.fst, hx₁⟩ + x.snd,
        -dirichletLaplacian ⟨x.fst, hx₁⟩ + x.snd)).ofLp.1 =
        (2 : ℂ) • dirichletLaplacian ⟨x.fst, hx₁⟩ := by
      change dirichletLaplacian ⟨x.fst, hx₁⟩ + x.snd = _
      rw [hx₂, two_smul]
    have hA_snd : (WithLp.toLp 2 (dirichletLaplacian ⟨x.fst, hx₁⟩ + x.snd,
        -dirichletLaplacian ⟨x.fst, hx₁⟩ + x.snd)).ofLp.2 = 0 := by
      change -dirichletLaplacian ⟨x.fst, hx₁⟩ + x.snd = 0
      rw [hx₂, neg_add_cancel]
    rw [hA_fst, hA_snd, inner_zero_left, add_zero, inner_smul_left]
    have h2re : ((starRingEnd ℂ) (2 : ℂ) *
        ⟪dirichletLaplacian ⟨x.fst, hx₁⟩, x.ofLp.1⟫_ℂ).re =
        2 * (⟪dirichletLaplacian ⟨x.fst, hx₁⟩, x.fst⟫_ℂ).re := by
      simp only [map_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rfl
    rw [h2re]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (dirichletLaplacian_dissipative ⟨x.fst, hx₁⟩)
  have hker : algSubspace E ⊓ constrainedDom E Q A = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hx2, hxD⟩
    have hx2' : x ∈ algSubspace E := hx2
    dsimp only [E] at hx2'
    rw [mem_algSubspace_id_iff] at hx2'
    obtain ⟨hx₁, hx₂⟩ := (hD_char x).mp hxD
    have hdom0 : (⟨x.fst, hx₁⟩ : dirichletLaplacian.domain) = 0 := Subtype.ext hx2'
    have hxsnd : x.snd = 0 := by rw [hx₂, hdom0, dirichletLaplacian.map_zero]
    exact (WithLp.prodContinuousLinearEquiv 2 ℂ L2UnitInterval L2UnitInterval).injective
      (Prod.ext hx2' hxsnd)
  have hrange : ∀ y : ExampleState, ∃ x : ExampleState, ∃ hx : x ∈ A.domain,
      E x - A ⟨x, hx⟩ = E y := by
    intro y
    let x₁ := dirichletResolvent 1 zero_lt_one y.fst
    have hx₁ : x₁ ∈ dirichletLaplacian.domain := dirichletResolvent_mem_domain zero_lt_one y.fst
    let x : ExampleState := WithLp.toLp 2 (x₁, dirichletLaplacian ⟨x₁, hx₁⟩)
    have hx : x ∈ A.domain := by
      rw [mem_exampleNoRadOp_domain_iff, WithLp.toLp_fst]
      exact hx₁
    refine ⟨x, hx, ?_⟩
    have hx_fst : x.fst = x₁ := rfl
    have hx_snd : x.snd = dirichletLaplacian ⟨x₁, hx₁⟩ := rfl
    have hdom1 : (⟨x.fst, hx⟩ : dirichletLaplacian.domain) = ⟨x₁, hx₁⟩ := Subtype.ext hx_fst
    refine (WithLp.prodContinuousLinearEquiv 2 ℂ L2UnitInterval L2UnitInterval).injective ?_
    rw [WithLp.prodContinuousLinearEquiv_apply, WithLp.prodContinuousLinearEquiv_apply]
    refine Prod.ext ?_ ?_
    · change (E x).fst - (A ⟨x, hx⟩).fst = (E y).fst
      have hAx1 : (A ⟨x, hx⟩).fst =
          dirichletLaplacian ⟨x₁, hx₁⟩ + dirichletLaplacian ⟨x₁, hx₁⟩ := by
        change dirichletLaplacian ⟨x.fst, hx⟩ + x.snd = _
        rw [hdom1, hx_snd]
      dsimp only [E]
      rw [blockE_fst, blockE_fst, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
        hAx1, hx_fst]
      have hspec := dirichletResolvent_spec zero_lt_one y.fst
      simp only [Complex.ofReal_one, one_smul, two_smul] at hspec
      exact hspec
    · change (E x).snd - (A ⟨x, hx⟩).snd = (E y).snd
      have hAx2 : (A ⟨x, hx⟩).snd = 0 := by
        change -dirichletLaplacian ⟨x.fst, hx⟩ + x.snd = 0
        rw [hdom1, hx_snd, neg_add_cancel]
      dsimp only [E]
      rw [blockE_snd, blockE_snd, hAx2, sub_zero]
  have hgen : GeneratesContractionSemigroup
      (reducedOp E Q A isClosed_range_blockE_id isPositive_refl_comp_blockE_id hker) :=
    reducedOp_generatesContractionSemigroup E Q A isClosed_range_blockE_id
      isPositive_refl_comp_blockE_id hdiss hker hrange
  have hres : ∀ s : ℝ, 0 < s →
      (s : ℂ) ∈ eResolventSet E A ∧ (1 / 2 : ℝ) ≤ ‖rightEResolvent E A (s : ℂ)‖ := by
    intro s hs
    let R := exampleResolvent s hs
    have hR : IsEResolventAt E A (s : ℂ) R := by
      refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun x ↦ ?_⟩
      · rw [mem_exampleNoRadOp_domain_iff, exampleResolvent_fst]
        exact dirichletResolvent_mem_domain hs _
      · have hx₁ : (R z).fst ∈ dirichletLaplacian.domain := by
          rw [exampleResolvent_fst]
          exact dirichletResolvent_mem_domain hs _
        have hspec := dirichletResolvent_spec hs (z.fst - z.snd)
        have hAd : dirichletLaplacian ⟨(R z).fst, hx₁⟩ =
            (1 / 2 : ℂ) • ((s : ℂ) • (R z).fst - (z.fst - z.snd)) := by
          have h1 : (2 : ℂ) • dirichletLaplacian ⟨(R z).fst, hx₁⟩ =
              (s : ℂ) • (R z).fst - (z.fst - z.snd) := by
            have hdomEq : (⟨(R z).fst, hx₁⟩ : dirichletLaplacian.domain) =
                ⟨dirichletResolvent s hs (z.fst - z.snd), dirichletResolvent_mem_domain hs _⟩ :=
              Subtype.ext (exampleResolvent_fst s hs z)
            rw [hdomEq, exampleResolvent_fst]
            exact eq_sub_of_add_eq (add_eq_of_eq_sub' hspec.symm)
          calc dirichletLaplacian ⟨(R z).fst, hx₁⟩
              = (1 / 2 : ℂ) • ((2 : ℂ) • dirichletLaplacian ⟨(R z).fst, hx₁⟩) := by
                rw [smul_smul]; norm_num
            _ = (1 / 2 : ℂ) • ((s : ℂ) • (R z).fst - (z.fst - z.snd)) := by rw [h1]
        have hsnd : (R z).snd = dirichletLaplacian ⟨(R z).fst, hx₁⟩ - z.snd := by
          rw [exampleResolvent_snd, hAd]; rfl
        refine (WithLp.prodContinuousLinearEquiv 2 ℂ L2UnitInterval L2UnitInterval).injective ?_
        rw [WithLp.prodContinuousLinearEquiv_apply, WithLp.prodContinuousLinearEquiv_apply]
        refine Prod.ext ?_ ?_
        · change (s : ℂ) • (E (R z)).fst - (A ⟨R z, hx₁⟩).fst = z.fst
          have hA1 : (A ⟨R z, hx₁⟩).fst = dirichletLaplacian ⟨(R z).fst, hx₁⟩ + (R z).snd := rfl
          rw [blockE_fst, ContinuousLinearMap.id_apply, hA1, hsnd]
          have h2 : (s : ℂ) • (R z).fst - (2 : ℂ) • dirichletLaplacian ⟨(R z).fst, hx₁⟩ =
              z.fst - z.snd := by
            rw [hAd, smul_smul]
            norm_num
          calc (s : ℂ) • (R z).fst -
                (dirichletLaplacian ⟨(R z).fst, hx₁⟩ +
                  (dirichletLaplacian ⟨(R z).fst, hx₁⟩ - z.snd))
              = ((s : ℂ) • (R z).fst - (2 : ℂ) • dirichletLaplacian ⟨(R z).fst, hx₁⟩) +
                  z.snd := by
                rw [two_smul]; abel
            _ = (z.fst - z.snd) + z.snd := by rw [h2]
            _ = z.fst := sub_add_cancel _ _
        · change (s : ℂ) • (E (R z)).snd - (A ⟨R z, hx₁⟩).snd = z.snd
          have hA2 : (A ⟨R z, hx₁⟩).snd = -dirichletLaplacian ⟨(R z).fst, hx₁⟩ + (R z).snd := rfl
          dsimp only [E]
          rw [blockE_snd, smul_zero, zero_sub, hA2, hsnd]
          abel
      · have hx₁ : (x : ExampleState).fst ∈ dirichletLaplacian.domain := x.2
        let u : dirichletLaplacian.domain := ⟨(x : ExampleState).fst, hx₁⟩
        let w1 := (s : ℂ) • (E (x : ExampleState)).fst - (A x).fst
        let w2 := (s : ℂ) • (E (x : ExampleState)).snd - (A x).snd
        let v := w1 - w2
        have hw1 : w1 = (s : ℂ) • (u : L2UnitInterval) - (dirichletLaplacian u +
            (x : ExampleState).snd) := by
          dsimp only [w1, E, A]
          rw [blockE_fst, ContinuousLinearMap.id_apply]
          rfl
        have hw2 : w2 = dirichletLaplacian u - (x : ExampleState).snd := by
          dsimp only [w2, E, A]
          rw [blockE_snd, smul_zero, zero_sub]
          change -(-dirichletLaplacian u + (x : ExampleState).snd) = _
          abel
        have hv : v = (s : ℂ) • (u : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u := by
          dsimp only [v]
          rw [hw1, hw2, two_smul]
          abel
        have hleft : dirichletResolvent s hs v = (x : ExampleState).fst := by
          rw [hv]
          exact dirichletResolvent_left_inv hs u
        change R ((s : ℂ) • E (x : ExampleState) - A x) = (x : ExampleState)
        apply (WithLp.prodContinuousLinearEquiv 2 ℂ L2UnitInterval L2UnitInterval).injective
        rw [WithLp.prodContinuousLinearEquiv_apply, WithLp.prodContinuousLinearEquiv_apply]
        refine Prod.ext ?_ ?_
        · change (R ((s : ℂ) • E (x : ExampleState) - A x)).fst = (x : ExampleState).fst
          rw [exampleResolvent_fst]
          exact hleft
        · change (R ((s : ℂ) • E (x : ExampleState) - A x)).snd = (x : ExampleState).snd
          rw [exampleResolvent_snd]
          have hv' : (s : ℂ) • ((x : ExampleState).fst) - v =
              (2 : ℂ) • dirichletLaplacian u := by
            rw [hv]; abel
          change (1 / 2 : ℂ) • ((s : ℂ) • dirichletResolvent s hs v - v) - w2 =
            (x : ExampleState).snd
          rw [hleft, hv', hw2, smul_smul]
          norm_num
    have hmem : (s : ℂ) ∈ eResolventSet E A := (mem_eResolventSet_iff E A (s : ℂ)).mpr ⟨R, hR⟩
    have heRes : eResolvent E A (s : ℂ) = R := eResolvent_eq_of_isEResolventAt hR
    have hbound : ∀ k : ℕ,
        dirichletEigenval k / (s + 2 * dirichletEigenval k) ≤
          ‖rightEResolvent E A (s : ℂ)‖ := by
      intro k
      let ek := dirichletEigenfun k
      let μk := dirichletEigenval k
      let wk : ExampleState := WithLp.toLp 2 (ek, (0 : L2UnitInterval))
      have hwk_norm : ‖wk‖ = 1 := by
        have hsq : ‖wk‖ ^ 2 = 1 := by
          rw [@norm_sq_eq_re_inner ℂ, RCLike.re_to_complex, WithLp.prod_inner_apply]
          have h1 : wk.ofLp.1 = ek := rfl
          have h2 : wk.ofLp.2 = 0 := rfl
          rw [h1, h2, inner_zero_left, add_zero, ← RCLike.re_to_complex,
            ← @norm_sq_eq_re_inner ℂ, dirichletEigenfun_norm k, one_pow]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)
      have hdenom_pos : 0 < s + 2 * μk := by
        have hμ := dirichletEigenval_pos k
        linarith
      have hdenom_ne : (s : ℂ) + 2 * (μk : ℂ) ≠ 0 := by
        exact_mod_cast hdenom_pos.ne'
      have hRes_ek :
          dirichletResolvent s hs ek = (1 / (s + 2 * μk : ℂ)) • ek := by
        let u : dirichletLaplacian.domain := ⟨ek, dirichletEigenfun_mem_domain k⟩
        have hsm := dirichletLaplacian.map_smul (1 / (s + 2 * μk : ℂ)) u
        have hlin :
            (s : ℂ) • ((1 / (s + 2 * μk : ℂ)) • (u : L2UnitInterval)) -
              (2 : ℂ) • dirichletLaplacian ((1 / (s + 2 * μk : ℂ)) • u) = ek := by
          rw [hsm, dirichletLaplacian_eigenfun k, smul_smul, smul_smul, smul_smul, ← sub_smul]
          have hcoeff :
              (s : ℂ) * (1 / (s + 2 * μk : ℂ)) -
                (2 : ℂ) * (1 / (s + 2 * μk : ℂ)) * (-(dirichletEigenval k : ℝ) : ℂ) = 1 := by
            have hne : (s : ℂ) + 2 * (dirichletEigenval k : ℂ) ≠ 0 := hdenom_ne
            calc (s : ℂ) * (1 / (s + 2 * (dirichletEigenval k : ℂ))) -
                  (2 : ℂ) * (1 / (s + 2 * (dirichletEigenval k : ℂ))) *
                    (-(dirichletEigenval k : ℝ) : ℂ)
                = ((s : ℂ) + 2 * (dirichletEigenval k : ℂ)) /
                    ((s : ℂ) + 2 * (dirichletEigenval k : ℂ)) := by ring
              _ = 1 := div_self hne
          rw [hcoeff, one_smul]
        have hleft := dirichletResolvent_left_inv hs ((1 / (s + 2 * μk : ℂ)) • u)
        rw [Submodule.coe_smul] at hleft
        conv_lhs => rw [← hlin]
        exact hleft
      have hright_snd :
          (rightEResolvent E A (s : ℂ) wk).snd =
            (-(μk : ℂ) / (s + 2 * μk : ℂ)) • ek := by
        rw [rightEResolvent_def, ContinuousLinearMap.comp_apply, heRes]
        change (R (E wk)).snd = _
        have hEwk_fst : (E wk).fst = ek := by
          dsimp only [E]
          rw [blockE_fst, ContinuousLinearMap.id_apply, WithLp.toLp_fst]
        have hEwk_snd : (E wk).snd = 0 := by
          dsimp only [E]
          exact blockE_snd _ _
        rw [exampleResolvent_snd, hEwk_fst, hEwk_snd, sub_zero, sub_zero, hRes_ek, smul_smul]
        nth_rw 2 [← one_smul ℂ ek]
        rw [← sub_smul, smul_smul]
        congr 1
        calc (1 / 2 : ℂ) * ((s : ℂ) * (1 / ((s : ℂ) + 2 * (μk : ℂ))) - 1)
            = ((s : ℂ) * ((s : ℂ) + 2 * (μk : ℂ))⁻¹ - 1) * (1 / 2 : ℂ) := by
              rw [one_div]; ring
          _ = -((μk : ℂ) * ((s : ℂ) + 2 * (μk : ℂ))⁻¹) := by
              have hinv : ((s : ℂ) + 2 * (μk : ℂ)) * ((s : ℂ) + 2 * (μk : ℂ))⁻¹ = 1 :=
                mul_inv_cancel₀ hdenom_ne
              linear_combination (1 / 2 : ℂ) * hinv
          _ = -(μk : ℂ) / ((s : ℂ) + 2 * (μk : ℂ)) := by rw [div_eq_mul_inv, neg_mul]
      have hsnd_le :
          ‖(rightEResolvent E A (s : ℂ) wk).snd‖ ≤ ‖rightEResolvent E A (s : ℂ) wk‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ,
          @norm_sq_eq_re_inner ℂ, WithLp.prod_inner_apply]
        have h0 : 0 ≤ (⟪(rightEResolvent E A (s : ℂ) wk).ofLp.1,
            (rightEResolvent E A (s : ℂ) wk).ofLp.1⟫_ℂ).re := by
          rw [← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
          exact sq_nonneg _
        have hsnd_eq : (rightEResolvent E A (s : ℂ) wk).ofLp.2 =
            (rightEResolvent E A (s : ℂ) wk).snd := rfl
        rw [hsnd_eq]
        simp only [RCLike.re_to_complex, Complex.add_re]
        linarith
      have hval : ‖(-(μk : ℂ) / (s + 2 * μk : ℂ)) • ek‖ = μk / (s + 2 * μk) := by
        rw [norm_smul, dirichletEigenfun_norm k, mul_one, norm_div, norm_neg,
          Complex.norm_real, Real.norm_of_nonneg (dirichletEigenval_pos k).le]
        have hdenC : (s : ℂ) + 2 * (μk : ℂ) = ((s + 2 * μk : ℝ) : ℂ) := by push_cast; rfl
        rw [hdenC, Complex.norm_real, Real.norm_of_nonneg hdenom_pos.le]
      have hop := (rightEResolvent E A (s : ℂ)).le_opNorm wk
      rw [hwk_norm, mul_one] at hop
      calc μk / (s + 2 * μk)
          = ‖(rightEResolvent E A (s : ℂ) wk).snd‖ := by rw [hright_snd, hval]
        _ ≤ ‖rightEResolvent E A (s : ℂ) wk‖ := hsnd_le
        _ ≤ ‖rightEResolvent E A (s : ℂ)‖ := hop
    have hlim : Tendsto (fun k : ℕ ↦ dirichletEigenval k / (s + 2 * dirichletEigenval k))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have hdiv : ∀ᶠ k in atTop,
          dirichletEigenval k / (s + 2 * dirichletEigenval k) =
            1 / (s / dirichletEigenval k + 2) := by
        refine Eventually.of_forall fun k ↦ ?_
        have hμ := (dirichletEigenval_pos k).ne'
        field_simp [hμ]
      refine Tendsto.congr' (hdiv.mono fun k hk ↦ hk.symm) ?_
      have hsdiv : Tendsto (fun k : ℕ ↦ s / dirichletEigenval k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_dirichletEigenval
      have hden : Tendsto (fun k : ℕ ↦ s / dirichletEigenval k + 2) atTop (𝓝 (0 + 2)) :=
        hsdiv.add tendsto_const_nhds
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (s / dirichletEigenval k + 2))
          atTop (𝓝 (1 / (0 + 2))) := tendsto_const_nhds.div hden (by norm_num)
      simpa using h1
    exact ⟨hmem, le_of_tendsto hlim (Eventually.of_forall hbound)⟩
  refine ⟨hdiss, hker, hrange, ⟨hker, hgen⟩, hres, ?_⟩
  intro hERad
  rw [isERadial_def] at hERad
  obtain ⟨_, K, hKpos, hK⟩ := hERad
  let s : ℝ := 2 * K + 1
  have hs : 0 < s := by linarith
  have h1 := (hK 1 s hs).1
  rw [pow_one, pow_one] at h1
  have hhalf := (hres s hs).2
  have hlt : K / s < 1 / 2 := by
    rw [div_lt_div_iff₀ hs (by norm_num)]
    dsimp only [s]
    linarith
  linarith

end Counterexample

end Papers.arxiv_2611_12721

end
