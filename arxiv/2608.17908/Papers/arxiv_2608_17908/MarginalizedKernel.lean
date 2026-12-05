module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "An RKHS Framework for Fixed
   Effects in Permanental Process Models", arXiv:2608.17908, https://arxiv.org/abs/2608.17908.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17908.BaselineResolvent
public import Papers.arxiv_2608_17908.FixedEffectsModel

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import PaperLib.Analysis.PositiveDefinite.KernelOperations

/-!
# Finite-$\tau$ Marginalized Kernel $k_\tau$, Sum-Space Norm, and Quadratic Form

Formalization of Section 2.2 of `arXiv:2608.17908v3`:

1. **Marginalized kernel $k_\tau$**: `marginalizedKernel` given by
   $k_\tau(s, t) = k(s, t) + \tau^2 \langle x(s), x(t)\rangle$, its symmetry, and its positive
   semidefiniteness.
2. **Integral operators for $k_\tau$**: `kernelContCLM_marginalizedKernel` and
   `kernelLpCLM_marginalizedKernel` decomposing $K_\tau = K + \tau^2 X X^*$.
3. **Variational RKHS norm and quadratic form equivalence**:
   `exists_coe_eq_marginalizedKernel_iff`, `norm_sq_marginalizedKernel_eq_sInf`
   ($\|f\|_{K_\tau}^2 = \inf_{f = g + X\beta} (\|g\|_K^2 + \tau^{-2}\|\beta\|_2^2)$),
   `exists_coe_eq_equivKernelZeroCont_marginalized_iff`, and
   `quadratic_form_equivKernelZeroCont_marginalized`
   ($\frac{c}{2}\|f\|_{L^2}^2 + \frac{\gamma}{2}\|f\|_{K_\tau}^2 = \frac{1}{2}\|f\|_{R_\tau}^2$).

## Main declarations

* `Papers.arxiv_2608_17908.marginalizedKernel`,
  `Papers.arxiv_2608_17908.marginalizedKernel_symm`,
  `Papers.arxiv_2608_17908.marginalizedKernel_posSemidef`.
* `Papers.arxiv_2608_17908.kernelContCLM_marginalizedKernel`,
  `Papers.arxiv_2608_17908.kernelLpCLM_marginalizedKernel`.
* `Papers.arxiv_2608_17908.exists_coe_eq_marginalizedKernel_iff`,
  `Papers.arxiv_2608_17908.norm_sq_marginalizedKernel_eq_sInf`,
  `Papers.arxiv_2608_17908.exists_coe_eq_equivKernelZeroCont_marginalized_iff`,
  `Papers.arxiv_2608_17908.quadratic_form_equivKernelZeroCont_marginalized`.

## Source correspondence

* `arXiv:2608.17908v3`:
  - Section 2.2 (Eq. (2.4)–(2.6)): `marginalizedKernel`, `kernelLpCLM_marginalizedKernel`,
    `exists_coe_eq_marginalizedKernel_iff`, `norm_sq_marginalizedKernel_eq_sInf`,
    `exists_coe_eq_equivKernelZeroCont_marginalized_iff`,
    `quadratic_form_equivKernelZeroCont_marginalized`.
-/

namespace Papers.arxiv_2608_17908

public section

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped InnerProductSpace Matrix

noncomputable section

section MarginalizedKernel

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {p : ℕ}

/-- Marginalized kernel `k_τ(s, t) = k(s, t) + τ^2 * ⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ`
obtained by integrating out a Gaussian prior `β ~ N(0, τ^2 I)`. -/
def marginalizedKernel (k : C(Ω × Ω, ℝ)) (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ))
    (τ : ℝ) : C(Ω × Ω, ℝ) :=
  ⟨fun q ↦ k q + τ ^ 2 * ⟪fixedEffectsVec X q.1, fixedEffectsVec X q.2⟫_ℝ,
    k.continuous.add (continuous_const.mul
      ((continuous_fixedEffectsVec X).comp continuous_fst |>.inner
        ((continuous_fixedEffectsVec X).comp continuous_snd)))⟩

omit [CompactSpace Ω] in
/-- Unfolding formula for `marginalizedKernel`. -/
theorem marginalizedKernel_def (k : C(Ω × Ω, ℝ))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (τ : ℝ) :
    marginalizedKernel k X τ =
      ⟨fun q ↦ k q + τ ^ 2 * ⟪fixedEffectsVec X q.1, fixedEffectsVec X q.2⟫_ℝ,
        k.continuous.add (continuous_const.mul
          ((continuous_fixedEffectsVec X).comp continuous_fst |>.inner
            ((continuous_fixedEffectsVec X).comp continuous_snd)))⟩ := by
  rfl

omit [CompactSpace Ω] in
/-- Pointwise evaluation of `marginalizedKernel`. -/
@[simp, grind =]
theorem marginalizedKernel_apply (k : C(Ω × Ω, ℝ))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (τ : ℝ) (s t : Ω) :
    marginalizedKernel k X τ (s, t) =
      k (s, t) + τ ^ 2 * ⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ := by
  rfl

omit [CompactSpace Ω] in
/-- Symmetry of `marginalizedKernel` when `k` is symmetric. -/
theorem marginalizedKernel_symm {k : C(Ω × Ω, ℝ)} (hk_symm : ∀ s t, k (s, t) = k (t, s))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (τ : ℝ) (s t : Ω) :
    marginalizedKernel k X τ (s, t) = marginalizedKernel k X τ (t, s) := by
  rw [marginalizedKernel_apply, marginalizedKernel_apply, hk_symm s t, real_inner_comm]

omit [CompactSpace Ω] in
/-- Positive semidefiniteness of `marginalizedKernel` when `k` is positive semidefinite. -/
theorem marginalizedKernel_posSemidef {k : C(Ω × Ω, ℝ)}
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ))
    (τ : ℝ) :
    Matrix.PosSemidef (fun s t ↦ marginalizedKernel k X τ (s, t)) := by
  have hgram : Matrix.PosSemidef
      (fun s t ↦ τ ^ 2 * ⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ) := by
    refine TauCeti.posSemidef_of_inner_eq (Φ₀ := fun s ↦ τ • fixedEffectsVec X s) fun s t ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
  exact hk.add hgram

end MarginalizedKernel

section MarginalizedIntegralAndNorm

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {p : ℕ}

omit [SecondCountableTopology Ω] in
/-- Continuous integral operator of `marginalizedKernel k X τ`:
`kernelContCLM (marginalizedKernel k X τ) μ h =`
`kernelContCLM k μ h + τ ^ 2 • X ((fixedEffectsLpCLM X μ).adjoint h)`. -/
theorem kernelContCLM_marginalizedKernel (k : C(Ω × Ω, ℝ))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (τ : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (h : Lp ℝ 2 μ) :
    kernelContCLM (marginalizedKernel k X τ) μ h =
      kernelContCLM k μ h + τ ^ 2 • X ((fixedEffectsLpCLM X μ).adjoint h) := by
  ext s
  have hXadj : X ((fixedEffectsLpCLM X μ).adjoint h) s =
      ∫ t, ⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ * h t ∂μ := by
    rw [← inner_fixedEffectsVec X s, ContinuousLinearMap.adjoint_inner_right,
      fixedEffectsLpCLM_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)
      (X (fixedEffectsVec X s))] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, mul_comm,
      ← inner_fixedEffectsVec X t (fixedEffectsVec X s), real_inner_comm]
  have hint1 : Integrable (fun t ↦ k (s, t) * h t) μ :=
    memLp_one_iff_integrable.1
      (((k.curry s).memLp (p := 2) (μ := μ) ℝ).mul (Lp.memLp h))
  have hint2 :
      Integrable (fun t ↦ τ ^ 2 * ⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ * h t) μ :=
    memLp_one_iff_integrable.1
      ((({ toFun := fun t ↦ τ ^ 2 * ⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ
           continuous_toFun := continuous_const.mul
             (continuous_const.inner (continuous_fixedEffectsVec X)) } : C(Ω, ℝ)).memLp
        (p := 2) (μ := μ) ℝ).mul (Lp.memLp h))
  rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, kernelContCLM_apply,
    kernelContCLM_apply, hXadj, ← integral_const_mul]
  have hadd : (fun t ↦ marginalizedKernel k X τ (s, t) * h t) =
      fun t ↦ k (s, t) * h t + τ ^ 2 * ⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ * h t := by
    ext t
    rw [marginalizedKernel_apply]
    ring
  have hmul : (fun t ↦ τ ^ 2 * (⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ * h t)) =
      fun t ↦ τ ^ 2 * ⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ * h t := by
    ext t; ring
  rw [hadd, integral_add hint1 hint2, hmul]

/-- $L^2(\Omega, \mu)$ integral operator of `marginalizedKernel k X τ`:
`kernelLpCLM (marginalizedKernel k X τ) μ =`
`kernelLpCLM k μ + τ ^ 2 • ((fixedEffectsLpCLM X μ).comp (fixedEffectsLpCLM X μ).adjoint)`. -/
theorem kernelLpCLM_marginalizedKernel (k : C(Ω × Ω, ℝ))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (τ : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    kernelLpCLM (marginalizedKernel k X τ) μ =
      kernelLpCLM k μ +
        τ ^ 2 • ((fixedEffectsLpCLM X μ).comp (fixedEffectsLpCLM X μ).adjoint) := by
  ext1 h
  rw [← toLp_kernelContCLM, kernelContCLM_marginalizedKernel, map_add, map_smul,
    toLp_kernelContCLM]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fixedEffectsLpCLM_apply]

omit [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
@[instance_reducible]
private noncomputable def scaledFixedEffectsRKHS
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (hX : Function.Injective X)
    {τ : ℝ} (hτ : 0 < τ) : RKHS ℝ (EuclideanSpace ℝ (Fin p)) Ω ℝ where
  coeCLM := ContinuousLinearMap.pi fun s ↦ τ • ((ContinuousMap.evalCLM ℝ s).comp X)
  coeCLM_injective := fun _ _ h ↦ by
    apply hX
    ext s
    have hs := congrFun h s
    simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousMap.evalCLM_apply, smul_eq_mul] at hs
    exact mul_left_cancel₀ hτ.ne' hs

omit [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
private lemma kernel_scaledFixedEffectsRKHS (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ))
    (hX : Function.Injective X) {τ : ℝ} (hτ : 0 < τ) (s t : Ω) :
    @RKHS.kernel ℝ _ Ω ℝ _ _ (EuclideanSpace ℝ (Fin p)) _ _
        (scaledFixedEffectsRKHS X hX hτ) _ _ s t 1 =
      τ ^ 2 * ⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ := by
  let : RKHS ℝ (EuclideanSpace ℝ (Fin p)) Ω ℝ := scaledFixedEffectsRKHS X hX hτ
  have hker (x : Ω) : RKHS.kerFun (EuclideanSpace ℝ (Fin p)) x 1 = τ • fixedEffectsVec X x := by
    refine ext_inner_right ℝ fun β ↦ ?_
    rw [RKHS.kerFun_inner]
    change ⟪(1 : ℝ), τ * X β x⟫_ℝ = ⟪τ • fixedEffectsVec X x, β⟫_ℝ
    rw [real_inner_smul_left, inner_fixedEffectsVec, RCLike.inner_apply, conj_trivial, mul_one]
  change RKHS.kernel (EuclideanSpace ℝ (Fin p)) s t 1 = _
  calc RKHS.kernel (EuclideanSpace ℝ (Fin p)) s t 1
      = ⟪RKHS.kernel (EuclideanSpace ℝ (Fin p)) s t 1, (1 : ℝ)⟫_ℝ := by simp
    _ = ⟪RKHS.kerFun (EuclideanSpace ℝ (Fin p)) t 1,
          RKHS.kerFun (EuclideanSpace ℝ (Fin p)) s 1⟫_ℝ :=
        RKHS.kernel_inner (EuclideanSpace ℝ (Fin p)) s t 1 1
    _ = τ ^ 2 * ⟪fixedEffectsVec X s, fixedEffectsVec X t⟫_ℝ := by
        rw [hker t, hker s, real_inner_smul_left, real_inner_smul_right, real_inner_comm,
          ← mul_assoc, ← sq]

omit [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
/-- Function-space characterization of the marginalized RKHS $\mathcal{H}_{K_\tau}$: for
`0 < τ` and injective `X`, a function `f : Ω → ℝ` lies in `H_{K_τ}` if and only if
`f = g + X β` for some `g : H_K` and `β : EuclideanSpace ℝ (Fin p)`. -/
theorem exists_coe_eq_marginalizedKernel_iff
    {H_K H_Kτ : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
    [RKHS ℝ H_K Ω ℝ] [NormedAddCommGroup H_Kτ] [InnerProductSpace ℝ H_Kτ] [CompleteSpace H_Kτ]
    [RKHS ℝ H_Kτ Ω ℝ]
    (k : C(Ω × Ω, ℝ)) (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) {τ : ℝ} (hτ : 0 < τ)
    (hX : Function.Injective X)
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hkτ_eq : ∀ s t, RKHS.kernel H_Kτ s t 1 = marginalizedKernel k X τ (s, t))
    (f : Ω → ℝ) :
    (∃ f_τ : H_Kτ, ⇑f_τ = f) ↔
      ∃ (g : H_K) (β : EuclideanSpace ℝ (Fin p)), ∀ s, f s = g s + X β s := by
  let : RKHS ℝ (EuclideanSpace ℝ (Fin p)) Ω ℝ := scaledFixedEffectsRKHS X hX hτ
  have hker :
      RKHS.kernel H_Kτ = RKHS.kernel (RKHS.Add'.sumSpace H_K (EuclideanSpace ℝ (Fin p))) := by
    ext s t
    rw [hkτ_eq s t, RKHS.Add'.kernel_sum_eq_sum_of_kernel, Matrix.add_apply, add_apply, hk_eq s t,
      kernel_scaledFixedEffectsRKHS X hX hτ s t, marginalizedKernel_apply]
  let eqv : H_Kτ ≃ₗᵢ[ℝ] RKHS.Add'.sumSpace H_K (EuclideanSpace ℝ (Fin p)) := RKHS.equiv hker
  have hsum_iff : (∃ f_τ : H_Kτ, ⇑f_τ = f) ↔
      ∃ f_s : RKHS.Add'.sumSpace H_K (EuclideanSpace ℝ (Fin p)), ⇑f_s = f := by
    constructor
    · rintro ⟨f_τ, rfl⟩
      exact ⟨eqv f_τ, RKHS.coe_equiv hker f_τ⟩
    · rintro ⟨f_s, rfl⟩
      refine ⟨eqv.symm f_s, ?_⟩
      have h1 := RKHS.coe_equiv hker (eqv.symm f_s)
      rw [eqv.apply_symm_apply] at h1
      exact h1.symm
  rw [hsum_iff, RKHS.Add'.exists_coe_eq_sumSpace_iff]
  constructor
  · rintro ⟨g, βE, rfl⟩
    refine ⟨g, τ • βE, fun s ↦ ?_⟩
    change g s + τ * X βE s = g s + X (τ • βE) s
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  · rintro ⟨g, β, hf⟩
    refine ⟨g, τ⁻¹ • β, funext fun s ↦ ?_⟩
    change f s = g s + τ * X (τ⁻¹ • β) s
    rw [hf s, map_smul, ContinuousMap.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hτ.ne', one_mul]

omit [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
/-- **Marginalized RKHS variational squared-norm identity**: for `0 < τ`, injective `X`, and
`f_τ : H_{K_τ}`, `‖f_τ‖ ^ 2` equals the infimum of `‖g‖ ^ 2 + (1 / τ ^ 2) * ‖β‖ ^ 2` over all
decompositions `f_τ = g + X β` with `g : H_K` and `β : EuclideanSpace ℝ (Fin p)`. -/
theorem norm_sq_marginalizedKernel_eq_sInf
    {H_K H_Kτ : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
    [RKHS ℝ H_K Ω ℝ] [NormedAddCommGroup H_Kτ] [InnerProductSpace ℝ H_Kτ] [CompleteSpace H_Kτ]
    [RKHS ℝ H_Kτ Ω ℝ]
    (k : C(Ω × Ω, ℝ)) (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) {τ : ℝ} (hτ : 0 < τ)
    (hX : Function.Injective X)
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hkτ_eq : ∀ s t, RKHS.kernel H_Kτ s t 1 = marginalizedKernel k X τ (s, t))
    (f_τ : H_Kτ) :
    ‖f_τ‖ ^ 2 = sInf {r : ℝ | ∃ (g : H_K) (β : EuclideanSpace ℝ (Fin p)),
      (∀ s, f_τ s = g s + X β s) ∧ r = ‖g‖ ^ 2 + (1 / τ ^ 2) * ‖β‖ ^ 2} := by
  let : RKHS ℝ (EuclideanSpace ℝ (Fin p)) Ω ℝ := scaledFixedEffectsRKHS X hX hτ
  have hker :
      RKHS.kernel H_Kτ = RKHS.kernel (RKHS.Add'.sumSpace H_K (EuclideanSpace ℝ (Fin p))) := by
    ext s t
    rw [hkτ_eq s t, RKHS.Add'.kernel_sum_eq_sum_of_kernel, Matrix.add_apply, add_apply, hk_eq s t,
      kernel_scaledFixedEffectsRKHS X hX hτ s t, marginalizedKernel_apply]
  let eqv : H_Kτ ≃ₗᵢ[ℝ] RKHS.Add'.sumSpace H_K (EuclideanSpace ℝ (Fin p)) := RKHS.equiv hker
  have hcoe : ∀ s, (eqv f_τ) s = f_τ s := fun s ↦ congrFun (RKHS.coe_equiv hker f_τ) s
  rw [← eqv.norm_map f_τ, RKHS.Add'.norm_sq_sumSpace_eq_sInf (eqv f_τ)]
  congr 1
  ext r
  constructor
  · rintro ⟨g, βE, hdec, rfl⟩
    refine ⟨g, τ • βE, fun s ↦ ?_, ?_⟩
    · have hs := (hcoe s).symm.trans (hdec s)
      change f_τ s = g s + τ * X βE s at hs
      rw [hs, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ, mul_pow]
      have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
      field_simp
  · rintro ⟨g, β, hdec, rfl⟩
    refine ⟨g, τ⁻¹ • β, fun s ↦ ?_, ?_⟩
    · rw [hcoe s, hdec s]
      change g s + X β s = g s + τ * X (τ⁻¹ • β) s
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hτ.ne', one_mul]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ), mul_pow]
      have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
      field_simp

/-- Function-space equality between `H_{K_τ}` and any RKHS `H_{R_τ}` with equivalent kernel
`equivKernelZeroCont c γ (marginalizedKernel k X τ) ...`. -/
theorem exists_coe_eq_equivKernelZeroCont_marginalized_iff
    {H_Kτ H_Rτ : Type*} [NormedAddCommGroup H_Kτ] [InnerProductSpace ℝ H_Kτ] [CompleteSpace H_Kτ]
    [RKHS ℝ H_Kτ Ω ℝ] [NormedAddCommGroup H_Rτ] [InnerProductSpace ℝ H_Rτ] [CompleteSpace H_Rτ]
    [RKHS ℝ H_Rτ Ω ℝ]
    (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (τ : ℝ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hc : 0 < c) (hγ : 0 < γ)
    (hkτ_eq : ∀ s t, RKHS.kernel H_Kτ s t 1 = marginalizedKernel k X τ (s, t))
    (hrτ_eq : ∀ s t, RKHS.kernel H_Rτ s t 1 =
      equivKernelZeroCont c γ (marginalizedKernel k X τ) (marginalizedKernel_posSemidef hk X τ)
        μ hc hγ (s, t))
    (f : Ω → ℝ) :
    (∃ u : H_Rτ, ⇑u = f) ↔ (∃ f_τ : H_Kτ, ⇑f_τ = f) :=
  exists_coe_eq_equivKernelZeroCont_iff c γ (marginalizedKernel k X τ)
    (marginalizedKernel_posSemidef hk X τ) μ hc hγ hkτ_eq hrτ_eq f

/-- **Finite-$\tau$ marginalized quadratic-form equivalence**: for `0 < c`, `0 < γ`, and
functions `u : H_{R_τ}`, `f_τ : H_{K_τ}` agreeing pointwise on `Ω`,
`(c / 2) * ‖rkhsToLpCLM μ hkτ_eq f_τ‖ ^ 2 + (γ / 2) * ‖f_τ‖ ^ 2 = (1 / 2) * ‖u‖ ^ 2`. -/
theorem quadratic_form_equivKernelZeroCont_marginalized
    {H_Kτ H_Rτ : Type*} [NormedAddCommGroup H_Kτ] [InnerProductSpace ℝ H_Kτ] [CompleteSpace H_Kτ]
    [RKHS ℝ H_Kτ Ω ℝ] [NormedAddCommGroup H_Rτ] [InnerProductSpace ℝ H_Rτ] [CompleteSpace H_Rτ]
    [RKHS ℝ H_Rτ Ω ℝ]
    (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (τ : ℝ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hc : 0 < c) (hγ : 0 < γ)
    (hkτ_eq : ∀ s t, RKHS.kernel H_Kτ s t 1 = marginalizedKernel k X τ (s, t))
    (hrτ_eq : ∀ s t, RKHS.kernel H_Rτ s t 1 =
      equivKernelZeroCont c γ (marginalizedKernel k X τ) (marginalizedKernel_posSemidef hk X τ)
        μ hc hγ (s, t))
    {u : H_Rτ} {f_τ : H_Kτ} (hfg : ∀ s, u s = f_τ s) :
    (c / 2) * ‖rkhsToLpCLM (H_K := H_Kτ) μ hkτ_eq f_τ‖ ^ 2 + (γ / 2) * ‖f_τ‖ ^ 2 =
      (1 / 2) * ‖u‖ ^ 2 := by
  have hsq := norm_sq_equivKernelZeroCont_eq c γ (marginalizedKernel k X τ)
    (marginalizedKernel_posSemidef hk X τ) μ hc hγ hkτ_eq hrτ_eq hfg
  linarith

end MarginalizedIntegralAndNorm

end

end

end Papers.arxiv_2608_17908
