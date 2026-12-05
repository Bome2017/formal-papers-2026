module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2604_20287.Integrability

/-!
# Distributional Curl-Freeness `(H1)`

This module formalizes condition `(H1)` (`IsCurlFreeOff`) of Scardia and Tolotti
(`arXiv:2604.20287`, Section 2.3):
- `isCurlFreeOff_dislocationStrainGen`: distributional curl-freeness of `dislocationStrainGen`
  off `singularSetGen`, proved by splitting test functions across `coreUnionGen` and a smooth
  three-strip partition of unity, integrating by parts along horizontal and vertical slices of
  `globalDeformGen` on `middleStripGen`, and applying symmetry of mixed second derivatives.

## Main declarations

* `frontier_coreUnionGen_subset_rawSingularSetGen`: inclusion `frontier(coreUnionGen) ⊆ S_raw`.
* `isCurlFreeOff_dislocationStrainGen`: verification of `(H1)` (`IsCurlFreeOff`).

## Source correspondence

* `main.tex`, Section 2.3 (Eq. (13)).
-/

public section

namespace Papers.arxiv_2604_20287

open MeasureTheory Set Filter
open scoped ENNReal Matrix Topology ContDiff

/-! ### Measure-Preserving Coordinate Helpers and Derivative Calculus -/

private noncomputable def prodMeasEquivEuclidean : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodMeasEquivEuclidean_apply (p : ℝ × ℝ) :
    prodMeasEquivEuclidean p = mkVec p.1 p.2 := by
  ext <;> rfl

private lemma measurePreserving_mkVec :
    MeasurePreserving (fun p : ℝ × ℝ ↦ mkVec p.1 p.2) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_finTwoArrow (α := ℝ)).symm
  have heq : (fun p : ℝ × ℝ ↦ mkVec p.1 p.2) = prodMeasEquivEuclidean :=
    funext fun p ↦ (prodMeasEquivEuclidean_apply p).symm
  rw [heq]
  exact h1.comp h2

private lemma integral_euclidean_eq_prod (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f x = ∫ p : ℝ × ℝ, f (mkVec p.1 p.2) ∂(volume.prod volume) := by
  have heq : (fun p : ℝ × ℝ ↦ f (mkVec p.1 p.2)) = fun p ↦ f (prodMeasEquivEuclidean p) :=
    funext fun p ↦ by rw [prodMeasEquivEuclidean_apply]
  have hmp : MeasurePreserving prodMeasEquivEuclidean (volume.prod volume) volume := by
    convert measurePreserving_mkVec using 1
    funext p; exact prodMeasEquivEuclidean_apply p
  rw [heq]
  exact (hmp.integral_comp prodMeasEquivEuclidean.measurableEmbedding f).symm

private lemma integrable_euclidean_iff_prod {f : EuclideanSpace ℝ (Fin 2) → ℝ} :
    Integrable f volume ↔ Integrable (fun p : ℝ × ℝ ↦ f (mkVec p.1 p.2)) (volume.prod volume) := by
  have heq : (fun p : ℝ × ℝ ↦ f (mkVec p.1 p.2)) = f ∘ prodMeasEquivEuclidean :=
    funext fun p ↦ by dsimp [Function.comp]; rw [prodMeasEquivEuclidean_apply]
  have hmp : MeasurePreserving prodMeasEquivEuclidean (volume.prod volume) volume := by
    convert measurePreserving_mkVec using 1
    funext p; exact prodMeasEquivEuclidean_apply p
  rw [heq]
  exact (hmp.integrable_comp_emb prodMeasEquivEuclidean.measurableEmbedding).symm

private lemma contDiff_partial_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ φ x e₁) :=
  (hφ.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_partial_one {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ φ x e₂) :=
  (hφ.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_mixed_zero_one {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (fderiv ℝ φ) x e₁ e₂) :=
  (((hφ.fderiv_right le_rfl).fderiv_right le_rfl).clm_apply contDiff_const).clm_apply contDiff_const

private lemma hasDerivAt_line_zero {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ ∞ g) (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ g (mkVec t x₁)) (fderiv ℝ g (mkVec x₀ x₁) e₁) x₀ := by
  have hline : HasDerivAt (fun t : ℝ ↦ mkVec t x₁) e₁ x₀ := by
    have heq : (fun t : ℝ ↦ mkVec t x₁) = fun t ↦ t • e₁ + mkVec 0 x₁ := by
      funext t; ext <;> simp
    rw [heq]
    simpa using ((hasDerivAt_id x₀).smul_const e₁).add_const (mkVec 0 x₁)
  exact (hg.differentiable (by simp) (mkVec x₀ x₁)).hasFDerivAt.comp_hasDerivAt x₀ hline

private lemma hasDerivAt_line_one {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ ∞ g) (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ g (mkVec x₀ t)) (fderiv ℝ g (mkVec x₀ x₁) e₂) x₁ := by
  have hline : HasDerivAt (fun t : ℝ ↦ mkVec x₀ t) e₂ x₁ := by
    have heq : (fun t : ℝ ↦ mkVec x₀ t) = fun t ↦ t • e₂ + mkVec x₀ 0 := by
      funext t; ext <;> simp
    rw [heq]
    simpa using ((hasDerivAt_id x₁).smul_const e₂).add_const (mkVec x₀ 0)
  exact (hg.differentiable (by simp) (mkVec x₀ x₁)).hasFDerivAt.comp_hasDerivAt x₁ hline

/-! ### Constant-Strain Curl Vanishing and Three-Strip Partition of Unity -/

private lemma fderiv2_eq_zero_of_notMem_tsupport
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ tsupport φ) :
    fderiv ℝ (fderiv ℝ φ) x = 0 := by
  have hfd1 : fderiv ℝ φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with z hz
    rw [Filter.EventuallyEq.fderiv_eq (notMem_tsupport_iff_eventuallyEq.mp hz)]; simp
  rw [Filter.EventuallyEq.fderiv_eq hfd1]; simp

private lemma integral_const_mat_curl_test_eq_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    {L : ℝ} (hL : 0 < L) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (htsupp : tsupport ψ ⊆ interior (crystalDomain L)) (r : Fin 2) :
    ∫ x in crystalDomain L, (A r 0 * fderiv ℝ ψ x e₂ - A r 1 * fderiv ℝ ψ x e₁) = 0 := by
  have hsub_Ω : tsupport ψ ⊆ crystalDomain L := htsupp.trans interior_subset
  have hzero_out : ∀ x ∉ crystalDomain L,
      A r 0 * fderiv ℝ ψ x e₂ - A r 1 * fderiv ℝ ψ x e₁ = 0 := by
    intro x hx
    have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsub_Ω h)
    have hfd : fderiv ℝ ψ x = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
    simp [hfd]
  have hsupp_Ω : Function.support
      (fun x ↦ A r 0 * fderiv ℝ ψ x e₂ - A r 1 * fderiv ℝ ψ x e₁) ⊆ crystalDomain L :=
    fun x hx ↦ by_contra fun hnot ↦ hx (hzero_out x hnot)
  rw [← integral_indicator (isClosed_crystalDomain L).measurableSet,
    Set.indicator_eq_self.mpr hsupp_Ω]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      A r 0 * fderiv ℝ ψ (mkVec p.1 p.2) e₂ - A r 1 * fderiv ℝ ψ (mkVec p.1 p.2) e₁)
      (volume.prod volume) := by
    rw [← integrable_euclidean_iff_prod
      (f := fun x ↦ A r 0 * fderiv ℝ ψ x e₂ - A r 1 * fderiv ℝ ψ x e₁)]
    have hc : Continuous fun x ↦ A r 0 * fderiv ℝ ψ x e₂ - A r 1 * fderiv ℝ ψ x e₁ :=
      (continuous_const.mul (contDiff_partial_one hψ).continuous).sub
        (continuous_const.mul (contDiff_partial_zero hψ).continuous)
    have hcs : HasCompactSupport fun x ↦ A r 0 * fderiv ℝ ψ x e₂ - A r 1 * fderiv ℝ ψ x e₁ := by
      refine hsupp.mono' ?_
      intro x hx
      by_contra hnot
      have hfd : fderiv ℝ ψ x = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq (notMem_tsupport_iff_eventuallyEq.mp hnot)]; simp
      exact hx (by simp [hfd])
    exact hc.integrable_of_hasCompactSupport hcs
  have hmk_left : ∀ x₁ : ℝ, Continuous (fun x₀ ↦ mkVec x₀ x₁) := by
    intro x₁
    have heq : (fun x₀ ↦ mkVec x₀ x₁) = fun x₀ ↦ x₀ • e₁ + mkVec 0 x₁ := by
      funext x₀; ext <;> simp
    rw [heq]; fun_prop
  have hmk_right : ∀ x₀ : ℝ, Continuous (fun x₁ ↦ mkVec x₀ x₁) := by
    intro x₀
    have heq : (fun x₁ ↦ mkVec x₀ x₁) = fun x₁ ↦ x₁ • e₂ + mkVec x₀ 0 := by
      funext x₁; ext <;> simp
    rw [heq]; fun_prop
  rw [integral_euclidean_eq_prod, integral_prod _ hint_prod]
  have hinner : ∀ x₀ : ℝ,
      (∫ x₁ : ℝ, A r 0 * fderiv ℝ ψ (mkVec x₀ x₁) e₂ - A r 1 * fderiv ℝ ψ (mkVec x₀ x₁) e₁) =
        -(A r 1 * ∫ x₁ : ℝ, fderiv ℝ ψ (mkVec x₀ x₁) e₁) := by
    intro x₀
    have hc1 : Continuous fun x₁ ↦ fderiv ℝ ψ (mkVec x₀ x₁) e₂ :=
      (contDiff_partial_one hψ).continuous.comp (hmk_right x₀)
    have hc2 : Continuous fun x₁ ↦ fderiv ℝ ψ (mkVec x₀ x₁) e₁ :=
      (contDiff_partial_zero hψ).continuous.comp (hmk_right x₀)
    have hvanish : ∀ x₁ : ℝ, x₁ ∉ Icc (-2 * L) 0 → ψ (mkVec x₀ x₁) = 0 := by
      intro x₁ hx₁
      by_contra hne
      have hmem : mkVec x₀ x₁ ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.mpr hne)
      have hΩ := mem_crystalDomain_iff.mp (hsub_Ω hmem)
      exact hx₁ ⟨hΩ.2.2.1, hΩ.2.2.2⟩
    have hcs1 : HasCompactSupport fun x₁ ↦ fderiv ℝ ψ (mkVec x₀ x₁) e₂ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2 * L) (b := 0)) ?_
      intro x₁ hx₁
      by_contra hnot
      have hev : (fun t ↦ ψ (mkVec x₀ t)) =ᶠ[𝓝 x₁] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with t ht
        exact hvanish t ht
      have hd : deriv (fun t ↦ ψ (mkVec x₀ t)) x₁ = 0 := by
        rw [Filter.EventuallyEq.deriv_eq hev]; simp
      rw [(hasDerivAt_line_one hψ x₀ x₁).deriv] at hd
      exact hx₁ hd
    have hcs2 : HasCompactSupport fun x₁ ↦ fderiv ℝ ψ (mkVec x₀ x₁) e₁ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2 * L) (b := 0)) ?_
      intro x₁ hx₁
      by_contra hnot
      have hnot_Ω : mkVec x₀ x₁ ∉ crystalDomain L := fun hΩ ↦
        hnot ⟨(mem_crystalDomain_iff.mp hΩ).2.2.1, (mem_crystalDomain_iff.mp hΩ).2.2.2⟩
      have hev : ψ =ᶠ[𝓝 (mkVec x₀ x₁)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot_Ω (hsub_Ω h)
      have hfd : fderiv ℝ ψ (mkVec x₀ x₁) = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
      exact hx₁ (by simp [hfd])
    have hi1 : Integrable (fun x₁ ↦ A r 0 * fderiv ℝ ψ (mkVec x₀ x₁) e₂) volume :=
      (continuous_const.mul hc1).integrable_of_hasCompactSupport hcs1.mul_left
    have hi2 : Integrable (fun x₁ ↦ A r 1 * fderiv ℝ ψ (mkVec x₀ x₁) e₁) volume :=
      (continuous_const.mul hc2).integrable_of_hasCompactSupport hcs2.mul_left
    rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
    have hftc : ∫ x₁ : ℝ, fderiv ℝ ψ (mkVec x₀ x₁) e₂ = 0 := by
      have hsupp_sub : Function.support (fun x₁ ↦ fderiv ℝ ψ (mkVec x₀ x₁) e₂) ⊆
          Ioc (-2 * L - 1) 1 := by
        intro x₁ hx₁
        by_contra hnot
        have hnot2 : x₁ ∉ Icc (-2 * L) 0 := fun h ↦ hnot ⟨by linarith [h.1], by linarith [h.2]⟩
        have hev : (fun t ↦ ψ (mkVec x₀ t)) =ᶠ[𝓝 x₁] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot2] with t ht
          exact hvanish t ht
        have hd : deriv (fun t ↦ ψ (mkVec x₀ t)) x₁ = 0 := by
          rw [Filter.EventuallyEq.deriv_eq hev]; simp
        rw [(hasDerivAt_line_one hψ x₀ x₁).deriv] at hd
        exact hx₁ hd
      have hderiv_eq : (fun t ↦ fderiv ℝ ψ (mkVec x₀ t) e₂) =
          deriv (fun t ↦ ψ (mkVec x₀ t)) :=
        funext fun t ↦ (hasDerivAt_line_one hψ x₀ t).deriv.symm
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x₁ hx₁ ↦ Function.notMem_support.mp fun h ↦ hx₁ (hsupp_sub h)),
        ← intervalIntegral.integral_of_le (by linarith), hderiv_eq]
      obtain ⟨C1, hC1⟩ := (isCompact_uIcc (a := -2 * L - 1) (b := 1)).exists_bound_of_continuousOn
        hc1.continuousOn
      let K1 : NNReal := Real.toNNReal (max C1 0)
      have hψ1_lip : LipschitzOnWith K1 (fun t ↦ ψ (mkVec x₀ t)) (uIcc (-2 * L - 1) 1) :=
        (convex_uIcc _ _).lipschitzOnWith_of_nnNorm_deriv_le
          (fun t _ ↦ (hasDerivAt_line_one hψ x₀ t).differentiableAt)
          (fun t ht ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm, ← hderiv_eq]
            exact le_trans (hC1 t ht) (le_trans (le_max_left _ _)
              (le_of_eq (Real.coe_toNNReal _ (le_max_right _ _)).symm)))
      have hftc1 := hψ1_lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
      rw [hftc1, hvanish 1 (by simp), hvanish (-2 * L - 1) (by simp)]
      ring
    rw [hftc, mul_zero, zero_sub]
  simp_rw [hinner]
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ ψ (mkVec p.1 p.2) e₁) (volume.prod volume) := by
    rw [← integrable_euclidean_iff_prod (f := fun x ↦ fderiv ℝ ψ x e₁)]
    refine (contDiff_partial_zero hψ).continuous.integrable_of_hasCompactSupport (hsupp.mono' ?_)
    intro x hx
    by_contra hnot
    have hfd : fderiv ℝ ψ x = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (notMem_tsupport_iff_eventuallyEq.mp hnot)]; simp
    exact hx (by simp [hfd])
  rw [integral_neg, integral_const_mul, ← integral_prod _ hint2, integral_prod_symm _ hint2]
  have hinner2 : ∀ x₁ : ℝ, ∫ x₀ : ℝ, fderiv ℝ ψ (mkVec x₀ x₁) e₁ = 0 := by
    intro x₁
    have hc : Continuous fun x₀ ↦ fderiv ℝ ψ (mkVec x₀ x₁) e₁ :=
      (contDiff_partial_zero hψ).continuous.comp (hmk_left x₁)
    have hvanish : ∀ x₀ : ℝ, x₀ ∉ Icc (-L) L → ψ (mkVec x₀ x₁) = 0 := by
      intro x₀ hx₀
      by_contra hne
      have hmem : mkVec x₀ x₁ ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.mpr hne)
      have hΩ := mem_crystalDomain_iff.mp (hsub_Ω hmem)
      exact hx₀ ⟨hΩ.1, hΩ.2.1⟩
    have hsupp_sub : Function.support (fun x₀ ↦ fderiv ℝ ψ (mkVec x₀ x₁) e₁) ⊆
        Ioc (-L - 1) (L + 1) := by
      intro x₀ hx₀
      by_contra hnot
      have hnot2 : x₀ ∉ Icc (-L) L := fun h ↦ hnot ⟨by linarith [h.1], by linarith [h.2]⟩
      have hev : (fun t ↦ ψ (mkVec t x₁)) =ᶠ[𝓝 x₀] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot2] with t ht
        exact hvanish t ht
      have hd : deriv (fun t ↦ ψ (mkVec t x₁)) x₀ = 0 := by
        rw [Filter.EventuallyEq.deriv_eq hev]; simp
      rw [(hasDerivAt_line_zero hψ x₀ x₁).deriv] at hd
      exact hx₀ hd
    have hderiv_eq : (fun t ↦ fderiv ℝ ψ (mkVec t x₁) e₁) =
        deriv (fun t ↦ ψ (mkVec t x₁)) :=
      funext fun t ↦ (hasDerivAt_line_zero hψ t x₁).deriv.symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x₀ hx₀ ↦ Function.notMem_support.mp fun h ↦ hx₀ (hsupp_sub h)),
      ← intervalIntegral.integral_of_le (by linarith), hderiv_eq]
    obtain ⟨C0, hC0⟩ := (isCompact_uIcc (a := -L - 1) (b := L + 1)).exists_bound_of_continuousOn
      hc.continuousOn
    let K0 : NNReal := Real.toNNReal (max C0 0)
    have hψ0_lip : LipschitzOnWith K0 (fun t ↦ ψ (mkVec t x₁)) (uIcc (-L - 1) (L + 1)) :=
      (convex_uIcc _ _).lipschitzOnWith_of_nnNorm_deriv_le
        (fun t _ ↦ (hasDerivAt_line_zero hψ t x₁).differentiableAt)
        (fun t ht ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, ← hderiv_eq]
          exact le_trans (hC0 t ht) (le_trans (le_max_left _ _)
            (le_of_eq (Real.coe_toNNReal _ (le_max_right _ _)).symm)))
    have hftc0 := hψ0_lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [hftc0, hvanish (L + 1) (by simp), hvanish (-L - 1) (by simp)]
    ring
  simp [hinner2]

private lemma exists_strip_partition_of_unity {r₁ r₂ r₀₁ r₀₂ : ℝ}
    (hr01 : 0 < r₀₁) (hr1 : r₀₁ < r₁)
    (hr02 : 0 < r₀₂) (hr2 : r₀₂ < r₂) :
    ∃ χL χM χR : ℝ → ℝ,
      ContDiff ℝ ∞ χL ∧ ContDiff ℝ ∞ χM ∧ ContDiff ℝ ∞ χR ∧
      (∀ t, χL t + χM t + χR t = 1) ∧
      (∀ t, χL t ≠ 0 → t < -r₁ + 3 * r₀₁ / 4) ∧
      (∀ t, χM t ≠ 0 → -r₁ + r₀₁ / 4 < t ∧ t < r₂ - r₀₂ / 4) ∧
      (∀ t, χR t ≠ 0 → r₂ - 3 * r₀₂ / 4 < t) := by
  let χL : ℝ → ℝ := fun t ↦ Real.smoothTransition (((-r₁ + 3 * r₀₁ / 4) - t) / (r₀₁ / 2))
  let χR : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - (r₂ - 3 * r₀₂ / 4)) / (r₀₂ / 2))
  let χM : ℝ → ℝ := fun t ↦ 1 - χL t - χR t
  have hr01_half : 0 < r₀₁ / 2 := half_pos hr01
  have hr02_half : 0 < r₀₂ / 2 := half_pos hr02
  have hχL : ContDiff ℝ ∞ χL :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const (r₀₁ / 2))
  have hχR : ContDiff ℝ ∞ χR :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (r₀₂ / 2))
  have hχM : ContDiff ℝ ∞ χM := (contDiff_const.sub hχL).sub hχR
  refine ⟨χL, χM, χR, hχL, hχM, hχR, fun t ↦ by dsimp [χM]; ring, ?_, ?_, ?_⟩
  · intro t ht
    by_contra hge
    have hnonpos : ((-r₁ + 3 * r₀₁ / 4) - t) / (r₀₁ / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hr01_half)
    exact ht (Real.smoothTransition.zero_of_nonpos hnonpos)
  · intro t ht
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hL1 : χL t = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div hr01_half).mpr (by linarith))
      have hR0 : χR t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hr02_half))
      exact ht (by dsimp [χM]; linarith)
    · by_contra hge
      have hR1 : χR t = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div hr02_half).mpr (by linarith))
      have hL0 : χL t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hr01_half))
      exact ht (by dsimp [χM]; linarith)
  · intro t ht
    by_contra hle
    have hnonpos : (t - (r₂ - 3 * r₀₂ / 4)) / (r₀₂ / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hr02_half)
    exact ht (Real.smoothTransition.zero_of_nonpos hnonpos)

/-! ### Horizontal and Vertical Integration by Parts on `middleStripGen` -/

private lemma middleStrip_ibp_horiz
    {L τ lam eps θ r₁ r₂ : ℝ} {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hcompat : (τ * eps / r₁) • b₁ + (τ * eps / r₂) • b₂ = (4 * Real.sin θ) • e₁)
    (r : Fin 2) {x₁ a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, mkVec t x₁ ∈ middleStripGen L lam eps r₁ r₂)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hga : g a = 0) (hgb : g b = 0) :
    (∫ t in a..b,
      dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (mkVec t x₁) r 0 * g t) =
    -(∫ t in a..b,
      globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ (mkVec t x₁) r * deriv g t) := by
  classical
  rcases exists_middleStrip_finite_closed_cover (L := L) (τ := τ) (lam := lam) (eps := eps)
      (θ := θ) (r₁ := r₁) (r₂ := r₂) (b₁ := b₁) (b₂ := b₂) hL hcore hle₁ hle₂ hcompat with
    ⟨m, P, A, c, hclosed, haff, hcover⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ mkVec t x₁
  have hγ_lip : LipschitzWith 1 γ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    have hd : dist (γ s) (γ t) = dist s t := by
      have hsq : ‖γ s - γ t‖ ^ 2 = (s - t) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [γ, Real.norm_eq_abs, sq_abs]
      rw [← sq_abs (s - t)] at hsq
      rw [dist_eq_norm, Real.dist_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    simp [hd]
  let E : Fin m → Set ℝ := fun j ↦ γ ⁻¹' P j ∩ Icc a b
  have hE_closed : ∀ j ∈ (Finset.univ : Finset (Fin m)), IsClosed (E j) := fun j _ ↦
    ((hclosed j).preimage hγ_lip.continuous).inter isClosed_Icc
  have hE_cover : Icc a b ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin m)), E j := fun t ht ↦ by
    rcases hcover (γ t) (hseg t ht) with ⟨j, hP, _⟩
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hP, ht⟩
  let u1 : ℝ → ℝ := fun t ↦ globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) r
  let M : NNReal := Finset.univ.sup fun j : Fin m ↦ ‖A j r 0‖₊ + ‖A j r 1‖₊
  have hu1_lip : LipschitzOnWith M u1 (Icc a b) := by
    refine lipschitzOnWith_Icc_of_finite_closed_cover hE_cover hE_closed ?_
    intro j _ s hs t ht hsI htI
    have hgr_eq : ∀ z, (matMulVec (A j) z + c j) r = A j r 0 * z 0 + A j r 1 * z 1 + c j r :=
      fun z ↦ by fin_cases r <;> simp
    have hgs : u1 s = A j r 0 * s + A j r 1 * x₁ + c j r := by
      dsimp only [u1, γ]; rw [haff j (mkVec s x₁) ⟨hs.1, hseg s hsI⟩, hgr_eq]; simp
    have hgt : u1 t = A j r 0 * t + A j r 1 * x₁ + c j r := by
      dsimp only [u1, γ]; rw [haff j (mkVec t x₁) ⟨ht.1, hseg t htI⟩, hgr_eq]; simp
    have hM : (‖A j r 0‖₊ + ‖A j r 1‖₊ : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun k : Fin m ↦ ‖A k r 0‖₊ + ‖A k r 1‖₊)
        (Finset.mem_univ j))
    calc dist (u1 s) (u1 t) = |A j r 0 * (s - t)| := by rw [Real.dist_eq, hgs, hgt]; ring_nf
      _ = |A j r 0| * dist s t := by rw [abs_mul, Real.dist_eq]
      _ ≤ (‖A j r 0‖₊ + ‖A j r 1‖₊ : ℝ) * dist s t := by
          simp only [coe_nnNorm, Real.norm_eq_abs]
          nlinarith [abs_nonneg (A j r 1), dist_nonneg (x := s) (y := t)]
      _ ≤ (M : ℝ) * dist s t := mul_le_mul_of_nonneg_right hM dist_nonneg
  have hu1_ac : AbsolutelyContinuousOnInterval u1 a b :=
    (uIcc_of_le hab ▸ hu1_lip).absolutelyContinuousOnInterval
  have hg_deriv_cont : Continuous (deriv g) := by
    have heq : deriv g = fun x ↦ fderiv ℝ g x 1 :=
      funext fun x ↦ ((hg.differentiable (by simp) x).hasFDerivAt.hasDerivAt).deriv
    rw [heq]
    exact (((hg.fderiv_right (m := ∞)) le_rfl).clm_apply contDiff_const).continuous
  obtain ⟨Cg, hCg⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    hg_deriv_cont.continuousOn
  let Kg : NNReal := Real.toNNReal (max Cg 0)
  have hg_lip : LipschitzOnWith Kg g (uIcc a b) :=
    (convex_uIcc a b).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ (hg.differentiable (by simp)).differentiableAt)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact le_trans (hCg x hx) (le_trans (le_max_left _ _)
          (le_of_eq (Real.coe_toNNReal _ (le_max_right _ _)).symm)))
  have hg_ac : AbsolutelyContinuousOnInterval g a b := hg_lip.absolutelyContinuousOnInterval
  have hbad_ae : ∀ᵐ t ∂volume, ∀ j : Fin m, t ∈ E j → AccPt t (𝓟 (E j)) := by
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ j : Fin m, {t ∈ E j | ¬ AccPt t (𝓟 (E j))}) ?_ ?_
    · intro t ht; push Not at ht; rcases ht with ⟨j, htE, hnot⟩
      exact mem_iUnion.mpr ⟨j, htE, hnot⟩
    · exact measure_iUnion_null fun j ↦ (countable_not_accPt (E j)).measure_zero volume
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc a b →
      deriv u1 t = dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) r 0 := by
    filter_upwards [hu1_ac.ae_differentiableAt, hbad_ae] with t hut hacc htI
    have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab ▸ htI)
    have ht_uIcc : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
    rcases hcover (γ t) (hseg t ht_Icc) with ⟨j, hγP, hβA⟩
    let f : ℝ → ℝ := fun s ↦ A j r 0 * s + A j r 1 * x₁ + c j r
    have heq_on : EqOn u1 f (E j) := fun s hs ↦ by
      dsimp only [u1, f, γ]
      rw [haff j (mkVec s x₁) ⟨hs.1, hseg s hs.2⟩]
      fin_cases r <;> simp
    have hfd : HasDerivAt f (A j r 0) t := by
      simpa [f] using (((hasDerivAt_id t).const_mul (A j r 0)).add_const (A j r 1 * x₁)).add_const
        (c j r)
    rw [deriv_eq_of_eqOn_accPt (hut ht_uIcc) hfd.differentiableAt heq_on ⟨hγP, ht_Icc⟩
      (hacc j ⟨hγP, ht_Icc⟩), hfd.deriv, hβA]
  have hibp := hu1_ac.integral_mul_deriv_eq_deriv_mul hg_ac
  rw [hga, hgb, mul_zero, mul_zero, sub_zero] at hibp
  have hcongr : (∫ t in a..b,
      dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) r 0 * g t) =
      ∫ t in a..b, deriv u1 t * g t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with t ht htI
    rw [ht htI]
  rw [hcongr]
  linarith

private lemma middleStrip_ibp_vert
    {L τ lam eps θ r₁ r₂ : ℝ} {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hcompat : (τ * eps / r₁) • b₁ + (τ * eps / r₂) • b₂ = (4 * Real.sin θ) • e₁)
    (r : Fin 2) {x₀ c d : ℝ} (hcd : c ≤ d)
    (hseg : ∀ t ∈ Icc c d, mkVec x₀ t ∈ middleStripGen L lam eps r₁ r₂)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : g c = 0) (hgd : g d = 0) :
    (∫ t in c..d,
      dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (mkVec x₀ t) r 1 * g t) =
    -(∫ t in c..d,
      globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ (mkVec x₀ t) r * deriv g t) := by
  classical
  rcases exists_middleStrip_finite_closed_cover (L := L) (τ := τ) (lam := lam) (eps := eps)
      (θ := θ) (r₁ := r₁) (r₂ := r₂) (b₁ := b₁) (b₂ := b₂) hL hcore hle₁ hle₂ hcompat with
    ⟨m, P, A, c₀, hclosed, haff, hcover⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ mkVec x₀ t
  have hγ_lip : LipschitzWith 1 γ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    have hd : dist (γ s) (γ t) = dist s t := by
      have hsq : ‖γ s - γ t‖ ^ 2 = (s - t) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [γ, Real.norm_eq_abs, sq_abs]
      rw [← sq_abs (s - t)] at hsq
      rw [dist_eq_norm, Real.dist_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    simp [hd]
  let E : Fin m → Set ℝ := fun j ↦ γ ⁻¹' P j ∩ Icc c d
  have hE_closed : ∀ j ∈ (Finset.univ : Finset (Fin m)), IsClosed (E j) := fun j _ ↦
    ((hclosed j).preimage hγ_lip.continuous).inter isClosed_Icc
  have hE_cover : Icc c d ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin m)), E j := fun t ht ↦ by
    rcases hcover (γ t) (hseg t ht) with ⟨j, hP, _⟩
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hP, ht⟩
  let u2 : ℝ → ℝ := fun t ↦ globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) r
  let M : NNReal := Finset.univ.sup fun j : Fin m ↦ ‖A j r 0‖₊ + ‖A j r 1‖₊
  have hu2_lip : LipschitzOnWith M u2 (Icc c d) := by
    refine lipschitzOnWith_Icc_of_finite_closed_cover hE_cover hE_closed ?_
    intro j _ s hs t ht hsI htI
    have hgr_eq : ∀ z, (matMulVec (A j) z + c₀ j) r = A j r 0 * z 0 + A j r 1 * z 1 + c₀ j r :=
      fun z ↦ by fin_cases r <;> simp
    have hgs : u2 s = A j r 0 * x₀ + A j r 1 * s + c₀ j r := by
      dsimp only [u2, γ]; rw [haff j (mkVec x₀ s) ⟨hs.1, hseg s hsI⟩, hgr_eq]; simp
    have hgt : u2 t = A j r 0 * x₀ + A j r 1 * t + c₀ j r := by
      dsimp only [u2, γ]; rw [haff j (mkVec x₀ t) ⟨ht.1, hseg t htI⟩, hgr_eq]; simp
    have hM : (‖A j r 0‖₊ + ‖A j r 1‖₊ : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun k : Fin m ↦ ‖A k r 0‖₊ + ‖A k r 1‖₊)
        (Finset.mem_univ j))
    calc dist (u2 s) (u2 t) = |A j r 1 * (s - t)| := by rw [Real.dist_eq, hgs, hgt]; ring_nf
      _ = |A j r 1| * dist s t := by rw [abs_mul, Real.dist_eq]
      _ ≤ (‖A j r 0‖₊ + ‖A j r 1‖₊ : ℝ) * dist s t := by
          simp only [coe_nnNorm, Real.norm_eq_abs]
          nlinarith [abs_nonneg (A j r 0), dist_nonneg (x := s) (y := t)]
      _ ≤ (M : ℝ) * dist s t := mul_le_mul_of_nonneg_right hM dist_nonneg
  have hu2_ac : AbsolutelyContinuousOnInterval u2 c d :=
    (uIcc_of_le hcd ▸ hu2_lip).absolutelyContinuousOnInterval
  have hg_deriv_cont : Continuous (deriv g) := by
    have heq : deriv g = fun x ↦ fderiv ℝ g x 1 :=
      funext fun x ↦ ((hg.differentiable (by simp) x).hasFDerivAt.hasDerivAt).deriv
    rw [heq]
    exact (((hg.fderiv_right (m := ∞)) le_rfl).clm_apply contDiff_const).continuous
  obtain ⟨Cg, hCg⟩ := (isCompact_uIcc (a := c) (b := d)).exists_bound_of_continuousOn
    hg_deriv_cont.continuousOn
  let Kg : NNReal := Real.toNNReal (max Cg 0)
  have hg_lip : LipschitzOnWith Kg g (uIcc c d) :=
    (convex_uIcc c d).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ (hg.differentiable (by simp)).differentiableAt)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact le_trans (hCg x hx) (le_trans (le_max_left _ _)
          (le_of_eq (Real.coe_toNNReal _ (le_max_right _ _)).symm)))
  have hg_ac : AbsolutelyContinuousOnInterval g c d := hg_lip.absolutelyContinuousOnInterval
  have hbad_ae : ∀ᵐ t ∂volume, ∀ j : Fin m, t ∈ E j → AccPt t (𝓟 (E j)) := by
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ j : Fin m, {t ∈ E j | ¬ AccPt t (𝓟 (E j))}) ?_ ?_
    · intro t ht; push Not at ht; rcases ht with ⟨j, htE, hnot⟩
      exact mem_iUnion.mpr ⟨j, htE, hnot⟩
    · exact measure_iUnion_null fun j ↦ (countable_not_accPt (E j)).measure_zero volume
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc c d →
      deriv u2 t = dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) r 1 := by
    filter_upwards [hu2_ac.ae_differentiableAt, hbad_ae] with t hut hacc htI
    have ht_Icc : t ∈ Icc c d := Ioc_subset_Icc_self (uIoc_of_le hcd ▸ htI)
    have ht_uIcc : t ∈ uIcc c d := by rwa [uIcc_of_le hcd]
    rcases hcover (γ t) (hseg t ht_Icc) with ⟨j, hγP, hβA⟩
    let f : ℝ → ℝ := fun s ↦ A j r 0 * x₀ + A j r 1 * s + c₀ j r
    have heq_on : EqOn u2 f (E j) := fun s hs ↦ by
      dsimp only [u2, f, γ]
      rw [haff j (mkVec x₀ s) ⟨hs.1, hseg s hs.2⟩]
      fin_cases r <;> simp
    have hfd : HasDerivAt f (A j r 1) t := by
      simpa [f] using (((hasDerivAt_id t).const_mul (A j r 1)).const_add (A j r 0 * x₀)).add_const
        (c₀ j r)
    rw [deriv_eq_of_eqOn_accPt (hut ht_uIcc) hfd.differentiableAt heq_on ⟨hγP, ht_Icc⟩
      (hacc j ⟨hγP, ht_Icc⟩), hfd.deriv, hβA]
  have hibp := hu2_ac.integral_mul_deriv_eq_deriv_mul hg_ac
  rw [hgc, hgd, mul_zero, mul_zero, sub_zero] at hibp
  have hcongr : (∫ t in c..d,
      dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ (γ t) r 1 * g t) =
      ∫ t in c..d, deriv u2 t * g t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with t ht htI
    rw [ht htI]
  rw [hcongr]
  linarith

private lemma intervalIntegral_add_of_pairwiseDisjoint_cover {a b : ℝ} (hab : a ≤ b)
    {m : ℕ} {c d : Fin m → ℝ}
    (hcd : ∀ j, c j < d j)
    (hsub : ∀ j, Icc (c j) (d j) ⊆ Icc a b)
    (hdisj : Pairwise (fun j₁ j₂ ↦ Disjoint (Icc (c j₁) (d j₁)) (Icc (c j₂) (d j₂))))
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hsupp : ∀ t ∈ Ioc a b, t ∉ (⋃ j, Ioo (c j) (d j)) → f t = 0) :
    (∫ t in a..b, f t) = ∑ j : Fin m, ∫ t in (c j)..(d j), f t := by
  rw [intervalIntegral.integral_of_le hab]
  have hdisj_ioc : Pairwise (fun j₁ j₂ ↦ Disjoint (Ioc (c j₁) (d j₁)) (Ioc (c j₂) (d j₂))) :=
    fun j₁ j₂ hne ↦ (hdisj hne).mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have heq : (∫ t in Ioc a b, f t) =
      ∫ t in ⋃ j ∈ (Finset.univ : Finset (Fin m)), Ioc (c j) (d j), f t := by
    rw [← integral_indicator measurableSet_Ioc,
      ← integral_indicator (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc)]
    congr 1
    funext t
    by_cases htu : t ∈ ⋃ j ∈ (Finset.univ : Finset (Fin m)), Ioc (c j) (d j)
    · rcases mem_iUnion₂.mp htu with ⟨j, _, htj⟩
      have htab : t ∈ Ioc a b :=
        Ioc_subset_Ioc (hsub j ⟨le_rfl, le_of_lt (hcd j)⟩).1
          (hsub j ⟨le_of_lt (hcd j), le_rfl⟩).2 htj
      have htu' : t ∈ ⋃ j, Ioc (c j) (d j) := mem_iUnion.mpr ⟨j, htj⟩
      simp [htu', htab]
    · simp only [Set.indicator_of_notMem htu]
      by_cases htab : t ∈ Ioc a b
      · rw [Set.indicator_of_mem htab]
        refine hsupp t htab fun htioo ↦ htu ?_
        rcases mem_iUnion.mp htioo with ⟨j, htj⟩
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, Ioo_subset_Ioc_self htj⟩
      · simp [htab]
  rw [heq, integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc)
    (fun j₁ _ j₂ _ hne ↦ hdisj_ioc hne)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_of_le (le_of_lt (hcd j))]
  · intro j _
    refine (hf.mono_set ?_).1
    rw [uIcc_of_le hab, uIcc_of_le (le_of_lt (hcd j))]
    exact hsub j

/-! ### Middle-Strip Curl Vanishing via Fubini and Integration by Parts -/

private lemma integral_middleStrip_curl_eq_zero
    {L τ lam eps θ r₁ r₂ : ℝ} {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hcompat : (τ * eps / r₁) • b₁ + (τ * eps / r₂) • b₂ = (4 * Real.sin θ) • e₁)
    (r : Fin 2) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (htsupp : tsupport φ ⊆ (interior (crystalDomain L) ∩ {x | -r₁ < x 0 ∧ x 0 < r₂}) \
      coreUnionGen L lam eps r₁ r₂) :
    ∫ x in crystalDomain L,
      (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x r 0 * fderiv ℝ φ x e₂ -
        dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x r 1 * fderiv ℝ φ x e₁) = 0 := by
  let β := dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂
  let u := globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂
  have hsub_int : tsupport φ ⊆ interior (crystalDomain L) :=
    htsupp.trans (sdiff_subset.trans inter_subset_left)
  have hsub_Ω : tsupport φ ⊆ crystalDomain L := hsub_int.trans interior_subset
  have hzero_out : ∀ x ∉ crystalDomain L,
      β x r 0 * fderiv ℝ φ x e₂ - β x r 1 * fderiv ℝ φ x e₁ = 0 := by
    intro x hx
    have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsub_Ω h)
    have hfd : fderiv ℝ φ x = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
    simp [hfd]
  have hsupp_Ω : Function.support
      (fun x ↦ β x r 0 * fderiv ℝ φ x e₂ - β x r 1 * fderiv ℝ φ x e₁) ⊆ crystalDomain L :=
    fun x hx ↦ by_contra fun hnot ↦ hx (hzero_out x hnot)
  rw [← integral_indicator (isClosed_crystalDomain L).measurableSet,
    Set.indicator_eq_self.mpr hsupp_Ω, integral_euclidean_eq_prod]
  obtain ⟨Cβ, hCβ_nn, hCβ⟩ := abs_dislocationStrainGen_entry_le (L := L) (τ := τ) (θ := θ) hcore
    hle₁ hle₂ b₁ b₂
  have hu_meas := measurable_globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂
  obtain ⟨Cu, hCu_nn, hCu⟩ := exists_bound_globalDeformGen_on_crystalDomain hL hcore hle₁ hle₂ b₁ b₂
  have hu_coord_le : ∀ (x : EuclideanSpace ℝ (Fin 2)), x ∈ crystalDomain L → |u x r| ≤ Cu :=
    fun x hxΩ ↦ le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u x) r) (hCu x hxΩ)
  have hd2_cont : Continuous fun x ↦ fderiv ℝ φ x e₂ := (contDiff_partial_one hφ).continuous
  have hd1_cont : Continuous fun x ↦ fderiv ℝ φ x e₁ := (contDiff_partial_zero hφ).continuous
  have hd12_cont : Continuous fun x ↦ fderiv ℝ (fderiv ℝ φ) x e₁ e₂ :=
    (contDiff_mixed_zero_one hφ).continuous
  have hsymm_2nd : ∀ x, fderiv ℝ (fderiv ℝ φ) x e₁ e₂ = fderiv ℝ (fderiv ℝ φ) x e₂ e₁ :=
    fun x ↦ ((hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq e₁ e₂
  have hmk_cont : Continuous (fun p : ℝ × ℝ ↦ mkVec p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ mkVec p.1 p.2) = fun p ↦ p.1 • e₁ + p.2 • e₂ := by
      funext p; ext <;> simp
    rw [heq]; fun_prop
  have hmk_left : ∀ x₁ : ℝ, Continuous (fun x₀ ↦ mkVec x₀ x₁) := fun x₁ ↦
    hmk_cont.comp (continuous_id.prodMk continuous_const)
  have hmk_right : ∀ x₀ : ℝ, Continuous (fun x₁ ↦ mkVec x₀ x₁) := fun x₀ ↦
    hmk_cont.comp (continuous_const.prodMk continuous_id)
  have hmk_left_cd : ∀ x₁ : ℝ, ContDiff ℝ ∞ (fun s : ℝ ↦ mkVec s x₁) := fun x₁ ↦ by
    have heq : (fun s : ℝ ↦ mkVec s x₁) = fun s ↦ s • e₁ + x₁ • e₂ := funext fun s ↦ by ext <;> simp
    rw [heq]; fun_prop
  have hmk_right_cd : ∀ x₀ : ℝ, ContDiff ℝ ∞ (fun s : ℝ ↦ mkVec x₀ s) := fun x₀ ↦ by
    have heq : (fun s : ℝ ↦ mkVec x₀ s) = fun s ↦ x₀ • e₁ + s • e₂ := funext fun s ↦ by ext <;> simp
    rw [heq]; fun_prop
  have hrect_compact : IsCompact (Icc (-L) L ×ˢ Icc (-2 * L) 0) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M1', hM1⟩ := hrect_compact.exists_bound_of_continuousOn
    (hd1_cont.comp hmk_cont).continuousOn
  obtain ⟨M2', hM2⟩ := hrect_compact.exists_bound_of_continuousOn
    (hd2_cont.comp hmk_cont).continuousOn
  obtain ⟨M12', hM12⟩ := hrect_compact.exists_bound_of_continuousOn
    (hd12_cont.comp hmk_cont).continuousOn
  let M1 := max M1' 0
  let M2 := max M2' 0
  let M12 := max M12' 0
  have hint_prod1 : Integrable (fun p : ℝ × ℝ ↦
      β (mkVec p.1 p.2) r 0 * fderiv ℝ φ (mkVec p.1 p.2) e₂) (volume.prod volume) := by
    rw [← integrable_euclidean_iff_prod (f := fun x ↦ β x r 0 * fderiv ℝ φ x e₂)]
    have hm0 : Measurable fun x ↦ β x r 0 :=
      measurable_dislocationStrainGen_entry r 0 L τ lam eps θ r₁ r₂ b₁ b₂
    have hfin : volume (crystalDomain L) < ⊤ := (isCompact_crystalDomain L).measure_lt_top
    have : IsFiniteMeasure (volume.restrict (crystalDomain L)) := ⟨by simpa using hfin⟩
    refine (integrableOn_iff_integrable_of_support_subset (s := crystalDomain L)
      (fun x hx ↦ by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot (hsub_Ω h)
        have hfd : fderiv ℝ φ x = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
        exact hx (by simp [hfd]))).mp ?_
    refine Integrable.of_bound (hm0.mul hd2_cont.measurable).aestronglyMeasurable.restrict
      (Cβ * M2) ?_
    filter_upwards [ae_restrict_mem (isClosed_crystalDomain L).measurableSet] with x hxΩ
    have hx := mem_crystalDomain_iff.mp hxΩ
    have hm_eq : mkVec (x 0) (x 1) = x := by ext <;> rfl
    have hb2 : ‖fderiv ℝ φ x e₂‖ ≤ M2 := by
      dsimp only [M2]
      have h2 := hM2 (x 0, x 1) ⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2⟩⟩
      dsimp only [Function.comp_apply] at h2
      rw [hm_eq] at h2
      exact le_trans h2 (le_max_left _ _)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hCβ x r 0) hb2 (norm_nonneg _) hCβ_nn
  have hint_prod2 : Integrable (fun p : ℝ × ℝ ↦
      β (mkVec p.1 p.2) r 1 * fderiv ℝ φ (mkVec p.1 p.2) e₁) (volume.prod volume) := by
    rw [← integrable_euclidean_iff_prod (f := fun x ↦ β x r 1 * fderiv ℝ φ x e₁)]
    have hm1 : Measurable fun x ↦ β x r 1 :=
      measurable_dislocationStrainGen_entry r 1 L τ lam eps θ r₁ r₂ b₁ b₂
    have hfin : volume (crystalDomain L) < ⊤ := (isCompact_crystalDomain L).measure_lt_top
    have : IsFiniteMeasure (volume.restrict (crystalDomain L)) := ⟨by simpa using hfin⟩
    refine (integrableOn_iff_integrable_of_support_subset (s := crystalDomain L)
      (fun x hx ↦ by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot (hsub_Ω h)
        have hfd : fderiv ℝ φ x = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
        exact hx (by simp [hfd]))).mp ?_
    refine Integrable.of_bound (hm1.mul hd1_cont.measurable).aestronglyMeasurable.restrict
      (Cβ * M1) ?_
    filter_upwards [ae_restrict_mem (isClosed_crystalDomain L).measurableSet] with x hxΩ
    have hx := mem_crystalDomain_iff.mp hxΩ
    have hm_eq : mkVec (x 0) (x 1) = x := by ext <;> rfl
    have hb1 : ‖fderiv ℝ φ x e₁‖ ≤ M1 := by
      dsimp only [M1]
      have h1 := hM1 (x 0, x 1) ⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2⟩⟩
      dsimp only [Function.comp_apply] at h1
      rw [hm_eq] at h1
      exact le_trans h1 (le_max_left _ _)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hCβ x r 1) hb1 (norm_nonneg _) hCβ_nn
  rw [integral_sub hint_prod1 hint_prod2,
    integral_prod_symm _ hint_prod1, integral_prod _ hint_prod2]
  let U_M : Set (EuclideanSpace ℝ (Fin 2)) :=
    (interior (crystalDomain L) ∩ {x | -r₁ < x 0 ∧ x 0 < r₂}) \ coreUnionGen L lam eps r₁ r₂
  have hUM_open : IsOpen U_M :=
    (isOpen_interior.inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const))).sdiff
      (isClosed_coreUnionGen L lam eps r₁ r₂)
  have hnot_int_left : ∀ x₁ : ℝ, mkVec (-L) x₁ ∉ interior (crystalDomain L) := by
    intro x₁ hm
    rcases Metric.isOpen_iff.mp isOpen_interior (mkVec (-L) x₁) hm with ⟨δ, hδ, hsub⟩
    have hmemΩ : mkVec (-L - δ / 2) x₁ ∈ crystalDomain L := by
      refine interior_subset (hsub ?_)
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖mkVec (-L - δ / 2) x₁ - mkVec (-L) x₁‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (mkVec (-L - δ / 2) x₁ - mkVec (-L) x₁)]
    have := (mem_crystalDomain_iff.mp hmemΩ).1
    simp at this; linarith
  have hnot_int_bot : ∀ x₀ : ℝ, mkVec x₀ (-2 * L) ∉ interior (crystalDomain L) := by
    intro x₀ hm
    rcases Metric.isOpen_iff.mp isOpen_interior (mkVec x₀ (-2 * L)) hm with ⟨δ, hδ, hsub⟩
    have hmemΩ : mkVec x₀ (-2 * L - δ / 2) ∈ crystalDomain L := by
      refine interior_subset (hsub ?_)
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖mkVec x₀ (-2 * L - δ / 2) - mkVec x₀ (-2 * L)‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (mkVec x₀ (-2 * L - δ / 2) - mkVec x₀ (-2 * L))]
    have := (mem_crystalDomain_iff.mp hmemΩ).2.2.1
    simp at this; linarith
  have h1_ibp : ∀ x₁ : ℝ,
      (∫ x₀ : ℝ, β (mkVec x₀ x₁) r 0 * fderiv ℝ φ (mkVec x₀ x₁) e₂) =
      -(∫ x₀ : ℝ, u (mkVec x₀ x₁) r * fderiv ℝ (fderiv ℝ φ) (mkVec x₀ x₁) e₁ e₂) := by
    intro x₁
    by_cases hx1 : x₁ ∈ Icc (-2 * L) 0
    · let Kx : Set ℝ := {x₀ ∈ Icc (-L) L | mkVec x₀ x₁ ∈ tsupport φ}
      have hKx_compact : IsCompact Kx :=
        isCompact_Icc.inter_right ((isClosed_tsupport φ).preimage (hmk_left x₁))
      let Ux : Set ℝ := {x₀ | mkVec x₀ x₁ ∈ U_M}
      have hUx_open : IsOpen Ux := hUM_open.preimage (hmk_left x₁)
      have hKx_sub : Kx ⊆ Ux := fun x₀ hx₀ ↦ htsupp hx₀.2
      rcases exists_disjoint_closed_intervals_cover hKx_compact hUx_open hKx_sub with
        ⟨m, a, b, hab, hsubUx, hdisj, hcov⟩
      have hsub_Icc : ∀ j, Icc (a j) (b j) ⊆ Icc (-L) L := fun j t ht ↦ by
        have hΩ := mem_crystalDomain_iff.mp (interior_subset (hsubUx j ht).1.1)
        exact ⟨hΩ.1, hΩ.2.1⟩
      have hvanish1 : ∀ x₀ ∉ Ioc (-L) L,
          β (mkVec x₀ x₁) r 0 * fderiv ℝ φ (mkVec x₀ x₁) e₂ = 0 := by
        intro x₀ hx₀
        have hnot_ts : mkVec x₀ x₁ ∉ tsupport φ := fun hm ↦ by
          have hΩ := mem_crystalDomain_iff.mp (hsub_Ω hm)
          rcases eq_or_lt_of_le hΩ.1 with heq | hlt
          · exact hnot_int_left x₁ (heq ▸ hsub_int hm)
          · exact hx₀ ⟨hlt, hΩ.2.1⟩
        have hev : φ =ᶠ[𝓝 (mkVec x₀ x₁)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
        have hfd : fderiv ℝ φ (mkVec x₀ x₁) = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
        simp [hfd]
      have hvanish2 : ∀ x₀ ∉ Ioc (-L) L,
          u (mkVec x₀ x₁) r * fderiv ℝ (fderiv ℝ φ) (mkVec x₀ x₁) e₁ e₂ = 0 := by
        intro x₀ hx₀
        have hnot_ts : mkVec x₀ x₁ ∉ tsupport φ := fun hm ↦ by
          have hΩ := mem_crystalDomain_iff.mp (hsub_Ω hm)
          rcases eq_or_lt_of_le hΩ.1 with heq | hlt
          · exact hnot_int_left x₁ (heq ▸ hsub_int hm)
          · exact hx₀ ⟨hlt, hΩ.2.1⟩
        simp [fderiv2_eq_zero_of_notMem_tsupport hnot_ts]
      have hi1 : IntervalIntegrable (fun x₀ ↦ β (mkVec x₀ x₁) r 0 * fderiv ℝ φ (mkVec x₀ x₁) e₂)
          volume (-L) L := by
        refine IntervalIntegrable.mono_fun' (g := fun _ ↦ Cβ * M2) intervalIntegrable_const ?_ ?_
        · have hm0 : Measurable fun x₀ ↦ β (mkVec x₀ x₁) r 0 :=
            (measurable_dislocationStrainGen_entry r 0 L τ lam eps θ r₁ r₂ b₁ b₂).comp
              (hmk_left x₁).measurable
          exact (hm0.mul (hd2_cont.measurable.comp (hmk_left x₁).measurable)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_uIoc] with x₀ hx₀
          have hx₀' := uIoc_of_le (a := -L) (b := L) (by linarith [hL]) ▸ hx₀
          have hb2 : ‖fderiv ℝ φ (mkVec x₀ x₁) e₂‖ ≤ M2 := by
            dsimp only [M2]
            have h2 := hM2 (x₀, x₁) ⟨Ioc_subset_Icc_self hx₀', hx1⟩
            dsimp only [Function.comp_apply] at h2
            exact le_trans h2 (le_max_left _ _)
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hCβ _ r 0) hb2 (norm_nonneg _) hCβ_nn
      have hi2 : IntervalIntegrable (fun x₀ ↦
          u (mkVec x₀ x₁) r * fderiv ℝ (fderiv ℝ φ) (mkVec x₀ x₁) e₁ e₂) volume (-L) L := by
        refine IntervalIntegrable.mono_fun' (g := fun _ ↦ Cu * M12) intervalIntegrable_const ?_ ?_
        · have hmu : Measurable fun x₀ ↦ u (mkVec x₀ x₁) r :=
            ((EuclideanSpace.proj r).continuous.measurable.comp hu_meas).comp
              (hmk_left x₁).measurable
          exact (hmu.mul (hd12_cont.measurable.comp (hmk_left x₁).measurable)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_uIoc] with x₀ hx₀
          have hx₀' := uIoc_of_le (a := -L) (b := L) (by linarith [hL]) ▸ hx₀
          have hΩ : mkVec x₀ x₁ ∈ crystalDomain L :=
            mem_crystalDomain_iff.mpr ⟨(Ioc_subset_Icc_self hx₀').1, (Ioc_subset_Icc_self hx₀').2,
              hx1.1, hx1.2⟩
          have hb12 : ‖fderiv ℝ (fderiv ℝ φ) (mkVec x₀ x₁) e₁ e₂‖ ≤ M12 := by
            dsimp only [M12]
            have h12 := hM12 (x₀, x₁) ⟨Ioc_subset_Icc_self hx₀', hx1⟩
            dsimp only [Function.comp_apply] at h12
            exact le_trans h12 (le_max_left _ _)
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hu_coord_le _ hΩ) hb12 (norm_nonneg _) hCu_nn
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish1,
        ← intervalIntegral.integral_of_le (by linarith [hL]),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish2,
        ← intervalIntegral.integral_of_le (by linarith [hL])]
      rw [intervalIntegral_add_of_pairwiseDisjoint_cover (by linarith [hL]) hab hsub_Icc hdisj hi1
        (fun t ht hnot ↦ by
          have hnot_ts : mkVec t x₁ ∉ tsupport φ := fun hm ↦
            hnot (hcov ⟨Ioc_subset_Icc_self ht, hm⟩)
          have hev : φ =ᶠ[𝓝 (mkVec t x₁)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
          have hfd : fderiv ℝ φ (mkVec t x₁) = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
          simp [hfd]),
        intervalIntegral_add_of_pairwiseDisjoint_cover (by linarith [hL]) hab hsub_Icc hdisj hi2
        (fun t ht hnot ↦ by
          have hnot_ts : mkVec t x₁ ∉ tsupport φ := fun hm ↦
            hnot (hcov ⟨Ioc_subset_Icc_self ht, hm⟩)
          simp [fderiv2_eq_zero_of_notMem_tsupport hnot_ts]),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hga : fderiv ℝ φ (mkVec (a j) x₁) e₂ = 0 := by
        have hnot_ts : mkVec (a j) x₁ ∉ tsupport φ := fun hm ↦ by
          have hmem := hcov ⟨hsub_Icc j ⟨le_rfl, le_of_lt (hab j)⟩, hm⟩
          rcases mem_iUnion.mp hmem with ⟨j', hj'⟩
          by_cases hjj : j' = j
          · subst hjj; linarith [hj'.1]
          · exact Set.disjoint_left.mp (hdisj hjj) (Ioo_subset_Icc_self hj')
              ⟨le_rfl, le_of_lt (hab j)⟩
        have hev : φ =ᶠ[𝓝 (mkVec (a j) x₁)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
        have hfd : fderiv ℝ φ (mkVec (a j) x₁) = 0 := by
          rw [Filter.EventuallyEq.fderiv_eq hev]; simp
        simp [hfd]
      have hgb : fderiv ℝ φ (mkVec (b j) x₁) e₂ = 0 := by
        have hnot_ts : mkVec (b j) x₁ ∉ tsupport φ := fun hm ↦ by
          have hmem := hcov ⟨hsub_Icc j ⟨le_of_lt (hab j), le_rfl⟩, hm⟩
          rcases mem_iUnion.mp hmem with ⟨j', hj'⟩
          by_cases hjj : j' = j
          · subst hjj; linarith [hj'.2]
          · exact Set.disjoint_left.mp (hdisj hjj) (Ioo_subset_Icc_self hj')
              ⟨le_of_lt (hab j), le_rfl⟩
        have hev : φ =ᶠ[𝓝 (mkVec (b j) x₁)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
        have hfd : fderiv ℝ φ (mkVec (b j) x₁) = 0 := by
          rw [Filter.EventuallyEq.fderiv_eq hev]; simp
        simp [hfd]
      have hibp := middleStrip_ibp_horiz (g := fun s ↦ fderiv ℝ φ (mkVec s x₁) e₂)
        hL hcore hle₁ hle₂ hcompat r (le_of_lt (hab j))
        (fun t ht ↦ by
          have h := hsubUx j ht
          exact mem_middleStripGen_iff.mpr ⟨interior_subset h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
        ((contDiff_partial_one hφ).comp (hmk_left_cd x₁)) hga hgb
      have hderiv_g : ∀ t : ℝ,
          deriv (fun s ↦ fderiv ℝ φ (mkVec s x₁) e₂) t =
            fderiv ℝ (fderiv ℝ φ) (mkVec t x₁) e₁ e₂ := by
        intro t
        have hd := hasDerivAt_line_zero (contDiff_partial_one hφ) t x₁
        have hclm : fderiv ℝ (fun z ↦ fderiv ℝ φ z e₂) (mkVec t x₁) e₁ =
            fderiv ℝ (fderiv ℝ φ) (mkVec t x₁) e₁ e₂ := by
          have hfd_phi := ((hφ.fderiv_right (m := ∞)) le_rfl).differentiable (by simp) (mkVec t x₁)
          have heq_f : fderiv ℝ (fun z ↦ fderiv ℝ φ z e₂) (mkVec t x₁) =
              (ContinuousLinearMap.apply ℝ ℝ e₂).comp (fderiv ℝ (fderiv ℝ φ) (mkVec t x₁)) :=
            ((ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp (mkVec t x₁)
              hfd_phi.hasFDerivAt).fderiv
          rw [heq_f]; rfl
        rw [hd.deriv, hclm]
      simp_rw [hderiv_g] at hibp
      exact hibp
    · have hz1 : ∀ x₀ : ℝ, β (mkVec x₀ x₁) r 0 * fderiv ℝ φ (mkVec x₀ x₁) e₂ = 0 := by
        intro x₀
        have hnot_Ω : mkVec x₀ x₁ ∉ crystalDomain L := fun hΩ ↦
          hx1 ⟨(mem_crystalDomain_iff.mp hΩ).2.2.1, (mem_crystalDomain_iff.mp hΩ).2.2.2⟩
        have hev : φ =ᶠ[𝓝 (mkVec x₀ x₁)] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hnot_Ω (hsub_Ω hm)
        have hfd : fderiv ℝ φ (mkVec x₀ x₁) = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
        simp [hfd]
      have hz2 : ∀ x₀ : ℝ, u (mkVec x₀ x₁) r * fderiv ℝ (fderiv ℝ φ) (mkVec x₀ x₁) e₁ e₂ = 0 := by
        intro x₀
        have hnot_Ω : mkVec x₀ x₁ ∉ crystalDomain L := fun hΩ ↦
          hx1 ⟨(mem_crystalDomain_iff.mp hΩ).2.2.1, (mem_crystalDomain_iff.mp hΩ).2.2.2⟩
        simp [fderiv2_eq_zero_of_notMem_tsupport fun hm ↦ hnot_Ω (hsub_Ω hm)]
      simp [hz1, hz2]
  have hd21_cont : Continuous fun x ↦ fderiv ℝ (fderiv ℝ φ) x e₂ e₁ := by
    have heq : (fun x ↦ fderiv ℝ (fderiv ℝ φ) x e₂ e₁) =
        fun x ↦ fderiv ℝ (fderiv ℝ φ) x e₁ e₂ := funext fun x ↦ (hsymm_2nd x).symm
    rw [heq]; exact hd12_cont
  have h2_ibp : ∀ x₀ : ℝ,
      (∫ x₁ : ℝ, β (mkVec x₀ x₁) r 1 * fderiv ℝ φ (mkVec x₀ x₁) e₁) =
      -(∫ x₁ : ℝ, u (mkVec x₀ x₁) r * fderiv ℝ (fderiv ℝ φ) (mkVec x₀ x₁) e₂ e₁) := by
    intro x₀
    by_cases hx0 : x₀ ∈ Icc (-L) L
    · let Ky : Set ℝ := {x₁ ∈ Icc (-2 * L) 0 | mkVec x₀ x₁ ∈ tsupport φ}
      have hKy_compact : IsCompact Ky :=
        isCompact_Icc.inter_right ((isClosed_tsupport φ).preimage (hmk_right x₀))
      let Uy : Set ℝ := {x₁ | mkVec x₀ x₁ ∈ U_M}
      have hUy_open : IsOpen Uy := hUM_open.preimage (hmk_right x₀)
      have hKy_sub : Ky ⊆ Uy := fun x₁ hx₁ ↦ htsupp hx₁.2
      rcases exists_disjoint_closed_intervals_cover hKy_compact hUy_open hKy_sub with
        ⟨m, c, d, hcd, hsubUy, hdisj, hcov⟩
      have hsub_Icc : ∀ j, Icc (c j) (d j) ⊆ Icc (-2 * L) 0 := fun j t ht ↦ by
        have hΩ := mem_crystalDomain_iff.mp (interior_subset (hsubUy j ht).1.1)
        exact ⟨hΩ.2.2.1, hΩ.2.2.2⟩
      have hvanish1 : ∀ x₁ ∉ Ioc (-2 * L) 0,
          β (mkVec x₀ x₁) r 1 * fderiv ℝ φ (mkVec x₀ x₁) e₁ = 0 := by
        intro x₁ hx₁
        have hnot_ts : mkVec x₀ x₁ ∉ tsupport φ := fun hm ↦ by
          have hΩ := mem_crystalDomain_iff.mp (hsub_Ω hm)
          rcases eq_or_lt_of_le hΩ.2.2.1 with heq | hlt
          · exact hnot_int_bot x₀ (heq ▸ hsub_int hm)
          · exact hx₁ ⟨hlt, hΩ.2.2.2⟩
        have hev : φ =ᶠ[𝓝 (mkVec x₀ x₁)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
        have hfd : fderiv ℝ φ (mkVec x₀ x₁) = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
        simp [hfd]
      have hvanish2 : ∀ x₁ ∉ Ioc (-2 * L) 0,
          u (mkVec x₀ x₁) r * fderiv ℝ (fderiv ℝ φ) (mkVec x₀ x₁) e₂ e₁ = 0 := by
        intro x₁ hx₁
        have hnot_ts : mkVec x₀ x₁ ∉ tsupport φ := fun hm ↦ by
          have hΩ := mem_crystalDomain_iff.mp (hsub_Ω hm)
          rcases eq_or_lt_of_le hΩ.2.2.1 with heq | hlt
          · exact hnot_int_bot x₀ (heq ▸ hsub_int hm)
          · exact hx₁ ⟨hlt, hΩ.2.2.2⟩
        simp [fderiv2_eq_zero_of_notMem_tsupport hnot_ts]
      have hi1 : IntervalIntegrable (fun x₁ ↦ β (mkVec x₀ x₁) r 1 * fderiv ℝ φ (mkVec x₀ x₁) e₁)
          volume (-2 * L) 0 := by
        refine IntervalIntegrable.mono_fun' (g := fun _ ↦ Cβ * M1) intervalIntegrable_const ?_ ?_
        · have hm1 : Measurable fun x₁ ↦ β (mkVec x₀ x₁) r 1 :=
            (measurable_dislocationStrainGen_entry r 1 L τ lam eps θ r₁ r₂ b₁ b₂).comp
              (hmk_right x₀).measurable
          exact (hm1.mul (hd1_cont.measurable.comp (hmk_right x₀).measurable)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_uIoc] with x₁ hx₁
          have hx₁' := uIoc_of_le (a := -2 * L) (b := 0) (by linarith [hL]) ▸ hx₁
          have hb1 : ‖fderiv ℝ φ (mkVec x₀ x₁) e₁‖ ≤ M1 := by
            dsimp only [M1]
            have h1 := hM1 (x₀, x₁) ⟨hx0, Ioc_subset_Icc_self hx₁'⟩
            dsimp only [Function.comp_apply] at h1
            exact le_trans h1 (le_max_left _ _)
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hCβ _ r 1) hb1 (norm_nonneg _) hCβ_nn
      have hi2 : IntervalIntegrable (fun x₁ ↦
          u (mkVec x₀ x₁) r * fderiv ℝ (fderiv ℝ φ) (mkVec x₀ x₁) e₂ e₁) volume (-2 * L) 0 := by
        refine IntervalIntegrable.mono_fun' (g := fun _ ↦ Cu * M12) intervalIntegrable_const ?_ ?_
        · have hmu : Measurable fun x₁ ↦ u (mkVec x₀ x₁) r :=
            ((EuclideanSpace.proj r).continuous.measurable.comp hu_meas).comp
              (hmk_right x₀).measurable
          exact (hmu.mul (hd21_cont.measurable.comp (hmk_right x₀).measurable)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_uIoc] with x₁ hx₁
          have hx₁' := uIoc_of_le (a := -2 * L) (b := 0) (by linarith [hL]) ▸ hx₁
          have hΩ : mkVec x₀ x₁ ∈ crystalDomain L :=
            mem_crystalDomain_iff.mpr ⟨hx0.1, hx0.2, (Ioc_subset_Icc_self hx₁').1,
              (Ioc_subset_Icc_self hx₁').2⟩
          have hb21 : ‖fderiv ℝ (fderiv ℝ φ) (mkVec x₀ x₁) e₂ e₁‖ ≤ M12 := by
            rw [← hsymm_2nd]
            dsimp only [M12]
            have h12 := hM12 (x₀, x₁) ⟨hx0, Ioc_subset_Icc_self hx₁'⟩
            dsimp only [Function.comp_apply] at h12
            exact le_trans h12 (le_max_left _ _)
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hu_coord_le _ hΩ) hb21 (norm_nonneg _) hCu_nn
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish1,
        ← intervalIntegral.integral_of_le (by linarith [hL]),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish2,
        ← intervalIntegral.integral_of_le (by linarith [hL])]
      rw [intervalIntegral_add_of_pairwiseDisjoint_cover (by linarith [hL]) hcd hsub_Icc hdisj hi1
        (fun t ht hnot ↦ by
          have hnot_ts : mkVec x₀ t ∉ tsupport φ := fun hm ↦
            hnot (hcov ⟨Ioc_subset_Icc_self ht, hm⟩)
          have hev : φ =ᶠ[𝓝 (mkVec x₀ t)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
          have hfd : fderiv ℝ φ (mkVec x₀ t) = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
          simp [hfd]),
        intervalIntegral_add_of_pairwiseDisjoint_cover (by linarith [hL]) hcd hsub_Icc hdisj hi2
        (fun t ht hnot ↦ by
          have hnot_ts : mkVec x₀ t ∉ tsupport φ := fun hm ↦
            hnot (hcov ⟨Ioc_subset_Icc_self ht, hm⟩)
          simp [fderiv2_eq_zero_of_notMem_tsupport hnot_ts]),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hgc : fderiv ℝ φ (mkVec x₀ (c j)) e₁ = 0 := by
        have hnot_ts : mkVec x₀ (c j) ∉ tsupport φ := fun hm ↦ by
          have hmem := hcov ⟨hsub_Icc j ⟨le_rfl, le_of_lt (hcd j)⟩, hm⟩
          rcases mem_iUnion.mp hmem with ⟨j', hj'⟩
          by_cases hjj : j' = j
          · subst hjj; linarith [hj'.1]
          · exact Set.disjoint_left.mp (hdisj hjj) (Ioo_subset_Icc_self hj')
              ⟨le_rfl, le_of_lt (hcd j)⟩
        have hev : φ =ᶠ[𝓝 (mkVec x₀ (c j))] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
        have hfd : fderiv ℝ φ (mkVec x₀ (c j)) = 0 := by
          rw [Filter.EventuallyEq.fderiv_eq hev]; simp
        simp [hfd]
      have hgd : fderiv ℝ φ (mkVec x₀ (d j)) e₁ = 0 := by
        have hnot_ts : mkVec x₀ (d j) ∉ tsupport φ := fun hm ↦ by
          have hmem := hcov ⟨hsub_Icc j ⟨le_of_lt (hcd j), le_rfl⟩, hm⟩
          rcases mem_iUnion.mp hmem with ⟨j', hj'⟩
          by_cases hjj : j' = j
          · subst hjj; linarith [hj'.2]
          · exact Set.disjoint_left.mp (hdisj hjj) (Ioo_subset_Icc_self hj')
              ⟨le_of_lt (hcd j), le_rfl⟩
        have hev : φ =ᶠ[𝓝 (mkVec x₀ (d j))] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
        have hfd : fderiv ℝ φ (mkVec x₀ (d j)) = 0 := by
          rw [Filter.EventuallyEq.fderiv_eq hev]; simp
        simp [hfd]
      have hibp := middleStrip_ibp_vert (g := fun s ↦ fderiv ℝ φ (mkVec x₀ s) e₁)
        hL hcore hle₁ hle₂ hcompat r (le_of_lt (hcd j))
        (fun t ht ↦ by
          have h := hsubUy j ht
          exact mem_middleStripGen_iff.mpr ⟨interior_subset h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
        ((contDiff_partial_zero hφ).comp (hmk_right_cd x₀)) hgc hgd
      have hderiv_g : ∀ t : ℝ,
          deriv (fun s ↦ fderiv ℝ φ (mkVec x₀ s) e₁) t =
            fderiv ℝ (fderiv ℝ φ) (mkVec x₀ t) e₂ e₁ := by
        intro t
        have hd := hasDerivAt_line_one (contDiff_partial_zero hφ) x₀ t
        have hclm : fderiv ℝ (fun z ↦ fderiv ℝ φ z e₁) (mkVec x₀ t) e₂ =
            fderiv ℝ (fderiv ℝ φ) (mkVec x₀ t) e₂ e₁ := by
          have hfd_phi := ((hφ.fderiv_right (m := ∞)) le_rfl).differentiable (by simp) (mkVec x₀ t)
          have heq_f : fderiv ℝ (fun z ↦ fderiv ℝ φ z e₁) (mkVec x₀ t) =
              (ContinuousLinearMap.apply ℝ ℝ e₁).comp (fderiv ℝ (fderiv ℝ φ) (mkVec x₀ t)) :=
            ((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp (mkVec x₀ t)
              hfd_phi.hasFDerivAt).fderiv
          rw [heq_f]; rfl
        rw [hd.deriv, hclm]
      simp_rw [hderiv_g] at hibp
      exact hibp
    · have hz1 : ∀ x₁ : ℝ, β (mkVec x₀ x₁) r 1 * fderiv ℝ φ (mkVec x₀ x₁) e₁ = 0 := by
        intro x₁
        have hnot_Ω : mkVec x₀ x₁ ∉ crystalDomain L := fun hΩ ↦
          hx0 ⟨(mem_crystalDomain_iff.mp hΩ).1, (mem_crystalDomain_iff.mp hΩ).2.1⟩
        have hev : φ =ᶠ[𝓝 (mkVec x₀ x₁)] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hnot_Ω (hsub_Ω hm)
        have hfd : fderiv ℝ φ (mkVec x₀ x₁) = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
        simp [hfd]
      have hz2 : ∀ x₁ : ℝ, u (mkVec x₀ x₁) r * fderiv ℝ (fderiv ℝ φ) (mkVec x₀ x₁) e₂ e₁ = 0 := by
        intro x₁
        have hnot_Ω : mkVec x₀ x₁ ∉ crystalDomain L := fun hΩ ↦
          hx0 ⟨(mem_crystalDomain_iff.mp hΩ).1, (mem_crystalDomain_iff.mp hΩ).2.1⟩
        simp [fderiv2_eq_zero_of_notMem_tsupport fun hm ↦ hnot_Ω (hsub_Ω hm)]
      simp [hz1, hz2]
  simp_rw [h1_ibp, h2_ibp, hsymm_2nd]
  have hint_u : Integrable (fun p : ℝ × ℝ ↦
      u (mkVec p.1 p.2) r * fderiv ℝ (fderiv ℝ φ) (mkVec p.1 p.2) e₂ e₁) (volume.prod volume) := by
    rw [← integrable_euclidean_iff_prod
      (f := fun x ↦ u x r * fderiv ℝ (fderiv ℝ φ) x e₂ e₁)]
    have hmu : Measurable fun x ↦ u x r :=
      (EuclideanSpace.proj r).continuous.measurable.comp hu_meas
    have hfin : volume (crystalDomain L) < ⊤ := (isCompact_crystalDomain L).measure_lt_top
    have : IsFiniteMeasure (volume.restrict (crystalDomain L)) := ⟨by simpa using hfin⟩
    refine (integrableOn_iff_integrable_of_support_subset (s := crystalDomain L)
      (fun x hx ↦ by
        by_contra hnot
        exact hx (by simp [fderiv2_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hsub_Ω hm)]))).mp ?_
    refine Integrable.of_bound (hmu.mul hd21_cont.measurable).aestronglyMeasurable.restrict
      (Cu * M12) ?_
    filter_upwards [ae_restrict_mem (isClosed_crystalDomain L).measurableSet] with x hxΩ
    have hx := mem_crystalDomain_iff.mp hxΩ
    have hm_eq : mkVec (x 0) (x 1) = x := by ext <;> rfl
    have hb21 : ‖fderiv ℝ (fderiv ℝ φ) x e₂ e₁‖ ≤ M12 := by
      rw [← hsymm_2nd]
      dsimp only [M12]
      have h12 := hM12 (x 0, x 1) ⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2⟩⟩
      dsimp only [Function.comp_apply] at h12
      rw [hm_eq] at h12
      exact le_trans h12 (le_max_left _ _)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hu_coord_le x hxΩ) hb21 (norm_nonneg _) hCu_nn
  simp_rw [integral_neg]
  rw [neg_sub_neg, ← integral_prod _ hint_u, ← integral_prod_symm _ hint_u, sub_self]

/-! ### Condition `(H1)`: Verification of `IsCurlFreeOff` -/

/-- The topological frontier of the union of closed core squares `coreUnionGen` is contained
in the raw singular core boundary union `rawSingularSetGen`. -/
theorem frontier_coreUnionGen_subset_rawSingularSetGen (L lam eps r₁ r₂ : ℝ) :
    frontier (coreUnionGen L lam eps r₁ r₂) ⊆ rawSingularSetGen L lam eps r₁ r₂ := by
  have hfr_sq : ∀ (i : Fin 2) (r : ℝ) (k : ℕ),
      frontier ((· + transVec i r k) '' coreSquare (adjCoreRadiusOf r lam eps)) ⊆
        (· + transVec i r k) '' coreBoundary (adjCoreRadiusOf r lam eps) := by
    intro i r k x hx
    have hcoe : ((· + transVec i r k) '' coreSquare (adjCoreRadiusOf r lam eps)) =
        ((Homeomorph.addRight (transVec i r k)) '' coreSquare (adjCoreRadiusOf r lam eps)) := by
      ext z; simp [Homeomorph.addRight]
    rw [hcoe, ← (Homeomorph.addRight (transVec i r k)).image_frontier] at hx
    rcases hx with ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [frontier_eq_closure_inter_closure, (isClosed_coreSquare _).closure_eq] at hy
    rw [mem_coreBoundary_iff]
    refine ⟨hy.1, ?_⟩
    by_contra hstrict
    push Not at hstrict
    have hy_sq := mem_coreSquare_iff.mp hy.1
    have h0_ne : |y 0| ≠ adjCoreRadiusOf r lam eps := hstrict.1
    have h1_ne : |y 1| ≠ adjCoreRadiusOf r lam eps := hstrict.2
    have h0_lt1 : -adjCoreRadiusOf r lam eps < y 0 := by
      refine lt_of_le_of_ne hy_sq.1 fun heq ↦ h0_ne ?_
      rw [← heq, abs_neg, abs_of_nonneg (by linarith)]
    have h0_lt2 : y 0 < adjCoreRadiusOf r lam eps := by
      refine lt_of_le_of_ne hy_sq.2.1 fun heq ↦ h0_ne ?_
      rw [heq, abs_of_nonneg (by linarith)]
    have h1_lt1 : -adjCoreRadiusOf r lam eps < y 1 := by
      refine lt_of_le_of_ne hy_sq.2.2.1 fun heq ↦ h1_ne ?_
      rw [← heq, abs_neg, abs_of_nonneg (by linarith)]
    have h1_lt2 : y 1 < adjCoreRadiusOf r lam eps := by
      refine lt_of_le_of_ne hy_sq.2.2.2 fun heq ↦ h1_ne ?_
      rw [heq, abs_of_nonneg (by linarith)]
    have hopen : IsOpen ({z : EuclideanSpace ℝ (Fin 2) | -adjCoreRadiusOf r lam eps < z 0} ∩
        {z : EuclideanSpace ℝ (Fin 2) | z 0 < adjCoreRadiusOf r lam eps} ∩
        ({z : EuclideanSpace ℝ (Fin 2) | -adjCoreRadiusOf r lam eps < z 1} ∩
        {z : EuclideanSpace ℝ (Fin 2) | z 1 < adjCoreRadiusOf r lam eps})) :=
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const))
    have hmem_open : y ∈ ({z : EuclideanSpace ℝ (Fin 2) | -adjCoreRadiusOf r lam eps < z 0} ∩
        {z : EuclideanSpace ℝ (Fin 2) | z 0 < adjCoreRadiusOf r lam eps} ∩
        ({z : EuclideanSpace ℝ (Fin 2) | -adjCoreRadiusOf r lam eps < z 1} ∩
        {z : EuclideanSpace ℝ (Fin 2) | z 1 < adjCoreRadiusOf r lam eps})) :=
      ⟨⟨h0_lt1, h0_lt2⟩, ⟨h1_lt1, h1_lt2⟩⟩
    have hsub : ({z : EuclideanSpace ℝ (Fin 2) | -adjCoreRadiusOf r lam eps < z 0} ∩
        {z : EuclideanSpace ℝ (Fin 2) | z 0 < adjCoreRadiusOf r lam eps} ∩
        ({z : EuclideanSpace ℝ (Fin 2) | -adjCoreRadiusOf r lam eps < z 1} ∩
        {z : EuclideanSpace ℝ (Fin 2) | z 1 < adjCoreRadiusOf r lam eps})) ⊆
        coreSquare (adjCoreRadiusOf r lam eps) := fun z hz ↦
      mem_coreSquare_iff.mpr ⟨le_of_lt hz.1.1, le_of_lt hz.1.2, le_of_lt hz.2.1, le_of_lt hz.2.2⟩
    have hnhds : coreSquare (adjCoreRadiusOf r lam eps) ∈ 𝓝 y :=
      Filter.mem_of_superset (hopen.mem_nhds hmem_open) hsub
    exact (mem_closure_iff_nhds.mp hy.2 _ hnhds).elim fun z ⟨hz1, hz2⟩ ↦ hz2 hz1
  have hfr_fin : ∀ (s : Finset ℕ) (f : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
      frontier (⋃ k ∈ s, f k) ⊆ ⋃ k ∈ s, frontier (f k) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      have hins : (⋃ k ∈ insert a s, f k) = f a ∪ ⋃ k ∈ s, f k := by ext z; simp
      rw [hins]
      intro z hz
      rcases frontier_union_subset _ _ hz with h1 | h2
      · exact mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a s, h1.1⟩
      · rcases mem_iUnion₂.mp (ih h2.2) with ⟨k, hk, hzk⟩
        exact mem_iUnion₂.mpr ⟨k, Finset.mem_insert_of_mem hk, hzk⟩
  intro x hx
  have hcu_eq : coreUnionGen L lam eps r₁ r₂ =
      (⋃ k ∈ Finset.range (stripCount L r₁),
        (· + transVec 0 r₁ k) '' coreSquare (adjCoreRadiusOf r₁ lam eps)) ∪
      (⋃ k ∈ Finset.range (stripCount L r₂),
        (· + transVec 1 r₂ k) '' coreSquare (adjCoreRadiusOf r₂ lam eps)) := by
    ext y
    simp only [mem_coreUnionGen_iff, mem_union, mem_iUnion, Finset.mem_range, mem_image,
      exists_prop]
    constructor
    · rintro (⟨k, hk, hy⟩ | ⟨k, hk, hy⟩)
      · exact Or.inl ⟨k, hk, y - transVec 0 r₁ k, hy, sub_add_cancel _ _⟩
      · exact Or.inr ⟨k, hk, y - transVec 1 r₂ k, hy, sub_add_cancel _ _⟩
    · rintro (⟨k, hk, z, hz, rfl⟩ | ⟨k, hk, z, hz, rfl⟩)
      · exact Or.inl ⟨k, hk, by simpa using hz⟩
      · exact Or.inr ⟨k, hk, by simpa using hz⟩
  rw [hcu_eq] at hx
  rcases frontier_union_subset _ _ hx with hL | hR
  · rcases mem_iUnion₂.mp (hfr_fin _ _ hL.1) with ⟨k, hk, hxk⟩
    rcases hfr_sq 0 r₁ k hxk with ⟨y, hy, rfl⟩
    exact mem_rawSingularSetGen_iff.mpr (Or.inl ⟨k, Finset.mem_range.mp hk, by simpa using hy⟩)
  · rcases mem_iUnion₂.mp (hfr_fin _ _ hR.2) with ⟨k, hk, hxk⟩
    rcases hfr_sq 1 r₂ k hxk with ⟨y, hy, rfl⟩
    exact mem_rawSingularSetGen_iff.mpr (Or.inr ⟨k, Finset.mem_range.mp hk, by simpa using hy⟩)

/-- Condition `(H1)`: `dislocationStrainGen` is `L^2`-integrable off
`\overline{B_{\lambda\varepsilon}(S)}` and curl-free in the sense of distributions off `S`
whenever the Rank-1 compatibility condition `(Eq. 13)` holds on `\Sigma_1 \cap \Sigma_2`. -/
theorem isCurlFreeOff_dislocationStrainGen {L τ lam eps θ r₁ r₂ : ℝ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hcompat : (τ * eps / r₁) • b₁ + (τ * eps / r₂) • b₂ = (4 * Real.sin θ) • e₁) :
    IsCurlFreeOff L lam eps (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂)
      (singularSetGen L lam eps r₁ r₂) := by
  classical
  refine ⟨memLp_dislocationStrainGen hcore hle₁ hle₂ b₁ b₂ 2 sdiff_subset, ?_⟩
  intro r φ hφ hsupp htsupp
  obtain ⟨hr01_pos, h2r01⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₁
  obtain ⟨hr02_pos, h2r02⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₂
  let β := dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂
  let C := coreUnionGen L lam eps r₁ r₂
  have hC_closed : IsClosed C := isClosed_coreUnionGen L lam eps r₁ r₂
  have htsupp_disj_fr : Disjoint (tsupport φ) (frontier C) := by
    rw [Set.disjoint_left]
    intro x hxφ hxfr
    have hxΩ : x ∈ crystalDomain L := interior_subset (htsupp hxφ).1
    have hxraw : x ∈ rawSingularSetGen L lam eps r₁ r₂ :=
      frontier_coreUnionGen_subset_rawSingularSetGen L lam eps r₁ r₂ hxfr
    exact (htsupp hxφ).2 ⟨hxΩ, hxraw⟩
  let φ_out : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x ∈ C then 0 else φ x
  let φ_in : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ φ x - φ_out x
  have hφ_out_cd : ContDiff ℝ ∞ φ_out := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxint : x ∈ interior C
    · have hev : φ_out =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_interior.mem_nhds hxint] with z hz
        simp [φ_out, interior_subset hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · by_cases hxcl : x ∈ closure C
      · have hxfr : x ∈ frontier C := ⟨hxcl, hxint⟩
        have hnot_ts : x ∉ tsupport φ := Set.disjoint_right.mp htsupp_disj_fr hxfr
        have hev : φ_out =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot_ts] with z hz
          simp [φ_out, hz]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hev : φ_out =ᶠ[𝓝 x] φ := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with z hz
          have hnotC : z ∉ C := fun h ↦ hz (subset_closure h)
          simp [φ_out, hnotC]
        exact hφ.contDiffAt.congr_of_eventuallyEq hev
  have hφ_out_tsupp : tsupport φ_out ⊆ interior (crystalDomain L) \ C := by
    have hsub1 : tsupport φ_out ⊆ tsupport φ :=
      closure_mono fun x hx ↦ by
        simp only [Function.mem_support, φ_out, ne_eq, ite_eq_left_iff, not_forall] at hx
        exact Function.mem_support.mpr hx.2
    refine fun x hx ↦ ⟨(htsupp (hsub1 hx)).1, fun hxC ↦ ?_⟩
    rw [← hC_closed.closure_eq, closure_eq_interior_union_frontier] at hxC
    rcases hxC with hxint | hxfr
    · have hev : φ_out =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_interior.mem_nhds hxint] with z hz
        simp [φ_out, interior_subset hz]
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hx
    · exact Set.disjoint_left.mp htsupp_disj_fr (hsub1 hx) hxfr
  have hφ_out_supp : HasCompactSupport φ_out :=
    hsupp.mono' fun x hx ↦ by
      simp only [Function.mem_support, φ_out, ne_eq, ite_eq_left_iff, not_forall] at hx
      exact subset_tsupport φ (Function.mem_support.mpr hx.2)
  have hφ_in_cd : ContDiff ℝ ∞ φ_in := hφ.sub hφ_out_cd
  have hφ_in_supp : HasCompactSupport φ_in := hsupp.sub hφ_out_supp
  have hφ_in_tsupp : tsupport φ_in ⊆ interior (crystalDomain L) :=
    (tsupport_sub φ φ_out).trans
      (union_subset (htsupp.trans sdiff_subset) (hφ_out_tsupp.trans sdiff_subset))
  have h_in_eq : ∀ x,
      β x r 0 * fderiv ℝ φ_in x e₂ - β x r 1 * fderiv ℝ φ_in x e₁ =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) r 0 * fderiv ℝ φ_in x e₂ -
          (1 : Matrix (Fin 2) (Fin 2) ℝ) r 1 * fderiv ℝ φ_in x e₁ := by
    intro x
    by_cases hxC : x ∈ C
    · dsimp only [β]
      rw [dislocationStrainGen_on_coreUnionGen hcore hle₁ hle₂ hxC]
    · have hev : φ_in =ᶠ[𝓝 x] 0 := by
        filter_upwards [hC_closed.isOpen_compl.mem_nhds hxC] with z hz
        have hnotC : z ∉ C := hz
        simp [φ_in, φ_out, hnotC]
      have hfd : fderiv ℝ φ_in x = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
      simp [hfd]
  have hint_in : ∫ x in crystalDomain L,
      (β x r 0 * fderiv ℝ φ_in x e₂ - β x r 1 * fderiv ℝ φ_in x e₁) = 0 := by
    simp_rw [h_in_eq]
    exact integral_const_mat_curl_test_eq_zero 1 hL hφ_in_cd hφ_in_supp hφ_in_tsupp r
  obtain ⟨χL, χM, χR, hχL, hχM, hχR, hsum, hsuppL, hsuppM, hsuppR⟩ :=
    exists_strip_partition_of_unity (r₁ := r₁) (r₂ := r₂) hr01_pos (by linarith)
      hr02_pos (by linarith)
  let φL : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χL (x 0) * φ_out x
  let φM : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χM (x 0) * φ_out x
  let φR : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χR (x 0) * φ_out x
  have hproj0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hφL_cd : ContDiff ℝ ∞ φL := (hχL.comp hproj0).mul hφ_out_cd
  have hφM_cd : ContDiff ℝ ∞ φM := (hχM.comp hproj0).mul hφ_out_cd
  have hφR_cd : ContDiff ℝ ∞ φR := (hχR.comp hproj0).mul hφ_out_cd
  have hφL_supp : HasCompactSupport φL := hφ_out_supp.mul_left
  have hφM_supp : HasCompactSupport φM := hφ_out_supp.mul_left
  have hφR_supp : HasCompactSupport φR := hφ_out_supp.mul_left
  have hφL_tsupp : tsupport φL ⊆
      (interior (crystalDomain L) ∩ {x | x 0 < -r₁ + adjCoreRadiusOf r₁ lam eps}) \ C := by
    have hsub1 : tsupport φL ⊆ tsupport φ_out :=
      closure_mono fun x hx ↦ by
        simp only [Function.mem_support, φL, mul_ne_zero_iff] at hx; exact hx.2
    have hsub2 : tsupport φL ⊆ {x | x 0 ≤ -r₁ + 3 * adjCoreRadiusOf r₁ lam eps / 4} := by
      refine (isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous
        continuous_const).closure_subset_iff.mpr ?_
      intro x hx
      simp only [Function.mem_support, φL, mul_ne_zero_iff] at hx
      exact le_of_lt (hsuppL (x 0) hx.1)
    have hsub3 : tsupport φL ⊆ {x | x 0 < -r₁ + adjCoreRadiusOf r₁ lam eps} := fun x hx ↦ by
      have hle : x 0 ≤ -r₁ + 3 * adjCoreRadiusOf r₁ lam eps / 4 := hsub2 hx
      change x 0 < -r₁ + adjCoreRadiusOf r₁ lam eps
      linarith [hr01_pos]
    exact fun x hx ↦ ⟨⟨(hφ_out_tsupp (hsub1 hx)).1, hsub3 hx⟩, (hφ_out_tsupp (hsub1 hx)).2⟩
  have hφR_tsupp : tsupport φR ⊆
      (interior (crystalDomain L) ∩ {x | r₂ - adjCoreRadiusOf r₂ lam eps < x 0}) \ C := by
    have hsub1 : tsupport φR ⊆ tsupport φ_out :=
      closure_mono fun x hx ↦ by
        simp only [Function.mem_support, φR, mul_ne_zero_iff] at hx; exact hx.2
    have hsub2 : tsupport φR ⊆ {x | r₂ - 3 * adjCoreRadiusOf r₂ lam eps / 4 ≤ x 0} := by
      refine (isClosed_le continuous_const
        (EuclideanSpace.proj (0 : Fin 2)).continuous).closure_subset_iff.mpr ?_
      intro x hx
      simp only [Function.mem_support, φR, mul_ne_zero_iff] at hx
      exact le_of_lt (hsuppR (x 0) hx.1)
    have hsub3 : tsupport φR ⊆ {x | r₂ - adjCoreRadiusOf r₂ lam eps < x 0} := fun x hx ↦ by
      have hle : r₂ - 3 * adjCoreRadiusOf r₂ lam eps / 4 ≤ x 0 := hsub2 hx
      change r₂ - adjCoreRadiusOf r₂ lam eps < x 0
      linarith [hr02_pos]
    exact fun x hx ↦ ⟨⟨(hφ_out_tsupp (hsub1 hx)).1, hsub3 hx⟩, (hφ_out_tsupp (hsub1 hx)).2⟩
  have hφM_tsupp : tsupport φM ⊆
      (interior (crystalDomain L) ∩ {x | -r₁ < x 0 ∧ x 0 < r₂}) \ C := by
    have hsub1 : tsupport φM ⊆ tsupport φ_out :=
      closure_mono fun x hx ↦ by
        simp only [Function.mem_support, φM, mul_ne_zero_iff] at hx; exact hx.2
    have hsub2 : tsupport φM ⊆
        {x | -r₁ + adjCoreRadiusOf r₁ lam eps / 4 ≤ x 0 ∧
          x 0 ≤ r₂ - adjCoreRadiusOf r₂ lam eps / 4} := by
      refine ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous
          continuous_const)).closure_subset_iff.mpr ?_
      intro x hx
      simp only [Function.mem_support, φM, mul_ne_zero_iff] at hx
      exact ⟨le_of_lt (hsuppM (x 0) hx.1).1, le_of_lt (hsuppM (x 0) hx.1).2⟩
    have hsub3 : tsupport φM ⊆ {x | -r₁ < x 0 ∧ x 0 < r₂} := fun x hx ↦
      ⟨by linarith [(hsub2 hx).1, hr01_pos], by linarith [(hsub2 hx).2, hr02_pos]⟩
    exact fun x hx ↦ ⟨⟨(hφ_out_tsupp (hsub1 hx)).1, hsub3 hx⟩, (hφ_out_tsupp (hsub1 hx)).2⟩
  have hL_eq : ∀ x,
      β x r 0 * fderiv ℝ φL x e₂ - β x r 1 * fderiv ℝ φL x e₁ =
        rotMat (-θ) r 0 * fderiv ℝ φL x e₂ - rotMat (-θ) r 1 * fderiv ℝ φL x e₁ := by
    intro x
    by_cases hxL : x ∈ leftStripGen L lam eps r₁ r₂
    · dsimp only [β]; rw [(leftStripGen_strain_eq hL hcore hle₁ hxL).1]
    · have hnot_ts : x ∉ tsupport φL := fun hm ↦ hxL (mem_leftStripGen_iff.mpr
        ⟨interior_subset (hφL_tsupp hm).1.1, (hφL_tsupp hm).1.2, (hφL_tsupp hm).2⟩)
      have hev : φL =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
      have hfd : fderiv ℝ φL x = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
      simp [hfd]
  have hR_eq : ∀ x,
      β x r 0 * fderiv ℝ φR x e₂ - β x r 1 * fderiv ℝ φR x e₁ =
        rotMat θ r 0 * fderiv ℝ φR x e₂ - rotMat θ r 1 * fderiv ℝ φR x e₁ := by
    intro x
    by_cases hxR : x ∈ rightStripGen L lam eps r₁ r₂
    · dsimp only [β]; rw [(rightStripGen_strain_eq hL hcore (by linarith) hle₂ hxR).1]
    · have hnot_ts : x ∉ tsupport φR := fun hm ↦ hxR (mem_rightStripGen_iff.mpr
        ⟨interior_subset (hφR_tsupp hm).1.1, (hφR_tsupp hm).1.2, (hφR_tsupp hm).2⟩)
      have hev : φR =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
      have hfd : fderiv ℝ φR x = 0 := by rw [Filter.EventuallyEq.fderiv_eq hev]; simp
      simp [hfd]
  have hint_L : ∫ x in crystalDomain L,
      (β x r 0 * fderiv ℝ φL x e₂ - β x r 1 * fderiv ℝ φL x e₁) = 0 := by
    simp_rw [hL_eq]
    exact integral_const_mat_curl_test_eq_zero (rotMat (-θ)) hL hφL_cd hφL_supp
      (hφL_tsupp.trans (sdiff_subset.trans inter_subset_left)) r
  have hint_R : ∫ x in crystalDomain L,
      (β x r 0 * fderiv ℝ φR x e₂ - β x r 1 * fderiv ℝ φR x e₁) = 0 := by
    simp_rw [hR_eq]
    exact integral_const_mat_curl_test_eq_zero (rotMat θ) hL hφR_cd hφR_supp
      (hφR_tsupp.trans (sdiff_subset.trans inter_subset_left)) r
  have hint_M : ∫ x in crystalDomain L,
      (β x r 0 * fderiv ℝ φM x e₂ - β x r 1 * fderiv ℝ φM x e₁) = 0 :=
    integral_middleStrip_curl_eq_zero hL hcore hle₁ hle₂ hcompat r hφM_cd hφM_tsupp
  have hdecomp : φ = fun x ↦ φ_in x + (φL x + (φM x + φR x)) := by
    funext x
    have h1 : φ x = φ_in x + φ_out x := by simp [φ_in]
    have h2 : φ_out x = φL x + (φM x + φR x) := by
      dsimp only [φL, φM, φR]
      calc φ_out x = (χL (x 0) + χM (x 0) + χR (x 0)) * φ_out x := by rw [hsum, one_mul]
        _ = χL (x 0) * φ_out x + (χM (x 0) * φ_out x + χR (x 0) * φ_out x) := by ring
    linarith
  have hfd_decomp : ∀ x, fderiv ℝ φ x =
      fderiv ℝ φ_in x + (fderiv ℝ φL x + (fderiv ℝ φM x + fderiv ℝ φR x)) := by
    intro x
    rw [hdecomp]
    have d_in := (hφ_in_cd.differentiable (by simp) x).hasFDerivAt
    have dL := (hφL_cd.differentiable (by simp) x).hasFDerivAt
    have dM := (hφM_cd.differentiable (by simp) x).hasFDerivAt
    have dR := (hφR_cd.differentiable (by simp) x).hasFDerivAt
    exact (d_in.add (dL.add (dM.add dR))).fderiv
  have hint_fn : ∀ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior (crystalDomain L) →
      IntegrableOn (fun x ↦ β x r 0 * fderiv ℝ ψ x e₂ - β x r 1 * fderiv ℝ ψ x e₁)
        (crystalDomain L) volume := by
    intro ψ hψ hψ_supp hψ_tsupp
    obtain ⟨Cβ, hCβ_nn, hCβ⟩ := abs_dislocationStrainGen_entry_le (L := L) (τ := τ) (θ := θ) hcore
      hle₁ hle₂ b₁ b₂
    have hm0 : Measurable fun x ↦ β x r 0 :=
      measurable_dislocationStrainGen_entry r 0 L τ lam eps θ r₁ r₂ b₁ b₂
    have hm1 : Measurable fun x ↦ β x r 1 :=
      measurable_dislocationStrainGen_entry r 1 L τ lam eps θ r₁ r₂ b₁ b₂
    have hd1 : Continuous fun x ↦ fderiv ℝ ψ x e₁ := (contDiff_partial_zero hψ).continuous
    have hd2 : Continuous fun x ↦ fderiv ℝ ψ x e₂ := (contDiff_partial_one hψ).continuous
    have hmk_cont : Continuous (fun p : ℝ × ℝ ↦ mkVec p.1 p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ mkVec p.1 p.2) = fun p ↦ p.1 • e₁ + p.2 • e₂ := by
        funext p; ext <;> simp
      rw [heq]; fun_prop
    have hrect_compact : IsCompact (Icc (-L) L ×ˢ Icc (-2 * L) 0) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M1', hM1⟩ := hrect_compact.exists_bound_of_continuousOn
      (hd1.comp hmk_cont).continuousOn
    obtain ⟨M2', hM2⟩ := hrect_compact.exists_bound_of_continuousOn
      (hd2.comp hmk_cont).continuousOn
    let M1 := max M1' 0
    let M2 := max M2' 0
    have hfin : volume (crystalDomain L) < ⊤ := (isCompact_crystalDomain L).measure_lt_top
    have : IsFiniteMeasure (volume.restrict (crystalDomain L)) := ⟨by simpa using hfin⟩
    refine Integrable.of_bound
      ((hm0.mul hd2.measurable).sub (hm1.mul hd1.measurable)).aestronglyMeasurable.restrict
      (Cβ * M2 + Cβ * M1) ?_
    filter_upwards [ae_restrict_mem (isClosed_crystalDomain L).measurableSet] with x hxΩ
    have hx := mem_crystalDomain_iff.mp hxΩ
    have hm_eq : mkVec (x 0) (x 1) = x := by ext <;> rfl
    have hb2 : ‖fderiv ℝ ψ x e₂‖ ≤ M2 := by
      dsimp only [M2]
      have h2 := hM2 (x 0, x 1) ⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2⟩⟩
      dsimp only [Function.comp_apply] at h2
      rw [hm_eq] at h2
      exact le_trans h2 (le_max_left _ _)
    have hb1 : ‖fderiv ℝ ψ x e₁‖ ≤ M1 := by
      dsimp only [M1]
      have h1 := hM1 (x 0, x 1) ⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2⟩⟩
      dsimp only [Function.comp_apply] at h1
      rw [hm_eq] at h1
      exact le_trans h1 (le_max_left _ _)
    calc ‖β x r 0 * fderiv ℝ ψ x e₂ - β x r 1 * fderiv ℝ ψ x e₁‖
          ≤ ‖β x r 0 * fderiv ℝ ψ x e₂‖ + ‖β x r 1 * fderiv ℝ ψ x e₁‖ := norm_sub_le _ _
        _ = |β x r 0| * ‖fderiv ℝ ψ x e₂‖ + |β x r 1| * ‖fderiv ℝ ψ x e₁‖ := by
            simp [Real.norm_eq_abs]
        _ ≤ Cβ * M2 + Cβ * M1 := by have := hCβ x r 0; have := hCβ x r 1; gcongr
  have hi_in := hint_fn φ_in hφ_in_cd hφ_in_supp hφ_in_tsupp
  have hi_L := hint_fn φL hφL_cd hφL_supp (hφL_tsupp.trans (sdiff_subset.trans inter_subset_left))
  have hi_M := hint_fn φM hφM_cd hφM_supp (hφM_tsupp.trans (sdiff_subset.trans inter_subset_left))
  have hi_R := hint_fn φR hφR_cd hφR_supp (hφR_tsupp.trans (sdiff_subset.trans inter_subset_left))
  have hpointwise : ∀ x,
      β x r 0 * fderiv ℝ φ x e₂ - β x r 1 * fderiv ℝ φ x e₁ =
        (β x r 0 * fderiv ℝ φ_in x e₂ - β x r 1 * fderiv ℝ φ_in x e₁) +
          ((β x r 0 * fderiv ℝ φL x e₂ - β x r 1 * fderiv ℝ φL x e₁) +
            ((β x r 0 * fderiv ℝ φM x e₂ - β x r 1 * fderiv ℝ φM x e₁) +
              (β x r 0 * fderiv ℝ φR x e₂ - β x r 1 * fderiv ℝ φR x e₁))) := by
    intro x
    rw [hfd_decomp x]
    change β x r 0 *
        (fderiv ℝ φ_in x e₂ + (fderiv ℝ φL x e₂ + (fderiv ℝ φM x e₂ + fderiv ℝ φR x e₂))) -
      β x r 1 *
        (fderiv ℝ φ_in x e₁ + (fderiv ℝ φL x e₁ + (fderiv ℝ φM x e₁ + fderiv ℝ φR x e₁))) = _
    ring
  have hrew : (fun x ↦ β x r 0 * fderiv ℝ φ x e₂ - β x r 1 * fderiv ℝ φ x e₁) =
      fun x ↦
        (β x r 0 * fderiv ℝ φ_in x e₂ - β x r 1 * fderiv ℝ φ_in x e₁) +
          ((β x r 0 * fderiv ℝ φL x e₂ - β x r 1 * fderiv ℝ φL x e₁) +
            ((β x r 0 * fderiv ℝ φM x e₂ - β x r 1 * fderiv ℝ φM x e₁) +
              (β x r 0 * fderiv ℝ φR x e₂ - β x r 1 * fderiv ℝ φR x e₁))) :=
    funext hpointwise
  have h1 := integral_add hi_in (hi_L.add (hi_M.add hi_R))
  have h2 := integral_add hi_L (hi_M.add hi_R)
  have h3 := integral_add hi_M hi_R
  dsimp only [Pi.add_apply] at h1 h2 h3
  rw [hrew, h1, h2, h3, hint_in, hint_L, hint_M, hint_R]
  ring

end Papers.arxiv_2604_20287
