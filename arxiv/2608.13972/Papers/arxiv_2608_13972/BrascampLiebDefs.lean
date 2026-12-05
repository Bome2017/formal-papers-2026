module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brascamp–Lieb Definitions, Heat-Kernel Calculus, and Co-Isometry Identities (§4.2)

Defines the Brascamp–Lieb inequality (`eqn:BL`, `main.tex:1097-1110`) and optimal constant
`brascampLiebConst` (`C_BL`), proves quasi-measure-preservation of surjective linear maps on
Euclidean space, and establishes the heat-kernel derivative ratio bounds, vanishing Laplacian
integral, and co-isometry calculus identities used by the heat-flow proof of the geometric
Brascamp–Lieb inequality.

## Main definitions

* `Papers.arxiv_2608_13972.IsBrascampLiebBound`: constant `C ∈ ℝ≥0∞` satisfies `(4.5)` for all
  measurable nonnegative `f_k : (Fin (r k) → ℝ) → ℝ≥0`.
* `Papers.arxiv_2608_13972.brascampLiebConst`: the infimum `C_BL ∈ ℝ≥0∞` of valid constants.
* `Papers.arxiv_2608_13972.rectToEuclideanCLM`: continuous linear map on `EuclideanSpace` induced
  by a rectangular real matrix `Matrix (Fin r) (Fin n) ℝ`.

## Main results

* `Papers.arxiv_2608_13972.surjective_linearMap_quasiMeasurePreserving`: any surjective linear
  map `ℝ^n →ₗ ℝ^r` is quasi-measure-preserving for Lebesgue measure.
* `Papers.arxiv_2608_13972.heatKernel_conv_deriv_ratio_bounds`: polynomial-in-`‖x‖` bounds on
  `|∂_v u| / u`, `|∂_{vv} u| / u`, and `|Δ u| / u` for `u = K_t ⋆ g` with `g ∈ C_c^+`.
* `Papers.arxiv_2608_13972.integral_laplacian_eq_zero`: `∫ Δ F = 0` for rapidly decaying `C^2`
  functions on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2608_13972.laplacian_comp_coisometry`: `Δ (v ∘ A) = (Δ v) ∘ A` when `A Aᵀ = 1`.
-/

public section

namespace Papers.arxiv_2608_13972

open MeasureTheory Filter Topology Real Finset Matrix TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Convolution Laplacian ContDiff

/-! ### Core definitions: Brascamp–Lieb inequality and constant -/

section BLDefs

/-- A constant `C ∈ ℝ≥0∞` is a valid Brascamp–Lieb bound for linear maps
`B_k : (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ)` and exponents `u_k : ℝ` (`eqn:BL`,
`main.tex:1103-1108`) if for all measurable nonnegative functions `f_k : (Fin (r k) → ℝ) → ℝ≥0`,
`∫⁻ x, ∏ k, (f_k (B_k x))^{u_k} ≤ C * ∏ k, (∫⁻ y, f_k y)^{u_k}`. -/
@[expose]
def IsBrascampLiebBound {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ))
    (u : Fin m → ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ (f : (k : Fin m) → (Fin (r k) → ℝ) → ℝ≥0), (∀ k, Measurable (f k)) →
    ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, ((f k (B k x) : ℝ≥0∞)) ^ (u k) ≤
      C * ∏ k : Fin m, (∫⁻ y : Fin (r k) → ℝ, (f k y : ℝ≥0∞)) ^ (u k)

/-- The optimal Brascamp–Lieb constant `C_BL ∈ ℝ≥0∞` (`main.tex:1109-1110`). -/
noncomputable def brascampLiebConst {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ))
    (u : Fin m → ℝ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | IsBrascampLiebBound B u C}

theorem isBrascampLiebBound_mono {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ)} {u : Fin m → ℝ}
    {C₁ C₂ : ℝ≥0∞} (hC : C₁ ≤ C₂) (h1 : IsBrascampLiebBound B u C₁) :
    IsBrascampLiebBound B u C₂ := fun f hf =>
  (h1 f hf).trans (mul_le_mul_of_nonneg_right hC zero_le)

theorem brascampLiebConst_le_of_bound {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ)} {u : Fin m → ℝ}
    {C : ℝ≥0∞} (hC : IsBrascampLiebBound B u C) :
    brascampLiebConst B u ≤ C :=
  sInf_le hC

theorem brascampLiebConst_lt_top_iff {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ)} {u : Fin m → ℝ} :
    brascampLiebConst B u < ⊤ ↔ ∃ C : ℝ≥0, IsBrascampLiebBound B u (C : ℝ≥0∞) := by
  constructor
  · intro hlt
    rw [brascampLiebConst, sInf_lt_iff] at hlt
    obtain ⟨C, hC_bound, hC_lt⟩ := hlt
    exact ⟨C.toNNReal, by rwa [ENNReal.coe_toNNReal (ne_top_of_lt hC_lt)]⟩
  · rintro ⟨C, hC⟩
    exact lt_of_le_of_lt (brascampLiebConst_le_of_bound hC) ENNReal.coe_lt_top

/-- Any surjective linear map `L : ℝ^n →ₗ ℝ^r` is quasi-measure-preserving for Lebesgue measure. -/
theorem surjective_linearMap_quasiMeasurePreserving {n r : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hL : Function.Surjective L) :
    QuasiMeasurePreserving L volume volume := by
  refine ⟨L.continuous_of_finiteDimensional.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hvol
  obtain ⟨R, hLR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker L
  let k := Module.finrank ℝ K
  let bK : Module.Basis (Fin k) ℝ K := Module.finBasis ℝ K
  let e : ((Fin r → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] (Fin n → ℝ) :=
    R.comp (LinearMap.fst ℝ (Fin r → ℝ) (Fin k → ℝ)) +
      (K.subtype.comp bK.equivFun.symm.toLinearMap).comp (LinearMap.snd ℝ (Fin r → ℝ) (Fin k → ℝ))
  have hLRy : ∀ y : Fin r → ℝ, L (R y) = y := fun y => by
    have := LinearMap.congr_fun hLR y
    simpa [LinearMap.comp_apply] using this
  have hLK : ∀ z : Fin k → ℝ, L (bK.equivFun.symm z : Fin n → ℝ) = 0 := fun z =>
    LinearMap.mem_ker.mp (bK.equivFun.symm z).2
  have he_surj : Function.Surjective e := by
    intro x
    have hxK : x - R (L x) ∈ K := by
      simp only [K, LinearMap.mem_ker, map_sub, hLRy, sub_self]
    refine ⟨(L x, bK.equivFun ⟨x - R (L x), hxK⟩), ?_⟩
    simp [e]
  have he_inj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, z⟩ h0
    have hL0 : L (e (y, z)) = 0 := by rw [h0, map_zero]
    have hL_eval : L (e (y, z)) = y := by
      change L (R y + (bK.equivFun.symm z : Fin n → ℝ)) = y
      rw [map_add, hLRy y, hLK z, add_zero]
    have hy0 : y = 0 := hL_eval.symm.trans hL0
    subst hy0
    have hz_val : (bK.equivFun.symm z : Fin n → ℝ) = 0 := by
      simpa [e] using h0
    have hz0 : bK.equivFun.symm z = 0 := Subtype.ext hz_val
    have hz : z = 0 := bK.equivFun.symm.injective (by simpa using hz0)
    exact Prod.ext rfl hz
  let eEquiv : ((Fin r → ℝ) × (Fin k → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofBijective e ⟨he_inj, he_surj⟩
  have hpre : L ⁻¹' s = eEquiv '' (s ×ˢ Set.univ) := by
    ext x
    constructor
    · intro hx
      refine ⟨eEquiv.symm x, ?_, eEquiv.apply_symm_apply x⟩
      rcases hxy : eEquiv.symm x with ⟨y, z⟩
      have hx_eq : x = eEquiv (y, z) := by rw [← hxy, eEquiv.apply_symm_apply]
      have hLx : L x = y := by
        rw [hx_eq]
        change L (R y + (bK.equivFun.symm z : Fin n → ℝ)) = y
        rw [map_add, hLRy y, hLK z, add_zero]
      exact ⟨by rwa [← hLx], trivial⟩
    · rintro ⟨⟨y, z⟩, ⟨hy, _⟩, rfl⟩
      change L (R y + (bK.equivFun.symm z : Fin n → ℝ)) ∈ s
      rw [map_add, hLRy y, hLK z, add_zero]
      exact hy
  have hdim : r + k = n := by
    have h1 := eEquiv.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at h1
    exact h1
  let splitEquiv : ((Fin r → ℝ) × (Fin k → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin k) ℝ ℝ).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ (finSumFinEquiv.trans (finCongr hdim)).symm)
  let A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := eEquiv.toLinearMap.comp splitEquiv.symm.toLinearMap
  have hvol_split : volume (splitEquiv '' (s ×ˢ Set.univ)) = 0 := by
    have hzero_prod : (volume : Measure ((Fin r → ℝ) × (Fin k → ℝ))) (s ×ˢ Set.univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hvol, zero_mul]
    have hinv_mp : MeasurePreserving
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ)
          (finSumFinEquiv.trans (finCongr hdim))).symm.trans
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin k => ℝ)))
        volume volume :=
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin k => ℝ)).comp
        (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ)
          (finSumFinEquiv.trans (finCongr hdim))).symm
    have hEqImg : splitEquiv '' (s ×ˢ Set.univ) =
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ)
          (finSumFinEquiv.trans (finCongr hdim))).symm.trans
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin k => ℝ))) ⁻¹'
            (s ×ˢ Set.univ) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
        MeasurableEquiv.coe_trans, Function.comp_apply]
      constructor
      · rintro ⟨⟨y, z⟩, hy, rfl⟩
        have hback : (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin k => ℝ)
            ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ)
              (finSumFinEquiv.trans (finCongr hdim))).symm (splitEquiv (y, z)))).1 = y := by
          ext i
          simp [splitEquiv, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi,
            Equiv.sumPiEquivProdPi, LinearEquiv.sumArrowLequivProdArrow, LinearEquiv.funCongrLeft]
        rwa [hback]
      · intro hx
        refine ⟨MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin k => ℝ)
          ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ)
            (finSumFinEquiv.trans (finCongr hdim))).symm x), hx, ?_⟩
        ext i
        change (Equiv.sumArrowEquivProdArrow (Fin r) (Fin k) ℝ).symm
          (fun a => x (Fin.cast hdim (Fin.castAdd k a)),
            fun b => x (Fin.cast hdim (Fin.natAdd r b)))
          (finSumFinEquiv.symm (Fin.cast hdim.symm i)) = x i
        cases h : finSumFinEquiv.symm (Fin.cast hdim.symm i) with
        | inl a =>
          have ha : finSumFinEquiv (Sum.inl a) = Fin.cast hdim.symm i := by
            rw [← h, Equiv.apply_symm_apply]
          have hi : Fin.cast hdim (Fin.castAdd k a) = i := Fin.ext (by
            have hv := congrArg Fin.val ha
            simpa using hv)
          simp [Equiv.sumArrowEquivProdArrow_symm_apply_inl, hi]
        | inr b =>
          have hb : finSumFinEquiv (Sum.inr b) = Fin.cast hdim.symm i := by
            rw [← h, Equiv.apply_symm_apply]
          have hi : Fin.cast hdim (Fin.natAdd r b) = i := Fin.ext (by
            have hv := congrArg Fin.val hb
            simpa using hv)
          simp [Equiv.sumArrowEquivProdArrow_symm_apply_inr, hi]
    rw [hEqImg, hinv_mp.measure_preimage (hs.prod MeasurableSet.univ).nullMeasurableSet, hzero_prod]
  rw [Measure.map_apply L.continuous_of_finiteDimensional.measurable hs, hpre]
  have himg : eEquiv '' (s ×ˢ Set.univ) = A '' (splitEquiv '' (s ×ˢ Set.univ)) := by
    rw [← Set.image_comp]
    congr 1; ext p; simp [A]
  rw [himg, Measure.addHaar_image_linearMap, hvol_split, mul_zero]

end BLDefs

/-! ### Heat-kernel derivative formulas and decay bounds for `C_c^+` data -/

section HeatKernelCalculus

theorem fderiv_heatKernel_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (z v : E) :
    fderiv ℝ (heatKernel t : E → ℝ) z v = -(⟪z, v⟫ / (2 * t)) * heatKernel t z := by
  have hfn : (heatKernel t : E → ℝ) = fun x : E =>
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t)) :=
    funext (heatKernel_apply t)
  rw [hfn]
  have hnorm : HasFDerivAt (fun x : E => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have h1 := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
    convert h1 using 1
    · ext x; exact (real_inner_self_eq_norm_sq x).symm
    · ext w; simp [two_mul, real_inner_comm]
  have harg : HasFDerivAt (fun x : E => -‖x‖ ^ 2 / (4 * t))
      ((-1 / (4 * t)) • ((2 : ℝ) • innerSL ℝ z)) z := by
    have hEq : (fun x : E => -‖x‖ ^ 2 / (4 * t)) = fun x : E => (-1 / (4 * t)) * ‖x‖ ^ 2 := by
      ext x; ring
    rw [hEq]
    exact hnorm.const_mul (-1 / (4 * t))
  have hexp : HasFDerivAt (fun x : E => exp (-‖x‖ ^ 2 / (4 * t)))
      (exp (-‖z‖ ^ 2 / (4 * t)) • ((-1 / (4 * t)) • ((2 : ℝ) • innerSL ℝ z))) z :=
    harg.exp
  have hfull := hexp.const_mul ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  rw [hfull.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp [ne_of_gt ht]
  ring

theorem fderiv_fderiv_heatKernel_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (z v : E) :
    fderiv ℝ (fun y : E => fderiv ℝ (heatKernel t : E → ℝ) y v) z v =
      ((⟪z, v⟫ / (2 * t)) ^ 2 - ‖v‖ ^ 2 / (2 * t)) * heatKernel t z := by
  have hfn : (fun y : E => fderiv ℝ (heatKernel t : E → ℝ) y v) =
      fun y : E => -(⟪y, v⟫ / (2 * t)) * heatKernel t y :=
    funext fun y => fderiv_heatKernel_apply ht y v
  rw [hfn]
  have hlin : HasFDerivAt (fun y : E => -(⟪y, v⟫ / (2 * t)))
      ((-1 / (2 * t)) • (innerSL ℝ v)) z := by
    have hEq : (fun y : E => -(⟪y, v⟫ / (2 * t))) =
        fun y : E => (-1 / (2 * t)) * ⟪v, y⟫ := by
      ext y; rw [real_inner_comm]; ring
    rw [hEq]
    exact ((innerSL ℝ v).hasFDerivAt).const_mul (-1 / (2 * t))
  have hK : HasFDerivAt (heatKernel t : E → ℝ) (fderiv ℝ (heatKernel t : E → ℝ) z) z :=
    ((contDiff_heatKernel t (k := 2)).differentiable (by norm_num) z).hasFDerivAt
  have hprod : HasFDerivAt (fun y : E => -(⟪y, v⟫ / (2 * t)) * heatKernel t y) _ z :=
    hlin.mul hK
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, fderiv_heatKernel_apply ht z v]
  ring

theorem fderiv_heatKernel_convolution_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t M : ℝ} (ht : 0 < t) {g : E → ℝ} (hg : AEStronglyMeasurable g) (hM : ∀ᵐ y, ‖g y‖ ≤ M)
    (x v : E) :
    fderiv ℝ (heatKernel t ⋆ g) x v =
      ∫ z : E, fderiv ℝ (heatKernel t : E → ℝ) z v * g (x - z) := by
  have h1 := iteratedFDeriv_heatKernel_convolution ht hg hM 1 x
  have hstep : fderiv ℝ (heatKernel t ⋆ g) x v =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ ![v])
        (iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x) := by
    simp [iteratedFDeriv_one_apply]
  rw [hstep, h1]
  have hint : Integrable (fun z : E =>
      (iteratedFDeriv ℝ 1 (heatKernel t : E → ℝ) z).smulRight (g (x - z))) := by
    simpa only [ConvolutionExistsAt, ContinuousMultilinearMap.smulRightL_apply] using
      convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 => E) ℝ)
        (integrable_iteratedFDeriv_heatKernel (E := E) ht 1) hg hM x
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply, smul_eq_mul, mul_comm]

theorem fderiv_fderiv_heatKernel_convolution_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t M : ℝ} (ht : 0 < t) {g : E → ℝ} (hg : AEStronglyMeasurable g) (hM : ∀ᵐ y, ‖g y‖ ≤ M)
    (x v : E) :
    fderiv ℝ (fun y : E => fderiv ℝ (heatKernel t ⋆ g) y v) x v =
      ∫ z : E, fderiv ℝ (fun y : E => fderiv ℝ (heatKernel t : E → ℝ) y v) z v * g (x - z) := by
  have h1 := iteratedFDeriv_heatKernel_convolution ht hg hM 2 x
  have hstep : fderiv ℝ (fun y : E => fderiv ℝ (heatKernel t ⋆ g) y v) x v =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![v, v])
        (iteratedFDeriv ℝ 2 (heatKernel t ⋆ g) x) := by
    have hD : DifferentiableAt ℝ (fderiv ℝ (heatKernel t ⋆ g)) x :=
      ((contDiff_heatKernel_convolution ht hM).contDiffAt.fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)
    have hclm : HasFDerivAt (fun y : E => fderiv ℝ (heatKernel t ⋆ g) y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hD.hasFDerivAt
    rw [hclm.fderiv]
    simp [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_two_apply]
  rw [hstep, h1]
  have hint : Integrable (fun z : E =>
      (iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z).smulRight (g (x - z))) := by
    simpa only [ConvolutionExistsAt, ContinuousMultilinearMap.smulRightL_apply] using
      convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 => E) ℝ)
        (integrable_iteratedFDeriv_heatKernel (E := E) ht 2) hg hM x
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hD : DifferentiableAt ℝ (fderiv ℝ (heatKernel t : E → ℝ)) z :=
    ((contDiff_heatKernel t (k := 3)).contDiffAt.fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hclm : HasFDerivAt (fun y : E => fderiv ℝ (heatKernel t : E → ℝ) y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (heatKernel t : E → ℝ)) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hD.hasFDerivAt
  rw [hclm.fderiv]
  simp [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_two_apply, smul_eq_mul, mul_comm]

theorem heatKernel_conv_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t : ℝ} (ht : 0 < t) {g : E → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_supp : HasCompactSupport g) (hg_int : 0 < ∫ y, g y) (x : E) :
    0 < (heatKernel t ⋆ g) x := by
  have hne0 : ∃ y₀ : E, 0 < g y₀ := by
    by_contra h
    push Not at h
    have h0 : g = 0 := funext fun y => le_antisymm (h y) (hg_nn y)
    rw [h0] at hg_int
    simp at hg_int
  obtain ⟨y₀, hy₀⟩ := hne0
  have hcont_int : Continuous (fun z : E => heatKernel t z * g (x - z)) :=
    (contDiff_heatKernel t (k :=
      0)).continuous.mul (hg_cont.comp (continuous_const.sub continuous_id))
  have hnn_int : ∀ z : E, 0 ≤ heatKernel t z * g (x - z) :=
    fun z => mul_nonneg (heatKernel_pos ht z).le (hg_nn _)
  have hpos_at : 0 < heatKernel t (x - y₀) * g (x - (x - y₀)) := by
    rw [sub_sub_cancel]
    exact mul_pos (heatKernel_pos ht _) hy₀
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact hcont_int.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.mul_left (hg_supp.comp_homeomorph (Homeomorph.subLeft x)))
    hnn_int (ne_of_gt hpos_at)

theorem heatKernel_conv_gaussian_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t R : ℝ} (ht : 0 < t) {g : E → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_supp : ∀ y, R < ‖y‖ → g y = 0) (x : E) :
    (heatKernel t ⋆ g) x ≤
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (R ^ 2 / (4 * t)) *
        (∫ y, g y) * exp (-‖x‖ ^ 2 / (8 * t)) := by
  have hg_int : Integrable g :=
    hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt; push Not at hlt; exact hy (hg_supp y hlt))
  have hint_sub : Integrable (fun z : E => g (x - z)) := by
    simpa using hg_int.comp_sub_left x
  have hint_lhs : Integrable (fun z : E => heatKernel t z * g (x - z)) := by
    refine (hint_sub.const_mul ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mono'
      ((contDiff_heatKernel t (k := 0)).continuous.aestronglyMeasurable.mul
        hint_sub.aestronglyMeasurable) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht z), abs_of_nonneg (hg_nn _)]
    exact mul_le_mul_of_nonneg_right (heatKernel_le ht z) (hg_nn _)
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  let C := (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (R ^ 2 / (4 * t)) *
    exp (-‖x‖ ^ 2 / (8 * t))
  have hle : ∀ z : E, heatKernel t z * g (x - z) ≤ C * g (x - z) := fun z => by
    by_cases hR : R < ‖x - z‖
    · simp [hg_supp (x - z) hR]
    · push Not at hR
      refine mul_le_mul_of_nonneg_right ?_ (hg_nn _)
      rw [heatKernel_apply]
      dsimp only [C]
      rw [mul_assoc ((4 * π * t) ^ _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have htri : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by
        simpa [add_sub_cancel] using norm_add_le z (x - z)
      have hsq : ‖x‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * R ^ 2 := by
        have h1 : ‖x‖ ≤ ‖z‖ + R := by linarith
        have h2 : 0 ≤ (‖z‖ - R) ^ 2 := sq_nonneg _
        nlinarith [norm_nonneg x, norm_nonneg z]
      have h4t : 0 < 8 * t := by positivity
      rw [show R ^ 2 / (4 * t) + -‖x‖ ^ 2 / (8 * t) = (2 * R ^ 2 - ‖x‖ ^ 2) / (8 * t) by
        field_simp [ne_of_gt ht]; ring]
      rw [show -‖z‖ ^ 2 / (4 * t) = (-2 * ‖z‖ ^ 2) / (8 * t) by
        field_simp [ne_of_gt ht]; ring]
      exact div_le_div_of_nonneg_right (by linarith) h4t.le
  calc ∫ z : E, heatKernel t z * g (x - z)
      ≤ ∫ z : E, C * g (x - z) :=
        integral_mono hint_lhs (hint_sub.const_mul C) hle
    _ = C * ∫ z : E, g (x - z) := integral_const_mul C _
    _ = C * ∫ y : E, g y := by rw [integral_sub_left_eq_self g volume x]
    _ = (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (R ^ 2 / (4 * t)) *
          (∫ y, g y) * exp (-‖x‖ ^ 2 / (8 * t)) := by dsimp only [C]; ring

theorem heatKernel_conv_deriv_ratio_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t R : ℝ} (ht : 0 < t) {g : E → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_supp : ∀ y, R < ‖y‖ → g y = 0) (x v : E) :
    |fderiv ℝ (heatKernel t ⋆ g) x v| ≤
        ((‖x‖ + R) * ‖v‖ / (2 * t)) * (heatKernel t ⋆ g) x ∧
    |fderiv ℝ (fun y : E => fderiv ℝ (heatKernel t ⋆ g) y v) x v| ≤
        (((‖x‖ + R) * ‖v‖ / (2 * t)) ^ 2 + ‖v‖ ^ 2 / (2 * t)) * (heatKernel t ⋆ g) x ∧
    |Δ (heatKernel t ⋆ g) x| ≤
        ((‖x‖ + R) ^ 2 / (4 * t ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * t)) *
          (heatKernel t ⋆ g) x := by
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt; exact hy (hg_supp y hlt)
  obtain ⟨M, hM_all⟩ := hg_cont.bounded_above_of_compact_support hg_cs
  have hM : ∀ᵐ y : E, ‖g y‖ ≤ max M 0 :=
    Filter.Eventually.of_forall fun y => (hM_all y).trans (le_max_left M 0)
  have hK_int : Integrable (fun z : E => heatKernel t z * g (x - z)) := by
    refine ((integrable_heatKernel (E := E) ht).const_mul (max M 0)).mono'
      ((contDiff_heatKernel t (k := 0)).continuous.aestronglyMeasurable.mul
        (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht z), abs_of_nonneg (hg_nn _)]
    have hgle : g (x - z) ≤ max M 0 := by
      have h1 := (hM_all (x - z)).trans (le_max_left M 0)
      rwa [Real.norm_eq_abs, abs_of_nonneg (hg_nn _)] at h1
    calc heatKernel t z * g (x - z)
        ≤ heatKernel t z * max M 0 :=
          mul_le_mul_of_nonneg_left hgle (heatKernel_pos ht z).le
      _ = max M 0 * heatKernel t z := mul_comm _ _
  have hconv_eq : (heatKernel t ⋆ g) x = ∫ z : E, heatKernel t z * g (x - z) := by
    rw [convolution_def]; simp [smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [fderiv_heatKernel_convolution_apply ht hg_cont.aestronglyMeasurable hM x v, hconv_eq,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hK_int.const_mul _)
      (Filter.Eventually.of_forall fun z => ?_)
    by_cases hR : R < ‖x - z‖
    · simp [hg_supp (x - z) hR]
    · push Not at hR
      rw [fderiv_heatKernel_apply ht z v, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (heatKernel_pos ht z), abs_of_nonneg (hg_nn _)]
      have htri : ‖z‖ ≤ ‖x‖ + R := by
        calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le x (x - z)
          _ ≤ ‖x‖ + R := add_le_add_right hR _
      have hcs : |⟪z, v⟫ / (2 * t)| ≤ (‖x‖ + R) * ‖v‖ / (2 * t) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * t)]
        exact div_le_div_of_nonneg_right
          ((abs_real_inner_le_norm z v).trans (mul_le_mul_of_nonneg_right htri (norm_nonneg v)))
          (by positivity)
      have hnn : 0 ≤ heatKernel t z * g (x - z) :=
        mul_nonneg (heatKernel_pos ht z).le (hg_nn _)
      calc |⟪z, v⟫ / (2 * t)| * heatKernel t z * g (x - z)
          = |⟪z, v⟫ / (2 * t)| * (heatKernel t z * g (x - z)) := mul_assoc _ _ _
        _ ≤ ((‖x‖ + R) * ‖v‖ / (2 * t)) * (heatKernel t z * g (x - z)) :=
          mul_le_mul_of_nonneg_right hcs hnn
  · rw [fderiv_fderiv_heatKernel_convolution_apply ht hg_cont.aestronglyMeasurable hM x v, hconv_eq,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hK_int.const_mul _)
      (Filter.Eventually.of_forall fun z => ?_)
    by_cases hR : R < ‖x - z‖
    · simp [hg_supp (x - z) hR]
    · push Not at hR
      rw [fderiv_fderiv_heatKernel_apply ht z v, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (heatKernel_pos ht z), abs_of_nonneg (hg_nn _)]
      have htri : ‖z‖ ≤ ‖x‖ + R := by
        calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le x (x - z)
          _ ≤ ‖x‖ + R := add_le_add_right hR _
      have hcs : |⟪z, v⟫ / (2 * t)| ≤ (‖x‖ + R) * ‖v‖ / (2 * t) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * t)]
        exact div_le_div_of_nonneg_right
          ((abs_real_inner_le_norm z v).trans (mul_le_mul_of_nonneg_right htri (norm_nonneg v)))
          (by positivity)
      have hsq : (⟪z, v⟫ / (2 * t)) ^ 2 ≤ ((‖x‖ + R) * ‖v‖ / (2 * t)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have hcoeff : |(⟪z, v⟫ / (2 * t)) ^ 2 - ‖v‖ ^ 2 / (2 * t)| ≤
          ((‖x‖ + R) * ‖v‖ / (2 * t)) ^ 2 + ‖v‖ ^ 2 / (2 * t) :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity : 0 ≤ ‖v‖ ^ 2 / (2 * t))]
          exact add_le_add_left hsq _)
      have hnn : 0 ≤ heatKernel t z * g (x - z) :=
        mul_nonneg (heatKernel_pos ht z).le (hg_nn _)
      calc |(⟪z, v⟫ / (2 * t)) ^ 2 - ‖v‖ ^ 2 / (2 * t)| * heatKernel t z * g (x - z)
          = |(⟪z, v⟫ / (2 * t)) ^ 2 - ‖v‖ ^ 2 / (2 * t)| * (heatKernel t z * g (x - z)) :=
            mul_assoc _ _ _
        _ ≤ (((‖x‖ + R) * ‖v‖ / (2 * t)) ^ 2 + ‖v‖ ^ 2 / (2 * t)) *
              (heatKernel t z * g (x - z)) :=
          mul_le_mul_of_nonneg_right hcoeff hnn
  · rw [laplacian_heatKernel_convolution ht hg_cont.aestronglyMeasurable hM x, convolution_def,
      hconv_eq, ← integral_const_mul, ← Real.norm_eq_abs]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine norm_integral_le_of_norm_le (hK_int.const_mul _)
      (Filter.Eventually.of_forall fun z => ?_)
    by_cases hR : R < ‖x - z‖
    · simp [hg_supp (x - z) hR]
    · push Not at hR
      rw [laplacian_heatKernel t z, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (heatKernel_pos ht z), abs_of_nonneg (hg_nn _)]
      have htri : ‖z‖ ≤ ‖x‖ + R := by
        calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le x (x - z)
          _ ≤ ‖x‖ + R := add_le_add_right hR _
      have hsq : ‖z‖ ^ 2 ≤ (‖x‖ + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcoeff : |‖z‖ ^ 2 / (4 * t ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * t)| ≤
          (‖x‖ + R) ^ 2 / (4 * t ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * t) :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact add_le_add_left (div_le_div_of_nonneg_right hsq (by positivity)) _)
      have hnn : 0 ≤ heatKernel t z * g (x - z) :=
        mul_nonneg (heatKernel_pos ht z).le (hg_nn _)
      calc |‖z‖ ^ 2 / (4 * t ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * t)| *
              heatKernel t z * g (x - z)
          = |‖z‖ ^ 2 / (4 * t ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * t)| *
              (heatKernel t z * g (x - z)) := mul_assoc _ _ _
        _ ≤ ((‖x‖ + R) ^ 2 / (4 * t ^ 2) + (Module.finrank ℝ E : ℝ) / (2 * t)) *
              (heatKernel t z * g (x - z)) :=
          mul_le_mul_of_nonneg_right hcoeff hnn

end HeatKernelCalculus

/-! ### Vanishing integral of the Laplacian for rapidly decaying `C^2` functions -/

section LaplacianIntegralZero

private lemma integral_fderiv_coord_eq_zero {n : ℕ} (i : Fin n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_diff : ∀ x, DifferentiableAt ℝ g x)
    (hderiv_int : Integrable (fun x => fderiv ℝ g x (EuclideanSpace.basisFun (Fin n) ℝ i)))
    (hdecay : ∀ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun s : ℝ => g (x + s • EuclideanSpace.basisFun (Fin n) ℝ i)) atBot (𝓝 0) ∧
      Tendsto (fun s : ℝ => g (x + s • EuclideanSpace.basisFun (Fin n) ℝ i)) atTop (𝓝 0)) :
    ∫ x : EuclideanSpace ℝ (Fin n), fderiv ℝ g x (EuclideanSpace.basisFun (Fin n) ℝ i) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n' =>
    let e_i := EuclideanSpace.basisFun (Fin (n' + 1)) ℝ i
    let h : (Fin (n' + 1) → ℝ) → ℝ :=
      fun y => fderiv ℝ g (WithLp.toLp 2 y) e_i
    have hmp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n' + 1) → ℝ)) volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n' + 1))).symm
    have hEq1 : ∫ x : EuclideanSpace ℝ (Fin (n' + 1)), fderiv ℝ g x e_i =
        ∫ y : Fin (n' + 1) → ℝ, h y := by
      simpa [h] using (hmp1.integral_comp' (fun x => fderiv ℝ g x e_i)).symm
    rw [hEq1]
    have hh_int : Integrable h :=
      (hmp1.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin (n' + 1) → ℝ)).measurableEmbedding).mpr
        hderiv_int
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => ℝ) i
    have hmp2 : MeasurePreserving split.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n' + 1) => ℝ) i).symm
    have hEq2 : ∫ y : Fin (n' + 1) → ℝ, h y =
        ∫ p : ℝ × (Fin n' → ℝ), h (split.symm p) :=
      (hmp2.integral_comp' h).symm
    rw [hEq2]
    have hp_int : Integrable (fun p : ℝ × (Fin n' → ℝ) => h (split.symm p)) :=
      (hmp2.integrable_comp_emb split.symm.measurableEmbedding).mpr hh_int
    rw [Measure.volume_eq_prod, integral_prod_symm _ hp_int]
    have hslice_int : ∀ᵐ w : Fin n' → ℝ,
        Integrable (fun s : ℝ => h (split.symm (s, w))) :=
      hp_int.prod_left_ae
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hslice_int] with w hw_int
    let x0 : EuclideanSpace ℝ (Fin (n' + 1)) := WithLp.toLp 2 (split.symm (0, w))
    have hline : ∀ s : ℝ, WithLp.toLp 2 (split.symm (s, w)) = x0 + s • e_i := fun s => by
      ext j
      simp only [x0, e_i, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, EuclideanSpace.basisFun_apply, split,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hji : j = i
      · subst hji; simp [Fin.insertNth_apply_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hderiv_s : ∀ s : ℝ, HasDerivAt (fun t : ℝ => g (x0 + t • e_i))
        (h (split.symm (s, w))) s := fun s => by
      have haff : HasDerivAt (fun t : ℝ => x0 + t • e_i) e_i s := by
        simpa using ((hasDerivAt_id s).smul_const e_i).const_add x0
      have hcomp := (hg_diff (x0 + s • e_i)).hasFDerivAt.comp_hasDerivAt s haff
      rw [show h (split.symm (s, w)) = fderiv ℝ g (x0 + s • e_i) e_i by simp [h, hline s]]
      exact hcomp
    have h0 := integral_of_hasDerivAt_of_tendsto hderiv_s hw_int (hdecay x0).1 (hdecay x0).2
    simpa using h0

theorem integral_laplacian_eq_zero {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_c2 : ContDiff ℝ 2 F)
    (hii_int : ∀ i : Fin n,
      Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ F y (EuclideanSpace.basisFun (Fin n) ℝ i)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i)))
    (hdecay : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      Tendsto (fun s : ℝ =>
        fderiv ℝ F (x + s • EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ i)) atBot (𝓝 0) ∧
      Tendsto (fun s : ℝ =>
        fderiv ℝ F (x + s • EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ i)) atTop (𝓝 0)) :
    ∫ x : EuclideanSpace ℝ (Fin n), Δ F x = 0 := by
  have hlap : ∀ x : EuclideanSpace ℝ (Fin n),
      Δ F x = ∑ i : Fin n,
        fderiv ℝ (fun y => fderiv ℝ F y (EuclideanSpace.basisFun (Fin n) ℝ i)) x
          (EuclideanSpace.basisFun (Fin n) ℝ i) := fun x =>
    laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ)
      ((hF_c2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
  simp_rw [hlap]
  rw [integral_finsetSum _ fun i _ => hii_int i]
  refine Finset.sum_eq_zero fun i _ => integral_fderiv_coord_eq_zero i ?_ (hii_int i) (hdecay i)
  intro x
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).differentiableAt.comp
    x ((hF_c2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x))

end LaplacianIntegralZero

/-! ### Rectangular Euclidean CLMs and geometric BL co-isometry identities -/

section GeometricIdentities

/-- Continuous linear map `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r)` induced by a
rectangular real matrix `A : Matrix (Fin r) (Fin n) ℝ`. -/
noncomputable def rectToEuclideanCLM {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

@[simp]
theorem ofLp_rectToEuclideanCLM {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (rectToEuclideanCLM A x).ofLp = A *ᵥ x.ofLp := by
  ext i
  simp [rectToEuclideanCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

@[simp]
theorem rectToEuclideanCLM_apply {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    (rectToEuclideanCLM A x).ofLp i = (A *ᵥ x.ofLp) i := by
  rw [ofLp_rectToEuclideanCLM]

theorem rectToEuclideanCLM_inner_transpose {n r : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin r)) :
    ⟪rectToEuclideanCLM A x, y⟫ = ⟪x, rectToEuclideanCLM Aᵀ y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_rectToEuclideanCLM]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

theorem coisometry_norm_transpose {n r : ℕ} {A : Matrix (Fin r) (Fin n) ℝ}
    (hA : A * Aᵀ = 1) (y : EuclideanSpace ℝ (Fin r)) :
    ‖rectToEuclideanCLM Aᵀ y‖ = ‖y‖ := by
  have hsq : ‖rectToEuclideanCLM Aᵀ y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← rectToEuclideanCLM_inner_transpose]
    have hmul : rectToEuclideanCLM A (rectToEuclideanCLM Aᵀ y) = y := by
      ext i
      rw [ofLp_rectToEuclideanCLM, ofLp_rectToEuclideanCLM, Matrix.mulVec_mulVec, hA,
        Matrix.one_mulVec]
    rw [hmul]
  nlinarith [norm_nonneg (rectToEuclideanCLM Aᵀ y), norm_nonneg y]

theorem coisometry_norm_le {n r : ℕ} {A : Matrix (Fin r) (Fin n) ℝ}
    (hA : A * Aᵀ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖rectToEuclideanCLM A x‖ ≤ ‖x‖ := by
  have hsq : ‖rectToEuclideanCLM A x‖ ^ 2 ≤ ‖x‖ * ‖rectToEuclideanCLM A x‖ := by
    rw [← real_inner_self_eq_norm_sq, rectToEuclideanCLM_inner_transpose]
    calc ⟪x, rectToEuclideanCLM Aᵀ (rectToEuclideanCLM A x)⟫
        ≤ ‖x‖ * ‖rectToEuclideanCLM Aᵀ (rectToEuclideanCLM A x)‖ := real_inner_le_norm _ _
      _ = ‖x‖ * ‖rectToEuclideanCLM A x‖ := by rw [coisometry_norm_transpose hA]
  by_cases h0 : ‖rectToEuclideanCLM A x‖ = 0
  · rw [h0]; exact norm_nonneg x
  · have hpos : 0 < ‖rectToEuclideanCLM A x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem gradient_comp_rectToEuclideanCLM {n r : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    {v : EuclideanSpace ℝ (Fin r) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : DifferentiableAt ℝ v (rectToEuclideanCLM A x)) :
    gradient (v ∘ rectToEuclideanCLM A) x =
      rectToEuclideanCLM Aᵀ (gradient v (rectToEuclideanCLM A x)) := by
  apply ext_inner_right ℝ
  intro w
  rw [gradient, InnerProductSpace.toDual_symm_apply,
    ((hv.hasFDerivAt.comp x (rectToEuclideanCLM A).hasFDerivAt).fderiv),
    ContinuousLinearMap.comp_apply, real_inner_comm w _, ← rectToEuclideanCLM_inner_transpose,
    real_inner_comm _ (rectToEuclideanCLM A w), gradient, InnerProductSpace.toDual_symm_apply]

theorem laplacian_comp_coisometry {n r : ℕ} {A : Matrix (Fin r) (Fin n) ℝ}
    (hA : A * Aᵀ = 1) {v : EuclideanSpace ℝ (Fin r) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v (rectToEuclideanCLM A x)) :
    Δ (v ∘ rectToEuclideanCLM A) x = Δ v (rectToEuclideanCLM A x) := by
  let L := rectToEuclideanCLM A
  let en := EuclideanSpace.basisFun (Fin n) ℝ
  let er := EuclideanSpace.basisFun (Fin r) ℝ
  have hv1 : DifferentiableAt ℝ (fderiv ℝ v) (L x) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp_c2 : ContDiffAt ℝ 2 (v ∘ L) x := hv.comp x L.contDiff.contDiffAt
  have hcomp_d : DifferentiableAt ℝ (fderiv ℝ (v ∘ L)) x :=
    (hcomp_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [laplacian_eq_sum_fderiv_fderiv_apply en hcomp_d,
    laplacian_eq_sum_fderiv_fderiv_apply er hv1]
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun y => fderiv ℝ (v ∘ L) y (en i)) x (en i) =
        fderiv ℝ (fderiv ℝ v) (L x) (L (en i)) (L (en i)) := fun i => by
    have heq_fderiv : ∀ᶠ y in 𝓝 x,
        fderiv ℝ (v ∘ L) y (en i) = fderiv ℝ v (L y) (L (en i)) := by
      filter_upwards [L.continuous.continuousAt.eventually
        (hv.eventually (by decide : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞)))] with y hy
      have hdy : DifferentiableAt ℝ v (L y) := hy.differentiableAt (by norm_num)
      rw [(hdy.hasFDerivAt.comp y L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
    have hD2 : HasFDerivAt (fun y => fderiv ℝ v (L y) (L (en i)))
        (((ContinuousLinearMap.apply ℝ ℝ (L (en i))).comp
          (fderiv ℝ (fderiv ℝ v) (L x))).comp L) x :=
      ((ContinuousLinearMap.apply ℝ ℝ (L (en i))).hasFDerivAt.comp (L x) hv1.hasFDerivAt).comp
        x L.hasFDerivAt
    rw [(hD2.congr_of_eventuallyEq heq_fderiv).fderiv]
    rfl
  simp_rw [hterm]
  have hterm_r : ∀ a : Fin r,
      fderiv ℝ (fun y => fderiv ℝ v y (er a)) (L x) (er a) =
        fderiv ℝ (fderiv ℝ v) (L x) (er a) (er a) := fun a => by
    have hD2 : HasFDerivAt (fun y => fderiv ℝ v y (er a))
        ((ContinuousLinearMap.apply ℝ ℝ (er a)).comp (fderiv ℝ (fderiv ℝ v) (L x))) (L x) :=
      (ContinuousLinearMap.apply ℝ ℝ (er a)).hasFDerivAt.comp (L x) hv1.hasFDerivAt
    rw [hD2.fderiv]
    rfl
  simp_rw [hterm_r]
  have hLe : ∀ i : Fin n, L (en i) = ∑ a : Fin r, A a i • er a := fun i => by
    ext a
    simp only [L, en, er, rectToEuclideanCLM_apply, EuclideanSpace.basisFun_apply, Matrix.mulVec,
      dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro h; exact (h (Finset.mem_univ a)).elim
  let H := fderiv ℝ (fderiv ℝ v) (L x)
  calc ∑ i : Fin n, H (L (en i)) (L (en i))
      = ∑ i : Fin n, ∑ a : Fin r, ∑ b : Fin r, (A a i * A b i) * H (er a) (er b) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hstep1 : H (L (en i)) = ∑ a : Fin r, A a i • H (er a) := by
          rw [hLe i, map_sum]
          refine Finset.sum_congr rfl fun a _ => map_smul H (A a i) (er a)
        rw [hstep1, sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_apply, hLe i, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, smul_eq_mul, smul_eq_mul]; ring
    _ = ∑ a : Fin r, ∑ b : Fin r, (∑ i : Fin n, A a i * A b i) * H (er a) (er b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ a : Fin r, ∑ b : Fin r, (if a = b then (1 : ℝ) else 0) * H (er a) (er b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hab : ∑ i : Fin n, A a i * A b i = (A * Aᵀ) a b := by
          simp [Matrix.mul_apply, Matrix.transpose_apply]
        rw [hab, hA, Matrix.one_apply]
    _ = ∑ a : Fin r, H (er a) (er a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact (h (Finset.mem_univ a)).elim

theorem geometric_sum_rank {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (horth : ∀ k, B k * (B k)ᵀ = 1) (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1) :
    ∑ k : Fin m, p k * (r k : ℝ) = (n : ℝ) := by
  have htr := congrArg Matrix.trace hframe
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htr
  rw [← htr]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, horth k, Matrix.trace_one,
    Fintype.card_fin]

theorem geometric_sum_norm_sq {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin m, p k * ‖rectToEuclideanCLM (B k) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 : ∀ k : Fin m, ‖rectToEuclideanCLM (B k) x‖ ^ 2 =
      ⟪x, rectToEuclideanCLM ((B k)ᵀ * B k) x⟫ := fun k => by
    rw [← real_inner_self_eq_norm_sq, rectToEuclideanCLM_inner_transpose]
    congr 1; ext i
    rw [ofLp_rectToEuclideanCLM, ofLp_rectToEuclideanCLM, ofLp_rectToEuclideanCLM,
      Matrix.mulVec_mulVec]
  simp_rw [h1]
  calc ∑ k : Fin m, p k * ⟪x, rectToEuclideanCLM ((B k)ᵀ * B k) x⟫
      = ⟪x, ∑ k : Fin m, p k • rectToEuclideanCLM ((B k)ᵀ * B k) x⟫ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right]
    _ = ⟪x, rectToEuclideanCLM (∑ k : Fin m, p k • ((B k)ᵀ * B k)) x⟫ := by
        congr 1; ext i
        simp [rectToEuclideanCLM_apply, Matrix.sum_mulVec, Matrix.smul_mulVec]
    _ = ⟪x, x⟫ := by
        rw [hframe]
        congr 1; ext i; simp [rectToEuclideanCLM_apply]
    _ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x

theorem geometric_norm_sq_sub_sum {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1)
    (v : (k : Fin m) → EuclideanSpace ℝ (Fin (r k))) :
    let w : EuclideanSpace ℝ (Fin n) :=
      ∑ k : Fin m, p k • rectToEuclideanCLM (B k)ᵀ (v k)
    (∑ k : Fin m, p k * ‖v k‖ ^ 2) - ‖w‖ ^ 2 =
      ∑ k : Fin m, p k * ‖v k - rectToEuclideanCLM (B k) w‖ ^ 2 := by
  intro w
  have hexp : ∀ k : Fin m,
      ‖v k - rectToEuclideanCLM (B k) w‖ ^ 2 =
        ‖v k‖ ^ 2 - 2 * ⟪v k, rectToEuclideanCLM (B k) w⟫ +
          ‖rectToEuclideanCLM (B k) w‖ ^ 2 := fun k => by
    rw [norm_sub_sq_real]
  simp_rw [hexp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    geometric_sum_norm_sq hframe w]
  have hcross : ∑ k : Fin m, p k * (2 * ⟪v k, rectToEuclideanCLM (B k) w⟫) = 2 * ‖w‖ ^ 2 := by
    have h1 : ∀ k : Fin m,
        p k * (2 * ⟪v k, rectToEuclideanCLM (B k) w⟫) =
          2 * ⟪p k • rectToEuclideanCLM (B k)ᵀ (v k), w⟫ := fun k => by
      rw [real_inner_smul_left, real_inner_comm _ (v k), rectToEuclideanCLM_inner_transpose,
        real_inner_comm _ w]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, ← sum_inner]
    exact congrArg (2 * ·) (real_inner_self_eq_norm_sq w)
  rw [hcross]
  ring

end GeometricIdentities


section GaussianHelpers

theorem integrable_poly_mul_exp_neg_sq {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => (1 + ‖x‖ ^ 2) * exp (-c * ‖x‖ ^ 2)) := by
  let t : ℝ := 1 / (4 * c)
  have ht : 0 < t := by positivity
  have h0 := integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht
  have h2 := integrable_norm_rpow_mul_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht
    (α := 2) (by norm_num)
  have hEq : (fun x : EuclideanSpace ℝ (Fin n) => (1 + ‖x‖ ^ 2) * exp (-c * ‖x‖ ^ 2)) =
      fun x => ((4 * π * t) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2)) *
        (heatKernel t x + ‖x‖ ^ (2 : ℝ) * heatKernel t x) := by
    ext x
    rw [heatKernel_apply]
    have hpow : (4 * π * t) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) *
        (4 * π * t) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < 4 * π * t)]
      have hsum : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 +
          -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 = 0 := by ring
      rw [hsum, Real.rpow_zero]
    have hexp : -‖x‖ ^ 2 / (4 * t) = -c * ‖x‖ ^ 2 := by
      dsimp only [t]; field_simp [ne_of_gt hc]
    rw [hexp, Real.rpow_two]
    calc (1 + ‖x‖ ^ 2) * exp (-c * ‖x‖ ^ 2)
        = 1 * ((1 + ‖x‖ ^ 2) * exp (-c * ‖x‖ ^ 2)) := (one_mul _).symm
      _ = ((4 * π * t) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) *
            (4 * π * t) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2)) *
            ((1 + ‖x‖ ^ 2) * exp (-c * ‖x‖ ^ 2)) := by rw [hpow]
      _ = _ := by ring
  rw [hEq]
  exact (h0.add h2).const_mul _

theorem tendsto_poly_exp_neg_sq_line {n : ℕ} {c : ℝ} (hc : 0 < c)
    (x v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    Tendsto (fun s : ℝ => (1 + ‖x + s • v‖) * exp (-c * ‖x + s • v‖ ^ 2)) atBot (𝓝 0) ∧
    Tendsto (fun s : ℝ => (1 + ‖x + s • v‖) * exp (-c * ‖x + s • v‖ ^ 2)) atTop (𝓝 0) := by
  have h1d : Tendsto (fun u : ℝ => (1 + u) * exp (-c * u ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun u : ℝ => exp (-(c * u ^ 2))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_neg_atBot_iff]
      exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc
    have hlin : Tendsto (fun u : ℝ => u * exp (-(c * u ^ 2))) atTop (𝓝 0) := by
      have hdom : ∀ᶠ u : ℝ in atTop, ‖u * exp (-(c * u ^ 2))‖ ≤
        (2 / c) * exp (-(c / 2) * u ^ 2) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
        have hu0 : 0 ≤ u := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu0 (Real.exp_pos _).le)]
        have hstep : (c / 2) * u ≤ exp ((c / 2) * u ^ 2) := by
          have h1 := Real.add_one_le_exp ((c / 2) * u ^ 2)
          have h2 : u ≤ u ^ 2 := by nlinarith
          nlinarith
        have hmul : u * exp (-(c * u ^ 2)) =
          (u * exp (-(c / 2) * u ^ 2)) * exp (-(c / 2) * u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have hbd : u * exp (-(c / 2) * u ^ 2) ≤ 2 / c := by
          have hpos : 0 < exp ((c / 2) * u ^ 2) := Real.exp_pos _
          rw [show -(c / 2) * u ^ 2 = -((c / 2) * u ^ 2) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_iff₀ hpos]
          have : (2 / c) * ((c / 2) * u) = u := by field_simp [ne_of_gt hc]
          nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hc]
        rw [hmul]
        exact mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
      have hlim : Tendsto (fun u : ℝ => (2 / c) * exp (-(c / 2) * u ^ 2)) atTop (𝓝 0) := by
        have h2 : Tendsto (fun u : ℝ => exp (-(c / 2) * u ^ 2)) atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          have : (fun u : ℝ => -(c / 2) * u ^ 2) = fun u => -((c / 2) * u ^ 2) := by ext u; ring
          rw [this, Filter.tendsto_neg_atBot_iff]
          exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity)
        simpa using h2.const_mul (2 / c)
      exact squeeze_zero_norm' hdom hlim
    have hsum : Tendsto (fun u : ℝ => exp (-(c * u ^ 2)) + u * exp (-(c * u ^ 2))) atTop (𝓝 0) := by
      simpa using hsq.add hlin
    exact hsum.congr fun u => by rw [show -(c * u ^ 2) = -c * u ^ 2 by ring]; ring
  have hnorm_top : Tendsto (fun s : ℝ => ‖x + s • v‖) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨max 0 (M + ‖x‖), fun s hs => ?_⟩
    have hs0 : 0 ≤ s := le_trans (le_max_left _ _) hs
    have h1 : ‖s • v‖ - ‖x‖ ≤ ‖x + s • v‖ := by
      have := norm_sub_le (x + s • v) x
      simpa [add_sub_cancel_left] using this
    rw [norm_smul, Real.norm_of_nonneg hs0, hv, mul_one] at h1
    linarith [le_max_right (0 : ℝ) (M + ‖x‖)]
  have hnorm_bot : Tendsto (fun s : ℝ => ‖x + s • v‖) atBot atTop := by
    rw [Filter.tendsto_atBot_atTop]
    intro M
    refine ⟨-(max 0 (M + ‖x‖)), fun s hs => ?_⟩
    have hs0 : s ≤ 0 := by linarith [le_max_left (0 : ℝ) (M + ‖x‖)]
    have h1 : ‖s • v‖ - ‖x‖ ≤ ‖x + s • v‖ := by
      have := norm_sub_le (x + s • v) x
      simpa [add_sub_cancel_left] using this
    rw [norm_smul, Real.norm_of_nonpos hs0, hv, mul_one] at h1
    linarith [le_max_right (0 : ℝ) (M + ‖x‖)]
  exact ⟨h1d.comp hnorm_bot, h1d.comp hnorm_top⟩

end GaussianHelpers

end Papers.arxiv_2608_13972
