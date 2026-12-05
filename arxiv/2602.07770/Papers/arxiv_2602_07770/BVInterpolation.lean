module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.BVInterpolationGaussGreen

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2602_07770.GradientConvergence
import TauCeti.Analysis.BoundedVariation.Convolution
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Gradient Interpolation Inequality (`Proposition 4.1`)

Formalization of Proposition 4.1 (`prop:interpolation`, `(4.2)`) and the gradient-difference
remark (`main.tex:979–981`) of *Structure Preserving Approximation of Semiconcave Functions*
(`arXiv:2602.07770`, v2) in Lean with standard Lean axioms, building on
`Papers.«arxiv-2602.07770».BVInterpolationGaussGreen`:

* `not_bv_interpolation_of_seminorm_only`: witness on `Ω = (-1, 1) ⊆ ℝ¹` showing why full `BV`
  norm (`bvVecNorm`) is required rather than the total-variation seminorm alone.
* `exists_bv_interpolation_const`, `exists_bv_interpolation_ineq`: `L²` and `L^p` (`1 ≤ p`)
  gradient interpolation inequalities via dilation, mollification, and chart Gauss–Green bounds.
* `gradient_sub_ae_of_lipschitzOnWith`, `exists_bv_interpolation_diff_ineq`,
  `tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_bv`: gradient difference interpolation and
  `L^p(Ω)` convergence under uniform `Lip(closure Ω)` and `BV(Ω)` bounds (`main.tex:979–981`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_07770

/-! ### Counterexample to seminorm-only interpolation -/

section SeminormCounterexample

/-- **Necessity of the full `BV` norm (`main.tex:264–268`)**: on `Ω = (-1, 1) ⊆ ℝ¹` and
`v(x) = x₀`, the gradient `∇ v` is constant with `totalVariationOn volume Ω (∇ v)_0 = 0`,
whereas `0 < (eLpNorm (∇ v) 2 (volume.restrict Ω)).toReal`, so `prop:interpolation` fails if
`bvVecNorm` is replaced by the total variation seminorm alone. -/
theorem not_bv_interpolation_of_seminorm_only :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    ∃ hΩ : IsPaperDomain Ω,
      LipschitzOnWith 1 v (closure Ω) ∧ IsGradBVOn hΩ v ∧
      TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp 0) = 0 ∧
      0 < (eLpNorm (∇ v) 2 (volume.restrict Ω)).toReal ∧
      ¬ ∃ K : ℝ, ∫ x in Ω, ‖∇ v x‖ ^ 2 ≤ K * (⨆ x : ↥(closure Ω), |v x.1|) *
        (∑ j : Fin 1, (TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩
          (fun x ↦ (∇ v x).ofLp j)).toReal) := by
  intro Ω v
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 1)
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hv_grad (x) : ∇ v x = e := by
    have hv_eq : v = ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e) :=
      funext fun z ↦ by
        simp [v, e, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [hv_eq]
    exact (hasGradientAt_iff_hasFDerivAt.2
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e).hasFDerivAt).gradient
  have hv_lip : LipschitzOnWith 1 v (closure Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      simpa [v] using PiLp.norm_apply_le (x - y) 0
  have hcomp_eq : (fun x ↦ (∇ v x).ofLp 0) = fun _ ↦ (1 : ℝ) := by
    ext x; simp [hv_grad x, e, EuclideanSpace.single]
  have htv0 : TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp 0) = 0 := by
    rw [hcomp_eq]; exact TauCeti.totalVariationOn_const 1
  have hmem : IsGradBVOn hΩ v := (isGradBVOn_iff hΩ).2 fun j ↦ by
    rcases Fin.eq_zero j with rfl
    exact (TauCeti.memBV_iff).2 ⟨hcomp_eq ▸ integrableOn_const (hs := hΩ.measure_lt_top.ne),
      by rw [htv0]; exact ENNReal.zero_lt_top⟩
  have hvol_pos : 0 < volume Ω := hΩ.isOpen.measure_pos volume hΩ.nonempty
  have hvol_toReal_pos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos hvol_pos.ne' hΩ.measure_lt_top.ne
  have hμ_ne : volume.restrict Ω ≠ 0 := fun h0 ↦
    hvol_pos.ne' (by simpa using congrArg (fun m : Measure _ ↦ m univ) h0)
  have help_pos : 0 < (eLpNorm (∇ v) 2 (volume.restrict Ω)).toReal := by
    have hen : ‖e‖ₑ = 1 := by rw [← ofReal_norm, he_norm, ENNReal.ofReal_one]
    rw [show ∇ v = fun _ ↦ e from funext hv_grad, eLpNorm_const _ (by norm_num) hμ_ne,
      Measure.restrict_apply_univ, hen, one_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      one_div]
    exact Real.rpow_pos_of_pos hvol_toReal_pos _
  refine ⟨hΩ, hv_lip, hmem, htv0, help_pos, fun ⟨K, hK⟩ ↦ ?_⟩
  have hsq : ∫ x in Ω, ‖∇ v x‖ ^ 2 = (volume Ω).toReal := by
    rw [show (fun x ↦ ‖∇ v x‖ ^ 2) = fun _ ↦ (1 : ℝ) by ext x; simp [hv_grad x, he_norm],
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  rw [show (∑ j : Fin 1, (TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩
    (fun x ↦ (∇ v x).ofLp j)).toReal) = 0 by simp [htv0], mul_zero, hsq] at hK
  linarith

end SeminormCounterexample

/-! ### Dilation and mollification helpers for `exists_bv_interpolation_const` -/

section DilationHelpers

private lemma abs_setIntegral_sub_mul_le {X : Type*} [MeasureSpace X] {s : Set X} {f₁ f₂ g : X → ℝ}
    (hf_int : Integrable (f₁ - f₂) volume) {C_g : ℝ} (hCg : 0 ≤ C_g)
    (hg_bd : ∀ᵐ z ∂volume.restrict s, |g z| ≤ C_g)
    (hi₁ : IntegrableOn (fun z ↦ f₁ z * g z) s) (hi₂ : IntegrableOn (fun z ↦ f₂ z * g z) s) :
    |(∫ z in s, f₁ z * g z) - ∫ z in s, f₂ z * g z| ≤ C_g * ∫ z : X, |f₁ z - f₂ z| := by
  have heq : (∫ z in s, f₁ z * g z) - ∫ z in s, f₂ z * g z =
      ∫ z in s, (f₁ z - f₂ z) * g z := by
    rw [← integral_sub hi₁ hi₂]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sub_mul])
  rw [heq]; refine abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ abs_nonneg _) (hf_int.abs.const_mul C_g).integrableOn
    (hg_bd.mono fun z hz ↦ by
      dsimp only; rw [abs_mul,
        mul_comm C_g]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hf_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)) hCg

private lemma dilation_mollified_bounds {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure] (hdX_pos : 1 ≤ Module.finrank ℝ X)
    {Ω' : Opens X} (hΩ'_bdd : Bornology.IsBounded (Ω' : Set X)) {w' : X → ℝ}
    (hw' : TauCeti.MemBV volume Ω' w') {r : ℝ} (hr_pos : 0 < r)
    (ρ : ContDiffBump (0 : X))
    (hball_sub : ∀ z ∈ (Ω' : Set X), closedBall z ρ.rOut ⊆ (fun z : X ↦ r⁻¹ • z) ⁻¹' (Ω' : Set X)) :
    let u : X → ℝ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun z : X ↦ (Ω' : Set X).indicator w' (r⁻¹ • z))
    Integrable (fun z : X ↦ ‖fderiv ℝ u z‖) volume ∧
    (∫ z in (Ω' : Set X), |u z| ≤ r ^ Module.finrank ℝ X * ∫ z in (Ω' : Set X), |w' z|) ∧
    (∫ z in (Ω' : Set X), ‖fderiv ℝ u z‖ ≤
      r ^ (Module.finrank ℝ X - 1) * (TauCeti.totalVariationOn volume Ω' w').toReal) := by
  intro u
  let Ωr : Opens X :=
    ⟨(fun z : X ↦ r⁻¹ • z) ⁻¹' (Ω' : Set X), Ω'.isOpen.preimage (continuous_const_smul r⁻¹)⟩
  have hΩr_set : (Ωr : Set X) = r • (Ω' : Set X) :=
    Set.ext fun z ↦ (Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne' (Ω' : Set X) z).symm
  have hΩr_bdd : Bornology.IsBounded (Ωr : Set X) := by
    rw [hΩr_set, show r • (Ω' : Set X) = (fun x : X ↦ r • x) '' (Ω' : Set X) from rfl]
    exact (lipschitzWith_smul r).isBounded_image hΩ'_bdd
  let w_ext : X → ℝ := fun z ↦ (Ω' : Set X).indicator w' (r⁻¹ • z)
  have hw_ext_eq : w_ext = (Ωr : Set X).indicator (fun z ↦ w' (r⁻¹ • z)) := by
    ext z; by_cases hz : z ∈ (Ωr : Set X)
    · have hz' : r⁻¹ • z ∈ (Ω' : Set X) := hz; simp [w_ext, hz, hz']
    · have hz' : r⁻¹ • z ∉ (Ω' : Set X) := hz; simp [w_ext, hz, hz']
  have hw_ext_int : Integrable w_ext volume :=
    ((TauCeti.memBV_iff.1 hw').1.integrable_indicator Ω'.isOpen.measurableSet).comp_smul
      (inv_ne_zero hr_pos.ne')
  have hw_ext_cpt : HasCompactSupport w_ext :=
    HasCompactSupport.of_support_subset_isCompact hΩr_bdd.isCompact_closure fun z hz ↦ by
      rw [hw_ext_eq] at hz
      by_contra hnz; exact hz (Set.indicator_of_notMem (fun hm ↦ hnz (subset_closure hm)) _)
  have hu_cd : ContDiff ℝ ∞ u :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.contDiff_normed hw_ext_int.locallyIntegrable
  have hu_cpt : HasCompactSupport u :=
    ρ.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hw_ext_cpt
  have hu_int : Integrable u volume := hu_cd.continuous.integrable_of_hasCompactSupport hu_cpt
  have hfd_int : Integrable (fun z : X ↦ ‖fderiv ℝ u z‖) volume :=
    ((hu_cd.of_le (by simp) : ContDiff ℝ 1 u).continuous_fderiv
      one_ne_zero).norm.integrable_of_hasCompactSupport (hu_cpt.fderiv (𝕜 := ℝ)).norm
  refine ⟨hfd_int, ?_, ?_⟩
  · have h1 : ∫ z in (Ω' : Set X), |u z| ≤ ∫ z : X, |u z| :=
      setIntegral_le_integral hu_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
    have h2 : ∫ z : X, |u z| ≤ ∫ z : X, |w_ext z| := by
      rw [integrable_norm_l1_eq hu_int, integrable_norm_l1_eq hw_ext_int]
      exact ENNReal.toReal_mono (memLp_one_iff_integrable.2 hw_ext_int).eLpNorm_ne_top
        (TauCeti.eLpNorm_normed_convolution_le ENNReal.one_ne_top ρ
          (memLp_one_iff_integrable.2 hw_ext_int))
    have h5 : ∫ z : X, |w_ext z| = ∫ z in (Ωr : Set X), |w' (r⁻¹ • z)| := by
      rw [hw_ext_eq, ← integral_indicator Ωr.isOpen.measurableSet]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ (Ωr : Set X) <;> simp [hz])
    have h6 : ∫ z in (Ωr : Set X), |w' (r⁻¹ • z)| =
        r ^ Module.finrank ℝ X * ∫ z in (Ω' : Set X), |w' z| := by
      rw [Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ |w' y|) (Ωr : Set X)
        (inv_pos.2 hr_pos), show r⁻¹ • (Ωr : Set X) = (Ω' : Set X) by
          rw [hΩr_set, inv_smul_smul₀ hr_pos.ne'], smul_eq_mul, inv_pow, inv_inv]
    exact h1.trans (h2.trans (h5.trans h6).le)
  · have hTV_eq : TauCeti.totalVariationOn volume Ωr w_ext =
        ENNReal.ofReal (r ^ (Module.finrank ℝ X - 1)) * TauCeti.totalVariationOn volume Ω' w' := by
      rw [TauCeti.totalVariationOn_congr_ae (ae_restrict_of_forall_mem Ωr.isOpen.measurableSet
        fun z hz ↦ Set.indicator_of_mem (show r⁻¹ • z ∈ (Ω' : Set X) from hz) w'),
        TauCeti.totalVariationOn_comp_smul (μ := volume) (Ω := Ω') (V := Ωr) (fun _ hz ↦ hz)
          fun y hy ↦ by
            change r⁻¹ • (r⁻¹⁻¹ • y) ∈ (Ω' : Set X)
            simpa [inv_inv, inv_smul_smul₀ hr_pos.ne'] using hy]
      have hpow : |r⁻¹| / |r⁻¹| ^ Module.finrank ℝ X = r ^ (Module.finrank ℝ X - 1) := by
        rw [abs_of_pos (inv_pos.2 hr_pos), inv_pow, div_inv_eq_mul, inv_mul_eq_div]
        conv_lhs => rw [← Nat.sub_add_cancel hdX_pos, pow_succ]
        exact mul_div_cancel_right₀ _ hr_pos.ne'
      rw [hpow]
    have heq1 : ENNReal.ofReal (∫ z in (Ω' : Set X), ‖fderiv ℝ u z‖) =
        TauCeti.totalVariationOn volume Ω' u := by
      rw [ofReal_integral_eq_lintegral_ofReal hfd_int.integrableOn
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      refine (setLIntegral_congr_fun Ω'.isOpen.measurableSet fun z _ ↦ by
        rw [ofReal_norm]).trans ?_
      have hll : LocallyLipschitzOn (Ω' : Set X) u :=
        (hu_cd.of_le (by simp) : ContDiff ℝ 1 u).locallyLipschitz.locallyLipschitzOn
      exact hll.totalVariationOn_eq_setLIntegral_enorm_fderiv.symm
    have htv_fin : TauCeti.totalVariationOn volume Ωr w_ext ≠ ⊤ := by
      rw [hTV_eq]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (TauCeti.memBV_iff.1 hw').2).ne
    have htv_le : TauCeti.totalVariationOn volume Ω' u ≤ TauCeti.totalVariationOn volume Ωr w_ext :=
      ρ.totalVariationOn_normed_convolution_le
        (hw_ext_int.locallyIntegrable.locallyIntegrableOn (Ωr : Set X)) hball_sub
    rw [← heq1] at htv_le
    have htoReal := ENNReal.toReal_mono htv_fin htv_le
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), hTV_eq,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal

private lemma mollified_dilation_step_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))}
    (hΩ'_bdd : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    {C : ℝ} (hC_nn : 0 ≤ C) (hGG : GaussGreenBound Ω' C)
    (V' : TauCeti.W1p volume Ω' 2) {V'fun : WithLp 2 (ℝ × E) → ℝ}
    (hV'_cont : ContinuousOn V'fun (closure (Ω' : Set (WithLp 2 (ℝ × E)))))
    (hV'_val : TauCeti.W1p.value V' =ᵐ[volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))] V'fun)
    {Mv : ℝ} (hMv_nn : 0 ≤ Mv)
    (hMv : ∀ z ∈ closure (Ω' : Set (WithLp 2 (ℝ × E))), |V'fun z| ≤ Mv)
    {ej' : WithLp 2 (ℝ × E)} (hej' : ‖ej'‖ = 1)
    (hg_int : Integrable (fun z ↦ ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))))
    {u : WithLp 2 (ℝ × E) → ℝ} (hu_cd : ContDiff ℝ ∞ u) (hu_cpt : HasCompactSupport u)
    (hfd_int : Integrable (fun z : WithLp 2 (ℝ × E) ↦ ‖fderiv ℝ u z‖) volume)
    {A B : ℝ} (hA_nn : 0 ≤ A)
    (hL1_bound : ∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), |u z| ≤ A)
    (hBV_bound : ∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), ‖fderiv ℝ u z‖ ≤ B) :
    |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), u z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ| ≤
      (C + 1) * Mv * (A + B) := by
  have _inst : IsFiniteMeasure (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) :=
    ⟨by simpa using hΩ'_bdd.measure_lt_top⟩
  let u_test : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) :=
    TestFunction.mk u hu_cd hu_cpt (subset_univ _)
  have hcfd : Continuous fun z : WithLp 2 (ℝ × E) ↦ fderiv ℝ u z ej' :=
    ((hu_cd.of_le (by simp) : ContDiff ℝ 1 u).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  obtain ⟨Cu, hCu⟩ := (hu_cpt.fderiv_apply (𝕜 := ℝ) ej').exists_bound_of_continuous hcfd
  have hV_int : Integrable (fun z ↦ V'fun z * fderiv ℝ u z ej')
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) := by
    refine Integrable.of_bound (((hV'_cont.mono subset_closure).aestronglyMeasurable
      Ω'.isOpen.measurableSet).mul hcfd.aestronglyMeasurable) (Mv * Cu)
      (ae_restrict_of_forall_mem Ω'.isOpen.measurableSet fun z hz ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMv z (subset_closure hz)) (by simpa [Real.norm_eq_abs] using hCu z)
      (abs_nonneg _) hMv_nn
  have hgrad_int : Integrable (fun z ↦ u z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) :=
    hg_int.bdd_mul hu_cd.continuous.aestronglyMeasurable (Eventually.of_forall
      (hu_cpt.exists_bound_of_continuous hu_cd.continuous).choose_spec)
  have hV_bd : |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), V'fun z * fderiv ℝ u z ej'| ≤ Mv * B := by
    refine abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ abs_nonneg _) (hfd_int.integrableOn.const_mul Mv)
      (ae_restrict_of_forall_mem Ω'.isOpen.measurableSet fun z hz ↦ ?_)).trans ?_
    · dsimp only; rw [abs_mul]
      exact mul_le_mul (hMv z (subset_closure hz)) (by
        simpa [Real.norm_eq_abs, hej', mul_one] using (fderiv ℝ u z).le_opNorm ej')
        (abs_nonneg _) hMv_nn
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hBV_bound hMv_nn
  have hsum_eq : ∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), u z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ =
      (∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), (V'fun z * fderiv ℝ (u_test : _ → ℝ) z ej' +
        (u_test : _ → ℝ) z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ)) -
      ∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), V'fun z * fderiv ℝ u z ej' := by
    have hu_eq : (u_test : WithLp 2 (ℝ × E) → ℝ) = u := rfl
    rw [hu_eq, integral_add hV_int hgrad_int, add_sub_cancel_left]
  have htri : |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), u z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ| ≤
      C * Mv * (A + B) + Mv * B := by
    rw [hsum_eq]
    exact (abs_sub _ _).trans (add_le_add ((gaussGreenBound_iff.1 hGG V' hV'_cont hV'_val
      hMv_nn hMv hej' u_test).trans (mul_le_mul_of_nonneg_left
        (add_le_add hL1_bound hBV_bound) (mul_nonneg hC_nn hMv_nn))) hV_bd)
  exact htri.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_nn) hMv_nn)).trans_eq (by ring))

private lemma mollified_dilation_integral_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))}
    (hΩ'_bdd : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    (hΩ'_conv : Convex ℝ (Ω' : Set (WithLp 2 (ℝ × E)))) (h0 : (0 : WithLp 2 (ℝ × E)) ∈ Ω')
    {C : ℝ} (hC_nn : 0 ≤ C) (hGG : GaussGreenBound Ω' C)
    (V' : TauCeti.W1p volume Ω' 2) {V'fun : WithLp 2 (ℝ × E) → ℝ}
    (hV'_cont : ContinuousOn V'fun (closure (Ω' : Set (WithLp 2 (ℝ × E)))))
    (hV'_val : TauCeti.W1p.value V' =ᵐ[volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))] V'fun)
    {Mv : ℝ} (hMv_nn : 0 ≤ Mv) (hMv : ∀ z ∈ closure (Ω' : Set (WithLp 2 (ℝ × E))), |V'fun z| ≤ Mv)
    {ej' : WithLp 2 (ℝ × E)} (hej' : ‖ej'‖ = 1)
    {L : ℝ} (hL_grad : ∀ᵐ z ∂volume.restrict (Ω' : Set (WithLp 2 (ℝ × E))),
      |⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ| ≤ L)
    {w' : WithLp 2 (ℝ × E) → ℝ} (hw' : TauCeti.MemBV volume Ω' w') {r : ℝ} (hr : 1 < r) :
    |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), w' (r⁻¹ • z) * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ| ≤
      (C + 1) * Mv * (r ^ Module.finrank ℝ (WithLp 2 (ℝ × E)) *
          (∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), |w' z|) +
        r ^ (Module.finrank ℝ (WithLp 2 (ℝ × E)) -
          1) * (TauCeti.totalVariationOn volume Ω' w').toReal) := by
  have hdX_pos : 1 ≤ Module.finrank ℝ (WithLp 2 (ℝ × E)) := by
    have h1 : Module.finrank ℝ (WithLp 2 (ℝ × E)) = Module.finrank ℝ (ℝ × E) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq
    rw [h1, Module.finrank_prod, Module.finrank_self]; omega
  have hr_pos : 0 < r := zero_lt_one.trans hr
  let Ωr : Opens (WithLp 2 (ℝ × E)) :=
    ⟨(fun z : WithLp 2 (ℝ × E) ↦ r⁻¹ • z) ⁻¹' (Ω' : Set (WithLp 2 (ℝ × E))),
      Ω'.isOpen.preimage (continuous_const_smul r⁻¹)⟩
  have hΩr_set : (Ωr : Set (WithLp 2 (ℝ × E))) = r • (Ω' : Set (WithLp 2 (ℝ × E))) :=
    Set.ext fun z ↦ (Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne' _ z).symm
  have hΩr_bdd : Bornology.IsBounded (Ωr : Set (WithLp 2 (ℝ × E))) := by
    rw [hΩr_set, show r • (Ω' : Set (WithLp 2 (ℝ × E))) =
      (fun x ↦ r • x) '' (Ω' : Set (WithLp 2 (ℝ × E))) from rfl]
    exact (lipschitzWith_smul r).isBounded_image hΩ'_bdd
  have hΩ'_sub_Ωr : closure (Ω' : Set (WithLp 2 (ℝ × E))) ⊆ (Ωr : Set (WithLp 2 (ℝ × E))) :=
    closure_subset_preimage_inv_smul Ω'.isOpen hΩ'_conv h0 hr
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    hΩ'_bdd.isCompact_closure.exists_thickening_subset_open Ωr.isOpen hΩ'_sub_Ωr
  let ρ : ℕ → ContDiffBump (0 : WithLp 2 (ℝ × E)) := ContDiffBump.shrinking (half_pos hδ_pos)
  have hball_sub (k : ℕ) (z : WithLp 2 (ℝ × E)) (hz : z ∈ (Ω' : Set (WithLp 2 (ℝ × E)))) :
      closedBall z (ρ k).rOut ⊆ (Ωr : Set (WithLp 2 (ℝ × E))) := fun y hy ↦ by
    have hrOut_le : (ρ k).rOut ≤ δ / 2 := by
      simp only [ρ, ContDiffBump.rOut_shrinking]; exact div_le_self (by positivity) (by linarith)
    exact hδ_sub (Metric.ball_subset_thickening (subset_closure hz) δ
      (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith)))
  let w_ext : WithLp 2 (ℝ × E) → ℝ := fun z ↦ (Ω' : Set (WithLp 2 (ℝ × E))).indicator w' (r⁻¹ • z)
  have hw_ext_eq : w_ext = (Ωr : Set (WithLp 2 (ℝ × E))).indicator (fun z ↦ w' (r⁻¹ • z)) := by
    ext z; by_cases hz : z ∈ (Ωr : Set (WithLp 2 (ℝ × E)))
    · have hz' : r⁻¹ • z ∈ (Ω' : Set (WithLp 2 (ℝ × E))) := hz; simp [w_ext, hz, hz']
    · have hz' : r⁻¹ • z ∉ (Ω' : Set (WithLp 2 (ℝ × E))) := hz; simp [w_ext, hz, hz']
  have hw_ext_int : Integrable w_ext volume :=
    ((TauCeti.memBV_iff.1 hw').1.integrable_indicator Ω'.isOpen.measurableSet).comp_smul
      (inv_ne_zero hr_pos.ne')
  have hw_ext_cpt : HasCompactSupport w_ext :=
    HasCompactSupport.of_support_subset_isCompact hΩr_bdd.isCompact_closure fun z hz ↦ by
      rw [hw_ext_eq] at hz
      by_contra hnz; exact hz (Set.indicator_of_notMem (fun hm ↦ hnz (subset_closure hm)) _)
  let u : ℕ → WithLp 2 (ℝ × E) → ℝ :=
    fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_ext
  have hu_cd (k : ℕ) : ContDiff ℝ ∞ (u k) :=
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).contDiff_normed hw_ext_int.locallyIntegrable
  have hu_cpt (k : ℕ) : HasCompactSupport (u k) :=
    (ρ k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hw_ext_cpt
  have hu_int (k : ℕ) : Integrable (u k) volume :=
    (hu_cd k).continuous.integrable_of_hasCompactSupport (hu_cpt k)
  let μΩ := (volume : Measure (WithLp 2 (ℝ × E))).restrict (Ω' : Set (WithLp 2 (ℝ × E)))
  have hg_int : Integrable (fun z ↦ ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) μΩ := by
    have _inst : IsFiniteMeasure μΩ := ⟨by simpa [μΩ] using hΩ'_bdd.measure_lt_top⟩
    exact ((innerSL ℝ (E := WithLp 2 (ℝ × E))).flip ej').integrable_comp
      ((Lp.memLp (TauCeti.W1p.gradient V')).integrable (by norm_num))
  have hgrad_int (k : ℕ) :
      Integrable (fun z ↦ u k z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) μΩ :=
    hg_int.bdd_mul (hu_cd k).continuous.aestronglyMeasurable (Eventually.of_forall
      ((hu_cpt k).exists_bound_of_continuous (hu_cd k).continuous).choose_spec)
  let M_g := max L 0
  have hMg_bd : ∀ᵐ z ∂μΩ, |⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ| ≤ M_g :=
    hL_grad.mono fun _ hz ↦ hz.trans (le_max_left _ _)
  have hlim : Tendsto (fun k ↦ |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
        u k z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ|) atTop
      (𝓝 |∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
        w' (r⁻¹ • z) * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ|) := by
    have hel_lim : Tendsto (fun k ↦ ∫ z : WithLp 2 (ℝ × E), |u k z - w_ext z|) atTop (𝓝 0) :=
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top
          (ContDiffBump.tendsto_rOut_shrinking (half_pos hδ_pos))
          (memLp_one_iff_integrable.2 hw_ext_int))).congr fun k ↦
            (integrable_norm_l1_eq ((hu_int k).sub hw_ext_int)).symm
    have heq_target : ∫ z in (Ω' : Set (WithLp 2 (ℝ × E))),
          w' (r⁻¹ • z) * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ =
        ∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), w_ext z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ :=
      setIntegral_congr_fun Ω'.isOpen.measurableSet fun z hz ↦ by
        simp [hw_ext_eq, hΩ'_sub_Ωr (subset_closure hz)]
    rw [heq_target]; refine (Metric.tendsto_atTop.2 fun ε hε ↦ ?_).abs
    have hMg_pos : 0 < M_g + 1 := by positivity
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hel_lim (ε / (M_g + 1)) (div_pos hε hMg_pos)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hi_w : Integrable (fun z ↦ w_ext z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) μΩ := by
      rw [show (fun z ↦ w_ext z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) =
        fun z ↦ ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ * w_ext z from funext fun _ ↦ mul_comm _ _]
      exact hw_ext_int.integrableOn.bdd_mul hg_int.aestronglyMeasurable hMg_bd
    have hdiff := abs_setIntegral_sub_mul_le ((hu_int k).sub hw_ext_int)
      (by positivity : 0 ≤ M_g + 1) (hMg_bd.mono fun _ hz ↦ by linarith) (hgrad_int k) hi_w
    have hk_lt := hK₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hk_lt
    rw [Real.dist_eq]
    exact hdiff.trans_lt ((mul_lt_mul_of_pos_left hk_lt hMg_pos).trans_eq
      (mul_div_cancel₀ _ hMg_pos.ne'))
  refine le_of_tendsto' hlim fun k ↦ ?_
  obtain ⟨hfd_int_k, hL1_k, hBV_k⟩ :=
    dilation_mollified_bounds hdX_pos hΩ'_bdd hw' hr_pos (ρ k) (hball_sub k)
  exact mollified_dilation_step_bound hΩ'_bdd hC_nn hGG V' hV'_cont hV'_val hMv_nn hMv hej'
    hg_int (hu_cd k) (hu_cpt k) hfd_int_k
    (mul_nonneg (pow_nonneg hr_pos.le _) (integral_nonneg fun _ ↦ abs_nonneg _)) hL1_k hBV_k

private lemma tendsto_setIntegral_comp_inv_smul_mul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure] {s : Set X} {f g : X → ℝ} (hf : Integrable f volume)
    (hg_asm : AEStronglyMeasurable g (volume.restrict s)) {L : ℝ}
    (hg_bd : ∀ᵐ z ∂volume.restrict s, |g z| ≤ L) {r : ℕ → ℝ} (hr_pos : ∀ m, 0 < r m)
    (hr_lim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun m ↦ ∫ z in s, f ((r m)⁻¹ • z) * g z) atTop (𝓝 (∫ z in s, f z * g z)) := by
  let M_g := max L 0 + 1
  have hMg_pos : 0 < M_g := by positivity
  have hMg_bd : ∀ᵐ z ∂volume.restrict s, |g z| ≤ M_g :=
    hg_bd.mono fun _ hz ↦ hz.trans (by linarith [le_max_left L 0])
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  let δ := ε / (5 * M_g)
  have hδ : 0 < δ := by positivity
  obtain ⟨h, hh_cpt, hh_int_sub, hh_cont, _⟩ := hf.exists_hasCompactSupport_integral_sub_le hδ
  have hh_norm_sub : ∫ x : X, |f x - h x| ≤ δ := by simpa [Real.norm_eq_abs] using hh_int_sub
  obtain ⟨R, hR⟩ := hh_cpt.isCompact.isBounded.subset_closedBall (0 : X)
  let R₀ := max R 0
  obtain ⟨Mh, hMh⟩ := hh_cpt.exists_bound_of_continuous hh_cont
  have hr_inv : Tendsto (fun m ↦ (r m)⁻¹) atTop (𝓝 1) := by simpa using hr_lim.inv₀ one_ne_zero
  have hr_pow : Tendsto (fun m ↦ (r m) ^ Module.finrank ℝ X) atTop (𝓝 1) := by
    simpa using hr_lim.pow (Module.finrank ℝ X)
  let r' : ℕ → ℝ := fun m ↦ if (1 / 2 : ℝ) ≤ (r m)⁻¹ then (r m)⁻¹ else 1
  have hr'_ge (m : ℕ) : (1 / 2 : ℝ) ≤ r' m := by dsimp [r']; split_ifs with h <;> linarith
  have hr'_ev : ∀ᶠ m in atTop, r' m = (r m)⁻¹ :=
    (hr_inv.eventually (Ici_mem_nhds (a := (1 / 2 : ℝ)) (by norm_num))).mono fun m hm ↦ by
      dsimp [r']; split_ifs with h; exacts [rfl, False.elim (h hm)]
  have hr'_lim : Tendsto r' atTop (𝓝 1) := hr_inv.congr' (hr'_ev.mono fun _ h ↦ h.symm)
  have hdom_int :
      Integrable ((closedBall (0 : X) (2 * R₀)).indicator (fun _ ↦ 2 * max Mh 0)) volume :=
    (integrableOn_const (hs :=
      (isCompact_closedBall (0 : X) (2 * R₀)).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hh_dom_lim : Tendsto (fun m ↦ ∫ z : X, |h (r' m • z) - h z|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _z : X, (0 : ℝ) from by simp]
    refine tendsto_integral_of_dominated_convergence _ (fun m ↦
      ((hh_cont.comp (continuous_const_smul (r' m))).sub hh_cont).abs.aestronglyMeasurable)
      hdom_int (fun m ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · rw [Real.norm_eq_abs, abs_abs]
      by_cases hz : z ∈ closedBall (0 : X) (2 * R₀)
      · rw [Set.indicator_of_mem hz]
        have b1 := le_trans (by simpa [Real.norm_eq_abs] using hMh (r' m • z)) (le_max_left Mh 0)
        have b2 := le_trans (by simpa [Real.norm_eq_abs] using hMh z) (le_max_left Mh 0)
        exact (abs_sub _ _).trans (by linarith)
      · rw [Set.indicator_of_notMem hz]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        have hz1 : z ∉ tsupport h := fun hmem ↦ by
          have := Metric.mem_closedBall.1 (hR hmem); rw [dist_zero_right] at this
          linarith [le_max_left R 0, le_max_right R 0]
        have hz2 : r' m • z ∉ tsupport h := fun hmem ↦ by
          have h1 := Metric.mem_closedBall.1 (hR hmem)
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith [hr'_ge m])] at h1
          have h2 : R₀ < r' m * ‖z‖ := by nlinarith [hr'_ge m, le_max_right R 0]
          linarith [le_max_left R 0]
        simp [image_eq_zero_of_notMem_tsupport hz1, image_eq_zero_of_notMem_tsupport hz2]
    · simpa [sub_self, abs_zero] using (((hh_cont.tendsto z).comp
        (by simpa using hr'_lim.smul_const z)).sub (tendsto_const_nhds (x := h z))).abs
  have hh_inv_lim : Tendsto (fun m ↦ ∫ z : X, |h ((r m)⁻¹ • z) - h z|) atTop (𝓝 0) :=
    hh_dom_lim.congr' (hr'_ev.mono fun m hm ↦ by simp [hm])
  refine Filter.eventually_atTop.1
    (((hr_pow.eventually (Iio_mem_nhds one_lt_two)).and
      (hh_inv_lim.eventually (Iio_mem_nhds hδ))).mono fun m ⟨hpow_m, hh_m⟩ ↦ ?_)
  have hf_m : Integrable (fun z ↦ f ((r m)⁻¹ • z)) volume :=
    hf.comp_smul (inv_ne_zero (hr_pos m).ne')
  have hi_m : IntegrableOn (fun z ↦ f ((r m)⁻¹ • z) * g z) s := by
    rw [show (fun z ↦ f ((r m)⁻¹ • z) * g z) = fun z ↦ g z * f ((r m)⁻¹ • z) from
      funext fun _ ↦ mul_comm _ _]
    exact hf_m.integrableOn.bdd_mul hg_asm hMg_bd
  have hi_f : IntegrableOn (fun z ↦ f z * g z) s := by
    rw [show (fun z ↦ f z * g z) = fun z ↦ g z * f z from funext fun _ ↦ mul_comm _ _]
    exact hf.integrableOn.bdd_mul hg_asm hMg_bd
  have hdiff := abs_setIntegral_sub_mul_le (hf_m.sub hf) hMg_pos.le hMg_bd hi_m hi_f
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_cpt
  have hint1 : Integrable (fun z : X ↦ |f ((r m)⁻¹ • z) - h ((r m)⁻¹ • z)|) volume :=
    ((hf.sub hh_int).comp_smul (inv_ne_zero (hr_pos m).ne')).abs
  have hint2 : Integrable (fun z : X ↦ |h ((r m)⁻¹ • z) - h z|) volume :=
    ((hh_int.comp_smul (inv_ne_zero (hr_pos m).ne')).sub hh_int).abs
  have hint3 : Integrable (fun z : X ↦ |h z - f z|) volume := (hh_int.sub hf).abs
  have htri : ∫ z : X, |f ((r m)⁻¹ • z) - f z| ≤ (∫ z : X, |f ((r m)⁻¹ • z) - h ((r m)⁻¹ • z)|) +
      (∫ z : X, |h ((r m)⁻¹ • z) - h z|) + ∫ z : X, |h z - f z| := by
    have h12 : Integrable (fun z : X ↦
        |f ((r m)⁻¹ • z) - h ((r m)⁻¹ • z)| + |h ((r m)⁻¹ • z) - h z|) volume := hint1.add hint2
    rw [← integral_add hint1 hint2, ← integral_add h12 hint3]
    refine integral_mono_ae (hf_m.sub hf).abs (h12.add hint3) (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    linarith [abs_sub_le (f ((r m)⁻¹ • z)) (h ((r m)⁻¹ • z)) (f z),
      abs_sub_le (h ((r m)⁻¹ • z)) (h z) (f z)]
  have hscale : ∫ z : X, |f ((r m)⁻¹ • z) - h ((r m)⁻¹ • z)| =
      (r m) ^ Module.finrank ℝ X * ∫ z : X, |f z - h z| := by
    rw [← setIntegral_univ, Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ |f y - h y|)
      univ (inv_pos.2 (hr_pos m)), Set.smul_set_univ₀ (inv_ne_zero (hr_pos m).ne'),
      setIntegral_univ, smul_eq_mul, inv_pow, inv_inv]
  have h1 : (r m) ^ Module.finrank ℝ X * ∫ z : X, |f z - h z| ≤ 2 * δ := by
    nlinarith [integral_nonneg (μ := volume) (fun z : X ↦ abs_nonneg (f z - h z))]
  have h2 : ∫ z : X, |h z - f z| ≤ δ := by simpa [abs_sub_comm] using hh_norm_sub
  rw [Real.dist_eq]
  calc |(∫ z in s, f ((r m)⁻¹ • z) * g z) - ∫ z in s, f z * g z|
      ≤ M_g * ∫ z : X, |f ((r m)⁻¹ • z) - f z| := hdiff
    _ ≤ M_g * (4 * δ) := mul_le_mul_of_nonneg_left (by linarith [htri, hscale, h1, h2]) hMg_pos.le
    _ < ε := by
      have : M_g * (4 * δ) < M_g * (5 * δ) := mul_lt_mul_of_pos_left (by linarith) hMg_pos
      exact this.trans_eq (by dsimp [δ]; field_simp [hMg_pos.ne'])

end DilationHelpers

/-! ### Proposition 4.1 (`prop:interpolation`) and gradient-difference remark -/

section BVInterpolationMain

/-- **Gradient `BV` interpolation in `L²`**: there exists `K > 0` depending only on `Ω` such
that for every `v` Lipschitz on `closure Ω` with `∇ v ∈ BV(Ω)`,
`∫ x in Ω, ‖∇ v x‖ ^ 2 ≤ K * (⨆ x : ↥(closure Ω), |v x.1|) * bvVecNorm hΩ (∇ v)`. -/
theorem exists_bv_interpolation_const {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) :
    ∃ K > 0, ∀ {L : ℝ≥0} {v : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzOnWith L v (closure Ω) → IsGradBVOn hΩ v →
      ∫ x in Ω, ‖∇ v x‖ ^ 2 ≤ K * (⨆ x : ↥(closure Ω), |v x.1|) * bvVecNorm hΩ (∇ v) := by
  by_cases hd : d = 0
  · subst hd; refine ⟨1, one_pos, fun {L} {v} _ _ ↦ ?_⟩
    simp only [fun x : EuclideanSpace ℝ (Fin 0) ↦ show ∇ v x = 0 from Subsingleton.elim _ _,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.iSup_nonneg fun _ ↦ abs_nonneg _))
      (bvVecNorm_nonneg hΩ _)
  let x₀ := hΩ.nonempty.some
  let e_tr : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (AffineIsometryEquiv.vaddConst ℝ (-x₀)).trans
      (TauCeti.PDE.euclideanSplitEquiv (Nat.pos_of_ne_zero hd)).toAffineIsometryEquiv
  let X := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  let Ω' : Opens X := ⟨e_tr '' Ω, e_tr.toHomeomorph.isOpenMap _ hΩ.isOpen⟩
  have h0_mem : (0 : X) ∈ Ω' := ⟨x₀, hΩ.nonempty.some_mem, by simp [e_tr]⟩
  have hΩ'_bdd : Bornology.IsBounded (Ω' : Set X) :=
    e_tr.lipschitzWith.isBounded_image hΩ.isBounded
  have hΩ'_conv : Convex ℝ (Ω' : Set X) := hΩ.convex.affine_image e_tr.toAffineMap
  obtain ⟨L_dom, hΩ'_lip⟩ :=
    Convex.exists_isLipschitzDomainWith_image_of_isBounded hΩ.convex hΩ.isOpen hΩ.isBounded e_tr
  obtain ⟨C, hC_nn, hGG⟩ := gaussGreen_testFunction_bound hΩ'_lip hΩ'_bdd
  refine ⟨1 + C + 1, by positivity, fun {L} {v} hv_lip hv_bv ↦ ?_⟩
  let Mv := ⨆ x : ↥(closure Ω), |v x.1|
  have hMv_nn : 0 ≤ Mv := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hMv_bdd : BddAbove (Set.range fun x : ↥(closure Ω) ↦ |v x.1|) := by
    obtain ⟨B, hB⟩ :=
      hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hv_lip.continuousOn
    exact ⟨B, by rintro _ ⟨⟨x, hx⟩, rfl⟩; simpa [Real.norm_eq_abs] using hB x hx⟩
  have hpre_cl (z : X) (hz : z ∈ closure (Ω' : Set X)) : e_tr.symm z ∈ closure Ω := by
    change z ∈ closure (e_tr.toHomeomorph '' Ω) at hz
    rw [← e_tr.toHomeomorph.image_closure Ω] at hz
    rcases hz with ⟨x, hx, rfl⟩; simpa using hx
  have hMv : ∀ z ∈ closure (Ω' : Set X), |v (e_tr.symm z)| ≤ Mv := fun z hz ↦
    le_ciSup hMv_bdd ⟨e_tr.symm z, hpre_cl z hz⟩
  have hV'_cont : ContinuousOn (fun z : X ↦ v (e_tr.symm z)) (closure (Ω' : Set X)) :=
    hv_lip.continuousOn.comp e_tr.symm.continuous.continuousOn hpre_cl
  have hpre_Ω : (Ω' : Set X) = e_tr.symm ⁻¹' Ω := by
    ext z; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hz ↦ ⟨e_tr.symm z, hz, by simp⟩⟩
  let V := w1pOfLipschitzOnWith hΩ 2 v (hv_lip.mono subset_closure)
  let V' := TauCeti.W1p.compAffineIsometryEquivL e_tr.symm hpre_Ω V
  have hmp_symm : MeasurePreserving e_tr.symm volume volume := by
    rw [show (e_tr.symm : X → EuclideanSpace ℝ (Fin d)) =
      (· + e_tr.symm 0) ∘ e_tr.symm.linearIsometryEquiv from
        funext fun y ↦ by simpa [vadd_eq_add] using e_tr.symm.map_vadd 0 y]
    exact (measurePreserving_add_right volume (e_tr.symm 0)).comp
      e_tr.symm.linearIsometryEquiv.measurePreserving
  have hmaps : MapsTo e_tr.symm (Ω' : Set X) Ω := hpre_Ω ▸ Set.mapsTo_preimage _ _
  have hV'_val : TauCeti.W1p.value V' =ᵐ[volume.restrict (Ω' : Set X)] fun z ↦ v (e_tr.symm z) :=
    (TauCeti.W1p.value_compAffineIsometryEquivL_ae e_tr.symm hpre_Ω V).trans
      ((hmp_symm.quasiMeasurePreserving.restrict hmaps).ae_eq_comp
        (value_w1pOfLipschitzOnWith_ae hΩ 2 v (hv_lip.mono subset_closure)))
  have hV'_grad : TauCeti.W1p.gradient V' =ᵐ[volume.restrict (Ω' : Set X)]
      fun z ↦ e_tr.symm.linearIsometryEquiv.symm (∇ v (e_tr.symm z)) :=
    (TauCeti.W1p.gradient_compAffineIsometryEquivL_ae e_tr.symm hpre_Ω V).trans <|
      ((hmp_symm.quasiMeasurePreserving.restrict hmaps).ae_eq_comp
        (gradient_w1pOfLipschitzOnWith_ae hΩ 2 v (hv_lip.mono subset_closure))).mono
          fun _ hz ↦ congrArg _ hz
  have hcoord_bd (j : Fin d) : ∫ x in Ω, ((∇ v x).ofLp j) ^ 2 ≤
      (C + 1) * Mv * ((∫ x in Ω, |(∇ v x).ofLp j|) +
        (TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j)).toReal) := by
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    let ej' : X := e_tr.symm.linearIsometryEquiv.symm ej
    have hej' : ‖ej'‖ = 1 := by simp [ej', ej]
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (∇ v x).ofLp j
    let w' : X → ℝ := w ∘ e_tr.symm
    have hw'_int : IntegrableOn w' (Ω' : Set X) :=
      hpre_Ω ▸ (hmp_symm.integrableOn_comp_preimage e_tr.symm.toHomeomorph.measurableEmbedding).2
        (TauCeti.memBV_iff.1 ((isGradBVOn_iff hΩ).1 hv_bv j)).1
    have htv'_eq : TauCeti.totalVariationOn volume Ω' w' =
        TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ w := by
      have hcomap : Opens.comap ⟨e_tr.symm, e_tr.symm.continuous⟩ ⟨Ω, hΩ.isOpen⟩ = Ω' :=
        Opens.ext hpre_Ω.symm
      rw [← hcomap]; exact AffineIsometryEquiv.totalVariationOn_comap e_tr.symm hmp_symm
    have hw'_bv : TauCeti.MemBV volume Ω' w' :=
      TauCeti.memBV_iff.2 ⟨hw'_int,
        htv'_eq ▸ (TauCeti.memBV_iff.1 ((isGradBVOn_iff hΩ).1 hv_bv j)).2⟩
    have hL_grad : ∀ᵐ z ∂volume.restrict (Ω' : Set X),
        |⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ| ≤ (L : ℝ) := by
      filter_upwards [hV'_grad, ae_restrict_mem Ω'.isOpen.measurableSet] with z hzg hzΩ
      rw [hzg, LinearIsometryEquiv.inner_map_map]
      have hle := norm_gradient_le_of_lipschitzOnWith hΩ.isOpen (hv_lip.mono subset_closure)
        (e_tr.symm z) (hmaps hzΩ)
      exact (abs_real_inner_le_norm _ _).trans (by simpa [ej] using hle)
    let r : ℕ → ℝ := fun m ↦ 1 + 1 / ((m : ℝ) + 1)
    have hr_gt (m : ℕ) : 1 < r m := lt_add_of_pos_right 1 (by positivity)
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      simpa only [r, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let w₀ : X → ℝ := (Ω' : Set X).indicator w'
    have hgrad_inn_asm : AEStronglyMeasurable
        (fun z ↦ ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ) (volume.restrict (Ω' : Set X)) :=
      ((innerSL ℝ (E := X)).flip ej').continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)
    have hlhs_lim : Tendsto (fun m ↦ |∫ z in (Ω' : Set X),
          w' ((r m)⁻¹ • z) * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ|) atTop
        (𝓝 |∫ z in (Ω' : Set X), w' z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ|) := by
      have heq_m (m : ℕ) : ∫ z in (Ω' : Set X),
            w' ((r m)⁻¹ • z) * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ =
          ∫ z in (Ω' : Set X), w₀ ((r m)⁻¹ • z) * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ :=
        setIntegral_congr_fun Ω'.isOpen.measurableSet fun z hz ↦ by
          have hz_mem : (r m)⁻¹ • z ∈ (Ω' : Set X) := by
            simpa [smul_zero, zero_add] using hΩ'_conv h0_mem hz
              (sub_nonneg.2 (inv_le_one_of_one_le₀ (hr_gt m).le))
              (inv_pos.2 (zero_lt_one.trans (hr_gt m))).le (by ring)
          simp [w₀, hz_mem]
      have heq_t : ∫ z in (Ω' : Set X), w' z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ =
          ∫ z in (Ω' : Set X), w₀ z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ :=
        setIntegral_congr_fun Ω'.isOpen.measurableSet fun z hz ↦ by simp [w₀, hz]
      simp_rw [heq_m, heq_t]
      exact (tendsto_setIntegral_comp_inv_smul_mul
        (hw'_int.integrable_indicator Ω'.isOpen.measurableSet) hgrad_inn_asm hL_grad
        (fun m ↦ zero_lt_one.trans (hr_gt m)) hr_lim).abs
    have hrhs_lim : Tendsto (fun m ↦ (C + 1) * Mv * ((r m) ^ Module.finrank ℝ X *
          (∫ z in (Ω' : Set X), |w' z|) + (r m) ^ (Module.finrank ℝ X - 1) *
          (TauCeti.totalVariationOn volume Ω' w').toReal)) atTop
        (𝓝 ((C + 1) * Mv * ((∫ z in (Ω' : Set X), |w' z|) +
          (TauCeti.totalVariationOn volume Ω' w').toReal))) :=
      tendsto_const_nhds.mul (Tendsto.add (by simpa using (hr_lim.pow _).mul tendsto_const_nhds)
        (by simpa using (hr_lim.pow _).mul tendsto_const_nhds))
    have hbound_Ω' := le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim fun m ↦
      mollified_dilation_integral_bound hΩ'_bdd hΩ'_conv h0_mem hC_nn hGG V' hV'_cont hV'_val
        hMv_nn hMv hej' hL_grad hw'_bv (hr_gt m)
    have hlhs_eq : |∫ z in (Ω' : Set X), w' z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ| =
        ∫ x in Ω, ((∇ v x).ofLp j) ^ 2 := by
      have h1 : ∫ z in (Ω' : Set X), w' z * ⟪TauCeti.W1p.gradient V' z, ej'⟫_ℝ =
          ∫ z in (Ω' : Set X), (w (e_tr.symm z)) ^ 2 :=
        integral_congr_ae (hV'_grad.mono fun z hz ↦ by
          dsimp only; rw [hz, LinearIsometryEquiv.inner_map_map, real_inner_comm,
            EuclideanSpace.inner_single_left]; simp [w, w', sq])
      rw [h1, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
        ← hmp_symm.setIntegral_preimage_emb e_tr.symm.toHomeomorph.measurableEmbedding, ← hpre_Ω]
    have hL1_eq : ∫ z in (Ω' : Set X), |w' z| = ∫ x in Ω, |(∇ v x).ofLp j| := by
      rw [← hmp_symm.setIntegral_preimage_emb e_tr.symm.toHomeomorph.measurableEmbedding,
        ← hpre_Ω]; rfl
    rwa [hlhs_eq, hL1_eq, htv'_eq] at hbound_Ω'
  have hsq_sum : ∫ x in Ω, ‖∇ v x‖ ^ 2 = ∑ j : Fin d, ∫ x in Ω, ((∇ v x).ofLp j) ^ 2 := by
    simp_rw [fun x ↦ show ‖∇ v x‖ ^ 2 = ∑ j : Fin d, ((∇ v x).ofLp j) ^ 2 by
      simp [EuclideanSpace.norm_sq_eq]]
    refine integral_finsetSum _ fun j _ ↦ ?_
    let _inst : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ.measure_lt_top⟩
    have hgj : AEStronglyMeasurable (fun x ↦ (∇ v x).ofLp j) (volume.restrict Ω) :=
      (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient V)).congr
          (gradient_w1pOfLipschitzOnWith_ae hΩ 2 v (hv_lip.mono subset_closure)))
    refine Integrable.of_bound (hgj.pow 2) ((L : ℝ) ^ 2)
      (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun x hx ↦ ?_)
    have hcomp1 : |(∇ v x).ofLp j| ≤ ‖∇ v x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ v x) j
    have hcomp : |(∇ v x).ofLp j| ≤ (L : ℝ) :=
      hcomp1.trans (norm_gradient_le_of_lipschitzOnWith hΩ.isOpen (hv_lip.mono subset_closure) x hx)
    simpa [Real.norm_eq_abs, abs_sq] using sq_le_sq'
      (by linarith [abs_nonneg ((∇ v x).ofLp j)]) hcomp
  calc ∫ x in Ω, ‖∇ v x‖ ^ 2 = ∑ j : Fin d, ∫ x in Ω, ((∇ v x).ofLp j) ^ 2 := hsq_sum
    _ ≤ (C + 1) * Mv * bvVecNorm hΩ (∇ v) := by
        rw [bvVecNorm_def, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hcoord_bd j
    _ ≤ (1 + C + 1) * Mv * bvVecNorm hΩ (∇ v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hMv_nn)
          (bvVecNorm_nonneg hΩ _)

/-- **Proposition 4.1 (`prop:interpolation`, `(4.2)`)**: `BV`-gradient interpolation inequality in
`L^p(Ω)` for `1 ≤ p` against the `L^∞` bound (for `p ≥ 2`) or domain volume (for `1 ≤ p < 2`)
and `bvVecNorm hΩ (∇ v)`. -/
theorem exists_bv_interpolation_ineq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) :
    ∃ K > 0, ∀ {L : ℝ≥0} {v : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzOnWith L v (closure Ω) → IsGradBVOn hΩ v →
      ∀ {p : ℝ}, 1 ≤ p →
        (2 ≤ p → (eLpNorm (∇ v) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal ^ ((p - 2) / p) *
            (K * (⨆ x : ↥(closure Ω), |v x.1|) * bvVecNorm hΩ (∇ v)) ^ (1 / p)) ∧
        (p < 2 → (eLpNorm (∇ v) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          (volume Ω).toReal ^ ((2 - p) / (2 * p)) *
            (K * (⨆ x : ↥(closure Ω), |v x.1|) * bvVecNorm hΩ (∇ v)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_bv_interpolation_const hΩ
  refine ⟨K, hK_pos, fun {L} {v} hv_lip hv_bv {p} hp1 ↦ ?_⟩
  let B := K * (⨆ x : ↥(closure Ω), |v x.1|) * bvVecNorm hΩ (∇ v)
  have hB : ∫ x in Ω, ‖∇ v x‖ ^ 2 ≤ B := hK hv_lip hv_bv
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hK_pos.le (Real.iSup_nonneg fun _ ↦ abs_nonneg _))
    (bvVecNorm_nonneg hΩ _)
  let V := w1pOfLipschitzOnWith hΩ 2 v (hv_lip.mono subset_closure)
  have hgrad_asm : AEStronglyMeasurable (∇ v) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.gradient V)).congr
      (gradient_w1pOfLipschitzOnWith_ae hΩ 2 v (hv_lip.mono subset_closure))
  have hgrad_le_L : ∀ᵐ x ∂volume.restrict Ω, ‖∇ v x‖ ≤ (L : ℝ) :=
    ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun x hx ↦
      norm_gradient_le_of_lipschitzOnWith hΩ.isOpen (hv_lip.mono subset_closure) x hx
  let _inst : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ.measure_lt_top⟩
  have hsq_int : IntegrableOn (fun x ↦ ‖∇ v x‖ ^ 2) Ω :=
    Integrable.of_bound (hgrad_asm.norm.pow 2) ((L : ℝ) ^ 2) (hgrad_le_L.mono fun x hx ↦ by
      simpa [Real.norm_eq_abs, abs_sq] using sq_le_sq' (by linarith [norm_nonneg (∇ v x)]) hx)
  have h2_lint : ∫⁻ x in Ω, ‖∇ v x‖ₑ ^ (2 : ℝ) ∂volume ≤ ENNReal.ofReal B := by
    have heq : ∫⁻ x in Ω, ‖∇ v x‖ₑ ^ (2 : ℝ) ∂volume =
        ENNReal.ofReal (∫ x in Ω, ‖∇ v x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine setLIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    exact heq ▸ ENNReal.ofReal_le_ofReal hB
  have hp0 : 0 < p := by linarith
  refine ⟨fun hp2 ↦ ?_, fun hp_lt2 ↦ ?_⟩
  · let M_inf := (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal
    have hMinf_nn : 0 ≤ M_inf := ENNReal.toReal_nonneg
    have htop_lt : eLpNorm (∇ v) ⊤ (volume.restrict Ω) < ⊤ :=
      (eLpNorm_le_of_ae_bound hgrad_asm hgrad_le_L).trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by simp) (measure_ne_top _ _)) ENNReal.ofReal_lt_top)
    have hae_top : ∀ᵐ x ∂volume.restrict Ω, ‖∇ v x‖ ≤ M_inf := by
      have hae := ae_le_eLpNormEssSup (f := ∇ v) (μ := volume.restrict Ω)
      rw [← eLpNorm_exponent_top hgrad_asm] at hae
      exact hae.mono fun x hx ↦ by
        have h := ENNReal.toReal_mono htop_lt.ne hx
        rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h
    have hp_lint : ∫⁻ x in Ω, ‖∇ v x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal (M_inf ^ (p - 2) * B) := by
      calc ∫⁻ x in Ω, ‖∇ v x‖ₑ ^ p ∂volume
          ≤ ∫⁻ x in Ω, ENNReal.ofReal (M_inf ^ (p - 2)) * ‖∇ v x‖ₑ ^ (2 : ℝ) ∂volume := by
            refine lintegral_mono_ae (hae_top.mono fun x hx ↦ ?_)
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hMinf_nn _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show ‖∇ v x‖ ^ p = ‖∇ v x‖ ^ (p - 2) * ‖∇ v x‖ ^ (2 : ℝ) by
              by_cases h0 : ‖∇ v x‖ = 0
              · simp [h0, hp0.ne']
              · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]; simp]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.2 hp2)) (by positivity)
        _ = ENNReal.ofReal (M_inf ^ (p - 2)) * ∫⁻ x in Ω, ‖∇ v x‖ₑ ^ (2 : ℝ) ∂volume :=
            lintegral_const_mul _ (by measurability)
        _ ≤ ENNReal.ofReal (M_inf ^ (p - 2) * B) :=
            (mul_le_mul_of_nonneg_left h2_lint (by positivity)).trans_eq
              (ENNReal.ofReal_mul (Real.rpow_nonneg hMinf_nn _)).symm
    have hbound_enn : eLpNorm (∇ v) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal ((M_inf ^ (p - 2) * B) ^ (1 / p)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top hgrad_asm,
        ENNReal.toReal_ofReal hp0.le, ← ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hMinf_nn _) hB_nn) (by positivity)]
      exact ENNReal.rpow_le_rpow hp_lint (by positivity)
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hbound_enn).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hMinf_nn _) hB_nn, ← Real.rpow_mul hMinf_nn,
      show (p - 2) * (1 / p) = (p - 2) / p by ring]
  · have hexp : 1 / (ENNReal.ofReal p).toReal - 1 / (2 : ℝ≥0∞).toReal = (2 - p) / (2 * p) := by
      rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofNat]
      field_simp [hp0.ne']
    have h_univ : eLpNorm (∇ v) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        eLpNorm (∇ v) 2 (volume.restrict Ω) * (volume Ω) ^ ((2 - p) / (2 * p)) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (by simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp_lt2.le :
          ENNReal.ofReal p ≤ 2) hgrad_asm
      rwa [Measure.restrict_apply_univ, hexp] at h
    have h2_enn : eLpNorm (∇ v) 2 (volume.restrict Ω) ≤ ENNReal.ofReal (B ^ (1 / 2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hgrad_asm,
        ENNReal.toReal_ofNat, ← ENNReal.ofReal_rpow_of_nonneg hB_nn (by positivity)]
      exact ENNReal.rpow_le_rpow h2_lint (by positivity)
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (h2_enn.trans_lt ENNReal.ofReal_lt_top).ne
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hΩ.measure_lt_top.ne).ne) h_univ).trans ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal (by positivity) h2_enn) (by positivity)

/-- By Rademacher's theorem, for any `f` and `fn` Lipschitz on an open set `Ω`, the gradient
`∇ (f - fn)` agrees with `fun x ↦ ∇ f x - ∇ fn x` almost everywhere on `Ω`. -/
theorem gradient_sub_ae_of_lipschitzOnWith {d : ℕ} {L Lfn : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩo : IsOpen Ω)
    {f fn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lip : LipschitzOnWith L f Ω) (hfn_lip : LipschitzOnWith Lfn fn Ω) :
    ∇ (f - fn) =ᵐ[volume.restrict Ω] fun x ↦ ∇ f x - ∇ fn x := by
  filter_upwards [ae_restrict_mem hΩo.measurableSet,
    hf_lip.ae_differentiableWithinAt hΩo.measurableSet (μ := volume),
    hfn_lip.ae_differentiableWithinAt hΩo.measurableSet (μ := volume)] with x hxΩ hdf hdfn
  have h1 : DifferentiableAt ℝ f x := hdf.differentiableAt (hΩo.mem_nhds hxΩ)
  have h2 : DifferentiableAt ℝ fn x := hdfn.differentiableAt (hΩo.mem_nhds hxΩ)
  exact (hasGradientAt_iff_hasFDerivAt.2
    ((h1.hasGradientAt.hasFDerivAt.sub h2.hasGradientAt.hasFDerivAt).congr_fderiv
      (map_sub _ _ _).symm)).gradient

/-- **Remark (`main.tex:979–981`, gradient difference interpolation)**: for `v = f - fn` with
`f`, `fn` Lipschitz on `closure Ω` and `∇ f`, `∇ fn ∈ BV(Ω; ℝ^d)`, we have
`∇ (f - fn) ∈ BV(Ω; ℝ^d)`, `bvVecNorm hΩ (∇ (f - fn)) ≤ bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ fn)`,
and the `L^p(Ω)` bound on `fun x ↦ ∇ f x - ∇ fn x` in terms of
`⨆ x : ↥(closure Ω), |f x.1 - fn x.1|` and `bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ fn)`
(with `(L + Lfn)` for `2 ≤ p`). -/
theorem exists_bv_interpolation_diff_ineq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) :
    ∃ K > 0, ∀ {L Lfn : ℝ≥0} {f fn : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzOnWith L f (closure Ω) → LipschitzOnWith Lfn fn (closure Ω) →
      IsGradBVOn hΩ f → IsGradBVOn hΩ fn →
      IsGradBVOn hΩ (f - fn) ∧
      bvVecNorm hΩ (∇ (f - fn)) ≤ bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ fn) ∧
      ∀ {p : ℝ}, 1 ≤ p →
        (2 ≤ p →
          (eLpNorm (fun x ↦ ∇ f x - ∇ fn x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
            ((L : ℝ) + (Lfn : ℝ)) ^ ((p - 2) / p) *
              (K * (⨆ x : ↥(closure Ω), |f x.1 - fn x.1|) *
                (bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ fn))) ^ (1 / p)) ∧
        (p < 2 →
          (eLpNorm (fun x ↦ ∇ f x - ∇ fn x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
            (volume Ω).toReal ^ ((2 - p) / (2 * p)) *
              (K * (⨆ x : ↥(closure Ω), |f x.1 - fn x.1|) *
                (bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ fn))) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_bv_interpolation_ineq hΩ
  refine ⟨K, hK_pos, fun {L} {Lfn} {f} {fn} hf_lip hfn_lip hf_bv hfn_bv ↦ ?_⟩
  have hae : ∇ (f - fn) =ᵐ[volume.restrict Ω] fun x ↦ ∇ f x - ∇ fn x :=
    gradient_sub_ae_of_lipschitzOnWith hΩ.isOpen
      (hf_lip.mono subset_closure) (hfn_lip.mono subset_closure)
  have hsub_bv : IsGradBVOn hΩ (f - fn) := (isGradBVOn_iff hΩ).2 fun j ↦ by
    have hj : (fun x ↦ (∇ (f - fn) x).ofLp j) =ᵐ[volume.restrict Ω]
        fun x ↦ (∇ f x).ofLp j - (∇ fn x).ofLp j :=
      hae.mono fun _ hx ↦ by dsimp only; rw [hx, PiLp.sub_apply]
    exact (TauCeti.memBV_congr_ae hj).2
      (((isGradBVOn_iff hΩ).1 hf_bv j).sub ((isGradBVOn_iff hΩ).1 hfn_bv j))
  have hbv_le : bvVecNorm hΩ (∇ (f - fn)) ≤ bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ fn) := by
    rw [bvVecNorm_congr_ae hΩ hae]
    exact bvVecNorm_sub_le hΩ ((isGradBVOn_iff hΩ).1 hf_bv) ((isGradBVOn_iff hΩ).1 hfn_bv)
  have hsub_lip : LipschitzOnWith (L + Lfn) (f - fn) (closure Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.dist_eq, Pi.sub_apply, Pi.sub_apply,
        show (f x - fn x) - (f y - fn y) = (f x - f y) - (fn x - fn y) by ring]
      have h1 : |f x - f y| ≤ (L : ℝ) * dist x y := by
        simpa [Real.dist_eq] using hf_lip.dist_le_mul x hx y hy
      have h2 : |fn x - fn y| ≤ (Lfn : ℝ) * dist x y := by
        simpa [Real.dist_eq] using hfn_lip.dist_le_mul x hx y hy
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))
  refine ⟨hsub_bv, hbv_le, fun {p} hp1 ↦ ?_⟩
  obtain ⟨hge2, hlt2⟩ := hK hsub_lip hsub_bv hp1
  have help_eq : eLpNorm (fun x ↦ ∇ f x - ∇ fn x) (ENNReal.ofReal p) (volume.restrict Ω) =
      eLpNorm (∇ (f - fn)) (ENNReal.ofReal p) (volume.restrict Ω) := eLpNorm_congr_ae hae.symm
  have hsup_nn : 0 ≤ ⨆ x : ↥(closure Ω), |f x.1 - fn x.1| :=
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hB_le : K * (⨆ x : ↥(closure Ω), |(f - fn) x.1|) * bvVecNorm hΩ (∇ (f - fn)) ≤
      K * (⨆ x : ↥(closure Ω), |f x.1 - fn x.1|) * (bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ fn)) :=
    mul_le_mul_of_nonneg_left hbv_le (mul_nonneg hK_pos.le hsup_nn)
  have hB_nn : 0 ≤ K * (⨆ x : ↥(closure Ω), |(f - fn) x.1|) * bvVecNorm hΩ (∇ (f - fn)) :=
    mul_nonneg (mul_nonneg hK_pos.le hsup_nn) (bvVecNorm_nonneg hΩ _)
  refine ⟨fun hp2 ↦ ?_, fun hp_lt2 ↦ ?_⟩
  · have hasm : AEStronglyMeasurable (∇ (f - fn)) (volume.restrict Ω) :=
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient
        (w1pOfLipschitzOnWith hΩ 2 (f - fn) (hsub_lip.mono subset_closure)))).congr
        (gradient_w1pOfLipschitzOnWith_ae hΩ 2 (f - fn) (hsub_lip.mono subset_closure))
    have hbd : ∀ᵐ x ∂volume.restrict Ω, ‖∇ (f - fn) x‖ ≤ ((L + Lfn : ℝ≥0) : ℝ) :=
      ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun x hx ↦
        norm_gradient_le_of_lipschitzOnWith hΩ.isOpen (hsub_lip.mono subset_closure) x hx
    have htop_le : (eLpNorm (∇ (f - fn)) ⊤ (volume.restrict Ω)).toReal ≤ (L : ℝ) + (Lfn : ℝ) := by
      rw [eLpNorm_exponent_top hasm]
      exact (ENNReal.toReal_le_of_le_ofReal (by positivity)
        (eLpNormEssSup_le_of_ae_bound hbd)).trans_eq (by push_cast; rfl)
    rw [help_eq]
    exact (hge2 hp2).trans (mul_le_mul
      (Real.rpow_le_rpow ENNReal.toReal_nonneg htop_le (by positivity))
      (Real.rpow_le_rpow hB_nn hB_le (by positivity)) (by positivity) (by positivity))
  · rw [help_eq]
    exact (hlt2 hp_lt2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hB_nn hB_le (by positivity)) (by positivity))

/-- **Remark (`main.tex:979–981`, `L^p(Ω)` gradient convergence under uniform `W^{1,∞}` and
`BV` bounds)**: if `f` and `(fn n)` are bounded in `Lip(closure Ω)` and `bvVecNorm hΩ (∇ ·)` by
`R`, and `fn n → f` uniformly on `closure Ω`, then `∇ (fn n) → ∇ f` in `L^p(Ω)` for every
`1 ≤ p`. -/
theorem tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_bv {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) {L : ℝ≥0} {Lfn : ℕ → ℝ≥0}
    {R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure Ω))
    (hfn_lip : ∀ n, LipschitzOnWith (Lfn n) (fn n) (closure Ω))
    (hf_bv : IsGradBVOn hΩ f) (hfn_bv : ∀ n, IsGradBVOn hΩ (fn n))
    (hLfn_bdd : ∀ n, (Lfn n : ℝ) ≤ R) (hbv_bdd : ∀ n, bvVecNorm hΩ (∇ (fn n)) ≤ R)
    (hunif : TendstoUniformlyOn fn f atTop (closure Ω)) {p : ℝ} (hp1 : 1 ≤ p) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ ∇ f x - ∇ (fn n) x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_bv_interpolation_diff_ineq hΩ
  have hne_top : ∀ n : ℕ, eLpNorm (fun x ↦ ∇ f x - ∇ (fn n) x) (ENNReal.ofReal p)
      (volume.restrict Ω) ≠ ⊤ := fun n ↦
    ((memLp_gradient_of_lipschitzOnWith hΩ (hf_lip.mono subset_closure)).sub
      (memLp_gradient_of_lipschitzOnWith hΩ ((hfn_lip n).mono subset_closure))).eLpNorm_ne_top
  have hsup_lim : Tendsto (fun n ↦ ⨆ x : ↥(closure Ω), |f x.1 - fn n x.1|) atTop (𝓝 0) := by
    have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
    refine (ciSup_le fun x ↦ ?_).trans_lt (half_lt_self hε)
    simpa [Real.dist_eq, abs_sub_comm] using (hN n hn x.1 x.2).le
  have htoReal_lim : Tendsto (fun n ↦
      (eLpNorm (fun x ↦ ∇ f x - ∇ (fn n) x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal)
      atTop (𝓝 0) := by
    have hR_nn : 0 ≤ R := (bvVecNorm_nonneg hΩ (∇ (fn 0))).trans (hbv_bdd 0)
    have hinner : Tendsto (fun n ↦
        K * (⨆ x : ↥(closure Ω), |f x.1 - fn n x.1|) * (bvVecNorm hΩ (∇ f) + R))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hsup_lim).mul tendsto_const_nhds
    have hsup_nn (n : ℕ) : 0 ≤ ⨆ x : ↥(closure Ω), |f x.1 - fn n x.1| :=
      Real.iSup_nonneg fun _ ↦ abs_nonneg _
    have hB_nn (n : ℕ) : 0 ≤ K * (⨆ x : ↥(closure Ω), |f x.1 - fn n x.1|) *
        (bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ (fn n))) :=
      mul_nonneg (mul_nonneg hK_pos.le (hsup_nn n))
        (add_nonneg (bvVecNorm_nonneg hΩ _) (bvVecNorm_nonneg hΩ _))
    have hrpow_zero {q : ℝ} (hq : 0 < q) : Tendsto (fun n ↦
        (K * (⨆ x : ↥(closure Ω), |f x.1 - fn n x.1|) * (bvVecNorm hΩ (∇ f) + R)) ^ q)
        atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n ↦ (K * (⨆ x : ↥(closure Ω), |f x.1 - fn n x.1|) *
          (bvVecNorm hΩ (∇ f) + R)) ^ q) atTop (𝓝 ((0 : ℝ) ^ q)) :=
        ((Real.continuous_rpow_const hq.le).tendsto 0).comp hinner
      rwa [Real.zero_rpow hq.ne'] at hcomp
    by_cases hp2 : 2 ≤ p
    · have hp_exp : 0 ≤ (p - 2) / p := div_nonneg (sub_nonneg.2 hp2) (by linarith)
      have hp_inv : 0 < 1 / p := by positivity
      have hrhs : Tendsto (fun n ↦ ((L : ℝ) + R) ^ ((p - 2) / p) *
          (K * (⨆ x : ↥(closure Ω), |f x.1 - fn n x.1|) * (bvVecNorm hΩ (∇ f) + R)) ^
            (1 / p)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := ((L : ℝ) + R) ^ ((p - 2) / p))).mul
          (hrpow_zero hp_inv)
        rwa [mul_zero] at h
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hrhs
      have hn := (hK hf_lip (hfn_lip n) hf_bv (hfn_bv n)).2.2 hp1 |>.1 hp2
      exact hn.trans (mul_le_mul
        (Real.rpow_le_rpow (add_nonneg L.coe_nonneg (Lfn n).coe_nonneg)
          (add_le_add le_rfl (hLfn_bdd n)) hp_exp)
        (Real.rpow_le_rpow (hB_nn n) (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (hbv_bdd n)) (mul_nonneg hK_pos.le (hsup_nn n))) hp_inv.le)
        (Real.rpow_nonneg (hB_nn n) _) (Real.rpow_nonneg (add_nonneg L.coe_nonneg hR_nn) _))
    · have hp_lt2 : p < 2 := lt_of_not_ge hp2
      have hrhs : Tendsto (fun n ↦ (volume Ω).toReal ^ ((2 - p) / (2 * p)) *
          (K * (⨆ x : ↥(closure Ω), |f x.1 - fn n x.1|) * (bvVecNorm hΩ (∇ f) + R)) ^
            (1 / 2 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (volume Ω).toReal ^ ((2 - p) / (2 * p)))).mul
          (hrpow_zero (by norm_num : (0 : ℝ) < 1 / 2))
        rwa [mul_zero] at h
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hrhs
      have hn := (hK hf_lip (hfn_lip n) hf_bv (hfn_bv n)).2.2 hp1 |>.2 hp_lt2
      exact hn.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hB_nn n) (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (hbv_bdd n)) (mul_nonneg hK_pos.le (hsup_nn n))) (by norm_num))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  simpa only [ENNReal.ofReal_zero] using
    (ENNReal.tendsto_ofReal htoReal_lim).congr fun n ↦ ENNReal.ofReal_toReal (hne_top n)

end BVInterpolationMain

end Papers.arxiv_2602_07770
