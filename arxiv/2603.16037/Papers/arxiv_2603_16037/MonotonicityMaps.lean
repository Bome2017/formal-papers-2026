module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16037.Monotonicity

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.Separation.InvFunOn

/-!
# Preservation of DCRIE Under Increasing Concave Maps (Section 5, Theorem 10)

Formalization of Theorem 10 (`ArXiv.tex` L1279–1312, eq (50)) of Chadjiconstantinidis and Bozikas
(`arXiv:2603.16037`) on `[0, ∞)` (`Set.Ici 0`), without superfluous global-bijection or global
`ContinuousOn φ'` hypotheses:

- `dtMrl_sub_crie_map_eq_integral_deriv`, `crie_map_le_dtMrl_iff_integral_deriv_nonneg`: Jacobian
  identities for `dtMrl (μ.map φ) τ₁ τ₂ - crie (μ.map φ) τ₁ τ₂` (eq (50)).
- `crie_map_le_dtMrl_of_concave`: pointwise preservation of `crie ≤ dtMrl` for maps that are
  concave on `[φ⁻¹(τ₁), φ⁻¹(τ₂)] ⊆ [0, ∞)`.
- `isDCRIE_map_of_concave`: global `IsDCRIE` preservation on `[0, ∞)` for continuous strictly
  increasing concave maps (including both unbounded-above maps such as `Real.sqrt` and bounded-above
  maps such as `x ↦ 1 - Real.exp (-x)`).

## Source correspondence

- Section 5 (`arXiv:2603.16037`, Theorem 10, eq (50)).

## Mathematical notes

Theorem 10 (`ArXiv.tex` L1280, L1290) states that increasing **convex** transformations preserve
`IsDCRIE`, whereas its proof (`ArXiv.tex` L1292) uses $(\varphi^{-1})'$ increasing (equivalently
$\varphi$ **concave**) and omits strict monotonicity. The convex claim is falsified in
`ErrataMonotonicity.lean` (`erratum_thm10_convex_not_dcrie`); this module proves the sharp
increasing-concave theorem on `[0, ∞)`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

section Theorem10ConcaveMaps

private lemma probMap (μ : Measure ℝ) [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (hm : Measurable φ) :
    IsProbabilityMeasure (μ.map φ) :=
  (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

private lemma mem_intervalDomain_map_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) {φ φ_inv : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0)) (hm : Measurable φ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ φ_inv τ₁) (hr₁ : φ (φ_inv τ₁) = τ₁)
    (hτ₂ : 0 ≤ φ_inv τ₂) (hr₂ : φ (φ_inv τ₂) = τ₂) (h : (τ₁, τ₂) ∈ intervalDomain (μ.map φ)) :
    (φ_inv τ₁, φ_inv τ₂) ∈ intervalDomain μ := by
  have hS1 : survivalFun (μ.map φ) τ₁ = survivalFun μ (φ_inv τ₁) := by
    conv_lhs => rw [← hr₁]
    exact survivalFun_map_strictMonoOn_Ici h0 hφ hm hτ₁
  have hS2 : survivalFun (μ.map φ) τ₂ = survivalFun μ (φ_inv τ₂) := by
    conv_lhs => rw [← hr₂]
    exact survivalFun_map_strictMonoOn_Ici h0 hφ hm hτ₂
  rw [mem_intervalDomain_iff] at h ⊢
  rw [survivalFun_def, survivalFun_def] at hS1 hS2
  linarith

/-- Theorem 10 Jacobian identity (`ArXiv.tex` eq (50)) on `[0, ∞)` without global `ℝ → ℝ`
bijection or `ContinuousOn φ'` assumptions. -/
theorem dtMrl_sub_crie_map_eq_integral_deriv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) {φ φ' φ_inv : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0))
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_meas : Measurable φ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ φ_inv τ₁) (hright₁ : φ (φ_inv τ₁) = τ₁)
    (hτ₂ : 0 ≤ φ_inv τ₂) (hright₂ : φ (φ_inv τ₂) = τ₂)
    (hφ_deriv : ∀ x ∈ Ioc (φ_inv τ₁) (φ_inv τ₂),
      HasDerivWithinAt φ (φ' x) (Ioc (φ_inv τ₁) (φ_inv τ₂)) x)
    (h : (τ₁, τ₂) ∈ intervalDomain (μ.map φ)) :
    dtMrl (μ.map φ) τ₁ τ₂ - crie (μ.map φ) τ₁ τ₂ =
      ∫ x in Ioc (φ_inv τ₁) (φ_inv τ₂), φ' x *
        ((survivalFun μ x - survivalFun μ (φ_inv τ₂)) /
          (survivalFun μ (φ_inv τ₁) - survivalFun μ (φ_inv τ₂))) *
          (Real.log ((survivalFun μ x - survivalFun μ (φ_inv τ₂)) /
            (survivalFun μ (φ_inv τ₁) - survivalFun μ (φ_inv τ₂))) + 1) := by
  have _ := probMap μ hφ_meas
  let G : ℝ → ℝ := fun y ↦
    ((survivalFun (μ.map φ) y - survivalFun (μ.map φ) τ₂) /
      (survivalFun (μ.map φ) τ₁ - survivalFun (μ.map φ) τ₂)) *
      (Real.log ((survivalFun (μ.map φ) y - survivalFun (μ.map φ) τ₂) /
        (survivalFun (μ.map φ) τ₁ - survivalFun (μ.map φ) τ₂)) + 1)
  have himg : φ '' Ioc (φ_inv τ₁) (φ_inv τ₂) = Ioc τ₁ τ₂ := by
    rw [image_Ioc_strictMonoOn_Ici hφ hφ_cont hτ₁ hτ₂, hright₁, hright₂]
  have hmono : MonotoneOn φ (Ioc (φ_inv τ₁) (φ_inv τ₂)) :=
    hφ.monotoneOn.mono fun _ hx ↦ hτ₁.trans hx.1.le
  rw [dtMrl_sub_crie_eq_integral h, ← himg,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc hφ_deriv hmono G]
  have hS1 : survivalFun (μ.map φ) τ₁ = survivalFun μ (φ_inv τ₁) := by
    conv_lhs => rw [← hright₁]
    exact survivalFun_map_strictMonoOn_Ici h0 hφ hφ_meas hτ₁
  have hS2 : survivalFun (μ.map φ) τ₂ = survivalFun μ (φ_inv τ₂) := by
    conv_lhs => rw [← hright₂]
    exact survivalFun_map_strictMonoOn_Ici h0 hφ hφ_meas hτ₂
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hτ₁.trans hx.1.le
  dsimp only [G]
  rw [smul_eq_mul, survivalFun_map_strictMonoOn_Ici h0 hφ hφ_meas hx0, hS1, hS2]
  ring

/-- Theorem 10 (exact integral characterization on `[0, ∞)`). -/
theorem crie_map_le_dtMrl_iff_integral_deriv_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) {φ φ' φ_inv : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0))
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_meas : Measurable φ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ φ_inv τ₁) (hright₁ : φ (φ_inv τ₁) = τ₁)
    (hτ₂ : 0 ≤ φ_inv τ₂) (hright₂ : φ (φ_inv τ₂) = τ₂)
    (hφ_deriv : ∀ x ∈ Ioc (φ_inv τ₁) (φ_inv τ₂),
      HasDerivWithinAt φ (φ' x) (Ioc (φ_inv τ₁) (φ_inv τ₂)) x)
    (h : (τ₁, τ₂) ∈ intervalDomain (μ.map φ)) :
    crie (μ.map φ) τ₁ τ₂ ≤ dtMrl (μ.map φ) τ₁ τ₂ ↔
      0 ≤ ∫ x in Ioc (φ_inv τ₁) (φ_inv τ₂), φ' x *
        ((survivalFun μ x - survivalFun μ (φ_inv τ₂)) /
          (survivalFun μ (φ_inv τ₁) - survivalFun μ (φ_inv τ₂))) *
          (Real.log ((survivalFun μ x - survivalFun μ (φ_inv τ₂)) /
            (survivalFun μ (φ_inv τ₁) - survivalFun μ (φ_inv τ₂))) + 1) := by
  rw [← sub_nonneg, dtMrl_sub_crie_map_eq_integral_deriv h0 hφ hφ_cont hφ_meas hτ₁ hright₁ hτ₂
    hright₂ hφ_deriv h]

/-- Theorem 10 (pointwise increasing-concave bound on `[0, ∞)`, without `ContinuousOn φ'`). -/
theorem crie_map_le_dtMrl_of_concave {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) {φ φ' φ_inv : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0))
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_meas : Measurable φ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ φ_inv τ₁) (hright₁ : φ (φ_inv τ₁) = τ₁)
    (hτ₂ : 0 ≤ φ_inv τ₂) (hright₂ : φ (φ_inv τ₂) = τ₂)
    (hφ_deriv : ∀ x ∈ Ioc (φ_inv τ₁) (φ_inv τ₂),
      HasDerivWithinAt φ (φ' x) (Ioc (φ_inv τ₁) (φ_inv τ₂)) x)
    (hconc : ConcaveOn ℝ (Icc (φ_inv τ₁) (φ_inv τ₂)) φ)
    (hdom : (τ₁, τ₂) ∈ intervalDomain (μ.map φ))
    (hle : crie μ (φ_inv τ₁) (φ_inv τ₂) ≤ dtMrl μ (φ_inv τ₁) (φ_inv τ₂)) :
    crie (μ.map φ) τ₁ τ₂ ≤ dtMrl (μ.map φ) τ₁ τ₂ := by
  have _ := probMap μ hφ_meas
  have hdom' := mem_intervalDomain_map_Ici h0 hφ hφ_meas hτ₁ hright₁ hτ₂ hright₂ hdom
  let a := φ_inv τ₁
  let b := φ_inv τ₂
  let ν := volume.restrict (Ioc a b)
  let U : ℝ → ℝ := fun x ↦ (survivalFun μ x - survivalFun μ b) / (survivalFun μ a - survivalFun μ b)
  have hD : 0 < survivalFun μ a - survivalFun μ b := survivalFun_sub_pos_of_mem_intervalDomain hdom'
  have hder_Ioo : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x := fun x hx ↦
    (hφ_deriv x (Ioo_subset_Ioc_self hx)).hasDerivAt (Ioc_mem_nhds hx.1 hx.2)
  have hanti : AntitoneOn φ' (Ioo a b) := fun x hx y hy hxy ↦
    (hder_Ioo x hx).deriv ▸ (hder_Ioo y hy).deriv ▸
      (hconc.subset Ioo_subset_Icc_self (convex_Ioo a b)).antitoneOn_deriv
        (fun z hz ↦ (hder_Ioo z hz).differentiableAt) hx hy hxy
  have hφ'_nn : ∀ x ∈ Ioc a b, 0 ≤ φ' x := fun x hx ↦ by
    have hlt := (hasDerivWithinAt_iff_tendsto_slope.mp (hφ_deriv x hx)).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hx.1)
        fun z hz ↦ ⟨⟨hz.1, hz.2.le.trans hx.2⟩, hz.2.ne⟩))
    refine ge_of_tendsto hlt (eventually_of_mem (Ioo_mem_nhdsLT hx.1) fun z hz ↦ ?_)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (sub_nonpos.mpr ((hφ.le_iff_le (hτ₁.trans hz.1.le) (hτ₁.trans hx.1.le)).mpr hz.2.le))
      (sub_nonpos.mpr hz.2.le)
  have hφ'_int : Integrable φ' ν := by
    have himg : φ '' Ioc a b = Ioc τ₁ τ₂ := by
      rw [image_Ioc_strictMonoOn_Ici hφ hφ_cont hτ₁ hτ₂, hright₁, hright₂]
    have hinj : InjOn φ (Ioc a b) := hφ.injOn.mono fun _ hx ↦ hτ₁.trans hx.1.le
    have hg_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (φ '' Ioc a b) := by
      rw [himg]; exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have habs := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
      hφ_deriv hinj (fun _ ↦ (1 : ℝ))).mp hg_int
    exact habs.congr_fun (fun x hx ↦ by
      dsimp only; rw [smul_eq_mul, mul_one, abs_of_nonneg (hφ'_nn x hx)]) measurableSet_Ioc
  have hU_nn : ∀ {x}, x ≤ b → 0 ≤ U x := fun hx ↦
    div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hx)) hD.le
  have hU_le : ∀ {x}, a ≤ x → U x ≤ 1 := fun hx ↦
    (div_le_one hD).mpr (sub_le_sub_right (antitone_survivalFun μ hx) _)
  let f₁ : ℝ → ℝ := fun x ↦ φ' x * U x * (Real.log (U x) + 1)
  let f₃ : ℝ → ℝ := fun x ↦ φ' x * U x
  let f₄ : ℝ → ℝ := fun x ↦ U x * (Real.log (U x) + 1)
  have hU_m : AEStronglyMeasurable U ν :=
    (((measurable_survivalFun μ).sub_const _).div_const _).aestronglyMeasurable
  have hU_bd : ∀ᵐ x ∂ν, ‖U x‖ ≤ 1 := ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
    rw [Real.norm_of_nonneg (hU_nn hx.2)]; exact hU_le hx.1.le
  have hf4_m : AEStronglyMeasurable f₄ ν :=
    ((measurable_id.mul ((Real.measurable_log.comp measurable_id).add
      measurable_const)).aestronglyMeasurable.comp_measurable
      (((measurable_survivalFun μ).sub_const _).div_const _))
  have hf4_bd : ∀ᵐ x ∂ν, ‖f₄ x‖ ≤ 2 := ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
    have hu0 := hU_nn hx.2
    have hu1 := hU_le hx.1.le
    have heq : f₄ x = U x - Real.negMulLog (U x) := by
      dsimp only [f₄]; rw [Real.negMulLog_def]; dsimp; ring
    have hneg0 := Real.negMulLog_nonneg hu0 hu1
    have hneg1 := Real.negMulLog_le_one_sub_self hu0
    rw [heq, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hf2 : Integrable U ν := ((integrableOn_survivalFun_Ioc μ a b).sub
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const _
  have hf4 : Integrable f₄ ν := (hf2.sub (integrableOn_crie_integrand hdom')).congr
    (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply, f₄, U]; rw [negMulLog_def]; dsimp; ring)
  have hf3 : Integrable f₃ ν := (hφ'_int.bdd_mul hU_m hU_bd).congr (ae_of_all _ fun _ ↦
    mul_comm _ _)
  have hf1 : Integrable f₁ ν := (hφ'_int.bdd_mul hf4_m hf4_bd).congr (ae_of_all _ fun _ ↦ by
    dsimp only [f₁, f₄]; ring)
  have hae_Ioo : ∀ᵐ x ∂ν, x ∈ Ioo a b := by
    rw [ae_iff, Measure.restrict_apply₀ (by measurability)]
    exact measure_mono_null (fun x hx ↦ by
      have h1 : x ∈ Ioc a b := hx.2
      exact le_antisymm h1.2 (not_lt.mp fun hlt ↦ hx.1 ⟨h1.1, hlt⟩)) (measure_singleton b)
  have hprod_nn : 0 ≤ ∫ p : ℝ × ℝ, (f₁ p.1 * U p.2 + U p.1 * f₁ p.2) -
      (f₃ p.1 * f₄ p.2 + f₄ p.1 * f₃ p.2) ∂(ν.prod ν) := by
    refine integral_nonneg_of_ae (((Measure.quasiMeasurePreserving_fst.ae hae_Ioo).and
      (Measure.quasiMeasurePreserving_snd.ae hae_Ioo)).mono fun p ⟨hp1, hp2⟩ ↦ ?_)
    dsimp only
    rw [show (f₁ p.1 * U p.2 + U p.1 * f₁ p.2) - (f₃ p.1 * f₄ p.2 + f₄ p.1 * f₃ p.2) =
        U p.1 * U p.2 * ((φ' p.1 - φ' p.2) * ((Real.log (U p.1) + 1) - (Real.log (U p.2) + 1)))
        from by dsimp only [f₁, f₃, f₄, U]; ring]
    rcases (hU_nn hp1.2.le).eq_or_lt with h1 | h1; · simp [← h1]
    rcases (hU_nn hp2.2.le).eq_or_lt with h2 | h2; · simp [← h2]
    have hUl {x y} (h : x ≤ y) : U y ≤ U x :=
      div_le_div_of_nonneg_right (sub_le_sub_right (antitone_survivalFun μ h) _) hD.le
    refine mul_nonneg (mul_pos h1 h2).le ?_
    rcases le_total p.1 p.2 with h12 | h21
    · exact mul_nonneg (sub_nonneg.mpr (hanti hp1 hp2 h12))
        (by linarith [Real.log_le_log h2 (hUl h12)])
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hanti hp2 hp1 h21))
        (by linarith [Real.log_le_log h1 (hUl h21)])
  have hA : Integrable (fun p : ℝ × ℝ ↦ f₁ p.1 * U p.2 + U p.1 * f₁ p.2) (ν.prod ν) :=
    (hf1.mul_prod hf2).add (hf2.mul_prod hf1)
  have hB : Integrable (fun p : ℝ × ℝ ↦ f₃ p.1 * f₄ p.2 + f₄ p.1 * f₃ p.2) (ν.prod ν) :=
    (hf3.mul_prod hf4).add (hf4.mul_prod hf3)
  rw [integral_sub hA hB, integral_add (hf1.mul_prod hf2) (hf2.mul_prod hf1), integral_add
    (hf3.mul_prod hf4) (hf4.mul_prod hf3), integral_prod_mul, integral_prod_mul,
    integral_prod_mul, integral_prod_mul] at hprod_nn
  have hf2_pos : 0 < ∫ x, U x ∂ν := dtMrl_eq_integral_ratio hdom' ▸ dtMrl_pos hdom'
  have hf3_nn : 0 ≤ ∫ x, f₃ x ∂ν := integral_nonneg_of_ae (ae_restrict_of_forall_mem
    measurableSet_Ioc fun x hx ↦ mul_nonneg (hφ'_nn x hx) (hU_nn hx.2))
  have hf4_nn : 0 ≤ ∫ x, f₄ x ∂ν := (crie_le_dtMrl_iff_integral_nonneg hdom').mp hle
  exact (crie_map_le_dtMrl_iff_integral_deriv_nonneg h0 hφ hφ_cont hφ_meas hτ₁ hright₁ hτ₂
    hright₂ hφ_deriv hdom).mpr (by nlinarith)

private lemma nullSingletonClass_map_strictMonoOn_Ici {μ : Measure ℝ} [NullSingletonClass μ]
    (h0 : μ (Iio 0) = 0) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0)) (hm : Measurable φ) :
    NullSingletonClass (μ.map φ) := ⟨fun y ↦ by
  rw [Measure.map_apply hm (measurableSet_singleton y)]
  have hsub : φ ⁻¹' {y} ∩ Ici 0 ⊆ {Function.invFunOn φ (Ici 0) y} := fun x hx ↦ by
    have hin : y ∈ φ '' Ici 0 := ⟨x, hx.2, hx.1⟩
    have hinv_mem : Function.invFunOn φ (Ici 0) y ∈ Ici 0 :=
      Function.invFunOn_mem hin
    have hinv_eq : φ (Function.invFunOn φ (Ici 0) y) = y :=
      Function.invFunOn_eq hin
    exact mem_singleton_iff.mpr (hφ.injOn hx.2 hinv_mem (hx.1.trans hinv_eq.symm))
  have hnull1 : μ (φ ⁻¹' {y} ∩ Ici 0) = 0 :=
    measure_mono_null (fun _ hx ↦ hsub hx) (measure_singleton _)
  have hnull2 : μ (φ ⁻¹' {y} \ Ici 0) = 0 :=
    measure_mono_null (fun _ h ↦ mem_Iio.mpr (not_le.mp h.2)) h0
  exact le_antisymm ((measure_le_inter_add_sdiff μ (φ ⁻¹' {y}) (Ici 0)).trans
    (by rw [hnull1, hnull2, add_zero])) bot_le⟩

private lemma exists_lt_map_Ici_of_mem_intervalDomain {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) {φ : ℝ → ℝ} (hm : Measurable φ)
    {y τ₂ : ℝ} (hy : φ 0 < y) (hdom : (y, τ₂) ∈ intervalDomain (μ.map φ)) :
    ∃ b > 0, y < φ b := by
  have _ := probMap μ hm
  by_contra hnot
  push Not at hnot
  have hle : ∀ x ≥ (0 : ℝ), φ x ≤ y := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hx_pos
    · exact hy.le
    · exact hnot x hx_pos
  have hS0 : survivalFun (μ.map φ) y = 0 := by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def, Measure.map_apply hm measurableSet_Ioi]
    have hnull : μ (φ ⁻¹' Ioi y) = 0 := measure_mono_null (fun x hx ↦ by
      by_contra hx0
      rw [mem_Iio, not_lt] at hx0
      exact (mem_Ioi.mp hx).not_ge (hle x hx0)) h0
    rw [hnull, ENNReal.toReal_zero]
  rw [mem_intervalDomain_iff] at hdom
  rw [survivalFun_def] at hS0
  linarith [cdf_le_one (μ.map φ) τ₂]

private lemma mem_map_Ioi_of_lt {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0))
    (hφ_cont : ContinuousOn φ (Ici 0)) {y b : ℝ} (hy0 : φ 0 < y) (hb : 0 < b) (hyb : y < φ b) :
    0 < Function.invFunOn φ (Ici 0) y ∧ Function.invFunOn φ (Ici 0) y < b ∧
      φ (Function.invFunOn φ (Ici 0) y) = y := by
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hb.le (hφ_cont.mono Icc_subset_Ici_self)
    ⟨hy0.le, hyb.le⟩
  have hin : y ∈ φ '' Ici 0 := ⟨x, Icc_subset_Ici_self hx, hxy⟩
  have hmem := Function.invFunOn_mem hin
  have heq := Function.invFunOn_eq hin
  refine ⟨(hφ.lt_iff_lt le_rfl hmem).mp (by rw [heq]; exact hy0),
    (hφ.lt_iff_lt hmem hb.le).mp (by rw [heq]; exact hyb), heq⟩

private lemma hasDerivAt_cdf_map_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) {f φ φ' : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0))
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_meas : Measurable φ)
    (hφ_deriv : ∀ x > 0, HasDerivAt φ (φ' x) x) (hφ'_pos : ∀ x > 0, 0 < φ' x)
    (hderiv : ∀ t > 0, (∃ τ₂, (t, τ₂) ∈ intervalDomain μ) → HasDerivAt (cdf μ) (f t) t)
    {t : ℝ} (ht : φ 0 < t) (ht_dom : ∃ τ₂, (t, τ₂) ∈ intervalDomain (μ.map φ)) :
    let φ_inv := Function.invFunOn φ (Ici 0)
    HasDerivAt (cdf (μ.map φ)) (f (φ_inv t) * (φ' (φ_inv t))⁻¹) t := by
  have _ := probMap μ hφ_meas
  obtain ⟨τ₂, hdom_t⟩ := ht_dom
  obtain ⟨b, hb, htb⟩ := exists_lt_map_Ici_of_mem_intervalDomain h0 hφ_meas ht hdom_t
  let φ_inv := Function.invFunOn φ (Ici 0)
  obtain ⟨hx_pos, _, hx_eq⟩ := mem_map_Ioi_of_lt hφ hφ_cont ht hb htb
  have hcont_inv : ContinuousOn (Function.invFunOn φ (Icc 0 b)) (φ '' Icc 0 b) :=
    (hφ_cont.mono Icc_subset_Ici_self).continuousOn_invFunOn_image_of_isCompact isCompact_Icc
      Subset.rfl (hφ.injOn.mono Icc_subset_Ici_self) (by simp)
  have hev_img : ∀ᶠ y in 𝓝 t, y ∈ φ '' Icc 0 b := by
    refine Filter.mem_of_superset (Ioo_mem_nhds ht htb) fun y hy ↦ ?_
    obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc hb.le (hφ_cont.mono Icc_subset_Ici_self)
      ⟨hy.1.le, hy.2.le⟩
    exact ⟨z, hz, hzy⟩
  have hev_eq : Function.invFunOn φ (Icc 0 b) =ᶠ[𝓝 t] φ_inv := by
    refine hev_img.mono fun y hy ↦ ?_
    have hy0 := Set.image_mono Icc_subset_Ici_self hy
    exact hφ.injOn (Icc_subset_Ici_self (Function.invFunOn_mem hy)) (Function.invFunOn_mem hy0)
      ((Function.invFunOn_eq hy).trans (Function.invFunOn_eq hy0).symm)
  have hinv_cont : ContinuousAt φ_inv t :=
    (hcont_inv.continuousAt (mem_nhds_iff.mpr ⟨Ioo (φ 0) (φ b), fun y hy ↦ by
      obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc hb.le (hφ_cont.mono Icc_subset_Ici_self)
        ⟨hy.1.le, hy.2.le⟩
      exact ⟨z, hz, hzy⟩, isOpen_Ioo, ⟨ht, htb⟩⟩)).congr hev_eq
  have hev_right : ∀ᶠ y in 𝓝 t, φ (φ_inv y) = y :=
    hev_img.mono fun y hy ↦ Function.invFunOn_eq (Set.image_mono Icc_subset_Ici_self hy)
  have hinv_d : HasDerivAt φ_inv (φ' (φ_inv t))⁻¹ t :=
    HasDerivAt.of_local_left_inverse hinv_cont (hφ_deriv _ hx_pos) (hφ'_pos _ hx_pos).ne'
      hev_right
  have hc_lt : cdf μ (φ_inv t) < 1 := by
    have hSt := survivalFun_map_strictMonoOn_Ici h0 hφ hφ_meas hx_pos.le
    rw [hx_eq] at hSt
    rw [mem_intervalDomain_iff] at hdom_t
    rw [survivalFun_def, survivalFun_def] at hSt
    have hlt := hdom_t.trans_le (cdf_le_one (μ.map φ) τ₂)
    linarith
  obtain ⟨τ₂', hτ₂'⟩ := ((ProbabilityTheory.tendsto_cdf_atTop (μ := μ)).eventually
    (Ioi_mem_nhds hc_lt)).exists
  have hcdf_d : HasDerivAt (cdf μ) (f (φ_inv t)) (φ_inv t) :=
    hderiv _ hx_pos ⟨τ₂', mem_intervalDomain_iff.mpr hτ₂'⟩
  have hev_cdf : (fun y ↦ cdf μ (φ_inv y)) =ᶠ[𝓝 t] cdf (μ.map φ) := by
    refine hev_img.mono fun y hy ↦ ?_
    have hy0 := Set.image_mono Icc_subset_Ici_self hy
    have hSm := survivalFun_map_strictMonoOn_Ici h0 hφ hφ_meas (Function.invFunOn_mem hy0)
    rw [Function.invFunOn_eq hy0] at hSm
    rw [survivalFun_def, survivalFun_def] at hSm
    linarith
  exact (hcdf_d.comp t hinv_d).congr_of_eventuallyEq hev_cdf.symm

private lemma tendsto_trunc_ratio_of_tendsto_left {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {x L : ℝ}
    (hx_dom : (x, L) ∈ intervalDomain ν) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ0 : ψ 0 = 0) :
    Tendsto (fun b ↦ ∫ y in Ioc x b,
        ψ ((survivalFun ν y - survivalFun ν b) / (survivalFun ν x - survivalFun ν b)))
      (𝓝[<] L) (𝓝 (∫ y in Ioc x L,
        ψ ((survivalFun ν y - survivalFun ν L) / (survivalFun ν x - survivalFun ν L)))) := by
  have hxL : x < L := lt_of_mem_intervalDomain hx_dom
  have hSx : 0 < survivalFun ν x - survivalFun ν L :=
    survivalFun_sub_pos_of_mem_intervalDomain hx_dom
  have hS_cont : Continuous (survivalFun ν) := continuous_survivalFun_of_noAtoms ν
  have hS_lim : Tendsto (survivalFun ν) (𝓝[<] L) (𝓝 (survivalFun ν L)) :=
    hS_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hψ.continuousOn
  let F : ℝ → ℝ → ℝ := fun b y ↦
    (Ioc x b).indicator (fun z ↦
      ψ ((survivalFun ν z - survivalFun ν b) / (survivalFun ν x - survivalFun ν b))) y
  have hev_dom : ∀ᶠ b in 𝓝[<] L, b ∈ Ioo x L ∧ (x, b) ∈ intervalDomain ν := by
    refine Filter.Eventually.and (Ioo_mem_nhdsLT hxL) ?_
    have hlt := ((tendsto_const_nhds (x := survivalFun ν x)).sub hS_lim).eventually
      (Ioi_mem_nhds (by linarith : (0 : ℝ) < survivalFun ν x - survivalFun ν L))
    exact hlt.mono fun b hb ↦ mem_intervalDomain_iff.mpr (by
      simp only [survivalFun_def] at hb; linarith)
  have hF_meas : ∀ᶠ b in 𝓝[<] L,
      AEStronglyMeasurable (F b) (volume.restrict (Ioc x L)) := by
    refine Eventually.of_forall fun b ↦ ?_
    exact ((hψ.measurable.comp (((measurable_survivalFun ν).sub_const _).div_const _)).indicator
      measurableSet_Ioc).aestronglyMeasurable
  have hF_bd : ∀ᶠ b in 𝓝[<] L,
      ∀ᵐ y ∂(volume.restrict (Ioc x L)), ‖F b y‖ ≤ C := by
    refine hev_dom.mono fun b hb ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_
    dsimp only [F]
    by_cases hyb : y ∈ Ioc x b
    · rw [indicator_of_mem hyb]
      have hrat := ratio_mem_Icc hb.2 ⟨hyb.1.le, hyb.2⟩
      exact hC _ hrat
    · rw [indicator_of_notMem hyb, norm_zero]
      have h0C := hC 0 ⟨le_rfl, zero_le_one⟩
      rw [hψ0, norm_zero] at h0C
      exact h0C
  have h_lim : ∀ᵐ y ∂(volume.restrict (Ioc x L)),
      Tendsto (fun b ↦ F b y) (𝓝[<] L)
        (𝓝 (ψ ((survivalFun ν y - survivalFun ν L) / (survivalFun ν x - survivalFun ν L)))) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
    rcases hy.2.eq_or_lt with hyL_eq | hyL
    · simp only [F]
      have h0 : ∀ᶠ b in 𝓝[<] L, (Ioc x b).indicator (fun z ↦
          ψ ((survivalFun ν z - survivalFun ν b) / (survivalFun ν x - survivalFun ν b))) L = 0 :=
        eventually_of_mem self_mem_nhdsWithin fun b (hb : b < L) ↦
          indicator_of_notMem (s := Ioc x b)
            (fun hmem ↦ (mem_Iio.mp hb).not_ge (mem_Ioc.mp hmem).2) _
      rw [hyL_eq, sub_self, zero_div, hψ0]
      exact tendsto_const_nhds.congr' (h0.mono fun _ h ↦ h.symm)
    · have hev_y : ∀ᶠ b in 𝓝[<] L, y ∈ Ioc x b :=
        Filter.Eventually.mono (Ioo_mem_nhdsLT hyL) fun b hb ↦ ⟨hy.1, hb.1.le⟩
      have hrat : Tendsto (fun b ↦ (survivalFun ν y - survivalFun ν b) /
            (survivalFun ν x - survivalFun ν b)) (𝓝[<] L)
          (𝓝 ((survivalFun ν y - survivalFun ν L) / (survivalFun ν x - survivalFun ν L))) :=
        ((tendsto_const_nhds.sub hS_lim).div (tendsto_const_nhds.sub hS_lim) hSx.ne')
      exact (hψ.continuousAt.tendsto.comp hrat).congr' (hev_y.mono fun b hb ↦ by
        dsimp only [F, Function.comp_def]; rw [indicator_of_mem hb])
  have hdc := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ C) hF_meas hF_bd
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_lim
  refine hdc.congr' (hev_dom.mono fun b hb ↦ ?_)
  dsimp only [F]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_right hb.1.2.le)]

private lemma dtMrl_eq_dtMrl_of_survivalFun_eq_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {b τ₂ : ℝ} (hb : b ≤ τ₂) (hSb : survivalFun ν b = 0) {x : ℝ} (hx : x ≤ b)
    (hdom : (x, τ₂) ∈ intervalDomain ν) :
    (x, b) ∈ intervalDomain ν ∧ dtMrl ν x τ₂ = dtMrl ν x b := by
  have hSτ₂ : survivalFun ν τ₂ = 0 :=
    le_antisymm (hSb ▸ antitone_survivalFun ν hb) (survivalFun_nonneg ν τ₂)
  have hSx : 0 < survivalFun ν x := by
    have := survivalFun_lt_of_mem_intervalDomain hdom; linarith
  have hxb : (x, b) ∈ intervalDomain ν := mem_intervalDomain_iff.mpr (by
    simp only [survivalFun_def] at hSx hSb; linarith)
  refine ⟨hxb, ?_⟩
  have hz : ∫ y in Ioc b τ₂, (survivalFun ν y - survivalFun ν τ₂) /
      (survivalFun ν x - survivalFun ν τ₂) = 0 := setIntegral_eq_zero_of_forall_eq_zero
    fun y hy ↦ by
      rw [le_antisymm (hSb ▸ antitone_survivalFun ν hy.1.le) (survivalFun_nonneg ν y), hSτ₂,
        sub_self, zero_div]
  rw [dtMrl_eq_integral_ratio hdom, dtMrl_eq_integral_ratio hxb, ← Ioc_union_Ioc_eq_Ioc hx hb,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((integrableOn_ratio_Ioc ν x τ₂).mono_set (Ioc_subset_Ioc_right hb))
      ((integrableOn_ratio_Ioc ν x τ₂).mono_set (Ioc_subset_Ioc_left hx)), hz, add_zero]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [hSτ₂, hSb]

/-- Theorem 10 (`ArXiv.tex` L1279–1312, repaired to concave): if `X ≥ 0` a.s., `X` is `IsDCRIE`,
and `φ` is continuous, strictly increasing, differentiable with positive derivative on `(0, ∞)`, and
concave on `[0, ∞)`, then `φ(X)` is `IsDCRIE`. -/
theorem isDCRIE_map_of_concave {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : μ (Iio 0) = 0) {f φ φ' : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0))
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_meas : Measurable φ)
    (hφ_deriv : ∀ x > 0, HasDerivAt φ (φ' x) x) (hφ'_pos : ∀ x > 0, 0 < φ' x)
    (hconc : ConcaveOn ℝ (Ici 0) φ)
    (hderiv : ∀ t > 0, (∃ τ₂, (t, τ₂) ∈ intervalDomain μ) → HasDerivAt (cdf μ) (f t) t ∧ 0 < f t)
    (hdcrie : IsDCRIE μ) : IsDCRIE (μ.map φ) := by
  have _ := probMap μ hφ_meas
  have _ := nullSingletonClass_map_strictMonoOn_Ici h0 hφ hφ_meas
  have hIio0 : (μ.map φ) (Iio (φ 0)) = 0 := by
    rw [Measure.map_apply hφ_meas measurableSet_Iio]
    refine measure_mono_null (fun x hx ↦ ?_) h0
    by_contra hx0
    rw [mem_Iio, not_lt] at hx0
    rcases hx0.eq_or_lt with rfl | hx_pos
    · exact lt_irrefl _ hx
    · exact hx.not_ge (hφ le_rfl hx_pos.le hx_pos).le
  let φ_inv := Function.invFunOn φ (Ici 0)
  have hbase_le : ∀ {τ₁ τ₂ : ℝ}, φ 0 < τ₁ → (τ₁, τ₂) ∈ intervalDomain (μ.map φ) →
      (∃ c > 0, τ₂ < φ c) → crie (μ.map φ) τ₁ τ₂ ≤ dtMrl (μ.map φ) τ₁ τ₂ := by
    intro τ₁ τ₂ hτ₁ hdom ⟨c, hc, hτ₂c⟩
    have hlt := lt_of_mem_intervalDomain hdom
    set a := φ_inv τ₁
    set b := φ_inv τ₂
    obtain ⟨ha_pos, _, ha_eq⟩ := mem_map_Ioi_of_lt hφ hφ_cont hτ₁ hc (hlt.trans hτ₂c)
    obtain ⟨hb_pos, _, hb_eq⟩ := mem_map_Ioi_of_lt hφ hφ_cont (hτ₁.trans hlt) hc hτ₂c
    have ha0 : 0 < a := ha_pos
    have hb0 : 0 < b := hb_pos
    have hsub : Icc a b ⊆ Ici 0 := fun _ hx ↦ le_trans (le_of_lt ha0) hx.1
    have hdom_μ : (a, b) ∈ intervalDomain μ :=
      mem_intervalDomain_map_Ici h0 hφ hφ_meas (le_of_lt ha0) ha_eq (le_of_lt hb0) hb_eq hdom
    have hderiv_oc : ∀ x ∈ Ioc a b, HasDerivWithinAt φ (φ' x) (Ioc a b) x := fun x hx ↦
      (hφ_deriv x (lt_trans ha0 hx.1)).hasDerivWithinAt
    exact crie_map_le_dtMrl_of_concave h0 hφ hφ_cont hφ_meas (le_of_lt ha0) ha_eq (le_of_lt hb0)
      hb_eq hderiv_oc (hconc.subset hsub (convex_Icc a b)) hdom
      ((isDCRIE_iff_crie_le_dtMrl h0 hderiv).mp hdcrie a b hdom_μ)
  refine isDCRIE_of_Iio_cutoff_and_crie_le hIio0
    (g := fun y ↦ f (φ_inv y) * (φ' (φ_inv y))⁻¹) (fun t ht ht_dom ↦
      hasDerivAt_cdf_map_Ici h0 hφ hφ_cont hφ_meas hφ_deriv hφ'_pos (fun z hz h ↦ (hderiv z hz h).1)
        ht ht_dom) fun τ₁ τ₂ hτ₁ hdom ↦ ?_
  by_cases hupper : ∃ c > 0, τ₂ < φ c
  · exact hbase_le hτ₁ hdom hupper
  · push Not at hupper
    have hbdd : BddAbove (φ '' Ici 0) := ⟨τ₂, by
      rintro y ⟨x, hx, rfl⟩
      rcases hx.eq_or_lt with rfl | hx_pos
      · exact (hτ₁.trans (lt_of_mem_intervalDomain hdom)).le
      · exact hupper x hx_pos⟩
    set L := sSup (φ '' Ici 0)
    have hL_le : L ≤ τ₂ := csSup_le ⟨φ 0, 0, le_rfl, rfl⟩ (by
      rintro y ⟨x, hx, rfl⟩
      rcases hx.eq_or_lt with rfl | hx_pos
      · exact (hτ₁.trans (lt_of_mem_intervalDomain hdom)).le
      · exact hupper x hx_pos)
    have hlt_L : ∀ x : ℝ, 0 ≤ x → φ x < L := fun x hx ↦
      (hφ hx (add_nonneg hx zero_le_one) (lt_add_one x)).trans_le
        (le_csSup hbdd ⟨x + 1, add_nonneg hx zero_le_one, rfl⟩)
    have hSL : survivalFun (μ.map φ) L = 0 := by
      rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
        Measure.map_apply hφ_meas measurableSet_Ioi]
      have hnull : μ (φ ⁻¹' Ioi L) = 0 := measure_mono_null (fun x hx ↦ by
        by_contra hx0
        rw [mem_Iio, not_lt] at hx0
        exact (mem_Ioi.mp hx).not_ge (hlt_L x hx0).le) h0
      rw [hnull, ENNReal.toReal_zero]
    have hτ₁_lt_L : τ₁ < L := by
      by_contra hLτ₁
      rw [not_lt] at hLτ₁
      have hSτ₁ : survivalFun (μ.map φ) τ₁ = 0 :=
        le_antisymm (hSL ▸ antitone_survivalFun _ hLτ₁) (survivalFun_nonneg _ _)
      rw [mem_intervalDomain_iff] at hdom
      rw [survivalFun_def] at hSτ₁
      linarith [cdf_le_one (μ.map φ) τ₂]
    obtain ⟨hL_dom, hdt_eq⟩ := dtMrl_eq_dtMrl_of_survivalFun_eq_zero hL_le hSL hτ₁_lt_L.le hdom
    have hcrie_eq : crie (μ.map φ) τ₁ τ₂ = crie (μ.map φ) τ₁ L :=
      crie_eq_crie_of_survivalFun_eq_zero hL_le hSL hτ₁_lt_L.le
    rw [hcrie_eq, hdt_eq]
    have hS_cont := continuous_survivalFun_of_noAtoms (μ.map φ)
    have hev : ∀ᶠ b in 𝓝[<] L,
        crie (μ.map φ) τ₁ b ≤ dtMrl (μ.map φ) τ₁ b := by
      have hev_dom : ∀ᶠ b in 𝓝[<] L, b ∈ Ioo τ₁ L ∧ (τ₁, b) ∈ intervalDomain (μ.map φ) := by
        refine Filter.Eventually.and (Ioo_mem_nhdsLT hτ₁_lt_L) ?_
        have hlt : ∀ᶠ b in 𝓝[<] L, survivalFun (μ.map φ) b < survivalFun (μ.map φ) τ₁ :=
          (hS_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio L))).eventually
            (Iio_mem_nhds (survivalFun_lt_of_mem_intervalDomain hL_dom))
        exact hlt.mono fun b hb ↦ mem_intervalDomain_iff.mpr (by
          rw [survivalFun_def, survivalFun_def] at hb; linarith)
      refine hev_dom.mono fun b hb ↦ hbase_le hτ₁ hb.2 ?_
      obtain ⟨_, ⟨c, hc, rfl⟩, hbz⟩ := (lt_csSup_iff hbdd ⟨φ 0, 0, le_rfl, rfl⟩).mp hb.1.2
      rcases hc.eq_or_lt with rfl | hc_pos
      · exact ⟨1, zero_lt_one, hbz.trans (hφ le_rfl zero_le_one zero_lt_one)⟩
      · exact ⟨c, hc_pos, hbz⟩
    have h_crie : Tendsto (fun b ↦ crie (μ.map φ) τ₁ b) (𝓝[<] L)
        (𝓝 (crie (μ.map φ) τ₁ L)) := by
      simpa only [crie_def] using
        tendsto_trunc_ratio_of_tendsto_left hL_dom Real.continuous_negMulLog Real.negMulLog_zero
    have h_dtMrl : Tendsto (fun b ↦ dtMrl (μ.map φ) τ₁ b) (𝓝[<] L)
        (𝓝 (dtMrl (μ.map φ) τ₁ L)) := by
      have hev_eq : (fun b ↦ ∫ y in Ioc τ₁ b,
            id ((survivalFun (μ.map φ) y - survivalFun (μ.map φ) b) /
              (survivalFun (μ.map φ) τ₁ - survivalFun (μ.map φ) b))) =ᶠ[𝓝[<] L]
          fun b ↦ dtMrl (μ.map φ) τ₁ b := by
        have hlt : ∀ᶠ b in 𝓝[<] L, survivalFun (μ.map φ) b < survivalFun (μ.map φ) τ₁ :=
          (hS_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio L))).eventually
            (Iio_mem_nhds (survivalFun_lt_of_mem_intervalDomain hL_dom))
        exact hlt.mono fun b hb ↦ by
          simp only [id_eq]
          exact (dtMrl_eq_integral_ratio (mem_intervalDomain_iff.mpr (by
            rw [survivalFun_def, survivalFun_def] at hb; linarith))).symm
      rw [dtMrl_eq_integral_ratio hL_dom]
      simpa only [id_eq] using
        (tendsto_trunc_ratio_of_tendsto_left hL_dom continuous_id rfl).congr' hev_eq
    exact le_of_tendsto_of_tendsto h_crie h_dtMrl hev

end Theorem10ConcaveMaps

end Papers.arxiv_2603_16037
