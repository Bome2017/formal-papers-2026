module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.TransformDuality

import Mathlib.Analysis.RCLike.Basic

/-!
# Bochner Formal Duality and Null-Set Transfer for `R_α` and `R_α^*`

This module derives the null-set transfer principles and the scalar/Bochner formal duality identity
for `weightedKPlaneTransform` and `dualWeightedKPlaneTransform` from Proposition 3.7
(`\label{FormalDualProposition}`, Eq. `(3.5)`) of Datta, Deshmukh, and Kumar
(`arXiv:2610.39502v1`), in Lean with standard axioms:

* Null-set transfer from `riemannianVolume (𝓡 (m + 1)) (HypSpace m)` to `xiKSubmanifoldMeasure`
  (`ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume`) and from `xiKMeasure` to
  `xiKThroughMeasure` (`ae_xiKThroughMeasure_of_ae_xiKMeasure`).
* `AEMeasurable` and `AEStronglyMeasurable` invariance under `eWeightedKPlaneTransform`,
  `weightedKPlaneTransform`, `eDualWeightedKPlaneTransform`, and `dualWeightedKPlaneTransform`.
* Almost-everywhere `xiKSubmanifoldMeasure` integrability of `R_α f` and almost-everywhere
  `xiKThroughMeasure` integrability of `R_α^* φ` whenever `∫⁻ x, ‖f x‖ₑ * R_α^* Φ(x) dx < ∞`
  or `∫⁻ ξ, R_α F(ξ) * ‖φ ξ‖ₑ dξ < ∞`.
* Formal duality (`integral_weightedKPlaneTransform_mul_eq`): for `RCLike 𝕂` (`ℝ` or `ℂ`)
  functions `f : HypSpace m → 𝕂` and `φ : XiK m k → 𝕂` with `∫⁻ x, ‖f x‖ₑ * R_α^*(‖φ ·‖ₑ)(x) < ⊤`
  (or equivalently `∫⁻ ξ, R_α(‖f ·‖ₑ)(ξ) * ‖φ ξ‖ₑ < ⊤`),
  `∫ ξ, R_α f(ξ) * φ ξ ∂xiKMeasure m k hk = ∫ x, f x * R_α^* φ(x) dx`.

## Main declarations

* `Papers.arxiv_2610_39502.ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume`,
  `Papers.arxiv_2610_39502.ae_xiKThroughMeasure_of_ae_xiKMeasure`.
* `Papers.arxiv_2610_39502.aemeasurable_eWeightedKPlaneTransform`,
  `Papers.arxiv_2610_39502.aestronglyMeasurable_weightedKPlaneTransform`,
  `Papers.arxiv_2610_39502.aemeasurable_eDualWeightedKPlaneTransform`,
  `Papers.arxiv_2610_39502.aestronglyMeasurable_dualWeightedKPlaneTransform`.
* `Papers.arxiv_2610_39502.ae_isWeightedKPlaneIntegrableAt_of_eDual_lintegral_lt_top`,
  `Papers.arxiv_2610_39502.ae_integrable_dualWeightedKPlaneTransform_of_eWeighted`.
* `Papers.arxiv_2610_39502.integral_weightedKPlaneTransform_mul_eq_of_eWeighted_lintegral_lt_top`,
  `Papers.arxiv_2610_39502.integral_weightedKPlaneTransform_mul_eq`.

## Source correspondence

* Section 3 (`\label{TransfosmPreliminariesSection}`, lines 268–303):
  * Proposition 3.7 (`\label{FormalDualProposition}`, Eq. `(3.5)` `\label{DualityEquation}`):
    `integral_weightedKPlaneTransform_mul_eq`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Null-Set Transfer Principles via `R_α` and `R_α^*` -/

/-- Null-set transfer from ambient `HypSpace m` Riemannian volume to `k`-plane submanifold
measures: if `P` holds `a.e.` wrt `riemannianVolume`, then for `a.e.` `ξ` wrt `xiKMeasure m k hk`,
`P` holds `a.e.` wrt `xiKSubmanifoldMeasure hk1 ξ`. -/
theorem ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {P : HypSpace m → Prop}
    (hP : ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m), P x) :
    ∀ᵐ ξ ∂xiKMeasure m k hk, ∀ᵐ x ∂xiKSubmanifoldMeasure hk1 ξ, P x := by
  obtain ⟨N', hNN', hN'm, hN'vol⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let indN' : HypSpace m → ℝ≥0∞ := N'.indicator fun _ ↦ 1
  have hindN' : Measurable indN' := measurable_const.indicator hN'm
  have h0 := lintegral_eWeightedKPlaneTransform_mul_eq hk1 hk (k : ℝ) hindN'
    (measurable_const (a := (1 : ℝ≥0∞)))
  have hrhs0 :
      ∫⁻ x, indN' x * eDualWeightedKPlaneTransform hk (k : ℝ) (fun _ ↦ 1) x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) = 0 := by
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · exact (hindN'.mul
        (measurable_eDualWeightedKPlaneTransform hk (k : ℝ) measurable_const)).aemeasurable
    · filter_upwards [compl_mem_ae_iff.mpr hN'vol] with x hx
      simp only [indN', indicator_of_notMem (show x ∉ N' from hx), zero_mul]
      rfl
  have hlhs0 :
      ∫⁻ ξ, eWeightedKPlaneTransform hk1 (k : ℝ) indN' ξ ∂xiKMeasure m k hk = 0 := by
    simpa only [mul_one, hrhs0] using h0
  rw [lintegral_eq_zero_iff (measurable_eWeightedKPlaneTransform hk1 (k : ℝ) hindN')] at hlhs0
  filter_upwards [hlhs0] with ξ (hξ : eWeightedKPlaneTransform hk1 (k : ℝ) indN' ξ = 0)
  rw [eWeightedKPlaneTransform_natCast_self] at hξ
  have hsub_ae := (lintegral_eq_zero_iff hindN').mp hξ
  filter_upwards [hsub_ae] with x hx
  by_contra hnPx
  have hxN' : x ∈ N' := hNN' hnPx
  have hx0 : indN' x = 0 := hx
  simp [indN', hxN'] at hx0

/-- Null-set transfer from `XiK m k` to through-point fiber measures: if `Q` holds `a.e.` wrt
`xiKMeasure m k hk`, then for `a.e.` `x` wrt `riemannianVolume`, `Q` holds `a.e.` wrt
`xiKThroughMeasure m k hk x`. -/
theorem ae_xiKThroughMeasure_of_ae_xiKMeasure {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {Q : XiK m k → Prop}
    (hQ : ∀ᵐ ξ ∂xiKMeasure m k hk, Q ξ) :
    ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m),
      ∀ᵐ ξ ∂xiKThroughMeasure m k hk x, Q ξ := by
  obtain ⟨M', hMM', hM'm, hM'vol⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ)
  let indM' : XiK m k → ℝ≥0∞ := M'.indicator fun _ ↦ 1
  have hindM' : Measurable indM' := measurable_const.indicator hM'm
  have h0 := lintegral_eWeightedKPlaneTransform_mul_eq hk1 hk (k : ℝ)
    (measurable_const (a := (1 : ℝ≥0∞))) hindM'
  have hlhs0 :
      ∫⁻ ξ, eWeightedKPlaneTransform hk1 (k : ℝ) (fun _ ↦ 1) ξ * indM' ξ
        ∂xiKMeasure m k hk = 0 := by
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · exact ((measurable_eWeightedKPlaneTransform hk1 (k : ℝ) measurable_const).mul
        hindM').aemeasurable
    · filter_upwards [compl_mem_ae_iff.mpr hM'vol] with ξ hξ
      simp only [indM', indicator_of_notMem (show ξ ∉ M' from hξ), mul_zero]
      rfl
  have hrhs0 :
      ∫⁻ x, eDualWeightedKPlaneTransform hk (k : ℝ) indM' x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) = 0 := by
    simpa only [one_mul, hlhs0] using h0.symm
  rw [lintegral_eq_zero_iff (measurable_eDualWeightedKPlaneTransform hk (k : ℝ) hindM')]
    at hrhs0
  filter_upwards [hrhs0] with x (hx : eDualWeightedKPlaneTransform hk (k : ℝ) indM' x = 0)
  rw [eDualWeightedKPlaneTransform_def] at hx
  have heq_sub :
      (fun ξ : XiK m k ↦
        indM' ξ * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ ((k : ℝ) - (k : ℝ)))) =
      indM' := by
    ext ξ; simp [sub_self]
  rw [heq_sub] at hx
  have hsub_ae := (lintegral_eq_zero_iff hindM').mp hx
  filter_upwards [hsub_ae] with ξ hξ
  by_contra hnQξ
  have hξM' : ξ ∈ M' := hMM' hnQξ
  have hξ0 : indM' ξ = 0 := hξ
  simp [indM', hξM'] at hξ0

/-! ### 2. Almost-Everywhere Measurability and Congruence of `R_α` and `R_α^*` -/

theorem aemeasurable_eWeightedKPlaneTransform {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ)
    {F : HypSpace m → ℝ≥0∞}
    (hF : AEMeasurable F (riemannianVolume (𝓡 (m + 1)) (HypSpace m))) :
    AEMeasurable (eWeightedKPlaneTransform hk1 α F) (xiKMeasure m k hk) := by
  have hm : Measurable (eWeightedKPlaneTransform hk1 α (hF.mk F)) :=
    measurable_eWeightedKPlaneTransform hk1 α hF.measurable_mk
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk hF.ae_eq_mk.symm] with ξ hξ
  simp only [eWeightedKPlaneTransform_def]
  exact lintegral_congr_ae (hξ.mono fun x hx ↦ congrArg (· * _) hx)

theorem aestronglyMeasurable_weightedKPlaneTransform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ) {f : HypSpace m → E}
    (hf : AEStronglyMeasurable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m))) :
    AEStronglyMeasurable (weightedKPlaneTransform hk1 α f) (xiKMeasure m k hk) := by
  have hsm : StronglyMeasurable (weightedKPlaneTransform hk1 α (hf.mk f)) :=
    StronglyMeasurable.weightedKPlaneTransform hk1 α hf.stronglyMeasurable_mk
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk hf.ae_eq_mk.symm] with ξ hξ
  simp only [weightedKPlaneTransform_def]
  exact integral_congr_ae (hξ.mono fun x hx ↦ congrArg (_ • ·) hx)

theorem aemeasurable_eDualWeightedKPlaneTransform {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ)
    {Φ : XiK m k → ℝ≥0∞} (hΦ : AEMeasurable Φ (xiKMeasure m k hk)) :
    AEMeasurable (eDualWeightedKPlaneTransform hk α Φ)
      (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) := by
  have hm : Measurable (eDualWeightedKPlaneTransform hk α (hΦ.mk Φ)) :=
    measurable_eDualWeightedKPlaneTransform hk α hΦ.measurable_mk
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_xiKThroughMeasure_of_ae_xiKMeasure hk1 hk hΦ.ae_eq_mk.symm] with x hx
  simp only [eDualWeightedKPlaneTransform_def]
  exact lintegral_congr_ae (hx.mono fun ξ hξ ↦ congrArg (· * _) hξ)

theorem aestronglyMeasurable_dualWeightedKPlaneTransform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ) {φ : XiK m k → E}
    (hφ : AEStronglyMeasurable φ (xiKMeasure m k hk)) :
    AEStronglyMeasurable (dualWeightedKPlaneTransform hk α φ)
      (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) := by
  have hsm : StronglyMeasurable (dualWeightedKPlaneTransform hk α (hφ.mk φ)) :=
    StronglyMeasurable.dualWeightedKPlaneTransform hk α hφ.stronglyMeasurable_mk
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_xiKThroughMeasure_of_ae_xiKMeasure hk1 hk hφ.ae_eq_mk.symm] with x hx
  simp only [dualWeightedKPlaneTransform_def]
  exact integral_congr_ae (hx.mono fun ξ hξ ↦ congrArg (_ • ·) hξ)

/-! ### 3. Almost-Everywhere Integrability of `R_α f` and `R_α^* φ` -/

/-- If `∫⁻ x, ‖f x‖ₑ * eDualWeightedKPlaneTransform hk α Φ x dx < ⊤` where `0 < Φ ξ` `a.e.`,
then `IsWeightedKPlaneIntegrableAt hk1 α f ξ` holds for `a.e.` `ξ ∂xiKMeasure m k hk`. -/
theorem ae_isWeightedKPlaneIntegrableAt_of_eDual_lintegral_lt_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ)
    {f : HypSpace m → E}
    (hf : AEStronglyMeasurable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m)))
    {Φ : XiK m k → ℝ≥0∞} (hΦ : AEMeasurable Φ (xiKMeasure m k hk))
    (hΦ_pos : ∀ᵐ ξ ∂xiKMeasure m k hk, 0 < Φ ξ)
    (hlt : ∫⁻ x, ‖f x‖ₑ * eDualWeightedKPlaneTransform hk α Φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) < ⊤) :
    ∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ := by
  have hdu := lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable hk1 hk α hf.eNorm hΦ
  have hlhs_lt :
      ∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ * Φ ξ ∂xiKMeasure m k hk ≠ ⊤ :=
    (hdu ▸ hlt).ne
  have hm_prod :
      AEMeasurable (fun ξ ↦ eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ * Φ ξ)
        (xiKMeasure m k hk) :=
    (aemeasurable_eWeightedKPlaneTransform hk1 hk α hf.eNorm).mul hΦ
  have hae_lt := ae_lt_top' hm_prod hlhs_lt
  have hsub_ae := ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk hf.ae_eq_mk.symm
  filter_upwards [hae_lt, hΦ_pos, hsub_ae] with ξ hξ_top hξ_pos hξ_f
  have hξ_e : eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤ := by
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.top_mul hξ_pos.ne'] at hξ_top
    exact lt_irrefl ⊤ hξ_top
  have hf_sub : AEStronglyMeasurable f (xiKSubmanifoldMeasure hk1 ξ) :=
    hf.stronglyMeasurable_mk.aestronglyMeasurable.congr hξ_f
  exact (isWeightedKPlaneIntegrableAt_iff_eWeightedKPlaneTransform_lt_top hk1 α hf_sub).mpr hξ_e

/-- If `∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ * ‖φ ξ‖ₑ dξ < ⊤` where `0 < F x` `a.e.`,
then `ξ ↦ sinh^{α - k} d(x, u_ξ) • φ ξ` is `xiKThroughMeasure`-integrable for `a.e.` `x`. -/
theorem ae_integrable_dualWeightedKPlaneTransform_of_eWeighted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ)
    {φ : XiK m k → E}
    (hφ : AEStronglyMeasurable φ (xiKMeasure m k hk))
    {F : HypSpace m → ℝ≥0∞}
    (hF : AEMeasurable F (riemannianVolume (𝓡 (m + 1)) (HypSpace m)))
    (hF_pos : ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m), 0 < F x)
    (hlt : ∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ * ‖φ ξ‖ₑ ∂xiKMeasure m k hk < ⊤) :
    ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m),
      Integrable (fun ξ ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φ ξ)
        (xiKThroughMeasure m k hk x) := by
  have hdu := lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable hk1 hk α hF hφ.eNorm
  have hrhs_lt :
      ∫⁻ x, F x * eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) ≠ ⊤ :=
    (hdu ▸ hlt).ne
  have hm_prod :
      AEMeasurable (fun x ↦ F x * eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x)
        (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
    hF.mul (aemeasurable_eDualWeightedKPlaneTransform hk1 hk α hφ.eNorm)
  have hae_lt := ae_lt_top' hm_prod hrhs_lt
  have hthr_ae := ae_xiKThroughMeasure_of_ae_xiKMeasure hk1 hk hφ.ae_eq_mk.symm
  filter_upwards [hae_lt, hF_pos, hthr_ae] with x hx_top hx_pos hx_φ
  have hx_e : eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x < ⊤ := by
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.mul_top hx_pos.ne'] at hx_top
    exact lt_irrefl ⊤ hx_top
  have hφ_thr : AEStronglyMeasurable φ (xiKThroughMeasure m k hk x) :=
    hφ.stronglyMeasurable_mk.aestronglyMeasurable.congr hx_φ
  have hw_meas : Measurable (fun ξ : XiK m k ↦
      Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) :=
    ((Real.continuous_sinh.comp ((continuous_hypDist_right x).comp
      (continuous_originFoot m k))).measurable).pow_const _
  have hsm : AEStronglyMeasurable
      (fun ξ ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φ ξ)
      (xiKThroughMeasure m k hk x) :=
    hw_meas.aestronglyMeasurable.smul hφ_thr
  rw [Integrable, and_iff_right hsm, HasFiniteIntegral]
  have hcongr : ∀ ξ : XiK m k,
      ‖Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φ ξ‖ₑ =
        ‖φ ξ‖ₑ * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) :=
    fun ξ ↦ by
      have hnn : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
        Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
      rw [eNorm_smul, Real.eNorm_of_nonneg hnn, mul_comm]
  simp_rw [hcongr]
  simpa only [eDualWeightedKPlaneTransform_def] using hx_e

/-! ### 4. Bochner Formal Duality (`RCLike 𝕂`) -/

private lemma integral_weightedKPlaneTransform_mul_eq_nonneg {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {f : HypSpace m → ℝ} {φ : XiK m k → ℝ}
    (hf : AEMeasurable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m)))
    (hφ : AEMeasurable φ (xiKMeasure m k hk))
    (hf_nn : ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m), 0 ≤ f x)
    (hφ_nn : ∀ᵐ ξ ∂xiKMeasure m k hk, 0 ≤ φ ξ)
    (hfin : ∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ENNReal.ofReal (f x)) ξ *
        ENNReal.ofReal (φ ξ) ∂xiKMeasure m k hk < ⊤) :
    ∫ ξ, weightedKPlaneTransform hk1 α f ξ * φ ξ ∂xiKMeasure m k hk =
      ∫ x, f x * dualWeightedKPlaneTransform hk α φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) := by
  let F : HypSpace m → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  let Φ : XiK m k → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (φ ξ)
  have hF : AEMeasurable F (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) := hf.ennreal_ofReal
  have hΦ : AEMeasurable Φ (xiKMeasure m k hk) := hφ.ennreal_ofReal
  have hdu := lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable hk1 hk α hF hΦ
  have hrhs_fin : ∫⁻ x, F x * eDualWeightedKPlaneTransform hk α Φ x
      ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) < ⊤ := hdu ▸ hfin
  have hlhs_ae_top :=
    ae_lt_top' ((aemeasurable_eWeightedKPlaneTransform hk1 hk α hF).mul hΦ) hfin.ne
  have hrhs_ae_top :=
    ae_lt_top' (hF.mul (aemeasurable_eDualWeightedKPlaneTransform hk1 hk α hΦ)) hrhs_fin.ne
  have hf_sub_nn := ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk hf_nn
  have hφ_thr_nn := ae_xiKThroughMeasure_of_ae_xiKMeasure hk1 hk hφ_nn
  have hf_sub_ae := ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk hf.ae_eq_mk
  have hφ_thr_ae := ae_xiKThroughMeasure_of_ae_xiKMeasure hk1 hk hφ.ae_eq_mk
  have hlhs_int :
      Integrable (fun ξ ↦ weightedKPlaneTransform hk1 α f ξ * φ ξ) (xiKMeasure m k hk) := by
    have hsm : AEStronglyMeasurable (fun ξ ↦ weightedKPlaneTransform hk1 α f ξ * φ ξ)
        (xiKMeasure m k hk) :=
      (aestronglyMeasurable_weightedKPlaneTransform hk1 hk α
        hf.aestronglyMeasurable).mul hφ.aestronglyMeasurable
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [hφ_nn, hf_sub_nn] with ξ hξ_nn hx_nn
    rw [eNorm_mul, Real.eNorm_of_nonneg hξ_nn]
    refine mul_le_mul' ?_ le_rfl
    refine (enorm_weightedKPlaneTransform_le_eWeightedKPlaneTransform hk1 α f ξ).trans_eq ?_
    rw [eWeightedKPlaneTransform_def, eWeightedKPlaneTransform_def]
    exact lintegral_congr_ae (hx_nn.mono fun x hx ↦ by
      dsimp only
      rw [Real.eNorm_of_nonneg hx])
  have hrhs_int :
      Integrable (fun x ↦ f x * dualWeightedKPlaneTransform hk α φ x)
        (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) := by
    have hsm : AEStronglyMeasurable (fun x ↦ f x * dualWeightedKPlaneTransform hk α φ x)
        (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
      hf.aestronglyMeasurable.mul
        (aestronglyMeasurable_dualWeightedKPlaneTransform hk1 hk α hφ.aestronglyMeasurable)
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hrhs_fin
    filter_upwards [hf_nn, hφ_thr_nn] with x hx_nn hξ_nn
    rw [eNorm_mul, Real.eNorm_of_nonneg hx_nn]
    refine mul_le_mul' le_rfl ?_
    refine (enorm_dualWeightedKPlaneTransform_le_eDualWeightedKPlaneTransform hk α φ x).trans_eq ?_
    rw [eDualWeightedKPlaneTransform_def, eDualWeightedKPlaneTransform_def]
    exact lintegral_congr_ae (hξ_nn.mono fun ξ hξ ↦ by
      dsimp only
      rw [Real.eNorm_of_nonneg hξ])
  have hlhs_nn_eq :
      ENNReal.ofReal (∫ ξ, weightedKPlaneTransform hk1 α f ξ * φ ξ ∂xiKMeasure m k hk) =
        ∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ * Φ ξ ∂xiKMeasure m k hk := by
    have hae_nn : ∀ᵐ ξ ∂xiKMeasure m k hk,
        0 ≤ weightedKPlaneTransform hk1 α f ξ * φ ξ := by
      filter_upwards [hφ_nn, hf_sub_nn] with ξ hξ_nn hx_nn
      refine mul_nonneg ?_ hξ_nn
      rw [weightedKPlaneTransform_def]
      exact integral_nonneg_of_ae (hx_nn.mono fun x hx ↦
        smul_nonneg (Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _) hx)
    rw [ofReal_integral_eq_lintegral_ofReal hlhs_int hae_nn]
    refine lintegral_congr_ae ?_
    filter_upwards [hφ_nn, hf_sub_nn, hf_sub_ae, hlhs_ae_top] with ξ hξ_nn hx_nn hx_f htop
    have hsub_nn : ∀ᵐ x ∂xiKSubmanifoldMeasure hk1 ξ,
        0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) * f x :=
      hx_nn.mono fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _) hx
    have hw_meas : Measurable (fun x : HypSpace m ↦
        Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) :=
      ((Real.continuous_sinh.comp ((continuous_hypDist_right (originFoot ξ)).congr fun x ↦
        hypDist_comm _ x)).measurable).pow_const _
    have hsm_sub : AEStronglyMeasurable
        (fun x ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) * f x)
        (xiKSubmanifoldMeasure hk1 ξ) :=
      hw_meas.aestronglyMeasurable.mul
        (hf.measurable_mk.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hx_f))
    rcases le_or_gt (φ ξ) 0 with hle | hpos
    · have h0 : φ ξ = 0 := le_antisymm hle hξ_nn
      simp [Φ, h0]
    · have hΦpos : 0 < Φ ξ := ENNReal.ofReal_pos.mpr hpos
      have htop' : eWeightedKPlaneTransform hk1 α F ξ * Φ ξ < ⊤ := htop
      have hsub_lt : eWeightedKPlaneTransform hk1 α F ξ < ⊤ := by
        by_contra hnot
        rw [not_lt, top_le_iff] at hnot
        rw [hnot, ENNReal.top_mul hΦpos.ne'] at htop'
        exact lt_irrefl ⊤ htop'
      have hsub_lt' := hsub_lt
      rw [eWeightedKPlaneTransform_def] at hsub_lt'
      have hsub_int :
          Integrable (fun x ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • f x)
            (xiKSubmanifoldMeasure hk1 ξ) := by
        refine ⟨hsm_sub, ?_⟩
        rw [HasFiniteIntegral]
        refine lt_of_le_of_lt (lintegral_mono_ae ?_) hsub_lt'
        exact hx_nn.mono fun x hx ↦ by
          have hw : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
            Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
          change ‖Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) * f x‖ₑ ≤
            F x * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
          rw [Real.eNorm_of_nonneg (mul_nonneg hw hx), mul_comm, ENNReal.ofReal_mul hx]
      have hR_nn : 0 ≤ weightedKPlaneTransform hk1 α f ξ := by
        rw [weightedKPlaneTransform_def]
        exact integral_nonneg_of_ae hsub_nn
      rw [ENNReal.ofReal_mul hR_nn, weightedKPlaneTransform_def,
        show (fun x ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • f x) =
          (fun x ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) * f x) from rfl,
        ofReal_integral_eq_lintegral_ofReal
          (by simpa only [smul_eq_mul] using hsub_int) hsub_nn]
      congr 1
      rw [eWeightedKPlaneTransform_def]
      refine lintegral_congr_ae (hx_nn.mono fun x hx ↦ ?_)
      have hw : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
        Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
      change ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) * f x) =
        F x * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
      rw [mul_comm, ENNReal.ofReal_mul hx]
  have hrhs_nn_eq :
      ENNReal.ofReal (∫ x, f x * dualWeightedKPlaneTransform hk α φ x
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) =
        ∫⁻ x, F x * eDualWeightedKPlaneTransform hk α Φ x
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) := by
    have hae_nn : ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m),
        0 ≤ f x * dualWeightedKPlaneTransform hk α φ x := by
      filter_upwards [hf_nn, hφ_thr_nn] with x hx_nn hξ_nn
      refine mul_nonneg hx_nn ?_
      rw [dualWeightedKPlaneTransform_def]
      exact integral_nonneg_of_ae (hξ_nn.mono fun ξ hξ ↦
        smul_nonneg (Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _) hξ)
    rw [ofReal_integral_eq_lintegral_ofReal hrhs_int hae_nn]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_nn, hφ_thr_nn, hφ_thr_ae, hrhs_ae_top] with x hx_nn hξ_nn hξ_φ htop
    have hthr_nn : ∀ᵐ ξ ∂xiKThroughMeasure m k hk x,
        0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) * φ ξ :=
      hξ_nn.mono fun ξ hξ ↦
        mul_nonneg (Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _) hξ
    have hw_meas : Measurable (fun ξ : XiK m k ↦
        Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) :=
      ((Real.continuous_sinh.comp ((continuous_hypDist_right x).comp
        (continuous_originFoot m k))).measurable).pow_const _
    have hsm_thr : AEStronglyMeasurable
        (fun ξ ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) * φ ξ)
        (xiKThroughMeasure m k hk x) :=
      hw_meas.aestronglyMeasurable.smul
        (hφ.measurable_mk.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hξ_φ))
    rcases le_or_gt (f x) 0 with hle | hpos
    · have h0 : f x = 0 := le_antisymm hle hx_nn
      simp [F, h0]
    · have hFpos : 0 < F x := ENNReal.ofReal_pos.mpr hpos
      have htop' : F x * eDualWeightedKPlaneTransform hk α Φ x < ⊤ := htop
      have hthr_lt : eDualWeightedKPlaneTransform hk α Φ x < ⊤ := by
        by_contra hnot
        rw [not_lt, top_le_iff] at hnot
        rw [hnot, ENNReal.mul_top hFpos.ne'] at htop'
        exact lt_irrefl ⊤ htop'
      have hthr_lt' := hthr_lt
      rw [eDualWeightedKPlaneTransform_def] at hthr_lt'
      have hthr_int :
          Integrable (fun ξ ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φ ξ)
            (xiKThroughMeasure m k hk x) := by
        refine ⟨hsm_thr, ?_⟩
        rw [HasFiniteIntegral]
        refine lt_of_le_of_lt (lintegral_mono_ae ?_) hthr_lt'
        exact hξ_nn.mono fun ξ hξ ↦ by
          have hw : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
            Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
          change ‖Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) * φ ξ‖ₑ ≤
            Φ ξ * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
          rw [Real.eNorm_of_nonneg (mul_nonneg hw hξ), mul_comm, ENNReal.ofReal_mul hξ]
      rw [ENNReal.ofReal_mul hx_nn, dualWeightedKPlaneTransform_def,
        show (fun ξ ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φ ξ) =
          (fun ξ ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) * φ ξ) from rfl]
      rw [ofReal_integral_eq_lintegral_ofReal
        (by simpa only [smul_eq_mul] using hthr_int) hthr_nn]
      congr 1
      rw [eDualWeightedKPlaneTransform_def]
      refine lintegral_congr_ae (hξ_nn.mono fun ξ hξ ↦ ?_)
      have hw : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
        Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
      change ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) * φ ξ) =
        Φ ξ * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
      rw [mul_comm, ENNReal.ofReal_mul hξ]
  have hl_int_nn : 0 ≤ ∫ ξ, weightedKPlaneTransform hk1 α f ξ * φ ξ ∂xiKMeasure m k hk :=
    integral_nonneg_of_ae (by
      filter_upwards [hφ_nn, hf_sub_nn] with ξ hξ_nn hx_nn
      refine mul_nonneg ?_ hξ_nn
      rw [weightedKPlaneTransform_def]
      exact integral_nonneg_of_ae (hx_nn.mono fun x hx ↦
        smul_nonneg (Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _) hx))
  have hr_int_nn : 0 ≤ ∫ x, f x * dualWeightedKPlaneTransform hk α φ x
      ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) :=
    integral_nonneg_of_ae (by
      filter_upwards [hf_nn, hφ_thr_nn] with x hx_nn hξ_nn
      refine mul_nonneg hx_nn ?_
      rw [dualWeightedKPlaneTransform_def]
      exact integral_nonneg_of_ae (hξ_nn.mono fun ξ hξ ↦
        smul_nonneg (Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _) hξ))
  have hofReal_eq :
      ENNReal.ofReal (∫ ξ, weightedKPlaneTransform hk1 α f ξ * φ ξ ∂xiKMeasure m k hk) =
        ENNReal.ofReal (∫ x, f x * dualWeightedKPlaneTransform hk α φ x
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
    hlhs_nn_eq.trans (hdu.trans hrhs_nn_eq.symm)
  exact (ENNReal.ofReal_eq_ofReal_iff hl_int_nn hr_int_nn).mp hofReal_eq

private lemma integrable_weightedKPlaneTransform_mul_nonneg {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {f : HypSpace m → ℝ} {φ : XiK m k → ℝ}
    (hf : AEMeasurable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m)))
    (hφ : AEMeasurable φ (xiKMeasure m k hk))
    (hf_nn : ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m), 0 ≤ f x)
    (hφ_nn : ∀ᵐ ξ ∂xiKMeasure m k hk, 0 ≤ φ ξ)
    (hfin : ∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ENNReal.ofReal (f x)) ξ *
        ENNReal.ofReal (φ ξ) ∂xiKMeasure m k hk < ⊤) :
    Integrable (fun ξ ↦ weightedKPlaneTransform hk1 α f ξ * φ ξ) (xiKMeasure m k hk) ∧
      Integrable (fun x ↦ f x * dualWeightedKPlaneTransform hk α φ x)
        (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) := by
  have hdu := lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable hk1 hk α
    hf.ennreal_ofReal hφ.ennreal_ofReal
  have hf_sub_nn := ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk hf_nn
  have hφ_thr_nn := ae_xiKThroughMeasure_of_ae_xiKMeasure hk1 hk hφ_nn
  constructor
  · refine ⟨(aestronglyMeasurable_weightedKPlaneTransform hk1 hk α
        hf.aestronglyMeasurable).mul hφ.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [hφ_nn, hf_sub_nn] with ξ hξ_nn hx_nn
    rw [eNorm_mul, Real.eNorm_of_nonneg hξ_nn]
    refine mul_le_mul'
      ((enorm_weightedKPlaneTransform_le_eWeightedKPlaneTransform hk1 α f ξ).trans_eq ?_) le_rfl
    rw [eWeightedKPlaneTransform_def, eWeightedKPlaneTransform_def]
    exact lintegral_congr_ae (hx_nn.mono fun x hx ↦ by
      dsimp only
      rw [Real.eNorm_of_nonneg hx])
  · refine ⟨hf.aestronglyMeasurable.mul
        (aestronglyMeasurable_dualWeightedKPlaneTransform hk1 hk α hφ.aestronglyMeasurable), ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hdu ▸ hfin)
    filter_upwards [hf_nn, hφ_thr_nn] with x hx_nn hξ_nn
    rw [eNorm_mul, Real.eNorm_of_nonneg hx_nn]
    refine mul_le_mul' le_rfl
      ((enorm_dualWeightedKPlaneTransform_le_eDualWeightedKPlaneTransform hk α φ x).trans_eq ?_)
    rw [eDualWeightedKPlaneTransform_def, eDualWeightedKPlaneTransform_def]
    exact lintegral_congr_ae (hξ_nn.mono fun ξ hξ ↦ by
      dsimp only
      rw [Real.eNorm_of_nonneg hξ])

private lemma integral_weightedKPlaneTransform_mul_eq_real {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {f : HypSpace m → ℝ} {φ : XiK m k → ℝ}
    (hf : AEMeasurable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m)))
    (hφ : AEMeasurable φ (xiKMeasure m k hk))
    (hfin : ∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ * ‖φ ξ‖ₑ
        ∂xiKMeasure m k hk < ⊤) :
    ∫ ξ, weightedKPlaneTransform hk1 α f ξ * φ ξ ∂xiKMeasure m k hk =
      ∫ x, f x * dualWeightedKPlaneTransform hk α φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) := by
  let fp : HypSpace m → ℝ := fun x ↦ max (f x) 0
  let fm : HypSpace m → ℝ := fun x ↦ max (-f x) 0
  let φp : XiK m k → ℝ := fun ξ ↦ max (φ ξ) 0
  let φm : XiK m k → ℝ := fun ξ ↦ max (-φ ξ) 0
  have hfp_m : AEMeasurable fp (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
    hf.max measurable_const.aemeasurable
  have hfm_m : AEMeasurable fm (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
    hf.neg.max measurable_const.aemeasurable
  have hφp_m : AEMeasurable φp (xiKMeasure m k hk) := hφ.max measurable_const.aemeasurable
  have hφm_m : AEMeasurable φm (xiKMeasure m k hk) := hφ.neg.max measurable_const.aemeasurable
  have hfp_nn : ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m), 0 ≤ fp x :=
    Eventually.of_forall fun _ ↦ le_max_right _ _
  have hfm_nn : ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m), 0 ≤ fm x :=
    Eventually.of_forall fun _ ↦ le_max_right _ _
  have hφp_nn : ∀ᵐ ξ ∂xiKMeasure m k hk, 0 ≤ φp ξ :=
    Eventually.of_forall fun _ ↦ le_max_right _ _
  have hφm_nn : ∀ᵐ ξ ∂xiKMeasure m k hk, 0 ≤ φm ξ :=
    Eventually.of_forall fun _ ↦ le_max_right _ _
  have hfp_le : ∀ x, ENNReal.ofReal (fp x) ≤ ‖f x‖ₑ := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
  have hfm_le : ∀ x, ENNReal.ofReal (fm x) ≤ ‖f x‖ₑ := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
  have hφp_le : ∀ ξ, ENNReal.ofReal (φp ξ) ≤ ‖φ ξ‖ₑ := fun ξ ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
  have hφm_le : ∀ ξ, ENNReal.ofReal (φm ξ) ≤ ‖φ ξ‖ₑ := fun ξ ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
  have hmono_R : ∀ (G₁ G₂ : HypSpace m → ℝ≥0∞), (∀ x, G₁ x ≤ G₂ x) →
      ∀ ξ, eWeightedKPlaneTransform hk1 α G₁ ξ ≤ eWeightedKPlaneTransform hk1 α G₂ ξ :=
    fun _ _ hG ξ ↦ by
      rw [eWeightedKPlaneTransform_def, eWeightedKPlaneTransform_def]
      exact lintegral_mono fun x ↦ mul_le_mul' (hG x) le_rfl
  have hfin_bound : ∀ {g : HypSpace m → ℝ} {ψ : XiK m k → ℝ},
      (∀ x, ENNReal.ofReal (g x) ≤ ‖f x‖ₑ) → (∀ ξ, ENNReal.ofReal (ψ ξ) ≤ ‖φ ξ‖ₑ) →
      ∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ENNReal.ofReal (g x)) ξ *
          ENNReal.ofReal (ψ ξ) ∂xiKMeasure m k hk < ⊤ := fun hg hψ ↦
    lt_of_le_of_lt (lintegral_mono fun ξ ↦ mul_le_mul' (hmono_R _ _ hg ξ) (hψ ξ)) hfin
  have hfin_pp := hfin_bound hfp_le hφp_le
  have hfin_pm := hfin_bound hfp_le hφm_le
  have hfin_mp := hfin_bound hfm_le hφp_le
  have hfin_mm := hfin_bound hfm_le hφm_le
  have hdu_pp := integral_weightedKPlaneTransform_mul_eq_nonneg hk1 hk α hfp_m hφp_m hfp_nn hφp_nn
    hfin_pp
  have hdu_pm := integral_weightedKPlaneTransform_mul_eq_nonneg hk1 hk α hfp_m hφm_m hfp_nn hφm_nn
    hfin_pm
  have hdu_mp := integral_weightedKPlaneTransform_mul_eq_nonneg hk1 hk α hfm_m hφp_m hfm_nn hφp_nn
    hfin_mp
  have hdu_mm := integral_weightedKPlaneTransform_mul_eq_nonneg hk1 hk α hfm_m hφm_m hfm_nn hφm_nn
    hfin_mm
  have hint_pp := integrable_weightedKPlaneTransform_mul_nonneg hk1 hk α hfp_m hφp_m hfp_nn hφp_nn
    hfin_pp
  have hint_pm := integrable_weightedKPlaneTransform_mul_nonneg hk1 hk α hfp_m hφm_m hfp_nn hφm_nn
    hfin_pm
  have hint_mp := integrable_weightedKPlaneTransform_mul_nonneg hk1 hk α hfm_m hφp_m hfm_nn hφp_nn
    hfin_mp
  have hint_mm := integrable_weightedKPlaneTransform_mul_nonneg hk1 hk α hfm_m hφm_m hfm_nn hφm_nn
    hfin_mm
  have hsplit_f : (fun x ↦ f x) = fun x ↦ fp x - fm x := funext fun x ↦ by
    dsimp only [fp, fm]; linarith [max_zero_sub_eq_self (f x)]
  have hsplit_φ : (fun ξ ↦ φ ξ) = fun ξ ↦ φp ξ - φm ξ := funext fun ξ ↦ by
    dsimp only [φp, φm]; linarith [max_zero_sub_eq_self (φ ξ)]
  have hdu_e := lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable hk1 hk α hf.eNorm hφ.eNorm
  have hlhs_ae_top :=
    ae_lt_top' ((aemeasurable_eWeightedKPlaneTransform hk1 hk α hf.eNorm).mul hφ.eNorm) hfin.ne
  have hrhs_fin : ∫⁻ x, ‖f x‖ₑ * eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x
      ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) < ⊤ := hdu_e ▸ hfin
  have hrhs_ae_top :=
    ae_lt_top' (hf.eNorm.mul (aemeasurable_eDualWeightedKPlaneTransform hk1 hk α hφ.eNorm))
      hrhs_fin.ne
  have hfp_sub_ae := ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk hfp_m.ae_eq_mk
  have hfm_sub_ae := ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk hfm_m.ae_eq_mk
  have hφp_thr_ae := ae_xiKThroughMeasure_of_ae_xiKMeasure hk1 hk hφp_m.ae_eq_mk
  have hφm_thr_ae := ae_xiKThroughMeasure_of_ae_xiKMeasure hk1 hk hφm_m.ae_eq_mk
  have hlhs_ae_split :
      (fun ξ ↦ weightedKPlaneTransform hk1 α f ξ * φ ξ) =ᵐ[xiKMeasure m k hk]
        fun ξ ↦ weightedKPlaneTransform hk1 α fp ξ * φp ξ -
            weightedKPlaneTransform hk1 α fp ξ * φm ξ -
            weightedKPlaneTransform hk1 α fm ξ * φp ξ +
            weightedKPlaneTransform hk1 α fm ξ * φm ξ := by
    filter_upwards [hlhs_ae_top, hfp_sub_ae, hfm_sub_ae] with ξ htop hmfp hmfm
    by_cases hφ0 : φ ξ = 0
    · have hφp0 : φp ξ = 0 := by simp [φp, hφ0]
      have hφm0 : φm ξ = 0 := by simp [φm, hφ0]
      simp [hφ0, hφp0, hφm0]
    · have hφen_pos : 0 < ‖φ ξ‖ₑ := by simpa using hφ0
      have htop' : eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ * ‖φ ξ‖ₑ < ⊤ := htop
      have hR_lt : eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤ := by
        by_contra hnot
        rw [not_lt, top_le_iff] at hnot
        rw [hnot, ENNReal.top_mul hφen_pos.ne'] at htop'
        exact lt_irrefl ⊤ htop'
      have hfp_e_eq : (fun x ↦ ‖fp x‖ₑ) = fun x ↦ ENNReal.ofReal (fp x) :=
        funext fun x ↦ Real.eNorm_of_nonneg (le_max_right _ _)
      have hfm_e_eq : (fun x ↦ ‖fm x‖ₑ) = fun x ↦ ENNReal.ofReal (fm x) :=
        funext fun x ↦ Real.eNorm_of_nonneg (le_max_right _ _)
      have hfp_int : IsWeightedKPlaneIntegrableAt hk1 α fp ξ := by
        refine (isWeightedKPlaneIntegrableAt_iff_eWeightedKPlaneTransform_lt_top hk1 α
          (hfp_m.measurable_mk.aestronglyMeasurable.congr
            (Filter.EventuallyEq.symm hmfp))).mpr ?_
        rw [hfp_e_eq]
        exact lt_of_le_of_lt (hmono_R _ _ hfp_le ξ) hR_lt
      have hfm_int : IsWeightedKPlaneIntegrableAt hk1 α fm ξ := by
        refine (isWeightedKPlaneIntegrableAt_iff_eWeightedKPlaneTransform_lt_top hk1 α
          (hfm_m.measurable_mk.aestronglyMeasurable.congr
            (Filter.EventuallyEq.symm hmfm))).mpr ?_
        rw [hfm_e_eq]
        exact lt_of_le_of_lt (hmono_R _ _ hfm_le ξ) hR_lt
      rw [isWeightedKPlaneIntegrableAt_def] at hfp_int hfm_int
      have hRf_eq : weightedKPlaneTransform hk1 α f ξ =
          weightedKPlaneTransform hk1 α fp ξ - weightedKPlaneTransform hk1 α fm ξ := by
        rw [weightedKPlaneTransform_def, weightedKPlaneTransform_def, weightedKPlaneTransform_def,
          ← integral_sub hfp_int hfm_int]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hfx : f x = fp x - fm x := congrFun hsplit_f x
        dsimp only
        rw [hfx, smul_sub]
      rw [hRf_eq]
      have hφx : φ ξ = φp ξ - φm ξ := congrFun hsplit_φ ξ
      rw [hφx]
      ring
  have hrhs_ae_split :
      (fun x ↦ f x * dualWeightedKPlaneTransform hk α φ x)
          =ᵐ[riemannianVolume (𝓡 (m + 1)) (HypSpace m)]
        fun x ↦ fp x * dualWeightedKPlaneTransform hk α φp x -
            fp x * dualWeightedKPlaneTransform hk α φm x -
            fm x * dualWeightedKPlaneTransform hk α φp x +
            fm x * dualWeightedKPlaneTransform hk α φm x := by
    filter_upwards [hrhs_ae_top, hφp_thr_ae, hφm_thr_ae] with x htop hmφp hmφm
    by_cases hf0 : f x = 0
    · have hfp0 : fp x = 0 := by simp [fp, hf0]
      have hfm0 : fm x = 0 := by simp [fm, hf0]
      simp [hf0, hfp0, hfm0]
    · have hfen_pos : 0 < ‖f x‖ₑ := by simpa using hf0
      have htop' : ‖f x‖ₑ * eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x < ⊤ := htop
      have hR_lt : eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x < ⊤ := by
        by_contra hnot
        rw [not_lt, top_le_iff] at hnot
        rw [hnot, ENNReal.mul_top hfen_pos.ne'] at htop'
        exact lt_irrefl ⊤ htop'
      have hR_lt' := hR_lt
      rw [eDualWeightedKPlaneTransform_def] at hR_lt'
      have hw_meas : Measurable (fun ξ : XiK m k ↦
          Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) :=
        ((Real.continuous_sinh.comp ((continuous_hypDist_right x).comp
          (continuous_originFoot m k))).measurable).pow_const _
      have hφp_int : Integrable
          (fun ξ ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φp ξ)
          (xiKThroughMeasure m k hk x) := by
        refine ⟨hw_meas.aestronglyMeasurable.smul
          (hφp_m.measurable_mk.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hmφp)), ?_⟩
        rw [HasFiniteIntegral]
        refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) hR_lt'
        have hw : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
          Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
        rw [eNorm_smul, Real.eNorm_of_nonneg hw, mul_comm, Real.eNorm_of_nonneg (le_max_right _ _)]
        exact mul_le_mul' (hφp_le ξ) le_rfl
      have hφm_int : Integrable
          (fun ξ ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φm ξ)
          (xiKThroughMeasure m k hk x) := by
        refine ⟨hw_meas.aestronglyMeasurable.smul
          (hφm_m.measurable_mk.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hmφm)), ?_⟩
        rw [HasFiniteIntegral]
        refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) hR_lt'
        have hw : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
          Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
        rw [eNorm_smul, Real.eNorm_of_nonneg hw, mul_comm, Real.eNorm_of_nonneg (le_max_right _ _)]
        exact mul_le_mul' (hφm_le ξ) le_rfl
      have hRφ_eq : dualWeightedKPlaneTransform hk α φ x =
          dualWeightedKPlaneTransform hk α φp x - dualWeightedKPlaneTransform hk α φm x := by
        rw [dualWeightedKPlaneTransform_def, dualWeightedKPlaneTransform_def,
          dualWeightedKPlaneTransform_def, ← integral_sub hφp_int hφm_int]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        have hφx : φ ξ = φp ξ - φm ξ := congrFun hsplit_φ ξ
        dsimp only
        rw [hφx, smul_sub]
      rw [hRφ_eq]
      have hfx : f x = fp x - fm x := congrFun hsplit_f x
      rw [hfx]
      ring
  have hlhs_expand :
      (∫ ξ, weightedKPlaneTransform hk1 α fp ξ * φp ξ -
          weightedKPlaneTransform hk1 α fp ξ * φm ξ -
          weightedKPlaneTransform hk1 α fm ξ * φp ξ +
          weightedKPlaneTransform hk1 α fm ξ * φm ξ ∂xiKMeasure m k hk) =
        (∫ ξ, weightedKPlaneTransform hk1 α fp ξ * φp ξ ∂xiKMeasure m k hk) -
          (∫ ξ, weightedKPlaneTransform hk1 α fp ξ * φm ξ ∂xiKMeasure m k hk) -
          (∫ ξ, weightedKPlaneTransform hk1 α fm ξ * φp ξ ∂xiKMeasure m k hk) +
          (∫ ξ, weightedKPlaneTransform hk1 α fm ξ * φm ξ ∂xiKMeasure m k hk) := by
    let F1 : XiK m k → ℝ := fun ξ ↦ weightedKPlaneTransform hk1 α fp ξ * φp ξ
    let F2 : XiK m k → ℝ := fun ξ ↦ weightedKPlaneTransform hk1 α fp ξ * φm ξ
    let F3 : XiK m k → ℝ := fun ξ ↦ weightedKPlaneTransform hk1 α fm ξ * φp ξ
    let F4 : XiK m k → ℝ := fun ξ ↦ weightedKPlaneTransform hk1 α fm ξ * φm ξ
    change ∫ ξ, F1 ξ - F2 ξ - F3 ξ + F4 ξ ∂xiKMeasure m k hk = _
    have h12 : Integrable (fun ξ ↦ F1 ξ - F2 ξ) (xiKMeasure m k hk) := hint_pp.1.sub hint_pm.1
    have h123 : Integrable (fun ξ ↦ F1 ξ - F2 ξ - F3 ξ) (xiKMeasure m k hk) :=
      h12.sub hint_mp.1
    rw [integral_add h123 hint_mm.1, integral_sub h12 hint_mp.1, integral_sub hint_pp.1 hint_pm.1]
  have hrhs_expand :
      (∫ x, fp x * dualWeightedKPlaneTransform hk α φp x -
          fp x * dualWeightedKPlaneTransform hk α φm x -
          fm x * dualWeightedKPlaneTransform hk α φp x +
          fm x * dualWeightedKPlaneTransform hk α φm x
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) =
        (∫ x, fp x * dualWeightedKPlaneTransform hk α φp x
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) -
          (∫ x, fp x * dualWeightedKPlaneTransform hk α φm x
            ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) -
          (∫ x, fm x * dualWeightedKPlaneTransform hk α φp x
            ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) +
          (∫ x, fm x * dualWeightedKPlaneTransform hk α φm x
            ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) := by
    let G1 : HypSpace m → ℝ := fun x ↦ fp x * dualWeightedKPlaneTransform hk α φp x
    let G2 : HypSpace m → ℝ := fun x ↦ fp x * dualWeightedKPlaneTransform hk α φm x
    let G3 : HypSpace m → ℝ := fun x ↦ fm x * dualWeightedKPlaneTransform hk α φp x
    let G4 : HypSpace m → ℝ := fun x ↦ fm x * dualWeightedKPlaneTransform hk α φm x
    change ∫ x, G1 x - G2 x - G3 x + G4 x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) = _
    have h12 : Integrable (fun x ↦ G1 x - G2 x) (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
      hint_pp.2.sub hint_pm.2
    have h123 : Integrable (fun x ↦ G1 x - G2 x - G3 x)
        (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
      h12.sub hint_mp.2
    rw [integral_add h123 hint_mm.2, integral_sub h12 hint_mp.2, integral_sub hint_pp.2 hint_pm.2]
  rw [integral_congr_ae hlhs_ae_split, integral_congr_ae hrhs_ae_split,
    hlhs_expand, hrhs_expand, hdu_pp, hdu_pm, hdu_mp, hdu_mm]

private lemma weightedKPlaneTransform_rpow_conj_eq_re_im {𝕜 : Type*} [RCLike 𝕜]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) {f : HypSpace m → 𝕜} {ξ : XiK m k}
    (hf_int : IsWeightedKPlaneIntegrableAt hk1 α f ξ) :
    RCLike.re (weightedKPlaneTransform hk1 α f ξ) =
        weightedKPlaneTransform hk1 α (fun x ↦ RCLike.re (f x)) ξ ∧
      RCLike.im (weightedKPlaneTransform hk1 α f ξ) =
        weightedKPlaneTransform hk1 α (fun x ↦ RCLike.im (f x)) ξ := by
  rw [isWeightedKPlaneIntegrableAt_def] at hf_int
  constructor
  · rw [weightedKPlaneTransform_def, weightedKPlaneTransform_def,
      ← RCLike.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm RCLike.reCLM hf_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [RCLike.reCLM.map_smul]
  · rw [weightedKPlaneTransform_def, weightedKPlaneTransform_def,
      ← RCLike.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm RCLike.imCLM hf_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [RCLike.imCLM.map_smul]

/-- Bochner / `RCLike` formal duality: for `1 ≤ k ≤ m`, `α : ℝ`, and `a.e.` strongly measurable
scalar functions `f : HypSpace m → 𝕜` and `φ : XiK m k → 𝕜` (`RCLike 𝕂`, covering `ℝ` and `ℂ`)
satisfying `∫⁻ ξ, R_α (‖f ·‖ₑ) ξ * ‖φ ξ‖ₑ dξ < ⊤`,
`∫ ξ, R_α f(ξ) * φ ξ dξ = ∫ x, f(x) * R_α^* φ(x) dx`. -/
theorem integral_weightedKPlaneTransform_mul_eq_of_eWeighted_lintegral_lt_top
    {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ)
    {f : HypSpace m → 𝕜} {φ : XiK m k → 𝕜}
    (hf : AEStronglyMeasurable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m)))
    (hφ : AEStronglyMeasurable φ (xiKMeasure m k hk))
    (hfin : ∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ * ‖φ ξ‖ₑ
        ∂xiKMeasure m k hk < ⊤) :
    ∫ ξ, weightedKPlaneTransform hk1 α f ξ * φ ξ ∂xiKMeasure m k hk =
      ∫ x, f x * dualWeightedKPlaneTransform hk α φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) := by
  let fre : HypSpace m → ℝ := fun x ↦ RCLike.re (f x)
  let fim : HypSpace m → ℝ := fun x ↦ RCLike.im (f x)
  let φre : XiK m k → ℝ := fun ξ ↦ RCLike.re (φ ξ)
  let φim : XiK m k → ℝ := fun ξ ↦ RCLike.im (φ ξ)
  have hfre : AEMeasurable fre (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
    (RCLike.continuous_re.comp_aestronglyMeasurable hf).aemeasurable
  have hfim : AEMeasurable fim (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
    (RCLike.continuous_im.comp_aestronglyMeasurable hf).aemeasurable
  have hφre : AEMeasurable φre (xiKMeasure m k hk) :=
    (RCLike.continuous_re.comp_aestronglyMeasurable hφ).aemeasurable
  have hφim : AEMeasurable φim (xiKMeasure m k hk) :=
    (RCLike.continuous_im.comp_aestronglyMeasurable hφ).aemeasurable
  have hfin_comp : ∀ {g : HypSpace m → ℝ} {ψ : XiK m k → ℝ},
      (∀ x, ‖g x‖ₑ ≤ ‖f x‖ₑ) → (∀ ξ, ‖ψ ξ‖ₑ ≤ ‖φ ξ‖ₑ) →
      ∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖g x‖ₑ) ξ * ‖ψ ξ‖ₑ
        ∂xiKMeasure m k hk < ⊤ := fun hg hψ ↦
    lt_of_le_of_lt (lintegral_mono fun ξ ↦ by
      refine mul_le_mul' ?_ (hψ ξ)
      rw [eWeightedKPlaneTransform_def, eWeightedKPlaneTransform_def]
      exact lintegral_mono fun x ↦ mul_le_mul' (hg x) le_rfl) hfin
  have hfre_le : ∀ x, ‖fre x‖ₑ ≤ ‖f x‖ₑ := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (RCLike.abs_re_le_norm (f x))
  have hfim_le : ∀ x, ‖fim x‖ₑ ≤ ‖f x‖ₑ := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (RCLike.abs_im_le_norm (f x))
  have hφre_le : ∀ ξ, ‖φre ξ‖ₑ ≤ ‖φ ξ‖ₑ := fun ξ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (RCLike.abs_re_le_norm (φ ξ))
  have hφim_le : ∀ ξ, ‖φim ξ‖ₑ ≤ ‖φ ξ‖ₑ := fun ξ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (RCLike.abs_im_le_norm (φ ξ))
  have hdu_rr := integral_weightedKPlaneTransform_mul_eq_real hk1 hk α hfre hφre
    (hfin_comp hfre_le hφre_le)
  have hdu_ri := integral_weightedKPlaneTransform_mul_eq_real hk1 hk α hfre hφim
    (hfin_comp hfre_le hφim_le)
  have hdu_ir := integral_weightedKPlaneTransform_mul_eq_real hk1 hk α hfim hφre
    (hfin_comp hfim_le hφre_le)
  have hdu_ii := integral_weightedKPlaneTransform_mul_eq_real hk1 hk α hfim hφim
    (hfin_comp hfim_le hφim_le)
  have hdu_e := lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable hk1 hk α hf.eNorm hφ.eNorm
  have hlhs_ae_top :=
    ae_lt_top' ((aemeasurable_eWeightedKPlaneTransform hk1 hk α hf.eNorm).mul hφ.eNorm) hfin.ne
  have hrhs_fin : ∫⁻ x, ‖f x‖ₑ * eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x
      ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) < ⊤ := hdu_e ▸ hfin
  have hrhs_ae_top :=
    ae_lt_top' (hf.eNorm.mul (aemeasurable_eDualWeightedKPlaneTransform hk1 hk α hφ.eNorm))
      hrhs_fin.ne
  have hf_sub_ae := ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk hf.ae_eq_mk
  have hφ_thr_ae := ae_xiKThroughMeasure_of_ae_xiKMeasure hk1 hk hφ.ae_eq_mk
  have hlhs_int :
      Integrable (fun ξ ↦ weightedKPlaneTransform hk1 α f ξ * φ ξ) (xiKMeasure m k hk) := by
    refine ⟨(aestronglyMeasurable_weightedKPlaneTransform hk1 hk α hf).mul hφ, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) hfin
    rw [eNorm_mul]
    exact mul_le_mul' (enorm_weightedKPlaneTransform_le_eWeightedKPlaneTransform hk1 α f ξ) le_rfl
  have hrhs_int :
      Integrable (fun x ↦ f x * dualWeightedKPlaneTransform hk α φ x)
        (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) := by
    refine ⟨hf.mul (aestronglyMeasurable_dualWeightedKPlaneTransform hk1 hk α hφ), ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hrhs_fin
    rw [eNorm_mul]
    exact mul_le_mul' le_rfl
      (enorm_dualWeightedKPlaneTransform_le_eDualWeightedKPlaneTransform hk α φ x)
  have hlhs_comp : ∀ (ξ : XiK m k),
      (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ * ‖φ ξ‖ₑ < ⊤) →
      (AEStronglyMeasurable f (xiKSubmanifoldMeasure hk1 ξ)) →
      (RCLike.re (weightedKPlaneTransform hk1 α f ξ * φ ξ) =
          weightedKPlaneTransform hk1 α fre ξ * φre ξ -
            weightedKPlaneTransform hk1 α fim ξ * φim ξ) ∧
        (RCLike.im (weightedKPlaneTransform hk1 α f ξ * φ ξ) =
          weightedKPlaneTransform hk1 α fre ξ * φim ξ +
            weightedKPlaneTransform hk1 α fim ξ * φre ξ) := by
    intro ξ htop hsmf
    by_cases hφ0 : φ ξ = 0
    · have hφre0 : φre ξ = 0 := by simp [φre, hφ0]
      have hφim0 : φim ξ = 0 := by simp [φim, hφ0]
      simp [hφ0, hφre0, hφim0]
    · have hφen_pos : 0 < ‖φ ξ‖ₑ := by simpa using hφ0
      have hR_lt : eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤ := by
        by_contra hnot
        rw [not_lt, top_le_iff] at hnot
        rw [hnot, ENNReal.top_mul hφen_pos.ne'] at htop
        exact lt_irrefl ⊤ htop
      have hf_int : IsWeightedKPlaneIntegrableAt hk1 α f ξ :=
        (isWeightedKPlaneIntegrableAt_iff_eWeightedKPlaneTransform_lt_top hk1 α hsmf).mpr hR_lt
      obtain ⟨hre, him⟩ := weightedKPlaneTransform_rpow_conj_eq_re_im hk1 α hf_int
      rw [RCLike.mul_re, RCLike.mul_im, hre, him]
      exact ⟨rfl, rfl⟩
  have hrhs_comp : ∀ (x : HypSpace m),
      (‖f x‖ₑ * eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x < ⊤) →
      (AEStronglyMeasurable φ (xiKThroughMeasure m k hk x)) →
      (RCLike.re (f x * dualWeightedKPlaneTransform hk α φ x) =
          fre x * dualWeightedKPlaneTransform hk α φre x -
            fim x * dualWeightedKPlaneTransform hk α φim x) ∧
        (RCLike.im (f x * dualWeightedKPlaneTransform hk α φ x) =
          fre x * dualWeightedKPlaneTransform hk α φim x +
            fim x * dualWeightedKPlaneTransform hk α φre x) := by
    intro x htop hsmφ
    by_cases hf0 : f x = 0
    · have hfre0 : fre x = 0 := by simp [fre, hf0]
      have hfim0 : fim x = 0 := by simp [fim, hf0]
      simp [hf0, hfre0, hfim0]
    · have hfen_pos : 0 < ‖f x‖ₑ := by simpa using hf0
      have hR_lt : eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x < ⊤ := by
        by_contra hnot
        rw [not_lt, top_le_iff] at hnot
        rw [hnot, ENNReal.mul_top hfen_pos.ne'] at htop
        exact lt_irrefl ⊤ htop
      have hR_lt' := hR_lt
      rw [eDualWeightedKPlaneTransform_def] at hR_lt'
      have hw_meas : Measurable (fun ξ : XiK m k ↦
          Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) :=
        ((Real.continuous_sinh.comp ((continuous_hypDist_right x).comp
          (continuous_originFoot m k))).measurable).pow_const _
      have hφ_int : Integrable
          (fun ξ ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φ ξ)
          (xiKThroughMeasure m k hk x) := by
        refine ⟨hw_meas.aestronglyMeasurable.smul hsmφ, ?_⟩
        rw [HasFiniteIntegral]
        refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) hR_lt'
        have hw : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
          Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
        rw [eNorm_smul, Real.eNorm_of_nonneg hw, mul_comm]
      have hre : RCLike.re (dualWeightedKPlaneTransform hk α φ x) =
          dualWeightedKPlaneTransform hk α φre x := by
        rw [dualWeightedKPlaneTransform_def, dualWeightedKPlaneTransform_def,
          ← RCLike.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm RCLike.reCLM hφ_int]
        exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
          dsimp only; rw [RCLike.reCLM.map_smul]; rfl)
      have him : RCLike.im (dualWeightedKPlaneTransform hk α φ x) =
          dualWeightedKPlaneTransform hk α φim x := by
        rw [dualWeightedKPlaneTransform_def, dualWeightedKPlaneTransform_def,
          ← RCLike.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm RCLike.imCLM hφ_int]
        exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
          dsimp only; rw [RCLike.imCLM.map_smul]; rfl)
      rw [RCLike.mul_re, RCLike.mul_im, hre, him]
      exact ⟨rfl, rfl⟩
  have int_lhs_re : RCLike.re (∫ ξ, weightedKPlaneTransform hk1 α f ξ * φ ξ ∂xiKMeasure m k hk) =
      ∫ ξ, weightedKPlaneTransform hk1 α fre ξ * φre ξ -
        weightedKPlaneTransform hk1 α fim ξ * φim ξ ∂xiKMeasure m k hk := by
    rw [← RCLike.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm RCLike.reCLM hlhs_int]
    refine integral_congr_ae ?_
    filter_upwards [hlhs_ae_top, hf_sub_ae] with ξ htop hfx
    rw [RCLike.reCLM_apply]
    exact (hlhs_comp ξ htop
      (hf.stronglyMeasurable_mk.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hfx))).1
  have int_lhs_im : RCLike.im (∫ ξ, weightedKPlaneTransform hk1 α f ξ * φ ξ ∂xiKMeasure m k hk) =
      ∫ ξ, weightedKPlaneTransform hk1 α fre ξ * φim ξ +
        weightedKPlaneTransform hk1 α fim ξ * φre ξ ∂xiKMeasure m k hk := by
    rw [← RCLike.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm RCLike.imCLM hlhs_int]
    refine integral_congr_ae ?_
    filter_upwards [hlhs_ae_top, hf_sub_ae] with ξ htop hfx
    rw [RCLike.imCLM_apply]
    exact (hlhs_comp ξ htop
      (hf.stronglyMeasurable_mk.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hfx))).2
  have int_rhs_re : RCLike.re (∫ x, f x * dualWeightedKPlaneTransform hk α φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) =
      ∫ x, fre x * dualWeightedKPlaneTransform hk α φre x -
        fim x * dualWeightedKPlaneTransform hk α φim x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) := by
    rw [← RCLike.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm RCLike.reCLM hrhs_int]
    refine integral_congr_ae ?_
    filter_upwards [hrhs_ae_top, hφ_thr_ae] with x htop hxφ
    rw [RCLike.reCLM_apply]
    exact (hrhs_comp x htop
      (hφ.stronglyMeasurable_mk.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hxφ))).1
  have int_rhs_im : RCLike.im (∫ x, f x * dualWeightedKPlaneTransform hk α φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) =
      ∫ x, fre x * dualWeightedKPlaneTransform hk α φim x +
        fim x * dualWeightedKPlaneTransform hk α φre x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) := by
    rw [← RCLike.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm RCLike.imCLM hrhs_int]
    refine integral_congr_ae ?_
    filter_upwards [hrhs_ae_top, hφ_thr_ae] with x htop hxφ
    rw [RCLike.imCLM_apply]
    exact (hrhs_comp x htop
      (hφ.stronglyMeasurable_mk.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hxφ))).2
  have int_real_re := fun {g : HypSpace m → ℝ} {ψ : XiK m k → ℝ}
      (hg : AEMeasurable g (riemannianVolume (𝓡 (m + 1)) (HypSpace m)))
      (hψ : AEMeasurable ψ (xiKMeasure m k hk))
      (hgb : ∀ x, ‖g x‖ₑ ≤ ‖f x‖ₑ) (hψb : ∀ ξ, ‖ψ ξ‖ₑ ≤ ‖φ ξ‖ₑ) =>
    show Integrable (fun ξ ↦ weightedKPlaneTransform hk1 α g ξ * ψ ξ) (xiKMeasure m k hk) ∧
        Integrable (fun x ↦ g x * dualWeightedKPlaneTransform hk α ψ x)
          (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) by
      have hfin' := hfin_comp hgb hψb
      have hdu' := lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable hk1 hk α hg.eNorm
        hψ.eNorm
      constructor
      · refine ⟨(aestronglyMeasurable_weightedKPlaneTransform hk1 hk α
            hg.aestronglyMeasurable).mul hψ.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) hfin'
        rw [eNorm_mul]
        exact mul_le_mul' (enorm_weightedKPlaneTransform_le_eWeightedKPlaneTransform hk1 α g ξ)
          le_rfl
      · refine ⟨hg.aestronglyMeasurable.mul
            (aestronglyMeasurable_dualWeightedKPlaneTransform hk1 hk α hψ.aestronglyMeasurable),
            ?_⟩
        rw [HasFiniteIntegral]
        refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (hdu' ▸ hfin')
        rw [eNorm_mul]
        exact mul_le_mul' le_rfl
          (enorm_dualWeightedKPlaneTransform_le_eDualWeightedKPlaneTransform hk α ψ x)
  have hrr := int_real_re hfre hφre hfre_le hφre_le
  have hri := int_real_re hfre hφim hfre_le hφim_le
  have hir := int_real_re hfim hφre hfim_le hφre_le
  have hii := int_real_re hfim hφim hfim_le hφim_le
  apply RCLike.ext
  · rw [int_lhs_re, int_rhs_re, integral_sub hrr.1 hii.1, integral_sub hrr.2 hii.2,
      hdu_rr, hdu_ii]
  · rw [int_lhs_im, int_rhs_im, integral_add hri.1 hir.1, integral_add hri.2 hir.2,
      hdu_ri, hdu_ir]

/-- Bochner / `RCLike` formal duality under ambient integrability hypothesis: when
`∫⁻ x, ‖f x‖ₑ * eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x dx < ⊤`,
`∫ ξ, R_α f(ξ) * φ ξ dξ = ∫ x, f(x) * R_α^* φ(x) dx`. -/
theorem integral_weightedKPlaneTransform_mul_eq
    {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ)
    {f : HypSpace m → 𝕜} {φ : XiK m k → 𝕜}
    (hf : AEStronglyMeasurable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m)))
    (hφ : AEStronglyMeasurable φ (xiKMeasure m k hk))
    (hfin : ∫⁻ x, ‖f x‖ₑ * eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) < ⊤) :
    ∫ ξ, weightedKPlaneTransform hk1 α f ξ * φ ξ ∂xiKMeasure m k hk =
      ∫ x, f x * dualWeightedKPlaneTransform hk α φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) :=
  integral_weightedKPlaneTransform_mul_eq_of_eWeighted_lintegral_lt_top hk1 hk α hf hφ
    ((lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable hk1 hk α hf.eNorm hφ.eNorm).symm ▸
      hfin)

end Papers.arxiv_2610_39502

end

