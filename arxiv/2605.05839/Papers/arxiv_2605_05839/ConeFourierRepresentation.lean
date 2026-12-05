module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.ConeSliceFourier

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Cone Surface-Measure Fourier Representation

This module completes Section 3 of `arXiv:2605.05839`,
proving that for $d, n \ge 1$, $v_0 \in \mathcal{S}(\mathbb{R}^{N+1}, \mathbb{C})$, and
$\varphi \in \mathcal{S}(\mathbb{R}^{N+2}, \mathbb{C})$,
$\langle \widehat{U_{v_0}}, \varphi \rangle = \int_{\mathcal{C}} (a \varphi)(\xi, \eta)\,
dS_{\xi, \eta}$, by taking the $\varepsilon \to 0^+$ limit of the $\varepsilon$-slab average
$(2\varepsilon)^{-1} \int_{|\Upsilon| < \varepsilon} a \varphi$ in both critical-slice and
double-polar coordinates.

## Main declarations

- `Papers.arxiv_2605_05839.generalizedFourier_charSolTemperedDist`: exact surface-measure
  Fourier representation `\label{uhat-C}` on `coneMeasure d n`.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Section 3 (`\label{uhat}`, lines 268–326):
    `generalizedFourier_charSolTemperedDist`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

private theorem continuous_coneAmp {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) :
    Continuous (coneAmp (d := d) (n := n) v₀) := by
  have hups : Continuous (upsilon0 (d := d) (n := n)) := by
    rw [show (upsilon0 (d := d) (n := n)) = fun z ↦
        headCoordCLM d (fstXCLM d n z) + headCoordCLM n (sndYCLM d n z) from
      funext fun z ↦ by simp [upsilon0_def, headCoordCLM_apply, fstXCLM_apply, sndYCLM_apply]]
    exact ((headCoordCLM d).continuous.comp (fstXCLM d n).continuous).add
      ((headCoordCLM n).continuous.comp (sndYCLM d n).continuous)
  have htx : Continuous (fun z : Spacetime d n ↦ tailCoords (fstX z)) := by
    rw [show (fun z : Spacetime d n ↦ tailCoords (fstX z)) =
        fun z ↦ tailCoordsCLM d (fstXCLM d n z) from
      funext fun z ↦ by simp [tailCoordsCLM_apply, fstXCLM_apply]]
    exact (tailCoordsCLM d).continuous.comp (fstXCLM d n).continuous
  have hty : Continuous (fun z : Spacetime d n ↦ tailCoords (sndY z)) := by
    rw [show (fun z : Spacetime d n ↦ tailCoords (sndY z)) =
        fun z ↦ tailCoordsCLM n (sndYCLM d n z) from
      funext fun z ↦ by simp [tailCoordsCLM_apply, sndYCLM_apply]]
    exact (tailCoordsCLM n).continuous.comp (sndYCLM d n).continuous
  have hmk : Continuous (fun z : Spacetime d n ↦
      mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) := by
    have heq : (fun z : Spacetime d n ↦
          mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) =
        fun z ↦ (mkInitLIE d n) (WithLp.toLp 2 (upsilon0 z, WithLp.toLp 2
          (tailCoords (fstX z), tailCoords (sndY z)))) := by
      ext z i; simp [mkInitLIE_apply]
    rw [heq]
    exact (mkInitLIE d n).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (BarX d × BarY n))).symm.continuous.comp
        (hups.prodMk ((WithLp.prodContinuousLinearEquiv 2 ℝ (BarX d)
          (BarY n)).symm.continuous.comp (htx.prodMk hty))))
  have hfou : Continuous (fun z : Spacetime d n ↦
      initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) := by
    have heq : (fun z : Spacetime d n ↦
          initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) =
        fun z ↦ initFourierSchwartz v₀
          (mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) := by
      ext z; rw [initFourier_eq_initFourierSchwartz]
    rw [heq]
    exact (initFourierSchwartz v₀).continuous.comp hmk
  rw [show (coneAmp (d := d) (n := n) v₀) = fun z ↦
      ((2 * Real.pi * |upsilon0 z| : ℝ) : ℂ) *
        initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z)) from
    funext (coneAmp_def v₀)]
  exact (Complex.continuous_ofReal.comp (continuous_const.mul hups.abs)).mul hfou

private theorem continuous_mkXY {d n : ℕ} :
    Continuous (fun p : SpaceX d × SpaceY n ↦ mkXY p.1 p.2) := by
  let L : SpaceX d × SpaceY n →ₗ[ℝ] Spacetime d n :=
    { toFun := fun q ↦ mkXY q.1 q.2
      map_add' := fun q₁ q₂ ↦ mkXY_add q₁.1 q₂.1 q₁.2 q₂.2
      map_smul' := fun r q ↦ mkXY_smul r q.1 q.2 }
  exact L.continuous_of_finiteDimensional

private theorem coneAmp_norm_bound {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Spacetime d n, ‖coneAmp v₀ z‖ ≤ B := by
  let B₀ : ℝ := 2 * Real.pi * SchwartzMap.seminorm ℂ 1 0 (initFourierSchwartz v₀)
  refine ⟨max 0 B₀, le_max_left _ _, fun z ↦ ?_⟩
  let w := mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))
  have h_eq : coneAmp v₀ z =
      ((2 * Real.pi * |upsilon0 z| : ℝ) : ℂ) * initFourierSchwartz v₀ w := by
    rw [coneAmp_def, initFourier_eq_initFourierSchwartz]
  have hnorm_le : |upsilon0 z| ≤ ‖w‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), norm_sq_initSpace_eq, initS_mkInit, sq_abs]
    linarith [sq_nonneg ‖initBarX w‖, sq_nonneg ‖initBarY w‖]
  have hsem := SchwartzMap.le_seminorm ℂ 1 0 (initFourierSchwartz v₀) w
  rw [pow_one, norm_iteratedFDeriv_zero] at hsem
  have hmul_le : |upsilon0 z| * ‖initFourierSchwartz v₀ w‖ ≤
      SchwartzMap.seminorm ℂ 1 0 (initFourierSchwartz v₀) :=
    (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)).trans hsem
  calc ‖coneAmp v₀ z‖
      = ‖((2 * Real.pi * |upsilon0 z| : ℝ) : ℂ)‖ * ‖initFourierSchwartz v₀ w‖ := by
        rw [h_eq, norm_mul]
    _ = 2 * Real.pi * |upsilon0 z| * ‖initFourierSchwartz v₀ w‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    _ = 2 * Real.pi * (|upsilon0 z| * ‖initFourierSchwartz v₀ w‖) := by ring
    _ ≤ B₀ := mul_le_mul_of_nonneg_left hmul_le (by positivity)
    _ ≤ max 0 B₀ := le_max_right _ _

private theorem schwartz_norm_rpow_bound {d n : ℕ} (φ : 𝓢(Spacetime d n, ℂ)) (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Spacetime d n, ‖φ z‖ ≤ M * (1 + ‖z‖ ^ 2) ^ (-(K : ℝ)) := by
  let M : ℝ := ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * SchwartzMap.seminorm ℂ (2 * j) 0 φ
  refine ⟨M, Finset.sum_nonneg fun j _ ↦ by positivity, fun z ↦ ?_⟩
  have hz_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hpow : (1 + ‖z‖ ^ 2) ^ K * ‖φ z‖ ≤ M := by
    calc (1 + ‖z‖ ^ 2) ^ K * ‖φ z‖
        = (‖z‖ ^ 2 + 1) ^ K * ‖φ z‖ := by ring_nf
      _ = ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * (‖z‖ ^ (2 * j) * ‖φ z‖) := by
          rw [add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← pow_mul]; simp [one_pow]; ring
      _ ≤ M := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℂ φ (2 * j) z)
            (Nat.cast_nonneg _)
  rw [Real.rpow_neg hz_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).le.trans hpow

private theorem integrable_of_norm_rpow_bound {d n : ℕ} {F : Spacetime d n → ℂ}
    (hF_meas : AEStronglyMeasurable F volume) {C : ℝ} {K : ℕ} (hK : d + n + 2 ≤ K)
    (hF_bd : ∀ z : Spacetime d n, ‖F z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ (-(K : ℝ))) :
    Integrable F volume := by
  have hbase : Integrable (fun z : Spacetime d n ↦ (1 + ‖z‖ ^ 2) ^ (-(K : ℝ))) volume := by
    have heq : (fun z : Spacetime d n ↦ (1 + ‖z‖ ^ 2) ^ (-(K : ℝ))) =
        fun z ↦ (1 + ‖z‖ ^ 2) ^ (-(2 * (K : ℝ)) / 2) := by
      ext z; congr 1; ring
    rw [heq]
    refine integrable_rpow_neg_one_add_norm_sq (E := Spacetime d n) (μ := volume)
      (r := 2 * (K : ℝ)) ?_
    rw [finrank_euclideanSpace, Fintype.card_fin]
    have hK' : ((d + n + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    push_cast at hK' ⊢
    linarith
  exact (hbase.const_mul C).mono' hF_meas (Eventually.of_forall hF_bd)

private def slabAvg {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) (φ : 𝓢(Spacetime d n, ℂ))
    (ε : ℝ) : ℂ :=
  (((2 * ε)⁻¹ : ℝ) : ℂ) * ∫ z : Spacetime d n,
    {w : Spacetime d n | |upsilon w| < ε}.indicator (fun w ↦ coneAmp v₀ w * φ w) z

private theorem integrable_slabAvg_integrand {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (φ : 𝓢(Spacetime d n, ℂ)) (ε : ℝ) :
    Integrable (fun z : Spacetime d n ↦
      {w : Spacetime d n | |upsilon w| < ε}.indicator (fun w ↦ coneAmp v₀ w * φ w) z) volume := by
  let K : ℕ := d + n + 2
  obtain ⟨B, hB_nn, hB⟩ := coneAmp_norm_bound v₀
  obtain ⟨M, hM_nn, hM⟩ := schwartz_norm_rpow_bound φ K
  have hprod : Integrable (fun z : Spacetime d n ↦ coneAmp v₀ z * φ z) volume := by
    refine integrable_of_norm_rpow_bound
      ((continuous_coneAmp v₀).mul φ.continuous).aestronglyMeasurable
      (C := B * M) (K := K) le_rfl fun z ↦ ?_
    rw [norm_mul]
    exact (mul_le_mul (hB z) (hM z) (norm_nonneg _) hB_nn).trans_eq (by ring)
  have hopen : IsOpen {w : Spacetime d n | |upsilon w| < ε} :=
    isOpen_lt contDiff_upsilon.continuous.abs continuous_const
  exact hprod.indicator hopen.measurableSet

private theorem slabAvg_coneSlice_integrand {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (φ : 𝓢(Spacetime d n, ℂ)) {ε : ℝ} (hε : 0 < ε) {q : InitSpace d n} (hq : initS q ≠ 0) :
    (((4 * ε)⁻¹ : ℝ) : ℂ) * ∫ μ : ℝ,
        {w : Spacetime d n | |upsilon w| < ε}.indicator (fun w ↦ coneAmp v₀ w * φ w)
          (coneSliceEquiv d n (μ, q)) =
      ((Real.pi / 2 : ℝ) : ℂ) * initFourierSchwartz v₀ q *
        ∫ u in (-1 : ℝ)..1, φ (coneSliceEquiv d n (muStar q + (ε / |initS q|) * u, q)) := by
  let s : ℝ := initS q
  have hs_pos : 0 < |s| := abs_pos.mpr hq
  have hset : {μ : ℝ | |upsilon (coneSliceEquiv d n (μ, q))| < ε} =
      Ioo (muStar q - ε / |s|) (muStar q + ε / |s|) := by
    ext μ
    have hups : upsilon (coneSliceEquiv d n (μ, q)) = s * (μ - muStar q) := by
      rw [upsilon_coneSliceEquiv, muStar_def]
      dsimp [s]
      field_simp [hq]
      ring
    rw [mem_ofPred_eq, hups, abs_mul, ← lt_div_iff₀' hs_pos, abs_sub_lt_iff, mem_Ioo]
    constructor <;> rintro ⟨h_a, h_b⟩ <;> constructor <;> linarith
  have h_ind : (fun μ : ℝ ↦
      {w : Spacetime d n | |upsilon w| < ε}.indicator (fun w ↦ coneAmp v₀ w * φ w)
        (coneSliceEquiv d n (μ, q))) =
      (Ioo (muStar q - ε / |s|) (muStar q + ε / |s|)).indicator
        (fun μ ↦ ((2 * Real.pi * |s| : ℝ) : ℂ) * initFourierSchwartz v₀ q *
          φ (coneSliceEquiv d n (μ, q))) := by
    ext μ
    rw [← hset]
    by_cases hmem : |upsilon (coneSliceEquiv d n (μ, q))| < ε
    · have hm₁ : coneSliceEquiv d n (μ, q) ∈ {w : Spacetime d n | |upsilon w| < ε} := hmem
      have hm₂ : μ ∈ {μ' : ℝ | |upsilon (coneSliceEquiv d n (μ', q))| < ε} := hmem
      rw [Set.indicator_of_mem hm₁, Set.indicator_of_mem hm₂, coneAmp_coneSliceEquiv, mul_assoc]
    · have hm₁ : coneSliceEquiv d n (μ, q) ∉ {w : Spacetime d n | |upsilon w| < ε} := hmem
      have hm₂ : μ ∉ {μ' : ℝ | |upsilon (coneSliceEquiv d n (μ', q))| < ε} := hmem
      rw [Set.indicator_of_notMem hm₁, Set.indicator_of_notMem hm₂]
  have hle_ab : muStar q - ε / |s| ≤ muStar q + ε / |s| := by
    have hdiv_pos : 0 < ε / |s| := div_pos hε hs_pos
    linarith
  have h_comp := intervalIntegral.smul_integral_comp_add_mul
    (f := fun μ : ℝ ↦ φ (coneSliceEquiv d n (μ, q))) (d := muStar q) (c := ε / |s|)
    (a := -1) (b := 1)
  have hlim_a : muStar q + (ε / |s|) * (-1) = muStar q - ε / |s| := by ring
  have hlim_b : muStar q + (ε / |s|) * 1 = muStar q + ε / |s| := by ring
  rw [hlim_a, hlim_b] at h_comp
  rw [h_ind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hle_ab, intervalIntegral.integral_const_mul, ← h_comp,
    Complex.real_smul]
  have hconst : (((4 * ε)⁻¹ : ℝ) : ℂ) *
      (((2 * Real.pi * |s| : ℝ) : ℂ) * initFourierSchwartz v₀ q * ((ε / |s| : ℝ) : ℂ)) =
      ((Real.pi / 2 : ℝ) : ℂ) * initFourierSchwartz v₀ q := by
    have h_eq : (4 * ε)⁻¹ * (2 * Real.pi * |s|) * (ε / |s|) = Real.pi / 2 := by
      field_simp [hε.ne', hs_pos.ne']; ring
    calc (((4 * ε)⁻¹ : ℝ) : ℂ) *
          (((2 * Real.pi * |s| : ℝ) : ℂ) * initFourierSchwartz v₀ q * ((ε / |s| : ℝ) : ℂ))
        = (((4 * ε)⁻¹ * (2 * Real.pi * |s|) * (ε / |s|) : ℝ) : ℂ) * initFourierSchwartz v₀ q := by
          push_cast; ring
      _ = ((Real.pi / 2 : ℝ) : ℂ) * initFourierSchwartz v₀ q := by rw [h_eq]
  calc (((4 * ε)⁻¹ : ℝ) : ℂ) *
        (((2 * Real.pi * |s| : ℝ) : ℂ) * initFourierSchwartz v₀ q *
          (((ε / |s| : ℝ) : ℂ) * ∫ u in (-1 : ℝ)..1,
            φ (coneSliceEquiv d n (muStar q + (ε / |initS q|) * u, q))))
      = ((((4 * ε)⁻¹ : ℝ) : ℂ) *
          (((2 * Real.pi * |s| : ℝ) : ℂ) * initFourierSchwartz v₀ q * ((ε / |s| : ℝ) : ℂ))) *
          ∫ u in (-1 : ℝ)..1, φ (coneSliceEquiv d n (muStar q + (ε / |initS q|) * u, q)) := by
        ring
    _ = _ := by rw [hconst]

private theorem tendsto_slabAvg_slice {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (φ : 𝓢(Spacetime d n, ℂ)) :
    Tendsto (slabAvg v₀ φ) (𝓝[>] (0 : ℝ))
      (𝓝 (generalizedFourier (charSolTemperedDist (v₀.toLp 2)) φ)) := by
  let g_eps : ℝ → Spacetime d n → ℂ := fun ε z ↦
    {w : Spacetime d n | |upsilon w| < ε}.indicator (fun w ↦ coneAmp v₀ w * φ w) z
  let F₁ : ℝ → InitSpace d n → ℂ := fun ε q ↦
    if initS q = 0 then 0 else
      ((Real.pi / 2 : ℝ) : ℂ) * initFourierSchwartz v₀ q *
        ∫ u in (-1 : ℝ)..1, φ (coneSliceEquiv d n (muStar q + (ε / |initS q|) * u, q))
  have hslab_eq : ∀ ε : ℝ, 0 < ε → slabAvg v₀ φ ε = ∫ q : InitSpace d n, F₁ ε q := by
    intro ε hε
    let e : ℝ × InitSpace d n ≃ᵐ Spacetime d n :=
      (coneSliceEquiv d n).toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e ((2⁻¹ : ℝ≥0∞) • volume) volume :=
      measurePreserving_coneSliceEquiv d n
    have hg_int : Integrable (g_eps ε) volume := integrable_slabAvg_integrand v₀ φ ε
    have hg_comp_smul : Integrable (g_eps ε ∘ e) ((2⁻¹ : ℝ≥0∞) • volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hg_int
    have hg_comp : Integrable (fun p : ℝ × InitSpace d n ↦ g_eps ε (coneSliceEquiv d n p))
        (volume.prod volume) := by
      have h1 : Integrable (g_eps ε ∘ e) volume :=
        (integrable_smul_measure (by norm_num) (by norm_num)).mp hg_comp_smul
      rwa [Measure.volume_eq_prod] at h1
    have h1 : slabAvg v₀ φ ε = ∫ q : InitSpace d n, (((4 * ε)⁻¹ : ℝ) : ℂ) *
        ∫ μ : ℝ, g_eps ε (coneSliceEquiv d n (μ, q)) := by
      dsimp [slabAvg]
      rw [← hmp.integral_comp e.measurableEmbedding, integral_smul_measure]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, e,
        ContinuousLinearEquiv.coe_toHomeomorph, Homeomorph.toMeasurableEquiv_coe,
        Complex.real_smul]
      rw [← mul_assoc]
      change (((2 * ε)⁻¹ : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × InitSpace d n,
        g_eps ε (coneSliceEquiv d n p) = _
      rw [Measure.volume_eq_prod ℝ (InitSpace d n), integral_prod_symm _ hg_comp,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      push_cast; ring
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [ae_initS_ne_zero d n] with q hq
    rw [slabAvg_coneSlice_integrand v₀ φ hε hq]
    dsimp [F₁]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
  have hslab_ev : slabAvg v₀ φ =ᶠ[𝓝[>] (0 : ℝ)] fun ε ↦ ∫ q : InitSpace d n, F₁ ε q :=
    eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hslab_eq ε hε
  rw [tendsto_congr' hslab_ev, generalizedFourier_charSolTemperedDist_eq_pi_mul_muStar]
  let S₀ : ℝ := SchwartzMap.seminorm ℂ 0 0 φ
  have hS₀_nn : 0 ≤ S₀ := apply_nonneg _ φ
  have hφ_bd : ∀ z : Spacetime d n, ‖φ z‖ ≤ S₀ := fun z ↦ by
    simpa [S₀] using SchwartzMap.le_seminorm ℂ 0 0 φ z
  let bound : InitSpace d n → ℝ := fun q ↦ Real.pi * S₀ * ‖initFourierSchwartz v₀ q‖
  have hbound_int : Integrable bound volume :=
    ((initFourierSchwartz v₀).integrable.norm).const_mul (Real.pi * S₀)
  have hF₁_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F₁ ε) volume := by
    refine eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
    let e : ℝ × InitSpace d n ≃ᵐ Spacetime d n :=
      (coneSliceEquiv d n).toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e ((2⁻¹ : ℝ≥0∞) • volume) volume :=
      measurePreserving_coneSliceEquiv d n
    have hg_comp : Integrable (fun p : ℝ × InitSpace d n ↦ g_eps ε (coneSliceEquiv d n p))
        (volume.prod volume) := by
      have h1 : Integrable (g_eps ε ∘ e) volume :=
        (integrable_smul_measure (by norm_num) (by norm_num)).mp
          ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
            (integrable_slabAvg_integrand v₀ φ ε))
      rwa [Measure.volume_eq_prod] at h1
    have hprod_eq : (fun p : ℝ × InitSpace d n ↦ g_eps ε (coneSliceEquiv d n p)) =
        Function.uncurry (fun μ q ↦ g_eps ε (coneSliceEquiv d n (μ, q))) := rfl
    rw [hprod_eq] at hg_comp
    have hm_raw : AEStronglyMeasurable
        (fun q : InitSpace d n ↦
          (((4 * ε)⁻¹ : ℝ) : ℂ) * ∫ μ : ℝ, g_eps ε (coneSliceEquiv d n (μ, q)))
        volume :=
      (hg_comp.integral_prod_right.aestronglyMeasurable).const_mul _
    refine hm_raw.congr ?_
    filter_upwards [ae_initS_ne_zero d n] with q hq
    rw [slabAvg_coneSlice_integrand v₀ φ hε hq]
    dsimp [F₁]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
  have hF₁_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ q ∂volume, ‖F₁ ε q‖ ≤ bound q := by
    refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun q ↦ ?_
    dsimp [F₁, bound]
    split_ifs with hq
    · rw [norm_zero]; positivity
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos Real.pi_pos)]
      have hint_bd : ‖∫ u in (-1 : ℝ)..1,
          φ (coneSliceEquiv d n (muStar q + (ε / |initS q|) * u, q))‖ ≤ S₀ * |1 - (-1 : ℝ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ hφ_bd _
      rw [show |1 - (-1 : ℝ)| = 2 by norm_num] at hint_bd
      calc Real.pi / 2 * ‖initFourierSchwartz v₀ q‖ * ‖∫ u in (-1 : ℝ)..1,
              φ (coneSliceEquiv d n (muStar q + (ε / |initS q|) * u, q))‖
          ≤ Real.pi / 2 * ‖initFourierSchwartz v₀ q‖ * (S₀ * 2) := by
            gcongr
        _ = Real.pi * S₀ * ‖initFourierSchwartz v₀ q‖ := by ring
  have hF₁_lim : ∀ᵐ q ∂volume, Tendsto (fun ε ↦ F₁ ε q) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi : ℂ) * (initFourierSchwartz v₀ q * φ (coneSliceEquiv d n (muStar q, q))))) := by
    filter_upwards [ae_initS_ne_zero d n] with q hq
    let I_u (ε : ℝ) : ℂ := ∫ u in Ioc (-1 : ℝ) 1,
      φ (coneSliceEquiv d n (muStar q + (ε / |initS q|) * u, q))
    have hI_lim : Tendsto I_u (𝓝[>] (0 : ℝ))
        (𝓝 (∫ _u in Ioc (-1 : ℝ) 1, φ (coneSliceEquiv d n (muStar q, q)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ S₀) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · refine Eventually.of_forall fun ε ↦ Continuous.aestronglyMeasurable ?_
        exact φ.continuous.comp ((coneSliceEquiv d n).continuous.comp
          ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const))
      · exact Eventually.of_forall fun ε ↦ Eventually.of_forall fun u ↦ hφ_bd _
      · refine Eventually.of_forall fun u ↦ ?_
        have hcont : Continuous (fun ε : ℝ ↦
            φ (coneSliceEquiv d n (muStar q + (ε / |initS q|) * u, q))) :=
          φ.continuous.comp ((coneSliceEquiv d n).continuous.comp
            ((continuous_const.add ((continuous_id.div_const _).mul continuous_const)).prodMk
              continuous_const))
        have h0 : φ (coneSliceEquiv d n (muStar q + ((0 : ℝ) / |initS q|) * u, q)) =
            φ (coneSliceEquiv d n (muStar q, q)) := by simp
        simpa only [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    have hI_val : ∫ _u in Ioc (-1 : ℝ) 1, φ (coneSliceEquiv d n (muStar q, q)) =
        (2 : ℂ) * φ (coneSliceEquiv d n (muStar q, q)) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), Complex.real_smul]
      norm_num
    have hF_eq : (fun ε : ℝ ↦ F₁ ε q) =
        fun ε ↦ ((Real.pi / 2 : ℝ) : ℂ) * initFourierSchwartz v₀ q * I_u ε := by
      ext ε
      dsimp [F₁, I_u]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq, intervalIntegral.integral_of_le (by norm_num)]
    rw [hF_eq]
    have h_mul_eq :
        ((Real.pi / 2 : ℝ) : ℂ) * initFourierSchwartz v₀ q *
            ((2 : ℂ) * φ (coneSliceEquiv d n (muStar q, q))) =
          (Real.pi : ℂ) * (initFourierSchwartz v₀ q * φ (coneSliceEquiv d n (muStar q, q))) := by
      push_cast; ring
    rw [← h_mul_eq]
    exact (tendsto_const_nhds (x := ((Real.pi / 2 : ℝ) : ℂ) * initFourierSchwartz v₀ q)).mul
      (hI_val ▸ hI_lim)
  rw [← integral_const_mul]
  exact tendsto_integral_filter_of_dominated_convergence bound hF₁_meas hF₁_bd hbound_int hF₁_lim

private theorem integral_spacetime_polar_prod {d n : ℕ} {F : Spacetime d n → ℂ}
    (hF_meas : Measurable F) {C : ℝ} (hC_nn : 0 ≤ C)
    (hF_bd : ∀ z : Spacetime d n,
      ‖F z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ (-((2 * (d + n + 2) : ℕ) : ℝ))) :
    ∫ z : Spacetime d n, F z =
      ∫ r₁ in Ioi (0 : ℝ), r₁ ^ d •
        ∫ r₂ in Ioi (0 : ℝ), r₂ ^ n •
          ∫ p : SigmaManifold d n, F (mkXY (r₁ • p.1.1) (r₂ • p.2.1))
            ∂(((volume : Measure (SpaceX d)).toSphere).prod
              ((volume : Measure (SpaceY n)).toSphere)) := by
  let K₀ : ℕ := d + n + 2
  have hF_int : Integrable F volume :=
    integrable_of_norm_rpow_bound hF_meas.aestronglyMeasurable
      (C := C) (K := 2 * K₀) (by dsimp [K₀]; omega) (by simpa [K₀] using hF_bd)
  let eXY : SpaceX d × SpaceY n ≃ᵐ Spacetime d n :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceX d) (SpaceY n)).symm.toHomeomorph.trans
      (spacetimeProdLIE d n).symm.toHomeomorph).toMeasurableEquiv
  have hmpXY : MeasurePreserving eXY volume volume := by
    have h_eq : (eXY : SpaceX d × SpaceY n → Spacetime d n) = fun p ↦ mkXY p.1 p.2 := by
      ext p i; simp [eXY]
    rw [h_eq]; exact measurePreserving_mkXY d n
  have hXY_int : Integrable (fun p : SpaceX d × SpaceY n ↦ F (mkXY p.1 p.2))
      (volume.prod volume) := by
    have h1 := (hmpXY.integrable_comp_emb eXY.measurableEmbedding).mpr hF_int
    have h_eq : F ∘ eXY = fun p : SpaceX d × SpaceY n ↦ F (mkXY p.1 p.2) := by
      ext p; simp [eXY]
    rwa [h_eq, Measure.volume_eq_prod] at h1
  have hstep1 : ∫ z : Spacetime d n, F z =
      ∫ ξ : SpaceX d, ∫ η : SpaceY n, F (mkXY ξ η) := by
    rw [← hmpXY.integral_comp eXY.measurableEmbedding]
    have h_eq : (fun p : SpaceX d × SpaceY n ↦ F (eXY p)) =
        fun p : SpaceX d × SpaceY n ↦ F (mkXY p.1 p.2) := by
      ext p; simp [eXY]
    rw [h_eq, Measure.volume_eq_prod (SpaceX d) (SpaceY n), integral_prod _ hXY_int]
  let μSigX : Measure (SphereX d) := (volume : Measure (SpaceX d)).toSphere
  let μSigY : Measure (SphereY n) := (volume : Measure (SpaceY n)).toSphere
  let μSig : Measure (SigmaManifold d n) := μSigX.prod μSigY
  let νX : Measure (Ioi (0 : ℝ)) := Measure.volumeIoiPow d
  let νY : Measure (Ioi (0 : ℝ)) := Measure.volumeIoiPow n
  have hd_dim : Module.finrank ℝ (SpaceX d) - 1 = d := by
    rw [finrank_euclideanSpace_fin]; simp
  have hn_dim : Module.finrank ℝ (SpaceY n) - 1 = n := by
    rw [finrank_euclideanSpace_fin]; simp
  have h_outer := TauCeti.integrable_and_integral_eq_integral_prod_toSphere
    (μ := (volume : Measure (SpaceX d))) (fun ξ : SpaceX d ↦ ∫ η : SpaceY n, F (mkXY ξ η))
    hXY_int.integral_prod_left
  rw [hd_dim] at h_outer
  have hbaseX : Integrable (fun ξ : SpaceX d ↦ (1 + ‖ξ‖ ^ 2) ^ (-(K₀ : ℝ))) volume := by
    have heq : (fun ξ : SpaceX d ↦ (1 + ‖ξ‖ ^ 2) ^ (-(K₀ : ℝ))) =
        fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-(2 * (K₀ : ℝ)) / 2) := by
      ext ξ; congr 1; ring
    rw [heq]
    refine integrable_rpow_neg_one_add_norm_sq (E := SpaceX d) (μ := volume) (r := 2 * (K₀ : ℝ)) ?_
    rw [finrank_euclideanSpace, Fintype.card_fin]
    push_cast [K₀]; linarith
  have hbaseY : Integrable (fun η : SpaceY n ↦ (1 + ‖η‖ ^ 2) ^ (-(K₀ : ℝ))) volume := by
    have heq : (fun η : SpaceY n ↦ (1 + ‖η‖ ^ 2) ^ (-(K₀ : ℝ))) =
        fun η ↦ (1 + ‖η‖ ^ 2) ^ (-(2 * (K₀ : ℝ)) / 2) := by
      ext η; congr 1; ring
    rw [heq]
    refine integrable_rpow_neg_one_add_norm_sq (E := SpaceY n) (μ := volume) (r := 2 * (K₀ : ℝ)) ?_
    rw [finrank_euclideanSpace, Fintype.card_fin]
    push_cast [K₀]; linarith
  have h_inner_int (ξ : SpaceX d) : Integrable (fun η : SpaceY n ↦ F (mkXY ξ η)) volume := by
    have hcont_mk : Continuous (fun η : SpaceY n ↦ mkXY ξ η) :=
      continuous_mkXY.comp (continuous_const.prodMk continuous_id)
    have hmeas_η : AEStronglyMeasurable (fun η : SpaceY n ↦ F (mkXY ξ η)) volume :=
      (hF_meas.comp hcont_mk.measurable).aestronglyMeasurable
    refine (hbaseY.const_mul C).mono' hmeas_η (Eventually.of_forall fun η ↦ ?_)
    have hnorm_le : 1 + ‖η‖ ^ 2 ≤ 1 + ‖mkXY ξ η‖ ^ 2 := by
      rw [norm_sq_mkXY]; linarith [sq_nonneg ‖ξ‖]
    have hrpow_le : (1 + ‖mkXY ξ η‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤
        (1 + ‖η‖ ^ 2) ^ (-(K₀ : ℝ)) := by
      have h1 : (1 + ‖mkXY ξ η‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤
          (1 + ‖η‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_le
          (neg_nonpos.mpr (Nat.cast_nonneg _))
      have h2 : (1 + ‖η‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤ (1 + ‖η‖ ^ 2) ^ (-(K₀ : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖η‖]) ?_
        push_cast; linarith
      exact h1.trans h2
    calc ‖F (mkXY ξ η)‖ ≤ C * (1 + ‖mkXY ξ η‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) := by
            simpa [K₀] using hF_bd (mkXY ξ η)
      _ ≤ C * (1 + ‖η‖ ^ 2) ^ (-(K₀ : ℝ)) := by gcongr
  let G : (SphereX d × Ioi (0 : ℝ)) → (SphereY n × Ioi (0 : ℝ)) → ℂ := fun p₁ p₂ ↦
    F (mkXY ((p₁.2 : ℝ) • p₁.1.1) ((p₂.2 : ℝ) • p₂.1.1))
  have hp₁_int : Integrable (fun p₁ : SphereX d × Ioi (0 : ℝ) ↦
      C * (1 + ‖(p₁.2 : ℝ) • (p₁.1 : SpaceX d)‖ ^ 2) ^ (-(K₀ : ℝ))) (μSigX.prod νX) := by
    have h1 := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
      (μ := (volume : Measure (SpaceX d)))
      (fun ξ : SpaceX d ↦ (1 + ‖ξ‖ ^ 2) ^ (-(K₀ : ℝ))) hbaseX).1
    rw [hd_dim] at h1
    exact h1.const_mul C
  have hp₂_int : Integrable (fun p₂ : SphereY n × Ioi (0 : ℝ) ↦
      (1 + ‖(p₂.2 : ℝ) • (p₂.1 : SpaceY n)‖ ^ 2) ^ (-(K₀ : ℝ))) (μSigY.prod νY) := by
    have h1 := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
      (μ := (volume : Measure (SpaceY n)))
      (fun η : SpaceY n ↦ (1 + ‖η‖ ^ 2) ^ (-(K₀ : ℝ))) hbaseY).1
    rw [hn_dim] at h1
    exact h1
  have hG_int_prod : Integrable (Function.uncurry G) ((μSigX.prod νX).prod (μSigY.prod νY)) := by
    have hdom := hp₁_int.mul_prod hp₂_int
    have hG_meas : Measurable (Function.uncurry G) := by
      have hc1 : Continuous (fun q : (SphereX d × Ioi (0 : ℝ)) × (SphereY n × Ioi (0 : ℝ)) ↦
          (q.1.2 : ℝ) • (q.1.1 : SpaceX d)) :=
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      have hc2 : Continuous (fun q : (SphereX d × Ioi (0 : ℝ)) × (SphereY n × Ioi (0 : ℝ)) ↦
          (q.2.2 : ℝ) • (q.2.1 : SpaceY n)) :=
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      exact hF_meas.comp (continuous_mkXY.comp (hc1.prodMk hc2)).measurable
    refine hdom.mono' hG_meas.aestronglyMeasurable (Eventually.of_forall fun ⟨p₁, p₂⟩ ↦ ?_)
    let a := ‖(p₁.2 : ℝ) • (p₁.1 : SpaceX d)‖ ^ 2
    let b := ‖(p₂.2 : ℝ) • (p₂.1 : SpaceY n)‖ ^ 2
    have h_sq_le : (1 + a) * (1 + b) ≤ (1 + (a + b)) ^ 2 := by
      have ha : 0 ≤ a := sq_nonneg _
      have hb : 0 ≤ b := sq_nonneg _
      nlinarith
    have hnorm_sq : ‖mkXY ((p₁.2 : ℝ) • p₁.1.1) ((p₂.2 : ℝ) • p₂.1.1)‖ ^ 2 = a + b := by
      rw [norm_sq_mkXY]
    have hrpow : (1 + (a + b)) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤
        (1 + a) ^ (-(K₀ : ℝ)) * (1 + b) ^ (-(K₀ : ℝ)) := by
      have h1 : (1 + (a + b)) ^ (-((2 * K₀ : ℕ) : ℝ)) =
          ((1 + (a + b)) ^ 2) ^ (-(K₀ : ℝ)) := by
        rw [← Real.rpow_natCast (1 + (a + b)) 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      have h2 : ((1 + (a + b)) ^ 2) ^ (-(K₀ : ℝ)) ≤ ((1 + a) * (1 + b)) ^ (-(K₀ : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h_sq_le (neg_nonpos.mpr (Nat.cast_nonneg _))
      have h3 : ((1 + a) * (1 + b)) ^ (-(K₀ : ℝ)) =
          (1 + a) ^ (-(K₀ : ℝ)) * (1 + b) ^ (-(K₀ : ℝ)) :=
        Real.mul_rpow (by positivity) (by positivity)
      exact h1.symm ▸ (h2.trans_eq h3)
    calc ‖Function.uncurry G (p₁, p₂)‖
        ≤ C * (1 + (a + b)) ^ (-((2 * K₀ : ℕ) : ℝ)) := by
          simpa [Function.uncurry, G, hnorm_sq, K₀] using
            hF_bd (mkXY ((p₁.2 : ℝ) • p₁.1.1) ((p₂.2 : ℝ) • p₂.1.1))
      _ ≤ C * ((1 + a) ^ (-(K₀ : ℝ)) * (1 + b) ^ (-(K₀ : ℝ))) := by gcongr
      _ = C * (1 + a) ^ (-(K₀ : ℝ)) * (1 + b) ^ (-(K₀ : ℝ)) := by ring
  have hstep2 : ∫ z : Spacetime d n, F z =
      ∫ p₁ : SphereX d × Ioi (0 : ℝ),
        ∫ p₂ : SphereY n × Ioi (0 : ℝ), G p₁ p₂ ∂(μSigY.prod νY) ∂(μSigX.prod νX) := by
    rw [hstep1, h_outer.2]
    refine integral_congr_ae (Eventually.of_forall fun p₁ ↦ ?_)
    have h_in := TauCeti.integrable_and_integral_eq_integral_prod_toSphere
      (μ := (volume : Measure (SpaceY n)))
      (fun η : SpaceY n ↦ F (mkXY ((p₁.2 : ℝ) • p₁.1.1) η)) (h_inner_int _)
    rw [hn_dim] at h_in
    exact h_in.2
  have hstep3 :
      (∫ p₁ : SphereX d × Ioi (0 : ℝ),
        ∫ p₂ : SphereY n × Ioi (0 : ℝ), G p₁ p₂ ∂(μSigY.prod νY) ∂(μSigX.prod νX)) =
      ∫ r₁ : Ioi (0 : ℝ), ∫ r₂ : Ioi (0 : ℝ),
        ∫ p : SigmaManifold d n, F (mkXY ((r₁ : ℝ) • p.1.1) ((r₂ : ℝ) • p.2.1)) ∂μSig ∂νY ∂νX := by
    let e1 : ((SphereX d × Ioi (0 : ℝ)) × (SphereY n × Ioi (0 : ℝ))) ≃ᵐ
        ((Ioi (0 : ℝ) × SphereX d) × (Ioi (0 : ℝ) × SphereY n)) :=
      MeasurableEquiv.prodComm.prodCongr MeasurableEquiv.prodComm
    let e2 : ((Ioi (0 : ℝ) × SphereX d) × (Ioi (0 : ℝ) × SphereY n)) ≃ᵐ
        (Ioi (0 : ℝ) × (SphereX d × (Ioi (0 : ℝ) × SphereY n))) :=
      MeasurableEquiv.prodAssoc
    let e3_in : (SphereX d × (Ioi (0 : ℝ) × SphereY n)) ≃ᵐ
        (Ioi (0 : ℝ) × (SphereX d × SphereY n)) :=
      ((MeasurableEquiv.prodAssoc.symm).trans
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _))).trans
        MeasurableEquiv.prodAssoc
    let e3 : (Ioi (0 : ℝ) × (SphereX d × (Ioi (0 : ℝ) × SphereY n))) ≃ᵐ
        (Ioi (0 : ℝ) × (Ioi (0 : ℝ) × (SphereX d × SphereY n))) :=
      (MeasurableEquiv.refl _).prodCongr e3_in
    let e_all := (e1.trans e2).trans e3
    have hmp_e1 : MeasurePreserving e1 ((μSigX.prod νX).prod (μSigY.prod νY))
        ((νX.prod μSigX).prod (νY.prod μSigY)) :=
      (Measure.measurePreserving_swap (μ := μSigX) (ν := νX)).prod
        (Measure.measurePreserving_swap (μ := μSigY) (ν := νY))
    have hmp_e2 : MeasurePreserving e2 ((νX.prod μSigX).prod (νY.prod μSigY))
        (νX.prod (μSigX.prod (νY.prod μSigY))) :=
      measurePreserving_prodAssoc νX μSigX (νY.prod μSigY)
    have hmp_e3in : MeasurePreserving e3_in (μSigX.prod (νY.prod μSigY)) (νY.prod μSig) :=
      (measurePreserving_prodAssoc νY μSigX μSigY).comp
        (((Measure.measurePreserving_swap (μ := μSigX) (ν := νY)).prod
          (MeasurePreserving.id μSigY)).comp
          (measurePreserving_prodAssoc μSigX νY μSigY).symm)
    have hmp_e3 : MeasurePreserving e3 (νX.prod (μSigX.prod (νY.prod μSigY)))
        (νX.prod (νY.prod μSig)) :=
      (MeasurePreserving.id νX).prod hmp_e3in
    have hmp_all : MeasurePreserving e_all ((μSigX.prod νX).prod (μSigY.prod νY))
        (νX.prod (νY.prod μSig)) :=
      hmp_e3.comp (hmp_e2.comp hmp_e1)
    let G' : Ioi (0 : ℝ) × (Ioi (0 : ℝ) × SigmaManifold d n) → ℂ := fun q ↦
      F (mkXY ((q.1 : ℝ) • q.2.2.1.1) ((q.2.1 : ℝ) • q.2.2.2.1))
    have hG'_eq : G' ∘ e_all = Function.uncurry G := by
      ext ⟨⟨ζ, r₁⟩, ⟨σ, r₂⟩⟩
      rfl
    have hG'_int : Integrable G' (νX.prod (νY.prod μSig)) := by
      rw [← hmp_all.integrable_comp_emb e_all.measurableEmbedding, hG'_eq]
      exact hG_int_prod
    have hG'_slice (r₁ : Ioi (0 : ℝ)) :
        Integrable (fun q : Ioi (0 : ℝ) × SigmaManifold d n ↦ G' (r₁, q)) (νY.prod μSig) := by
      have hp_swap := (Measure.measurePreserving_swap (μ := νY) (ν := μSig))
      have h_in := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
        (μ := (volume : Measure (SpaceY n)))
        (fun η : SpaceY n ↦ F (mkXY ((r₁ : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : SpaceX d)) η))
        (h_inner_int _)).1
      have hm : Measurable (fun q : Ioi (0 : ℝ) × SigmaManifold d n ↦ G' (r₁, q)) := by
        have hc1 : Continuous (fun q : Ioi (0 : ℝ) × SigmaManifold d n ↦
            (r₁ : ℝ) • q.2.1.1) :=
          (continuous_const : Continuous (fun _ : Ioi (0 : ℝ) × SigmaManifold d n ↦ (r₁ : ℝ))).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
        have hc2 : Continuous (fun q : Ioi (0 : ℝ) × SigmaManifold d n ↦
            (q.1 : ℝ) • q.2.2.1) :=
          (continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
        exact hF_meas.comp (continuous_mkXY.comp (hc1.prodMk hc2)).measurable
      let e_in : (Ioi (0 : ℝ) × SigmaManifold d n) ≃ᵐ (SphereX d × (SphereY n × Ioi (0 : ℝ))) :=
        (MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc
      have hmp_in : MeasurePreserving e_in (νY.prod μSig) (μSigX.prod (μSigY.prod νY)) :=
        (measurePreserving_prodAssoc μSigX μSigY νY).comp
          (Measure.measurePreserving_swap (μ := νY) (ν := μSig))
      have hdom_in : Integrable (fun q : Ioi (0 : ℝ) × SigmaManifold d n ↦
          (1 : ℝ) * (1 + ‖(q.1 : ℝ) • (q.2.2 : SpaceY n)‖ ^ 2) ^ (-(K₀ : ℝ)))
          (νY.prod μSig) := by
        have hcomp : (fun q : Ioi (0 : ℝ) × SigmaManifold d n ↦
            (1 : ℝ) * (1 + ‖(q.1 : ℝ) • (q.2.2 : SpaceY n)‖ ^ 2) ^ (-(K₀ : ℝ))) =
            (fun p : SphereX d × (SphereY n × Ioi (0 : ℝ)) ↦
              (1 : ℝ) * (1 + ‖(p.2.2 : ℝ) • (p.2.1 : SpaceY n)‖ ^ 2) ^ (-(K₀ : ℝ))) ∘ e_in := by
          ext ⟨r₂, ζ, σ⟩; rfl
        rw [hcomp, hmp_in.integrable_comp_emb e_in.measurableEmbedding]
        exact (integrable_const (1 : ℝ)).mul_prod hp₂_int
      refine (hdom_in.const_mul C).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ⟨r₂, ζ, σ⟩ ↦ ?_)
      have hnorm_le : 1 + ‖(r₂ : ℝ) • (σ : SpaceY n)‖ ^ 2 ≤
          1 + ‖mkXY ((r₁ : ℝ) • ζ.1) ((r₂ : ℝ) • σ.1)‖ ^ 2 := by
        rw [norm_sq_mkXY]; linarith [sq_nonneg ‖(r₁ : ℝ) • ζ.1‖]
      have hrpow_le : (1 + ‖mkXY ((r₁ : ℝ) • ζ.1) ((r₂ : ℝ) • σ.1)‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤
          (1 + ‖(r₂ : ℝ) • (σ : SpaceY n)‖ ^ 2) ^ (-(K₀ : ℝ)) := by
        have h1 : (1 + ‖mkXY ((r₁ : ℝ) • ζ.1) ((r₂ : ℝ) • σ.1)‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤
            (1 + ‖(r₂ : ℝ) • (σ : SpaceY n)‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_le
            (neg_nonpos.mpr (Nat.cast_nonneg _))
        have h2 : (1 + ‖(r₂ : ℝ) • (σ : SpaceY n)‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤
            (1 + ‖(r₂ : ℝ) • (σ : SpaceY n)‖ ^ 2) ^ (-(K₀ : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖(r₂ : ℝ) • σ.1‖]) ?_
          push_cast; linarith
        exact h1.trans h2
      have h_rhs : C * ((1 : ℝ) * (1 + ‖(r₂ : ℝ) • (σ : SpaceY n)‖ ^ 2) ^ (-(K₀ : ℝ))) =
          C * (1 + ‖(r₂ : ℝ) • (σ : SpaceY n)‖ ^ 2) ^ (-(K₀ : ℝ)) := by ring
      dsimp [G']
      rw [h_rhs]
      have hbd : ‖F (mkXY ((r₁ : ℝ) • ζ.1) ((r₂ : ℝ) • σ.1))‖ ≤
          C * (1 + ‖mkXY ((r₁ : ℝ) • ζ.1) ((r₂ : ℝ) • σ.1)‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) := by
        simpa [K₀] using hF_bd (mkXY ((r₁ : ℝ) • ζ.1) ((r₂ : ℝ) • σ.1))
      exact hbd.trans (mul_le_mul_of_nonneg_left hrpow_le hC_nn)
    have h_lhs : (∫ p₁ : SphereX d × Ioi (0 : ℝ),
        ∫ p₂ : SphereY n × Ioi (0 : ℝ), G p₁ p₂ ∂(μSigY.prod νY) ∂(μSigX.prod νX)) =
        ∫ q : (SphereX d × Ioi (0 : ℝ)) × (SphereY n × Ioi (0 : ℝ)),
          Function.uncurry G q ∂((μSigX.prod νX).prod (μSigY.prod νY)) :=
      (integral_prod _ hG_int_prod).symm
    have h_rhs : ∫ q : Ioi (0 : ℝ) × (Ioi (0 : ℝ) × SigmaManifold d n),
          G' q ∂(νX.prod (νY.prod μSig)) =
        ∫ r₁ : Ioi (0 : ℝ), ∫ r₂ : Ioi (0 : ℝ),
          ∫ p : SigmaManifold d n,
            F (mkXY ((r₁ : ℝ) • p.1.1) ((r₂ : ℝ) • p.2.1)) ∂μSig ∂νY ∂νX := by
      rw [integral_prod _ hG'_int]
      refine integral_congr_ae (Eventually.of_forall fun r₁ ↦ ?_)
      exact integral_prod (fun q : Ioi (0 : ℝ) × SigmaManifold d n ↦
        G' (r₁, q)) (hG'_slice r₁)
    rw [h_lhs, ← h_rhs, ← hmp_all.integral_comp e_all.measurableEmbedding]
    rfl
  rw [hstep2, hstep3]
  have h_in_y : ∀ r₁ : Ioi (0 : ℝ),
      (∫ r₂ : Ioi (0 : ℝ),
        ∫ p : SigmaManifold d n, F (mkXY ((r₁ : ℝ) • p.1.1) ((r₂ : ℝ) • p.2.1)) ∂μSig ∂νY) =
      ∫ r₂ in Ioi (0 : ℝ), r₂ ^ n •
        ∫ p : SigmaManifold d n, F (mkXY ((r₁ : ℝ) • p.1.1) (r₂ • p.2.1)) ∂μSig := fun r₁ ↦
    TauCeti.integral_volumeIoiPow n (fun r₂ : ℝ ↦
      ∫ p : SigmaManifold d n, F (mkXY ((r₁ : ℝ) • p.1.1) (r₂ • p.2.1)) ∂μSig)
  simp_rw [h_in_y]
  exact TauCeti.integral_volumeIoiPow d (fun r₁ : ℝ ↦
    ∫ r₂ in Ioi (0 : ℝ), r₂ ^ n •
      ∫ p : SigmaManifold d n, F (mkXY (r₁ • p.1.1) (r₂ • p.2.1)) ∂μSig)

private theorem tendsto_slabAvg_cone {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) (φ : 𝓢(Spacetime d n, ℂ)) :
    Tendsto (slabAvg v₀ φ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z : Spacetime d n, coneAmp v₀ z * φ z ∂(coneMeasure d n))) := by
  let μSigX : Measure (SphereX d) := (volume : Measure (SpaceX d)).toSphere
  let μSigY : Measure (SphereY n) := (volume : Measure (SpaceY n)).toSphere
  let μSig : Measure (SigmaManifold d n) := μSigX.prod μSigY
  let K₀ : ℕ := d + n + 2
  obtain ⟨B, hB_nn, hB⟩ := coneAmp_norm_bound v₀
  obtain ⟨M, hM_nn, hM⟩ := schwartz_norm_rpow_bound φ (2 * K₀)
  let H : ℝ → ℝ → ℂ := fun r₁ r₂ ↦
    ∫ p : SigmaManifold d n,
      coneAmp v₀ (mkXY (r₁ • p.1.1) (r₂ • p.2.1)) * φ (mkXY (r₁ • p.1.1) (r₂ • p.2.1)) ∂μSig
  have hH_cont : Continuous (Function.uncurry H) := by
    let Φ : (ℝ × ℝ) → SigmaManifold d n → ℂ := fun q p ↦
      coneAmp v₀ (mkXY (q.1 • p.1.1) (q.2 • p.2.1)) * φ (mkXY (q.1 • p.1.1) (q.2 • p.2.1))
    have hΦ_cont : Continuous (Function.uncurry Φ) := by
      have hmk : Continuous (fun a : (ℝ × ℝ) × SigmaManifold d n ↦
          mkXY (a.1.1 • a.2.1.1) (a.1.2 • a.2.2.1)) := by
        have hx : Continuous (fun a : (ℝ × ℝ) × SigmaManifold d n ↦ a.1.1 • a.2.1.1) :=
          (continuous_fst.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
        have hy : Continuous (fun a : (ℝ × ℝ) × SigmaManifold d n ↦ a.1.2 • a.2.2.1) :=
          (continuous_snd.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
        exact continuous_mkXY.comp (hx.prodMk hy)
      exact ((continuous_coneAmp v₀).comp hmk).mul (φ.continuous.comp hmk)
    have : IsFiniteMeasure μSig := inferInstance
    refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    refine continuousAt_of_dominated (bound := fun _ ↦ B * M) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun q ↦ Continuous.aestronglyMeasurable ?_
      exact hΦ_cont.comp (continuous_const.prodMk continuous_id)
    · refine Eventually.of_forall fun ⟨r₁, r₂⟩ ↦ Eventually.of_forall fun p ↦ ?_
      dsimp [Φ]
      rw [norm_mul]
      have h1 : (1 + ‖mkXY (r₁ • p.1.1) (r₂ • p.2.1)‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [sq_nonneg ‖mkXY (r₁ • p.1.1) (r₂ • p.2.1)‖])
          (neg_nonpos.mpr (Nat.cast_nonneg _))
      calc ‖coneAmp v₀ (mkXY (r₁ • p.1.1) (r₂ • p.2.1))‖ *
              ‖φ (mkXY (r₁ • p.1.1) (r₂ • p.2.1))‖
          ≤ B * (M * (1 + ‖mkXY (r₁ • p.1.1) (r₂ • p.2.1)‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ))) :=
            mul_le_mul (hB _) (hM _) (norm_nonneg _) hB_nn
        _ ≤ B * (M * 1) := by gcongr
        _ = B * M := by ring
    · refine Eventually.of_forall fun p ↦ ?_
      exact (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hH_bd (r₁ r₂ : ℝ) :
      ‖H r₁ r₂‖ ≤ μSig.real univ * (B * M) * (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) := by
    have : IsFiniteMeasure μSig := inferInstance
    refine (norm_integral_le_of_norm_le_const (C := (B * M) * (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)))
      (Eventually.of_forall fun p ↦ ?_)).trans_eq (by ring)
    rw [norm_mul]
    have hnorm_sq : 1 + r₁ ^ 2 ≤ 1 + ‖mkXY (r₁ • p.1.1) (r₂ • p.2.1)‖ ^ 2 := by
      rw [norm_sq_mkXY, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one, sq_abs]
      linarith [sq_nonneg ‖r₂ • p.2.1‖]
    have hrpow : (1 + ‖mkXY (r₁ • p.1.1) (r₂ • p.2.1)‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤
        (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_sq (neg_nonpos.mpr (Nat.cast_nonneg _))
    calc ‖coneAmp v₀ (mkXY (r₁ • p.1.1) (r₂ • p.2.1))‖ *
            ‖φ (mkXY (r₁ • p.1.1) (r₂ • p.2.1))‖
        ≤ B * (M * (1 + ‖mkXY (r₁ • p.1.1) (r₂ • p.2.1)‖ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ))) :=
          mul_le_mul (hB _) (hM _) (norm_nonneg _) hB_nn
      _ ≤ B * (M * (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ))) := by gcongr
      _ = B * M * (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) := by ring
  let F₂ : ℝ → ℝ → ℂ := fun ε r₁ ↦ ((r₁ ^ d : ℝ) : ℂ) * ((((2 * ε)⁻¹ : ℝ) : ℂ) *
    ∫ s in Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε) ∩ Ioi (0 : ℝ),
      (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s))
  have hslab_eq : ∀ ε : ℝ, 0 < ε →
      slabAvg v₀ φ ε = ∫ r₁ in Ioi (0 : ℝ), F₂ ε r₁ := by
    intro ε hε
    let g_eps : Spacetime d n → ℂ := fun z ↦
      {w : Spacetime d n | |upsilon w| < ε}.indicator (fun w ↦ coneAmp v₀ w * φ w) z
    have hg_meas : Measurable g_eps := by
      have hopen : IsOpen {w : Spacetime d n | |upsilon w| < ε} :=
        isOpen_lt contDiff_upsilon.continuous.abs continuous_const
      exact (((continuous_coneAmp v₀).mul φ.continuous).measurable).indicator hopen.measurableSet
    have hpol := integral_spacetime_polar_prod (d := d) (n := n) hg_meas (mul_nonneg hB_nn hM_nn)
      fun z ↦ by
        dsimp [g_eps]
        by_cases hz : |upsilon z| < ε
        · simp only [hz, Set.indicator_of_mem, mem_ofPred_eq, norm_mul]
          exact (mul_le_mul (hB z) (hM z) (norm_nonneg _) hB_nn).trans_eq (by ring)
        · rw [Set.indicator_of_notMem (by simpa using hz), norm_zero]; positivity
    dsimp [slabAvg]
    rw [hpol, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r₁ (hr₁ : 0 < r₁) ↦ ?_
    rw [Complex.real_smul]
    dsimp only [F₂]
    rw [mul_left_comm]
    congr 2
    have h_inner_eq : ∀ r₂ : ℝ, 0 < r₂ →
        ∫ p : SigmaManifold d n, g_eps (mkXY (r₁ • p.1.1) (r₂ • p.2.1)) ∂μSig =
          {u : ℝ | |r₁ ^ 2 - u| < ε}.indicator (fun _ ↦ H r₁ r₂) (r₂ ^ 2) := by
      intro r₂ hr₂
      have hups (p : SigmaManifold d n) :
          upsilon (mkXY (r₁ • p.1.1) (r₂ • p.2.1)) = r₁ ^ 2 - r₂ ^ 2 := by
        simp [norm_smul, norm_eq_of_mem_sphere]
      by_cases hmem : |r₁ ^ 2 - r₂ ^ 2| < ε
      · have hm₁ : ∀ p : SigmaManifold d n,
            mkXY (r₁ • p.1.1) (r₂ • p.2.1) ∈ {w : Spacetime d n | |upsilon w| < ε} :=
          fun p ↦ by rw [mem_ofPred_eq, hups]; exact hmem
        have hm₂ : r₂ ^ 2 ∈ {u : ℝ | |r₁ ^ 2 - u| < ε} := hmem
        rw [Set.indicator_of_mem hm₂]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ Set.indicator_of_mem (hm₁ p) _)
      · have hm₁ : ∀ p : SigmaManifold d n,
            mkXY (r₁ • p.1.1) (r₂ • p.2.1) ∉ {w : Spacetime d n | |upsilon w| < ε} :=
          fun p h ↦ hmem (by rw [← hups p]; exact h)
        have hm₂ : r₂ ^ 2 ∉ {u : ℝ | |r₁ ^ 2 - u| < ε} := hmem
        rw [Set.indicator_of_notMem hm₂]
        exact integral_eq_zero_of_ae (Eventually.of_forall fun p ↦
          Set.indicator_of_notMem (hm₁ p) _)
    have h_r₂_eq :
        ∫ r₂ in Ioi (0 : ℝ), r₂ ^ n •
          ∫ p : SigmaManifold d n, g_eps (mkXY (r₁ • p.1.1) (r₂ • p.2.1)) ∂μSig =
        ∫ r₂ in Ioi (0 : ℝ), r₂ ^ n •
          {u : ℝ | |r₁ ^ 2 - u| < ε}.indicator (fun _ ↦ H r₁ r₂) (r₂ ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun r₂ hr₂ ↦ congrArg (r₂ ^ n • ·) (h_inner_eq r₂ hr₂)
    rw [h_r₂_eq]
    let g_s : ℝ → ℂ := fun u ↦ {u' : ℝ | |r₁ ^ 2 - u'| < ε}.indicator
      (fun s ↦ (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s)) u
    have him : (fun r₂ : ℝ ↦ r₂ ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext s; constructor
      · rintro ⟨r₂, hr₂, rfl⟩; exact sq_pos_of_pos hr₂
      · intro hs; refine ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩
    have hf' : ∀ r₂ ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r₂) (Ioi 0) r₂ :=
      fun r₂ _ ↦ by simpa using (hasDerivAt_pow 2 r₂).hasDerivWithinAt
    have hf_inj : InjOn (fun x : ℝ ↦ x ^ 2) (Ioi (0 : ℝ)) := by
      intro x hx y hy hxy
      nlinarith [hx.out, hy.out]
    have h_ch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hf' hf_inj g_s
    rw [him] at h_ch
    have h_rhs :
        ∫ r₂ in Ioi (0 : ℝ), r₂ ^ n •
          {u : ℝ | |r₁ ^ 2 - u| < ε}.indicator (fun _ ↦ H r₁ r₂) (r₂ ^ 2) =
        ∫ r₂ in Ioi (0 : ℝ), |(2 : ℝ) * r₂| • g_s (r₂ ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r₂ (hr₂ : 0 < r₂) ↦ ?_
      dsimp [g_s]
      rw [abs_of_pos (mul_pos two_pos hr₂)]
      by_cases hmem : |r₁ ^ 2 - r₂ ^ 2| < ε
      · have hm' : r₂ ^ 2 ∈ {u : ℝ | |r₁ ^ 2 - u| < ε} := hmem
        rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm', Real.sqrt_sq hr₂.le]
        have hn1 : r₂ * r₂ ^ (n - 1) = r₂ ^ n := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          simp [pow_succ']
        calc ((r₂ ^ n : ℝ) : ℂ) * H r₁ r₂
            = (((2 * r₂) * ((1 / 2 : ℝ) * r₂ ^ (n - 1)) : ℝ) : ℂ) * H r₁ r₂ := by
              congr 2; linarith [hn1]
          _ = ((2 * r₂ : ℝ) : ℂ) *
                ((((1 / 2 : ℝ) * r₂ ^ (n - 1) : ℝ) : ℂ) * H r₁ r₂) := by
              push_cast; ring
      · have hm' : r₂ ^ 2 ∉ {u : ℝ | |r₁ ^ 2 - u| < ε} := hmem
        rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm', mul_zero, mul_zero]
    rw [h_rhs, ← h_ch]
    have h_set_ind : {u : ℝ | |r₁ ^ 2 - u| < ε} = Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε) := by
      ext u; rw [mem_ofPred_eq, abs_sub_lt_iff, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    have h_gs_eq : (fun u : ℝ ↦ g_s u) = (Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε)).indicator
        (fun s ↦ (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s)) := by
      ext u; dsimp [g_s]; rw [h_set_ind]
    rw [h_gs_eq, setIntegral_indicator measurableSet_Ioo, Set.inter_comm]
  have hslab_ev : slabAvg v₀ φ =ᶠ[𝓝[>] (0 : ℝ)] fun ε ↦ ∫ r₁ in Ioi (0 : ℝ), F₂ ε r₁ :=
    eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hslab_eq ε hε
  rw [tendsto_congr' hslab_ev]
  let B_dom : ℝ := (2 ^ (n - 1 : ℕ) : ℝ) * (μSig.real univ * (B * M))
  let bound : ℝ → ℝ := fun r₁ ↦ B_dom * (1 + r₁ ^ 2) ^ (-1 : ℝ)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    have heq : bound = fun r₁ : ℝ ↦ B_dom * (1 + r₁ ^ 2)⁻¹ := by
      ext r₁; dsimp [bound]; rw [Real.rpow_neg_one]
    rw [heq]
    exact (integrable_inv_one_add_sq.const_mul B_dom).restrict
  have hF₂_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F₂ ε) (volume.restrict (Ioi (0 : ℝ))) := by
    refine eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ ?_
    have hcont_r : ContinuousOn (fun r₁ : ℝ ↦
        ∫ s in Ioi (0 : ℝ), (Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε)).indicator
          (fun s ↦ (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s)) s)
        (Ioi (0 : ℝ)) := by
      intro r₀ (hr₀ : 0 < r₀)
      refine ContinuousAt.continuousWithinAt ?_
      let R_bd : ℝ := (r₀ + 1 / 2) ^ 2 + 1
      let C_bd : ℝ := (1 / 2 : ℝ) * (Real.sqrt R_bd) ^ (n - 1) * (μSig.real univ * (B * M))
      let g_loc : ℝ → ℝ → ℂ := fun r₁ s ↦ (Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε)).indicator
        (fun s ↦ (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s)) s
      let bd_s : ℝ → ℝ := (Ioc (0 : ℝ) R_bd).indicator (fun _ ↦ C_bd)
      have hbd_int : Integrable bd_s (volume.restrict (Ioi (0 : ℝ))) := by
        rw [integrable_indicator_iff measurableSet_Ioc]
        exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono_measure
          Measure.restrict_le_self
      refine continuousAt_of_dominated (bound := bd_s) ?_ ?_ hbd_int ?_
      · refine Eventually.of_forall fun r₁ ↦ ?_
        have hcont_in : Continuous (fun s : ℝ ↦
            (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s)) :=
          (Complex.continuous_ofReal.comp
            (continuous_const.mul (Real.continuous_sqrt.pow (n - 1)))).mul
            (hH_cont.comp (continuous_const.prodMk Real.continuous_sqrt))
        exact (hcont_in.measurable.indicator measurableSet_Ioo).aestronglyMeasurable
      · filter_upwards [isOpen_Ioo.mem_nhds
          (show r₀ ∈ Ioo (r₀ / 2) (r₀ + 1 / 2) by constructor <;> linarith)] with r₁ hr₁
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Eventually.of_forall fun s (hs : 0 < s) ↦ ?_
        dsimp [g_loc, bd_s]
        by_cases hmem : s ∈ Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε)
        · have hs_le : s ≤ R_bd := by
            have hr₁_sq : r₁ ^ 2 ≤ (r₀ + 1 / 2) ^ 2 := by
              have hr₁_pos : 0 < r₁ := lt_trans (half_pos hr₀) hr₁.1
              nlinarith [hr₀, hr₁.1, hr₁.2]
            dsimp [R_bd]
            linarith [hmem.2, hε.2]
          have hs_mem : s ∈ Ioc (0 : ℝ) R_bd := ⟨hs, hs_le⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hs_mem, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hsqrt_le : Real.sqrt s ≤ Real.sqrt R_bd := Real.sqrt_le_sqrt hs_le
          have hpow_le : (Real.sqrt s) ^ (n - 1) ≤ (Real.sqrt R_bd) ^ (n - 1) :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _
          have hH1 : (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg r₁])
              (neg_nonpos.mpr (Nat.cast_nonneg _))
          have hH_le : ‖H r₁ (Real.sqrt s)‖ ≤ μSig.real univ * (B * M) :=
            (hH_bd r₁ _).trans (by
              have : 0 ≤ μSig.real univ * (B * M) :=
                mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hB_nn hM_nn)
              nlinarith)
          dsimp [C_bd]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hH_le
            (norm_nonneg _) (by positivity)
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          by_cases hs_mem : s ∈ Ioc (0 : ℝ) R_bd
          · simp only [hs_mem, Set.indicator_of_mem]; dsimp [C_bd]
            exact mul_nonneg (by positivity)
              (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hB_nn hM_nn))
          · simp [hs_mem]
      · have hnull : ({r₀ ^ 2 - ε, r₀ ^ 2 + ε} : Set ℝ)ᶜ ∈
            ae (volume.restrict (Ioi (0 : ℝ))) := by
          rw [mem_ae_iff, compl_compl, Measure.restrict_apply
            ((measurableSet_singleton _).insert _)]
          exact measure_mono_null inter_subset_left
            (((Set.toFinite ({r₀ ^ 2 - ε, r₀ ^ 2 + ε} : Set ℝ))).measure_zero volume)
        filter_upwards [hnull] with s hs
        have hs1 : s ≠ r₀ ^ 2 - ε := fun h ↦ hs (Or.inl h)
        have hs2 : s ≠ r₀ ^ 2 + ε := fun h ↦ hs (Or.inr h)
        have hcont_g : Continuous (fun r₁ : ℝ ↦
            (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s)) :=
          continuous_const.mul (hH_cont.comp (continuous_id.prodMk continuous_const))
        have hc_sub : ContinuousAt (fun r₁ : ℝ ↦ r₁ ^ 2 - ε) r₀ := by fun_prop
        have hc_add : ContinuousAt (fun r₁ : ℝ ↦ r₁ ^ 2 + ε) r₀ := by fun_prop
        rcases lt_or_gt_of_ne hs1 with hlt1 | hgt1
        · have hlt1' : s < r₀ ^ 2 - ε := hlt1
          have hev : ∀ᶠ r₁ in 𝓝 r₀, s < r₁ ^ 2 - ε :=
            hc_sub.eventually (lt_mem_nhds hlt1')
          change ContinuousAt (fun x : ℝ ↦ (Ioo (x ^ 2 - ε) (x ^ 2 + ε)).indicator
            (fun s ↦ (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H x (Real.sqrt s)) s)
            r₀
          rw [ContinuousAt, Set.indicator_of_notMem (by rintro ⟨h1, _⟩; linarith)]
          refine tendsto_const_nhds.congr' (hev.mono fun r₁ hr₁' ↦ ?_)
          exact (Set.indicator_of_notMem (by rintro ⟨h1, _⟩; linarith) _).symm
        · rcases lt_or_gt_of_ne hs2 with hlt2 | hgt2
          · have hgt1' : r₀ ^ 2 - ε < s := hgt1
            have hlt2' : s < r₀ ^ 2 + ε := hlt2
            have hev : ∀ᶠ r₁ in 𝓝 r₀, r₁ ^ 2 - ε < s ∧ s < r₁ ^ 2 + ε :=
              (hc_sub.eventually (gt_mem_nhds hgt1')).and (hc_add.eventually (lt_mem_nhds hlt2'))
            change ContinuousAt (fun x : ℝ ↦ (Ioo (x ^ 2 - ε) (x ^ 2 + ε)).indicator
              (fun s ↦ (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H x (Real.sqrt s)) s)
              r₀
            rw [ContinuousAt, Set.indicator_of_mem (mem_Ioo.mpr ⟨hgt1', hlt2'⟩)]
            refine hcont_g.continuousAt.tendsto.congr' (hev.mono fun r₁ hr₁' ↦ ?_)
            dsimp only
            rw [Set.indicator_of_mem (show s ∈ Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε) from hr₁')]
          · have hgt2' : r₀ ^ 2 + ε < s := hgt2
            have hev : ∀ᶠ r₁ in 𝓝 r₀, r₁ ^ 2 + ε < s :=
              hc_add.eventually (gt_mem_nhds hgt2')
            change ContinuousAt (fun x : ℝ ↦ (Ioo (x ^ 2 - ε) (x ^ 2 + ε)).indicator
              (fun s ↦ (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H x (Real.sqrt s)) s)
              r₀
            rw [ContinuousAt, Set.indicator_of_notMem (by rintro ⟨_, h2⟩; linarith)]
            refine tendsto_const_nhds.congr' (hev.mono fun r₁ hr₁' ↦ ?_)
            exact (Set.indicator_of_notMem (by rintro ⟨_, h2⟩; linarith) _).symm
    have h_eq : F₂ ε =ᶠ[ae (volume.restrict (Ioi (0 : ℝ)))] fun r₁ ↦
        ((r₁ ^ d : ℝ) : ℂ) * ((((2 * ε)⁻¹ : ℝ) : ℂ) *
          ∫ s in Ioi (0 : ℝ), (Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε)).indicator
            (fun s ↦ (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s))
            s) := by
      refine Eventually.of_forall fun r₁ ↦ ?_
      dsimp [F₂]
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_comm]
    have h_meas1 : AEStronglyMeasurable (fun r₁ : ℝ ↦
        ((r₁ ^ d : ℝ) : ℂ) * ((((2 * ε)⁻¹ : ℝ) : ℂ) *
          ∫ s in Ioi (0 : ℝ), (Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε)).indicator
            (fun s ↦ (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s))
            s)) (volume.restrict (Ioi (0 : ℝ))) :=
      ((Complex.continuous_ofReal.comp (continuous_id.pow d)).aestronglyMeasurable).mul
        ((hcont_r.aestronglyMeasurable measurableSet_Ioi).const_mul _)
    exact h_meas1.congr h_eq.symm
  have hF₂_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ r₁ ∂(volume.restrict (Ioi (0 : ℝ))), ‖F₂ ε r₁‖ ≤ bound r₁ := by
    refine eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun r₁ (hr₁ : 0 < r₁) ↦ ?_
    let S : Set ℝ := Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε) ∩ Ioi (0 : ℝ)
    let C_s : ℝ := (1 / 2 : ℝ) * (r₁ + 1) ^ (n - 1) *
      (μSig.real univ * (B * M) * (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)))
    have hC_s_nn : 0 ≤ C_s := by
      dsimp [C_s]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by positivity) _))
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hB_nn hM_nn))
          (Real.rpow_nonneg (by positivity) _))
    have hint_le : ‖∫ s in S,
        (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s)‖ ≤
        volume.real S * C_s := by
      have hS_fin : volume S < ⊤ :=
        (measure_mono inter_subset_left).trans_lt
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      refine (norm_setIntegral_le_of_norm_le_const hS_fin fun s hs ↦ ?_).trans_eq (mul_comm _ _)
      have hs_lt : s < (r₁ + 1) ^ 2 := by
        have h1 : r₁ ^ 2 + ε < r₁ ^ 2 + 2 * r₁ + 1 := by linarith [hε.2, hr₁]
        linarith [hs.1.2]
      have hsqrt_le : Real.sqrt s ≤ r₁ + 1 :=
        (Real.sqrt_le_sqrt hs_lt.le).trans_eq (Real.sqrt_sq (by linarith))
      have hpow_le : (Real.sqrt s) ^ (n - 1) ≤ (r₁ + 1) ^ (n - 1) :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      dsimp [C_s]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (hH_bd r₁ _)
        (norm_nonneg _) (by positivity)
    have hvol_le : volume.real S ≤ 2 * ε := by
      have h1 : volume S ≤ volume (Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε)) := measure_mono inter_subset_left
      have h2 := ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) h1
      change volume.real S ≤ volume.real (Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε)) at h2
      rw [Real.volume_real_Ioo_of_le (by linarith [hε.1])] at h2
      exact h2.trans_eq (by ring)
    have hF₂_norm : ‖F₂ ε r₁‖ ≤
        r₁ ^ d * ((2 * ε)⁻¹ * (2 * ε * C_s)) := by
      dsimp [F₂]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hr₁.le d),
        Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le hε.1.le))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (hint_le.trans (mul_le_mul_of_nonneg_right hvol_le hC_s_nn))
          (inv_nonneg.mpr (mul_nonneg two_pos.le hε.1.le)))
        (pow_nonneg hr₁.le d)
    have hcancel : (2 * ε)⁻¹ * (2 * ε * C_s) = C_s := by
      field_simp [hε.1.ne']
    rw [hcancel] at hF₂_norm
    refine hF₂_norm.trans ?_
    have hr1_le : r₁ ≤ 1 + r₁ ^ 2 := by nlinarith [sq_nonneg (r₁ - 1 / 2)]
    have hr1p_le : r₁ + 1 ≤ 2 * (1 + r₁ ^ 2) := by nlinarith [sq_nonneg (r₁ - 1 / 2)]
    have hpow_d : r₁ ^ d ≤ (1 + r₁ ^ 2) ^ d := pow_le_pow_left₀ hr₁.le hr1_le d
    have hpow_n : (r₁ + 1) ^ (n - 1) ≤ (2 ^ (n - 1 : ℕ) : ℝ) * (1 + r₁ ^ 2) ^ (n - 1) := by
      calc (r₁ + 1) ^ (n - 1) ≤ (2 * (1 + r₁ ^ 2)) ^ (n - 1) :=
            pow_le_pow_left₀ (by positivity) hr1p_le _
        _ = (2 ^ (n - 1 : ℕ) : ℝ) * (1 + r₁ ^ 2) ^ (n - 1) := by rw [mul_pow]
    have hpow_comb : (1 + r₁ ^ 2) ^ d * (1 + r₁ ^ 2) ^ (n - 1) *
        (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤ (1 + r₁ ^ 2) ^ (-1 : ℝ) := by
      have hpos1 : 0 < 1 + r₁ ^ 2 := by positivity
      have hge1 : 1 ≤ 1 + r₁ ^ 2 := le_add_of_nonneg_right (sq_nonneg r₁)
      rw [← pow_add, ← Real.rpow_natCast (1 + r₁ ^ 2), ← Real.rpow_add hpos1]
      refine Real.rpow_le_rpow_of_exponent_le hge1 ?_
      have hle : d + (n - 1) + 1 ≤ 2 * K₀ := by dsimp [K₀]; omega
      have hleR : ((d + (n - 1) : ℕ) : ℝ) + 1 ≤ ((2 * K₀ : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have h12 : (1 / 2 : ℝ) * (r₁ ^ d * (r₁ + 1) ^ (n - 1) * (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ))) ≤
        (2 ^ (n - 1 : ℕ) : ℝ) * (1 + r₁ ^ 2) ^ (-1 : ℝ) := by
      have hpos1 : 0 ≤ (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) := Real.rpow_nonneg (by positivity) _
      calc (1 / 2 : ℝ) * (r₁ ^ d * (r₁ + 1) ^ (n - 1) * (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)))
          ≤ 1 * (r₁ ^ d * (r₁ + 1) ^ (n - 1) * (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ))) := by
            gcongr; norm_num
        _ = r₁ ^ d * (r₁ + 1) ^ (n - 1) * (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) := one_mul _
        _ ≤ (1 + r₁ ^ 2) ^ d * ((2 ^ (n - 1 : ℕ) : ℝ) * (1 + r₁ ^ 2) ^ (n - 1)) *
              (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) := by gcongr
        _ = (2 ^ (n - 1 : ℕ) : ℝ) *
              ((1 + r₁ ^ 2) ^ d * (1 + r₁ ^ 2) ^ (n - 1) *
                (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ))) := by ring
        _ ≤ (2 ^ (n - 1 : ℕ) : ℝ) * (1 + r₁ ^ 2) ^ (-1 : ℝ) := by gcongr
    dsimp [C_s, bound, B_dom]
    calc r₁ ^ d * ((1 / 2 : ℝ) * (r₁ + 1) ^ (n - 1) *
            (μSig.real univ * (B * M) * (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ))))
        = (μSig.real univ * (B * M)) *
            ((1 / 2 : ℝ) * (r₁ ^ d * (r₁ + 1) ^ (n - 1) *
              (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)))) := by ring
      _ ≤ (μSig.real univ * (B * M)) * ((2 ^ (n - 1 : ℕ) : ℝ) * (1 + r₁ ^ 2) ^ (-1 : ℝ)) := by
            have h0 : 0 ≤ μSig.real univ * (B * M) :=
              mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hB_nn hM_nn)
            exact mul_le_mul_of_nonneg_left h12 h0
      _ = (2 ^ (n - 1 : ℕ) : ℝ) * (μSig.real univ * (B * M)) * (1 + r₁ ^ 2) ^ (-1 : ℝ) := by ring
  have hF₂_lim : ∀ᵐ r₁ ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun ε ↦ F₂ ε r₁) (𝓝[>] (0 : ℝ))
        (𝓝 ((((1 / 2 : ℝ) * r₁ ^ (d + n - 1) : ℝ) : ℂ) *
          ∫ p : SigmaManifold d n,
            coneAmp v₀ (coneParam p.1 p.2 r₁) * φ (coneParam p.1 p.2 r₁) ∂μSig)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun r₁ (hr₁ : 0 < r₁) ↦ ?_
    let g_H : ℝ → ℂ := fun s ↦
      (((1 / 2 : ℝ) * (Real.sqrt s) ^ (n - 1) : ℝ) : ℂ) * H r₁ (Real.sqrt s)
    have hg_H_cont : Continuous g_H :=
      (Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_sqrt.pow (n - 1)))).mul
        (hH_cont.comp (continuous_const.prodMk Real.continuous_sqrt))
    let I_u (ε : ℝ) : ℂ := ∫ u in Ioc (-1 : ℝ) 1, g_H (r₁ ^ 2 + ε * u)
    have h_ev_eq : (fun ε : ℝ ↦ F₂ ε r₁) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε ↦ ((r₁ ^ d * (2⁻¹ : ℝ) : ℝ) : ℂ) * I_u ε := by
      refine eventually_of_mem (Ioo_mem_nhdsGT (half_pos (sq_pos_of_pos hr₁))) fun ε hε ↦ ?_
      have hsub : Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε) ⊆ Ioi (0 : ℝ) := fun s hs ↦ by
        rw [mem_Ioi]
        linarith [sq_pos_of_pos hr₁, (mem_Ioo.mp hε).2, (mem_Ioo.mp hs).1]
      have hinter : Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε) ∩ Ioi (0 : ℝ) =
          Ioo (r₁ ^ 2 - ε) (r₁ ^ 2 + ε) := inter_eq_left.mpr hsub
      have h_ch := intervalIntegral.smul_integral_comp_add_mul
        (f := g_H) (d := r₁ ^ 2) (c := ε) (a := -1) (b := 1)
      have hlim_a : r₁ ^ 2 + ε * (-1) = r₁ ^ 2 - ε := by ring
      have hlim_b : r₁ ^ 2 + ε * 1 = r₁ ^ 2 + ε := by ring
      rw [hlim_a, hlim_b] at h_ch
      dsimp [F₂, I_u]
      rw [hinter, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hε.1]), ← h_ch,
        intervalIntegral.integral_of_le (by norm_num), Complex.real_smul]
      have hc_eq : ((r₁ ^ d : ℝ) : ℂ) * ((((2 * ε)⁻¹ : ℝ) : ℂ) * ((ε : ℂ) * I_u ε)) =
          ((r₁ ^ d * (2⁻¹ : ℝ) : ℝ) : ℂ) * I_u ε := by
        have he_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.1.ne'
        push_cast
        field_simp [he_ne]
      exact hc_eq
    have hI_lim : Tendsto I_u (𝓝[>] (0 : ℝ)) (𝓝 (∫ _u in Ioc (-1 : ℝ) 1, g_H (r₁ ^ 2))) := by
      let bd_u : ℝ := (1 / 2 : ℝ) * (Real.sqrt (3 * r₁ ^ 2 / 2)) ^ (n - 1) *
        (μSig.real univ * (B * M))
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ bd_u) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · refine Eventually.of_forall fun ε ↦ Continuous.aestronglyMeasurable ?_
        exact hg_H_cont.comp (continuous_const.add (continuous_const.mul continuous_id))
      · refine eventually_of_mem (Ioo_mem_nhdsGT (half_pos (sq_pos_of_pos hr₁))) fun ε hε ↦ ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun u hu ↦ ?_
        have hs_le : r₁ ^ 2 + ε * u ≤ 3 * r₁ ^ 2 / 2 := by
          nlinarith [hε.1, hε.2, hu.1, hu.2]
        have hsqrt_le : Real.sqrt (r₁ ^ 2 + ε * u) ≤ Real.sqrt (3 * r₁ ^ 2 / 2) :=
          Real.sqrt_le_sqrt hs_le
        have hpow_le : (Real.sqrt (r₁ ^ 2 + ε * u)) ^ (n - 1) ≤
            (Real.sqrt (3 * r₁ ^ 2 / 2)) ^ (n - 1) :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _
        have hH1 : (1 + r₁ ^ 2) ^ (-((2 * K₀ : ℕ) : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg r₁])
            (neg_nonpos.mpr (Nat.cast_nonneg _))
        have hH_le : ‖H r₁ (Real.sqrt (r₁ ^ 2 + ε * u))‖ ≤ μSig.real univ * (B * M) :=
          (hH_bd r₁ _).trans (by
            have : 0 ≤ μSig.real univ * (B * M) :=
              mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hB_nn hM_nn)
            nlinarith)
        dsimp [g_H, bd_u]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hH_le
          (norm_nonneg _) (by positivity)
      · refine Eventually.of_forall fun u ↦ ?_
        have hcont : Continuous (fun ε : ℝ ↦ g_H (r₁ ^ 2 + ε * u)) :=
          hg_H_cont.comp (continuous_const.add (continuous_id.mul continuous_const))
        have h0 : g_H (r₁ ^ 2 + (0 : ℝ) * u) = g_H (r₁ ^ 2) := by simp
        simpa only [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    have hI_val : ∫ _u in Ioc (-1 : ℝ) 1, g_H (r₁ ^ 2) = (2 : ℂ) * g_H (r₁ ^ 2) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), Complex.real_smul]
      norm_num
    have h_target : ((r₁ ^ d * (2⁻¹ : ℝ) : ℝ) : ℂ) * ((2 : ℂ) * g_H (r₁ ^ 2)) =
        (((1 / 2 : ℝ) * r₁ ^ (d + n - 1) : ℝ) : ℂ) *
          ∫ p : SigmaManifold d n,
            coneAmp v₀ (coneParam p.1 p.2 r₁) * φ (coneParam p.1 p.2 r₁) ∂μSig := by
      dsimp [g_H]
      rw [Real.sqrt_sq hr₁.le]
      have hd_sub : r₁ ^ d * r₁ ^ (n - 1) = r₁ ^ (d + n - 1) := by
        rw [← pow_add]; congr 1; omega
      have hH_eq : H r₁ r₁ = ∫ p : SigmaManifold d n,
          coneAmp v₀ (coneParam p.1 p.2 r₁) * φ (coneParam p.1 p.2 r₁) ∂μSig := by
        dsimp [H]
        simp_rw [coneParam_def]
      rw [hH_eq]
      calc ((r₁ ^ d * (2⁻¹ : ℝ) : ℝ) : ℂ) *
            ((2 : ℂ) * ((((1 / 2 : ℝ) * r₁ ^ (n - 1) : ℝ) : ℂ) *
              ∫ p : SigmaManifold d n,
                coneAmp v₀ (coneParam p.1 p.2 r₁) * φ (coneParam p.1 p.2 r₁) ∂μSig))
          = (((1 / 2 : ℝ) * (r₁ ^ d * r₁ ^ (n - 1)) : ℝ) : ℂ) *
              ∫ p : SigmaManifold d n,
                coneAmp v₀ (coneParam p.1 p.2 r₁) * φ (coneParam p.1 p.2 r₁) ∂μSig := by
            push_cast; ring
        _ = _ := by rw [hd_sub]
    rw [hI_val] at hI_lim
    refine Tendsto.congr' h_ev_eq.symm ?_
    rw [← h_target]
    exact (tendsto_const_nhds (x := ((r₁ ^ d * (2⁻¹ : ℝ) : ℝ) : ℂ))).mul hI_lim
  rw [integral_coneMeasure_eq (coneAmp_integrable_coneMeasure v₀ φ)]
  exact tendsto_integral_filter_of_dominated_convergence bound hF₂_meas hF₂_bd hbound_int hF₂_lim

/-- **Section 3 surface-measure Fourier representation**:
for $d, n \ge 1$, $v_0 \in \mathcal{S}(\mathbb{R}^{N+1}, \mathbb{C})$, and
$\varphi \in \mathcal{S}(\mathbb{R}^{N+2}, \mathbb{C})$,
$\langle \widehat{U_{v_0}}, \varphi \rangle = \int_{\mathcal{C}} (a \varphi)(\xi, \eta)\,
dS_{\xi, \eta}$. -/
theorem generalizedFourier_charSolTemperedDist {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) (φ : 𝓢(Spacetime d n, ℂ)) :
    generalizedFourier (charSolTemperedDist (v₀.toLp 2)) φ =
      ∫ z : Spacetime d n, coneAmp v₀ z * φ z ∂(coneMeasure d n) :=
  tendsto_nhds_unique (tendsto_slabAvg_slice v₀ φ) (tendsto_slabAvg_cone hd hn v₀ φ)

end Papers.arxiv_2605_05839

end
