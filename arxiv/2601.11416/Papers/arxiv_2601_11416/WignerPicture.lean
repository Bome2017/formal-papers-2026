module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Ponomarenko, Morteza Hajati,
   "Wigner picture of partially coherent accelerating beams", arXiv:2601.11416 (v1),
   https://arxiv.org/abs/2601.11416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudodifferentialHyperbolic.WignerQuantization
public import PaperLib.Analysis.SpecialFunctions.AiryWigner
public import Papers.arxiv_2601_11416.AcceleratingModes
public import Papers.arxiv_2601_11416.ParaxialEvolution

import PaperLib.Analysis.Pseudodifferential.WeylIdentities
import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Statistical Operator, Cross-Spectral Density, and Airy WDF (Equations 9–14, 16)

This module formalizes the statistical operator $\hat{W}(z)$, cross-spectral density (CSD),
Wigner distribution function (WDF), bridge to `TauCeti.Symbol.wignerTau (1 / 2)`, paraxial
free-space shear law, and coherent Airy eigenmode WDF from Equations (9)–(12), (14), and (16) of
S. A. Ponomarenko and M. Hajati, *Wigner picture of partially coherent accelerating beams*,
`arXiv:2601.11416v1`, together with the Case-1 disproof of the literal prefactor $2^{-1/3}$ printed
in Eq. (14).

## Main declarations

* `Papers.arxiv_2601_11416.measureCSD`, `Papers.arxiv_2601_11416.accelCSD`,
  `Papers.arxiv_2601_11416.discreteCSD`, `Papers.arxiv_2601_11416.statOpPairing`:
  accelerating beam CSD (Eq. 10), measure unification, discrete pseudo-modes, and statistical
  operator pairing $\langle u | \hat{W}(z) | v \rangle$ (Eq. 9).
* `Papers.arxiv_2601_11416.wdfOfCSD`,
  `Papers.arxiv_2601_11416.wdfOfPure_eq_wignerTau`,
  `Papers.arxiv_2601_11416.wdfOfSchwartz_paraxialSchwartz`: WDF (Eqs. 11–12), identification
  with canonical `TauCeti.Symbol.wignerTau (1 / 2)`, and free-space shear law (Eq. 16).
* `Papers.arxiv_2601_11416.airyBeamWigner`,
  `Papers.arxiv_2601_11416.wdf_airyBeam_eq`,
  `Papers.arxiv_2601_11416.literal_eq14_airyWigner_false`: exact coherent Airy WDF
  $2^{1/3}\mathrm{Ai}(2X + k^2)$ (repaired Eq. 14) and disproof of literal $2^{-1/3}$.

## Source correspondence

* `Wigner_picture_of_partially_coherent_accelerating_beams.tex`:
  - Eq. (9) (, line 95) – Eq. (10) (line 99) & line 101 discrete spectrum:
    `statOpPairing`, `statOpPairing_eq_integral_braKet`, `accelCSD`, `discreteCSD`, `measureCSD`.
  - Eqs. (11)–(12) (lines 105, 109): `wdfOfCSD`, `comCoord`, `diffCoord`,
    `wdfOfPure_eq_wignerTau`.
  - Eq. (14) (, line 117): `airyBeamWigner`, `wdf_airyBeam_eq`,
    `literalAiryBeamWigner`, `literal_eq14_airyWigner_false`.
  - Eq. (16) (, line 127): `wdfOfSchwartz_paraxialSchwartz`.

## Formalization Notes

* Eq. (14) ( at line 117 of
  `Wigner_picture_of_partially_coherent_accelerating_beams.tex`, `arXiv:2601.11416v1`) prints
  the prefactor $2^{-1/3}$, whereas exact integration gives $2^{1/3}$ (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped FourierTransform SchwartzMap RealInnerProductSpace Topology

namespace Papers.arxiv_2601_11416

/-! ### 1. Airy Beam Bounds, Cross-Spectral Density, and Statistical Operator (Eqs. 9–10) -/

/-- Global uniform norm bound for the propagating accelerating Airy eigenmodes `airyBeam`. -/
theorem exists_norm_airyBeam_le : ∃ C > 0, ∀ ε x z : ℝ, ‖airyBeam ε x z‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := Real.exists_abs_airyAi_le
  refine ⟨C, hC, fun ε x z ↦ ?_⟩
  rw [airyBeam_def, norm_mul, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    one_mul, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs, airyEigenfunction_def]
  exact hbd _

@[fun_prop]
theorem continuous_airyBeam_eps (x z : ℝ) : Continuous (fun ε : ℝ ↦ airyBeam ε x z) := by
  simp_rw [airyBeam_def, airyEigenfunction_def]
  fun_prop

@[fun_prop]
theorem continuous_airyBeam_x (ε z : ℝ) : Continuous (fun x : ℝ ↦ airyBeam ε x z) := by
  simp_rw [airyBeam_def, airyEigenfunction_def]
  fun_prop

private lemma continuous_airyBeam_uncurry (z : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ airyBeam q.1 q.2 z) := by
  simp_rw [airyBeam_def, airyEigenfunction_def]
  fun_prop

/-- General Borel-measure cross-spectral density built from coherent Airy eigenmodes. -/
def measureCSD (μ : Measure ℝ) (x₁ x₂ z : ℝ) : ℂ :=
  ∫ ε : ℝ, starRingEnd ℂ (airyBeam ε x₁ z) * airyBeam ε x₂ z ∂μ

theorem measureCSD_def (μ : Measure ℝ) (x₁ x₂ z : ℝ) :
    measureCSD μ x₁ x₂ z = ∫ ε : ℝ, starRingEnd ℂ (airyBeam ε x₁ z) * airyBeam ε x₂ z ∂μ := by
  rfl

/-- Hermitian symmetry of `measureCSD`. -/
theorem starRingEnd_measureCSD (μ : Measure ℝ) (x₁ x₂ z : ℝ) :
    starRingEnd ℂ (measureCSD μ x₁ x₂ z) = measureCSD μ x₂ x₁ z := by
  rw [measureCSD_def, measureCSD_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
  simp only [map_mul, starRingEnd_self_apply, mul_comm]

/-- Cross-spectral density `W(x₁, x₂, z) = ∫ p(ε) Ψ_ε*(x₁, z) Ψ_ε(x₂, z) dε` of a partially
coherent accelerating beam with noise spectrum `p` (Eq. 10). -/
def accelCSD (p : ℝ → ℝ) (x₁ x₂ z : ℝ) : ℂ :=
  ∫ ε : ℝ, (p ε : ℂ) * (starRingEnd ℂ (airyBeam ε x₁ z) * airyBeam ε x₂ z)

theorem accelCSD_def (p : ℝ → ℝ) (x₁ x₂ z : ℝ) :
    accelCSD p x₁ x₂ z =
      ∫ ε : ℝ, (p ε : ℂ) * (starRingEnd ℂ (airyBeam ε x₁ z) * airyBeam ε x₂ z) := by
  rfl

/-- Hermitian symmetry of `accelCSD`. -/
theorem starRingEnd_accelCSD (p : ℝ → ℝ) (x₁ x₂ z : ℝ) :
    starRingEnd ℂ (accelCSD p x₁ x₂ z) = accelCSD p x₂ x₁ z := by
  rw [accelCSD_def, accelCSD_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply, mul_comm]

/-- Continuous-spectrum `accelCSD` with nonnegative `p` coincides with `measureCSD` for the
density measure `p(ε) dε`. -/
theorem accelCSD_eq_measureCSD {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ ε, 0 ≤ p ε)
    (x₁ x₂ z : ℝ) :
    accelCSD p x₁ x₂ z =
      measureCSD (volume.withDensity (fun ε ↦ ENNReal.ofReal (p ε))) x₁ x₂ z := by
  rw [measureCSD_def,
    integral_withDensity_eq_integral_toReal_smul (f := fun ε ↦ ENNReal.ofReal (p ε))
      (ENNReal.measurable_ofReal.comp hp_meas) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    accelCSD_def]
  refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp_nonneg ε), Complex.real_smul]

/-- Discrete-spectrum pseudo-mode cross-spectral density
`∑' n, w n * Ψ_{ε_n}^*(x₁, z) Ψ_{ε_n}(x₂, z)` for `p(ε) = ∑_n p_n δ(ε - ε_n)` (line 101). -/
def discreteCSD (w εs : ℕ → ℝ) (x₁ x₂ z : ℝ) : ℂ :=
  ∑' n : ℕ, (w n : ℂ) * (starRingEnd ℂ (airyBeam (εs n) x₁ z) * airyBeam (εs n) x₂ z)

theorem discreteCSD_def (w εs : ℕ → ℝ) (x₁ x₂ z : ℝ) :
    discreteCSD w εs x₁ x₂ z =
      ∑' n : ℕ, (w n : ℂ) * (starRingEnd ℂ (airyBeam (εs n) x₁ z) * airyBeam (εs n) x₂ z) := by
  rfl

/-- Discrete pseudo-mode `discreteCSD` coincides with `measureCSD` for the atomic Dirac series
measure `∑_n w_n δ_{ε_n}`. -/
theorem discreteCSD_eq_measureCSD {w εs : ℕ → ℝ} (hw_nonneg : ∀ n, 0 ≤ w n)
    (hw_sum : Summable w) (x₁ x₂ z : ℝ) :
    discreteCSD w εs x₁ x₂ z =
      measureCSD (Measure.sum (fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (εs n)))
        x₁ x₂ z := by
  let f : ℝ → ℂ := fun ε ↦ starRingEnd ℂ (airyBeam ε x₁ z) * airyBeam ε x₂ z
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_airyBeam_le
  have hf_meas : Measurable f :=
    ((Complex.continuous_conj.comp (continuous_airyBeam_eps x₁ z)).mul
      (continuous_airyBeam_eps x₂ z)).measurable
  have hfin : ∀ n : ℕ, Integrable f (ENNReal.ofReal (w n) • Measure.dirac (εs n)) := fun n ↦ by
    refine ((integrable_const (C ^ 2) :
      Integrable (fun _ : ℝ ↦ C ^ 2) (Measure.dirac (εs n))).smul_measure
        ENNReal.ofReal_lt_top.ne).mono' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun ε ↦ ?_)
    dsimp only [f]
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (hC ε x₁ z) (hC ε x₂ z) (norm_nonneg _) hC_pos.le
  have hnorm_sum :
      Summable (fun n : ℕ ↦ ∫ ε : ℝ, ‖f ε‖ ∂(ENNReal.ofReal (w n) • Measure.dirac (εs n))) := by
    refine (hw_sum.mul_left (C ^ 2)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nonneg n), smul_eq_mul]
    dsimp only [f]
    rw [norm_mul, Complex.norm_conj, sq]
    calc w n * (‖airyBeam (εs n) x₁ z‖ * ‖airyBeam (εs n) x₂ z‖)
        ≤ w n * (C * C) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hC _ x₁ z) (hC _ x₂ z) (norm_nonneg _) hC_pos.le) (hw_nonneg n)
      _ = C * C * w n := mul_comm _ _
  have hf_int : Integrable f
      (Measure.sum (fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (εs n))) :=
    integrable_sum_measure hfin hnorm_sum
  rw [measureCSD_def, integral_sum_measure hf_int, discreteCSD_def]
  refine tsum_congr fun n ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nonneg n), Complex.real_smul]

/-- Sesquilinear pairing `⟨u | Ŵ(z) | v⟩` of the statistical operator `Ŵ(z)` (Eq. 9) on
Schwartz test functions `u, v : 𝓢(ℝ, ℂ)`. -/
def statOpPairing (p : ℝ → ℝ) (z : ℝ) (u v : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ x₁ : ℝ, ∫ x₂ : ℝ, starRingEnd ℂ (u x₁) * accelCSD p x₁ x₂ z * v x₂

theorem statOpPairing_def (p : ℝ → ℝ) (z : ℝ) (u v : 𝓢(ℝ, ℂ)) :
    statOpPairing p z u v =
      ∫ x₁ : ℝ, ∫ x₂ : ℝ, starRingEnd ℂ (u x₁) * accelCSD p x₁ x₂ z * v x₂ := by
  rfl

/-- Realization of Eq. (9): for any `p ∈ L¹(ℝ)`, the statistical operator pairing
with kernel `accelCSD p` equals the spectral integral `∫ p(ε) ⟨u | Ψ_ε(z)⟩ ⟨Ψ_ε(z) | v⟩ dε`. -/
theorem statOpPairing_eq_integral_braKet {p : ℝ → ℝ} (hp : Integrable p) (z : ℝ)
    (u v : 𝓢(ℝ, ℂ)) :
    statOpPairing p z u v =
      ∫ ε : ℝ, (p ε : ℂ) *
        ((∫ x₁ : ℝ, starRingEnd ℂ (u x₁) * starRingEnd ℂ (airyBeam ε x₁ z)) *
          (∫ x₂ : ℝ, airyBeam ε x₂ z * v x₂)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_airyBeam_le
  let G : ℝ → ℝ → ℝ → ℂ := fun x₁ x₂ ε ↦
    starRingEnd ℂ (u x₁) * ((p ε : ℂ) * (starRingEnd ℂ (airyBeam ε x₁ z) *
      airyBeam ε x₂ z)) * v x₂
  have hb_le (ε x₁ x₂ : ℝ) : ‖airyBeam ε x₁ z‖ * ‖airyBeam ε x₂ z‖ ≤ C ^ 2 := by
    rw [sq]
    exact mul_le_mul (hC ε x₁ z) (hC ε x₂ z) (norm_nonneg _) hC_pos.le
  have hm_u : AEStronglyMeasurable (fun x₁ : ℝ ↦ starRingEnd ℂ (u x₁)) volume :=
    (Complex.continuous_conj.comp u.continuous).aestronglyMeasurable
  have hm_v : AEStronglyMeasurable (fun x₂ : ℝ ↦ v x₂) volume := v.continuous.aestronglyMeasurable
  have hm_p : AEStronglyMeasurable (fun ε : ℝ ↦ (p ε : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hp.aestronglyMeasurable
  have h_x2_ε (x₁ : ℝ) : Integrable (fun q : ℝ × ℝ ↦ G x₁ q.1 q.2) (volume.prod volume) := by
    refine ((v.integrable (μ := volume)).norm.mul_prod
      (hp.norm.const_mul (‖u x₁‖ * C ^ 2))).mono' ?_ (Eventually.of_forall fun ⟨x₂, ε⟩ ↦ ?_)
    · have hm_b1 : Continuous (fun q : ℝ × ℝ ↦ starRingEnd ℂ (airyBeam q.2 x₁ z)) :=
        Complex.continuous_conj.comp ((continuous_airyBeam_eps x₁ z).comp continuous_snd)
      have hm_b2 : Continuous (fun q : ℝ × ℝ ↦ airyBeam q.2 q.1 z) :=
        (continuous_airyBeam_uncurry z).comp (continuous_snd.prodMk continuous_fst)
      exact (aestronglyMeasurable_const.mul ((hm_p.comp_snd).mul
        (hm_b1.aestronglyMeasurable.mul hm_b2.aestronglyMeasurable))).mul hm_v.comp_fst
    · dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
        Complex.norm_real, Real.norm_eq_abs]
      have hb := hb_le ε x₁ x₂
      calc ‖u x₁‖ * (|p ε| * (‖airyBeam ε x₁ z‖ * ‖airyBeam ε x₂ z‖)) * ‖v x₂‖
          ≤ ‖u x₁‖ * (|p ε| * C ^ 2) * ‖v x₂‖ := by gcongr
        _ = ‖v x₂‖ * (‖u x₁‖ * C ^ 2 * |p ε|) := by ring
  have h1 : statOpPairing p z u v = ∫ x₁ : ℝ, ∫ x₂ : ℝ, ∫ ε : ℝ, G x₁ x₂ ε := by
    rw [statOpPairing_def]
    refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun x₂ ↦ ?_)
    dsimp only [G]
    rw [accelCSD_def]
    simp_rw [← integral_const_mul, ← integral_mul_const]
  have h2 : (∫ x₁ : ℝ, ∫ x₂ : ℝ, ∫ ε : ℝ, G x₁ x₂ ε) =
      ∫ x₁ : ℝ, ∫ ε : ℝ, ∫ x₂ : ℝ, G x₁ x₂ ε := by
    refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_)
    exact integral_integral_swap (h_x2_ε x₁)
  let K : (ℝ × ℝ) × ℝ → ℂ := fun q ↦ G q.1.1 q.2 q.1.2
  have hK_meas : AEStronglyMeasurable K ((volume.prod volume).prod volume) := by
    have hm_b1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ starRingEnd ℂ (airyBeam q.1.2 q.1.1 z)) :=
      Complex.continuous_conj.comp
        ((continuous_airyBeam_uncurry z).comp (continuous_fst.snd.prodMk continuous_fst.fst))
    have hm_b2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ airyBeam q.1.2 q.2 z) :=
      (continuous_airyBeam_uncurry z).comp (continuous_fst.snd.prodMk continuous_snd)
    exact ((hm_u.comp_fst.comp_fst).mul ((hm_p.comp_snd.comp_fst).mul
      (hm_b1.aestronglyMeasurable.mul hm_b2.aestronglyMeasurable))).mul hm_v.comp_snd
  have hK_dom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ (‖u q.1.1‖ * |p q.1.2|) * (C ^ 2 * ‖v q.2‖))
      ((volume.prod volume).prod volume) :=
    ((u.integrable (μ := volume)).norm.mul_prod hp.norm).mul_prod
      ((v.integrable (μ := volume)).norm.const_mul (C ^ 2))
  have hK_int : Integrable K ((volume.prod volume).prod volume) := by
    refine hK_dom.mono' hK_meas (Eventually.of_forall fun ⟨⟨x₁, ε⟩, x₂⟩ ↦ ?_)
    dsimp only [K, G]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
      Complex.norm_real, Real.norm_eq_abs]
    have hb := hb_le ε x₁ x₂
    calc ‖u x₁‖ * (|p ε| * (‖airyBeam ε x₁ z‖ * ‖airyBeam ε x₂ z‖)) * ‖v x₂‖
        ≤ ‖u x₁‖ * (|p ε| * C ^ 2) * ‖v x₂‖ := by gcongr
      _ = ‖u x₁‖ * |p ε| * (C ^ 2 * ‖v x₂‖) := by ring
  have h_ε_x1_x2 : (∫ x₁ : ℝ, ∫ ε : ℝ, ∫ x₂ : ℝ, G x₁ x₂ ε) =
      ∫ ε : ℝ, ∫ x₁ : ℝ, ∫ x₂ : ℝ, G x₁ x₂ ε :=
    integral_integral_swap (f := fun x₁ ε ↦ ∫ x₂ : ℝ, G x₁ x₂ ε) hK_int.integral_prod_left
  rw [h1, h2, h_ε_x1_x2]
  refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
  have hid (x₁ x₂ : ℝ) : G x₁ x₂ ε =
      (p ε : ℂ) * ((starRingEnd ℂ (u x₁) * starRingEnd ℂ (airyBeam ε x₁ z)) *
        (airyBeam ε x₂ z * v x₂)) := by dsimp only [G]; ring
  simp_rw [hid, integral_const_mul, integral_mul_const]

/-! ### 2. Wigner Distribution Function and Bridge to `TauCeti.Symbol.wignerTau` (Eqs. 11–12, 16) -/

/-- Center-of-mass coordinate `X = (x₁ + x₂) / 2` (Eq. 12). -/
def comCoord (x₁ x₂ : ℝ) : ℝ := (x₁ + x₂) / 2

/-- Difference coordinate `x = x₂ - x₁` (Eq. 12). -/
def diffCoord (x₁ x₂ : ℝ) : ℝ := x₂ - x₁

@[simp]
theorem comCoord_sub_half_diffCoord (x₁ x₂ : ℝ) :
    comCoord x₁ x₂ - diffCoord x₁ x₂ / 2 = x₁ := by
  dsimp only [comCoord, diffCoord]; ring

@[simp]
theorem comCoord_add_half_diffCoord (x₁ x₂ : ℝ) :
    comCoord x₁ x₂ + diffCoord x₁ x₂ / 2 = x₂ := by
  dsimp only [comCoord, diffCoord]; ring

@[simp]
theorem comCoord_split (X x : ℝ) : comCoord (X - x / 2) (X + x / 2) = X := by
  dsimp only [comCoord]; ring

@[simp]
theorem diffCoord_split (X x : ℝ) : diffCoord (X - x / 2) (X + x / 2) = x := by
  dsimp only [diffCoord]; ring

/-- Wigner distribution function `W(X, k, z) = ∫ W(X - x/2, X + x/2, z) exp(-i k x) dx` associated
with a cross-spectral density `W` (Eq. 11). -/
def wdfOfCSD (W : ℝ → ℝ → ℝ → ℂ) (X k z : ℝ) : ℂ :=
  ∫ x : ℝ, W (X - x / 2) (X + x / 2) z * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))

theorem wdfOfCSD_def (W : ℝ → ℝ → ℝ → ℂ) (X k z : ℝ) :
    wdfOfCSD W X k z =
      ∫ x : ℝ, W (X - x / 2) (X + x / 2) z * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
  rfl

/-- Canonical 1D linear isometric equivalence `ℝ ≃ₗᵢ[ℝ] TauCeti.CoordinateSpace 1`. -/
def coordSpace1Equiv : ℝ ≃ₗᵢ[ℝ] TauCeti.CoordinateSpace 1 where
  toFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  invFun y := y.ofLp 0
  left_inv _ := rfl
  right_inv y := by
    ext i
    fin_cases i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' r := by
    simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl

@[simp]
theorem coordSpace1Equiv_apply (r : ℝ) (i : Fin 1) : (coordSpace1Equiv r).ofLp i = r := by
  dsimp only [coordSpace1Equiv]
  rfl

@[simp]
theorem coordSpace1Equiv_symm_apply (y : TauCeti.CoordinateSpace 1) :
    coordSpace1Equiv.symm y = y.ofLp 0 := by
  dsimp only [coordSpace1Equiv]
  rfl

theorem coordSpace1Equiv_inner (a b : ℝ) :
    ⟪coordSpace1Equiv a, coordSpace1Equiv b⟫ = a * b := by
  simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
    coordSpace1Equiv_apply, mul_comm]

/-- `coordSpace1Equiv` preserves Lebesgue volume between `ℝ` and `TauCeti.CoordinateSpace 1`. -/
theorem measurePreserving_coordSpace1Equiv :
    MeasurePreserving coordSpace1Equiv (volume : Measure ℝ)
      (volume : Measure (TauCeti.CoordinateSpace 1)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
      (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have h2 := (PiLp.volume_preserving_toLp (Fin 1)).comp h1
  have heq : (coordSpace1Equiv : ℝ → TauCeti.CoordinateSpace 1) =
      WithLp.toLp 2 ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext r i
    rw [coordSpace1Equiv_apply]
    rfl
  rwa [← heq] at h2

/-- Canonical lift of a Schwartz function `𝓢(ℝ, ℂ)` to `𝓢(TauCeti.CoordinateSpace 1, ℂ)`. -/
def schwartzToCoordSpace : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(TauCeti.CoordinateSpace 1, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coordSpace1Equiv.symm.toContinuousLinearEquiv

@[simp]
theorem schwartzToCoordSpace_apply (u : 𝓢(ℝ, ℂ)) (y : TauCeti.CoordinateSpace 1) :
    schwartzToCoordSpace u y = u (y.ofLp 0) := by
  dsimp only [schwartzToCoordSpace]
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  exact congrArg u (coordSpace1Equiv_symm_apply y)

theorem fourier_schwartzToCoordSpace_apply (u : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (schwartzToCoordSpace u) (coordSpace1Equiv ξ) = 𝓕 u ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have hcomp := (measurePreserving_coordSpace1Equiv.integral_comp
    coordSpace1Equiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y : TauCeti.CoordinateSpace 1 ↦
      𝐞 (-inner ℝ y (coordSpace1Equiv ξ)) • schwartzToCoordSpace u y)).symm
  rw [hcomp]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_def]
  rw [coordSpace1Equiv_inner, schwartzToCoordSpace_apply, RCLike.inner_apply, conj_trivial,
    mul_comm x ξ]
  rfl

/-- Bridge from Eq. (11) `wdfOfCSD` of a pure Schwartz state to `TauCeti.Symbol.wignerTau (1 / 2)`
at spatial coordinate `X` and Fourier coordinate `k / (2π)`. -/
theorem wdfOfPure_eq_wignerTau (u : 𝓢(ℝ, ℂ)) (X k : ℝ) :
    wdfOfCSD (fun x₁ x₂ _ ↦ starRingEnd ℂ (u x₁) * u x₂) X k 0 =
      TauCeti.Symbol.wignerTau (1 / 2) (schwartzToCoordSpace u) (schwartzToCoordSpace u)
        (TauCeti.Symbol.phaseJoin 1
          (coordSpace1Equiv X, coordSpace1Equiv (k / (2 * Real.pi)))) := by
  rw [TauCeti.Symbol.wignerTau_def, TauCeti.Symbol.phaseFst_phaseJoin,
    TauCeti.Symbol.phaseSnd_phaseJoin]
  have hcomp := (measurePreserving_coordSpace1Equiv.integral_comp
    coordSpace1Equiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun t : TauCeti.CoordinateSpace 1 ↦
      (𝐞 (-⟪t, coordSpace1Equiv (k / (2 * Real.pi))⟫) : ℂ) *
        (schwartzToCoordSpace u (coordSpace1Equiv X + (1 / 2 : ℝ) • t) *
          starRingEnd ℂ (schwartzToCoordSpace u
            (coordSpace1Equiv X - (1 - 1 / 2 : ℝ) • t))))).symm
  rw [hcomp, wdfOfCSD_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_def]
  have h1 : (coordSpace1Equiv X + (1 / 2 : ℝ) • coordSpace1Equiv x).ofLp 0 = X + x / 2 := by
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : (coordSpace1Equiv X - (1 - 1 / 2 : ℝ) • coordSpace1Equiv x).ofLp 0 = X - x / 2 := by
    simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [schwartzToCoordSpace_apply, schwartzToCoordSpace_apply, h1, h2, coordSpace1Equiv_inner,
    Real.fourierChar_apply]
  have hexp :
      Complex.exp (((2 * Real.pi * -(x * (k / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [hexp]
  ring

/-- The WDF of any pure Schwartz state is real-valued (`im = 0`), via
`TauCeti.Symbol.im_wignerHalf_self`. -/
theorem im_wdfOfPure_eq_zero (u : 𝓢(ℝ, ℂ)) (X k : ℝ) :
    (wdfOfCSD (fun x₁ x₂ _ ↦ starRingEnd ℂ (u x₁) * u x₂) X k 0).im = 0 := by
  rw [wdfOfPure_eq_wignerTau]
  exact TauCeti.Symbol.im_wignerHalf_self _ _

/-- **Free-space phase-space shear of the WDF (Eq. 16)** for any paraxial Schwartz wave packet:
`W(X, k, z) = W(X - k z, k, 0)`, via `TauCeti.Symbol.wignerHalf_eq_fourier_integral`. -/
theorem wdfOfSchwartz_paraxialSchwartz (u₀ : 𝓢(ℝ, ℂ)) (X k z : ℝ) :
    wdfOfCSD (fun x₁ x₂ t ↦ starRingEnd ℂ (paraxialSchwartz t u₀ x₁) *
        paraxialSchwartz t u₀ x₂) X k z =
      wdfOfCSD (fun x₁ x₂ t ↦ starRingEnd ℂ (paraxialSchwartz t u₀ x₁) *
        paraxialSchwartz t u₀ x₂) (X - k * z) k 0 := by
  have h_lhs : wdfOfCSD (fun x₁ x₂ t ↦ starRingEnd ℂ (paraxialSchwartz t u₀ x₁) *
        paraxialSchwartz t u₀ x₂) X k z =
      wdfOfCSD (fun x₁ x₂ _ ↦ starRingEnd ℂ (paraxialSchwartz z u₀ x₁) *
        paraxialSchwartz z u₀ x₂) X k 0 := rfl
  have h_rhs : wdfOfCSD (fun x₁ x₂ t ↦ starRingEnd ℂ (paraxialSchwartz t u₀ x₁) *
        paraxialSchwartz t u₀ x₂) (X - k * z) k 0 =
      wdfOfCSD (fun x₁ x₂ _ ↦ starRingEnd ℂ (u₀ x₁) * u₀ x₂) (X - k * z) k 0 := by
    rw [wdfOfCSD_def, wdfOfCSD_def]
    simp_rw [paraxialSchwartz_zero]
  rw [h_lhs, h_rhs, wdfOfPure_eq_wignerTau, wdfOfPure_eq_wignerTau,
    PaperLib.wignerHalf_eq_fourier_integral, PaperLib.wignerHalf_eq_fourier_integral]
  simp only [TauCeti.Symbol.phaseFst_phaseJoin, TauCeti.Symbol.phaseSnd_phaseJoin]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  let s : ℝ := t.ofLp 0
  have ht : t = coordSpace1Equiv s := by
    ext i
    fin_cases i
    rfl
  rw [ht]
  have hp1 : coordSpace1Equiv (k / (2 * Real.pi)) + (1 / 2 : ℝ) • coordSpace1Equiv s =
      coordSpace1Equiv (k / (2 * Real.pi) + s / 2) := by
    ext i; fin_cases i; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hp2 : coordSpace1Equiv (k / (2 * Real.pi)) - (1 / 2 : ℝ) • coordSpace1Equiv s =
      coordSpace1Equiv (k / (2 * Real.pi) - s / 2) := by
    ext i; fin_cases i; simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hp1, hp2, fourier_schwartzToCoordSpace_apply, fourier_schwartzToCoordSpace_apply,
    fourier_schwartzToCoordSpace_apply, fourier_schwartzToCoordSpace_apply,
    fourier_paraxialSchwartz_apply, fourier_paraxialSchwartz_apply,
    coordSpace1Equiv_inner, coordSpace1Equiv_inner]
  have hphase : paraxialPhase z (k / (2 * Real.pi) + s / 2) *
      starRingEnd ℂ (paraxialPhase z (k / (2 * Real.pi) - s / 2)) =
      Complex.exp (((-(2 * Real.pi * s * (k * z)) : ℝ) : ℂ) * Complex.I) := by
    rw [paraxialPhase_apply, paraxialPhase_apply, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [← Complex.exp_add]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  have hchar : (𝐞 (s * X) : ℂ) *
      Complex.exp (((-(2 * Real.pi * s * (k * z)) : ℝ) : ℂ) * Complex.I) =
      (𝐞 (s * (X - k * z)) : ℂ) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc (𝐞 (s * X) : ℂ) *
        (paraxialPhase z (k / (2 * Real.pi) + s / 2) * 𝓕 u₀ (k / (2 * Real.pi) + s / 2) *
          starRingEnd ℂ (paraxialPhase z (k / (2 * Real.pi) - s / 2) *
            𝓕 u₀ (k / (2 * Real.pi) - s / 2)))
      = ((𝐞 (s * X) : ℂ) * (paraxialPhase z (k / (2 * Real.pi) + s / 2) *
          starRingEnd ℂ (paraxialPhase z (k / (2 * Real.pi) - s / 2)))) *
          (𝓕 u₀ (k / (2 * Real.pi) + s / 2) *
            starRingEnd ℂ (𝓕 u₀ (k / (2 * Real.pi) - s / 2))) := by
        rw [map_mul (starRingEnd ℂ)]; ring
    _ = (𝐞 (s * (X - k * z)) : ℂ) *
          (𝓕 u₀ (k / (2 * Real.pi) + s / 2) *
            starRingEnd ℂ (𝓕 u₀ (k / (2 * Real.pi) - s / 2))) := by
        rw [hphase, hchar]

/-! ### 3. Coherent Airy Eigenmode WDF and Case-1 Eq. (14) Disproof -/

/-- Repaired Eq. (14) coherent Airy beam Wigner distribution:
`W_Ai(X, k) = 2^(1 / 3) * Ai(2 X + k²)`. -/
def airyBeamWigner (X k : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 3 : ℝ) * Real.airyAi (2 * X + k ^ 2)

theorem airyBeamWigner_def (X k : ℝ) :
    airyBeamWigner X k = (2 : ℝ) ^ (1 / 3 : ℝ) * Real.airyAi (2 * X + k ^ 2) := by
  rfl

@[fun_prop]
theorem continuous_airyBeamWigner : Continuous (fun q : ℝ × ℝ ↦ airyBeamWigner q.1 q.2) := by
  unfold airyBeamWigner
  exact continuous_const.mul (Real.continuous_airyAi.comp (by fun_prop))

theorem airyBeamWigner_drift_eq (ε X k z : ℝ) :
    airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z) =
      (2 : ℝ) ^ (1 / 3 : ℝ) * Real.airyAi (2 * X + k ^ 2 - 2 * k * z - 2 * ε) := by
  rw [airyBeamWigner_def]
  congr 2
  ring

private lemma two_rpow_one_third_mul_two_third :
    (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 := by
  rw [← Real.rpow_add two_pos]
  norm_num

private lemma two_rpow_two_third_mul_neg_one_third :
    (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-1 / 3 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [← Real.rpow_add two_pos]
  norm_num

private lemma two_rpow_neg_four_third_mul_sq :
    (2 : ℝ) ^ (-4 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = 1 := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_add two_pos]
  norm_num

/-- Algebraic reduction of the Airy eigenmode Wigner integrand to the shifted Airy product times
the relative-momentum phase factor `exp(-i (k - z) x)`. -/
theorem airyBeam_wigner_integrand_eq (ε X k z x : ℝ) :
    (starRingEnd ℂ (airyBeam ε (X - x / 2) z) * airyBeam ε (X + x / 2) z) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) =
      ((Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (X - z ^ 2 / 2 - ε) -
          (2 : ℝ) ^ (1 / 3 : ℝ) * (x / 2)) *
        Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (X - z ^ 2 / 2 - ε) +
          (2 : ℝ) ^ (1 / 3 : ℝ) * (x / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((k - z : ℝ) : ℂ) * (x : ℂ)) := by
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let a : ℝ := c * (X - z ^ 2 / 2 - ε)
  rw [airyBeam_def, airyBeam_def]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg,
    airyEigenfunction_def]
  have hphase : (Complex.exp (-(((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(((z * (X - x / 2) : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(((-(ε * z) : ℝ) : ℂ) * Complex.I))) *
      (Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((z * (X + x / 2) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(ε * z) : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) =
      Complex.exp (-Complex.I * ((k - z : ℝ) : ℂ) * (x : ℂ)) := by
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ha1 : c * (X - x / 2 - z ^ 2 / 2 - ε) = a - c * (x / 2) := by dsimp [a]; ring
  have ha2 : c * (X + x / 2 - z ^ 2 / 2 - ε) = a + c * (x / 2) := by dsimp [a]; ring
  rw [ha1, ha2]
  calc (Complex.exp (-(((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-(((z * (X - x / 2) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-(((-(ε * z) : ℝ) : ℂ) * Complex.I)) * (Real.airyAi (a - c * (x / 2)) : ℂ)) *
        (Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((z * (X + x / 2) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(ε * z) : ℝ) : ℂ) * Complex.I) * (Real.airyAi (a + c * (x / 2)) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
      = ((Complex.exp (-(((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-(((z * (X - x / 2) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-(((-(ε * z) : ℝ) : ℂ) * Complex.I))) *
          (Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((z * (X + x / 2) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(ε * z) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) *
          ((Real.airyAi (a - c * (x / 2)) * Real.airyAi (a + c * (x / 2)) : ℝ) : ℂ) := by
        push_cast; ring
    _ = ((Real.airyAi (a - c * (x / 2)) * Real.airyAi (a + c * (x / 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((k - z : ℝ) : ℂ) * (x : ℂ)) := by
        rw [hphase, mul_comm]

/-- Pointwise norm of an Airy eigenmode Wigner cross-product equals the product of real Airy
amplitudes. -/
theorem norm_airyBeam_wigner_integrand_eq (ε X k z x : ℝ) :
    ‖(starRingEnd ℂ (airyBeam ε (X - x / 2) z) * airyBeam ε (X + x / 2) z) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))‖ =
      |Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (X - z ^ 2 / 2 - ε) -
          (2 : ℝ) ^ (1 / 3 : ℝ) * (x / 2)) *
        Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (X - z ^ 2 / 2 - ε) +
          (2 : ℝ) ^ (1 / 3 : ℝ) * (x / 2))| := by
  rw [airyBeam_wigner_integrand_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp (-Complex.I * ((k - z : ℝ) : ℂ) * (x : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((k - z : ℝ) : ℂ) * (x : ℂ) = (((-((k - z) * x) : ℝ) : ℂ) * Complex.I)
      by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, mul_one]

/-- Exact WDF of a propagating coherent Airy eigenmode `airyBeam ε` (repaired Eq. 14). -/
theorem wdf_airyBeam_eq (ε X k z : ℝ) :
    wdfOfCSD (fun x₁ x₂ t ↦ starRingEnd ℂ (airyBeam ε x₁ t) * airyBeam ε x₂ t) X k z =
      (airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z) : ℂ) := by
  rw [wdfOfCSD_def]
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let d : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hd_pos : 0 < d := by positivity
  let a : ℝ := c * (X - z ^ 2 / 2 - ε)
  have hid : (fun x : ℝ ↦
      (starRingEnd ℂ (airyBeam ε (X - x / 2) z) * airyBeam ε (X + x / 2) z) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦
        ((Real.airyAi (a - c * (x / 2)) * Real.airyAi (a + c * (x / 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((k - z : ℝ) : ℂ) * (x : ℂ)) :=
    funext fun x ↦ airyBeam_wigner_integrand_eq ε X k z x
  rw [hid]
  have hscale := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ ((Real.airyAi (a - c * (x / 2)) * Real.airyAi (a + c * (x / 2)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((k - z : ℝ) : ℂ) * (x : ℂ))) d
  rw [abs_of_pos (inv_pos.mpr hd_pos), Complex.real_smul, Complex.ofReal_inv] at hscale
  have hmul := congrArg ((d : ℂ) * ·) hscale
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd_pos.ne'), one_mul] at hmul
  rw [← hmul]
  have hsub : (∫ t : ℝ,
      ((Real.airyAi (a - c * (d * t / 2)) * Real.airyAi (a + c * (d * t / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((k - z : ℝ) : ℂ) * ((d * t : ℝ) : ℂ))) =
      ∫ t : ℝ, ((Real.airyAi (a - t) * Real.airyAi (a + t) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((d * (k - z) : ℝ) : ℂ) * (t : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hcd : c * (d * t / 2) = t := by
      calc c * (d * t / 2) = (c * d) / 2 * t := by ring
        _ = 2 / 2 * t := by rw [two_rpow_one_third_mul_two_third]
        _ = t := by ring
    rw [hcd]
    congr 2
    push_cast; ring
  rw [hsub, Real.integral_airyAi_sub_mul_airyAi_add_exp a (d * (k - z))]
  have harg : d * a + (2 : ℝ) ^ (-4 / 3 : ℝ) * (d * (k - z)) ^ 2 =
      2 * (X - z ^ 2 / 2 - ε) + (k - z) ^ 2 := by
    dsimp only [a]
    calc d * (c * (X - z ^ 2 / 2 - ε)) + (2 : ℝ) ^ (-4 / 3 : ℝ) * (d * (k - z)) ^ 2
        = (c * d) * (X - z ^ 2 / 2 - ε) + ((2 : ℝ) ^ (-4 / 3 : ℝ) * d ^ 2) * (k - z) ^ 2 := by
          ring
      _ = 2 * (X - z ^ 2 / 2 - ε) + 1 * (k - z) ^ 2 := by
          rw [two_rpow_one_third_mul_two_third, two_rpow_neg_four_third_mul_sq]
      _ = 2 * (X - z ^ 2 / 2 - ε) + (k - z) ^ 2 := by ring
  rw [← Complex.ofReal_mul, ← mul_assoc, two_rpow_two_third_mul_neg_one_third, harg,
    airyBeamWigner_def]

/-- Literal Eq. (14) formula printed in the paper with prefactor `2^(-1/3)`. -/
def literalAiryBeamWigner (X k : ℝ) : ℝ :=
  (2 : ℝ) ^ (-1 / 3 : ℝ) * Real.airyAi (2 * X + k ^ 2)

/-- **Case-1 disproof of literal Eq. (14)**: the prefactor `2^(-1/3)` printed
in Eq. (14) disagrees with the exact coherent Airy WDF at `(ε, X, k, z) = (0, 0, 0, 0)`. -/
theorem literal_eq14_airyWigner_false :
    wdfOfCSD (fun x₁ x₂ t ↦ starRingEnd ℂ (airyBeam 0 x₁ t) * airyBeam 0 x₂ t) 0 0 0 ≠
      (literalAiryBeamWigner 0 0 : ℂ) := by
  rw [wdf_airyBeam_eq, airyBeamWigner_def, literalAiryBeamWigner]
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, mul_zero, add_zero, ne_eq]
  intro h
  have hre := Complex.ofReal_injective h
  have hAi0 : 0 < Real.airyAi 0 := Real.airyAi_pos_of_nonneg le_rfl
  have hpow : (2 : ℝ) ^ (-1 / 3 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  linarith [mul_lt_mul_of_pos_right hpow hAi0]

end Papers.arxiv_2601_11416
