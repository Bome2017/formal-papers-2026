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

public import Papers.arxiv_2601_11416.WignerPicture

import PaperLib.Analysis.SpecialFunctions.AiryLaplace
import PaperLib.Analysis.SpecialFunctions.AiryWigner
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General Accelerating WDF, Finite-Power Truncation, and Marginals (Eqs. 13, 15–19)

This module builds on `Papers.arxiv_2601_11416.WignerPicture` to establish the general
accelerating beam Wigner distribution function (Eq. 13), the discrete pseudo-mode WDF series
(line 101), the general free-space shear law (Eq. 16), finite-power momentum-space cutoff beams
(Eqs. 15, 17), the momentum marginal $2^{-2/3} f_a(k)$ (Eq. 18), and the spatial intensity marginal
(Eq. 19) of S. A. Ponomarenko and M. Hajati,
*Wigner picture of partially coherent accelerating beams*, `arXiv:2601.11416v1`.

## Main declarations

* `Papers.arxiv_2601_11416.accelWigner`, `Papers.arxiv_2601_11416.wdf_accelCSD_eq`,
  `Papers.arxiv_2601_11416.im_wdf_accelCSD_eq_zero`,
  `Papers.arxiv_2601_11416.wdf_discreteCSD_eq`: general accelerating WDF (Eq. 13), reality,
  and discrete pseudo-mode WDF representation.
* `Papers.arxiv_2601_11416.accelWigner_shear`,
  `Papers.arxiv_2601_11416.finitePowerWigner`,
  `Papers.arxiv_2601_11416.finitePowerWigner_eq_shear`: phase-space shear evolution (Eq. 16)
  and finite-power accelerating WDF evolution law (Eqs. 15, 17).
* `Papers.arxiv_2601_11416.tendsto_momentumMarginal_airyBeamWigner`,
  `Papers.arxiv_2601_11416.tendsto_momentumMarginal_finitePowerWigner`,
  `Papers.arxiv_2601_11416.intensityMarginal`,
  `Papers.arxiv_2601_11416.integrable_finitePowerWigner_k`: momentum marginal $2^{-2/3} f(k)$
  (Eq. 18) and intensity marginal $I(X, z)$ (Eq. 19).

## Source correspondence

* `Wigner_picture_of_partially_coherent_accelerating_beams.tex`:
  - Eq. (13) (, line 113) & line 101 discrete spectrum: `accelWigner`,
    `wdf_accelCSD_eq`, `im_wdf_accelCSD_eq_zero`, `wdf_discreteCSD_eq`.
  - Eqs. (15)–(19) (, , , ,
    lines 123–141): `finitePowerWigner`, `accelWigner_shear`, `finitePowerWigner_zero`,
    `finitePowerWigner_eq_shear`, `tendsto_momentumMarginal_finitePowerWigner`,
    `intensityMarginal`, `integrable_finitePowerWigner_k`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Eqs. 4, 8, and 14).
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped Topology

namespace Papers.arxiv_2601_11416

/-! ### 1. General Accelerating WDF and Discrete Pseudo-Mode WDF (Eqs. 13, 16) -/

/-- General WDF of a partially coherent accelerating beam with noise spectrum `p` (Eq. 13):
`W(X, k, z) = ∫ p(ε) W_Ai(X - z²/2 - ε, k - z) dε`. -/
def accelWigner (p : ℝ → ℝ) (X k z : ℝ) : ℝ :=
  ∫ ε : ℝ, p ε * airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z)

theorem accelWigner_def (p : ℝ → ℝ) (X k z : ℝ) :
    accelWigner p X k z =
      ∫ ε : ℝ, p ε * airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z) := by
  rfl

private lemma two_rpow_one_third_mul_two_third' :
    (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 := by
  rw [← Real.rpow_add two_pos]
  norm_num

private lemma integrable_airyAi_wigner_x (a : ℝ) :
    Integrable (fun x : ℝ ↦
      |Real.airyAi (a - (2 : ℝ) ^ (1 / 3 : ℝ) * (x / 2)) *
        Real.airyAi (a + (2 : ℝ) ^ (1 / 3 : ℝ) * (x / 2))|) := by
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hcomp := (integrable_comp_mul_left_iff
    (fun t : ℝ ↦ |Real.airyAi (a - t) * Real.airyAi (a + t)|)
    (by positivity : (2⁻¹ : ℝ) * c ≠ 0)).mpr
      (Real.integrable_airyAi_sub_mul_airyAi_add a).norm
  refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Real.norm_eq_abs, c]
  congr 2 <;> ring

private lemma integral_airyAi_wigner_abs_eq (a : ℝ) :
    ∫ x : ℝ, |Real.airyAi (a - (2 : ℝ) ^ (1 / 3 : ℝ) * (x / 2)) *
        Real.airyAi (a + (2 : ℝ) ^ (1 / 3 : ℝ) * (x / 2))| =
      (2 : ℝ) ^ (2 / 3 : ℝ) * ∫ t : ℝ, |Real.airyAi (a - t) * Real.airyAi (a + t)| := by
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let d : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hd_pos : 0 < d := by positivity
  have hsc := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ |Real.airyAi (a - c * (x / 2)) * Real.airyAi (a + c * (x / 2))|) d
  rw [abs_of_pos (inv_pos.mpr hd_pos), smul_eq_mul] at hsc
  have hmul := congrArg (d * ·) hsc
  rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
  rw [← hmul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hcd : c * (d * t / 2) = t := by
    calc c * (d * t / 2) = (c * d) / 2 * t := by ring
      _ = 2 / 2 * t := by rw [two_rpow_one_third_mul_two_third']
      _ = t := by ring
  rw [hcd]

private lemma integral_airyAi_wigner_abs_le (X z ε M : ℝ)
    (hM_bd : ∀ a : ℝ, ∫ t : ℝ, |Real.airyAi (a - t) * Real.airyAi (a + t)| ≤
      M * (1 + max (-a) 0)) :
    ∫ x : ℝ, |Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (X - z ^ 2 / 2 - ε) -
        (2 : ℝ) ^ (1 / 3 : ℝ) * (x / 2)) *
      Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (X - z ^ 2 / 2 - ε) +
        (2 : ℝ) ^ (1 / 3 : ℝ) * (x / 2))| ≤
      ((2 : ℝ) ^ (2 / 3 : ℝ) * M * (1 + (2 : ℝ) ^ (1 / 3 : ℝ) * |X - z ^ 2 / 2| +
        (2 : ℝ) ^ (1 / 3 : ℝ))) * (1 + |ε|) := by
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let d : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hd_pos : 0 < d := by positivity
  have hneg : -(c * (X - z ^ 2 / 2 - ε)) ≤ c * |X - z ^ 2 / 2| + c * |ε| := by
    calc -(c * (X - z ^ 2 / 2 - ε)) = c * (-((X - z ^ 2 / 2)) + ε) := by ring
      _ ≤ c * (|X - z ^ 2 / 2| + |ε|) :=
        mul_le_mul_of_nonneg_left (add_le_add (neg_le_abs _) (le_abs_self _)) hc_pos.le
      _ = c * |X - z ^ 2 / 2| + c * |ε| := by ring
  have hmax_le : max (-(c * (X - z ^ 2 / 2 - ε))) 0 ≤ c * |X - z ^ 2 / 2| + c * |ε| :=
    max_le hneg (by positivity)
  have h1 : 1 + c * |X - z ^ 2 / 2| + c * |ε| ≤
      (1 + c * |X - z ^ 2 / 2| + c) * (1 + |ε|) := by
    have hprod : 0 ≤ c * |X - z ^ 2 / 2| * |ε| := by positivity
    calc 1 + c * |X - z ^ 2 / 2| + c * |ε|
        ≤ 1 + c * |X - z ^ 2 / 2| + c * |ε| + (c + |ε| + c * |X - z ^ 2 / 2| * |ε|) := by
          linarith [hc_pos.le, abs_nonneg ε, hprod]
      _ = (1 + c * |X - z ^ 2 / 2| + c) * (1 + |ε|) := by ring
  have hmax : 1 + max (-(c * (X - z ^ 2 / 2 - ε))) 0 ≤
      (1 + c * |X - z ^ 2 / 2| + c) * (1 + |ε|) := by linarith
  have hM_nonneg : 0 ≤ M := by
    have h0 := hM_bd 0
    simp only [neg_zero, max_self, add_zero, mul_one] at h0
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans h0
  rw [integral_airyAi_wigner_abs_eq]
  calc d * ∫ t : ℝ, |Real.airyAi (c * (X - z ^ 2 / 2 - ε) - t) *
          Real.airyAi (c * (X - z ^ 2 / 2 - ε) + t)|
      ≤ d * (M * (1 + max (-(c * (X - z ^ 2 / 2 - ε))) 0)) :=
        mul_le_mul_of_nonneg_left (hM_bd _) hd_pos.le
    _ ≤ d * (M * ((1 + c * |X - z ^ 2 / 2| + c) * (1 + |ε|))) := by
        gcongr
    _ = (d * M * (1 + c * |X - z ^ 2 / 2| + c)) * (1 + |ε|) := by ring

/-- **General accelerating WDF formula (Eq. 13, )**: for any noise spectrum
`p ∈ L¹(ℝ)` with finite first moment `ε p(ε) ∈ L¹(ℝ)`,
`wdfOfCSD (accelCSD p) X k z = accelWigner p X k z`. -/
theorem wdf_accelCSD_eq {p : ℝ → ℝ} (hp : Integrable p)
    (hp₁ : Integrable (fun ε : ℝ ↦ ε * p ε)) (X k z : ℝ) :
    wdfOfCSD (accelCSD p) X k z = (accelWigner p X k z : ℂ) := by
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let d : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  let F : ℝ → ℝ → ℂ := fun x ε ↦
    ((p ε : ℂ) * (starRingEnd ℂ (airyBeam ε (X - x / 2) z) * airyBeam ε (X + x / 2) z)) *
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
  obtain ⟨M, _, hM_bd⟩ := Real.exists_integral_abs_airyAi_sub_mul_airyAi_add_le
  have hF_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ F q.1 q.2) (volume.prod volume) := by
    have hm_p : AEStronglyMeasurable (fun ε : ℝ ↦ (p ε : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hp.aestronglyMeasurable
    have hm_b1 : Continuous (fun q : ℝ × ℝ ↦
        starRingEnd ℂ (airyBeam q.2 (X - q.1 / 2) z)) :=
      Complex.continuous_conj.comp
        ((continuous_airyBeam_eps (X - 0) z |> fun _ ↦ by
          simp_rw [airyBeam_def, airyEigenfunction_def]; fun_prop))
    have hm_b2 : Continuous (fun q : ℝ × ℝ ↦ airyBeam q.2 (X + q.1 / 2) z) := by
      simp_rw [airyBeam_def, airyEigenfunction_def]; fun_prop
    have hm_exp : Continuous (fun q : ℝ × ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (q.1 : ℂ))) :=
      by fun_prop
    exact ((hm_p.comp_snd.mul (hm_b1.aestronglyMeasurable.mul
      hm_b2.aestronglyMeasurable)).mul hm_exp.aestronglyMeasurable)
  have hF_norm (x ε : ℝ) :
      ‖F x ε‖ = |p ε| * |Real.airyAi (c * (X - z ^ 2 / 2 - ε) - c * (x / 2)) *
        Real.airyAi (c * (X - z ^ 2 / 2 - ε) + c * (x / 2))| := by
    have hrw : F x ε = (p ε : ℂ) *
        ((starRingEnd ℂ (airyBeam ε (X - x / 2) z) * airyBeam ε (X + x / 2) z) *
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) := by
      dsimp only [F]; ring
    rw [hrw, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_airyBeam_wigner_integrand_eq]
  have hF_int_x (ε : ℝ) : Integrable (fun x : ℝ ↦ F x ε) := by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ F x ε) volume := by
      have hc : Continuous (fun x : ℝ ↦
          (starRingEnd ℂ (airyBeam ε (X - x / 2) z) * airyBeam ε (X + x / 2) z) *
            Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) :=
        ((Complex.continuous_conj.comp
          ((continuous_airyBeam_x ε z).comp (continuous_const.sub (continuous_id.div_const 2)))).mul
          ((continuous_airyBeam_x ε z).comp
            (continuous_const.add (continuous_id.div_const 2)))).mul (by fun_prop)
      refine (hc.const_mul (p ε : ℂ)).aestronglyMeasurable.congr
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [F]; ring
    refine ((integrable_airyAi_wigner_x (c * (X - z ^ 2 / 2 - ε))).const_mul |p ε|).mono' hm
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [c]
    exact (hF_norm x ε).le
  have hF_norm_int : Integrable (fun ε : ℝ ↦ ∫ x : ℝ, ‖F x ε‖) := by
    let K : ℝ := d * M * (1 + c * |X - z ^ 2 / 2| + c)
    have hK_bd : Integrable (fun ε : ℝ ↦ K * (|p ε| + |ε * p ε|)) :=
      (hp.norm.add hp₁.norm).const_mul K
    have hint_eq (ε : ℝ) : ∫ x : ℝ, ‖F x ε‖ = |p ε| * ∫ x : ℝ,
        |Real.airyAi (c * (X - z ^ 2 / 2 - ε) - c * (x / 2)) *
          Real.airyAi (c * (X - z ^ 2 / 2 - ε) + c * (x / 2))| := by
      simp_rw [hF_norm]
      rw [integral_const_mul]
    have hsm_int : StronglyMeasurable (fun ε : ℝ ↦ ∫ x : ℝ,
        |Real.airyAi (c * (X - z ^ 2 / 2 - ε) - c * (x / 2)) *
          Real.airyAi (c * (X - z ^ 2 / 2 - ε) + c * (x / 2))|) :=
      StronglyMeasurable.integral_prod_left
        (f := fun x ε : ℝ ↦ |Real.airyAi (c * (X - z ^ 2 / 2 - ε) - c * (x / 2)) *
          Real.airyAi (c * (X - z ^ 2 / 2 - ε) + c * (x / 2))|)
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦ _).stronglyMeasurable
    have haesm : AEStronglyMeasurable (fun ε : ℝ ↦ ∫ x : ℝ, ‖F x ε‖) volume := by
      rw [show (fun ε : ℝ ↦ ∫ x : ℝ, ‖F x ε‖) = fun ε : ℝ ↦ |p ε| * ∫ x : ℝ,
          |Real.airyAi (c * (X - z ^ 2 / 2 - ε) - c * (x / 2)) *
            Real.airyAi (c * (X - z ^ 2 / 2 - ε) + c * (x / 2))| from funext hint_eq]
      exact hp.norm.aestronglyMeasurable.mul hsm_int.aestronglyMeasurable
    refine hK_bd.mono' haesm (Eventually.of_forall fun ε ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_eq ε]
    calc |p ε| * ∫ x : ℝ, |Real.airyAi (c * (X - z ^ 2 / 2 - ε) - c * (x / 2)) *
            Real.airyAi (c * (X - z ^ 2 / 2 - ε) + c * (x / 2))|
        ≤ |p ε| * (K * (1 + |ε|)) :=
          mul_le_mul_of_nonneg_left (integral_airyAi_wigner_abs_le X z ε M hM_bd) (abs_nonneg _)
      _ = K * (|p ε| + |ε * p ε|) := by rw [abs_mul]; ring
  have hF_swap_int : Integrable (fun q : ℝ × ℝ ↦ F q.2 q.1) (volume.prod volume) :=
    (integrable_prod_iff hF_meas.prod_swap).mpr ⟨Eventually.of_forall hF_int_x, hF_norm_int⟩
  have hF_prod_int : Integrable (Function.uncurry F) (volume.prod volume) :=
    integrable_swap_iff.mp hF_swap_int
  have h1 : wdfOfCSD (accelCSD p) X k z = ∫ x : ℝ, ∫ ε : ℝ, F x ε := by
    rw [wdfOfCSD_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [accelCSD_def, ← integral_mul_const]
  rw [h1, integral_integral_swap hF_prod_int]
  have h2 : ∫ ε : ℝ, ∫ x : ℝ, F x ε =
      ∫ ε : ℝ, ((p ε * airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z) : ℝ) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
    dsimp only
    have hmul : (fun x : ℝ ↦ F x ε) = fun x : ℝ ↦ (p ε : ℂ) *
        ((starRingEnd ℂ (airyBeam ε (X - x / 2) z) * airyBeam ε (X + x / 2) z) *
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) := by
      ext x; dsimp only [F]; ring
    have hwdf : (∫ x : ℝ, (starRingEnd ℂ (airyBeam ε (X - x / 2) z) * airyBeam ε (X + x / 2) z) *
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
        wdfOfCSD (fun x₁ x₂ t ↦ starRingEnd ℂ (airyBeam ε x₁ t) * airyBeam ε x₂ t) X k z := by
      rw [wdfOfCSD_def]
    rw [hmul, integral_const_mul, hwdf, wdf_airyBeam_eq, ← Complex.ofReal_mul]
  rw [h2, accelWigner_def]
  exact integral_ofReal (𝕜 := ℂ)

/-- Reality (`im = 0`) of `wdfOfCSD (accelCSD p)` for any `p ∈ L¹(ℝ)` with finite first moment. -/
theorem im_wdf_accelCSD_eq_zero {p : ℝ → ℝ} (hp : Integrable p)
    (hp₁ : Integrable (fun ε : ℝ ↦ ε * p ε)) (X k z : ℝ) :
    (wdfOfCSD (accelCSD p) X k z).im = 0 := by
  rw [wdf_accelCSD_eq hp hp₁, Complex.ofReal_im]

/-- Discrete pseudo-mode WDF (line 101 + Eq. 13): for summable `(1 + |ε_n|) * |w_n|`,
the WDF of `discreteCSD w εs` is the series of shifted coherent Airy WDFs. -/
theorem wdf_discreteCSD_eq {w εs : ℕ → ℝ} (hw : Summable (fun n : ℕ ↦ (1 + |εs n|) * |w n|))
    (X k z : ℝ) :
    wdfOfCSD (discreteCSD w εs) X k z =
      (((∑' n : ℕ, w n * airyBeamWigner (X - z ^ 2 / 2 - εs n) (k - z)) : ℝ) : ℂ) := by
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let d : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hc_pos : 0 < c := by positivity
  obtain ⟨M, _, hM_bd⟩ := Real.exists_integral_abs_airyAi_sub_mul_airyAi_add_le
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_airyBeam_le
  have hw_sum_abs : Summable (fun n : ℕ ↦ |w n|) :=
    hw.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦
      le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg (εs n)])
  let G : ℕ → ℝ → ℂ := fun n x ↦
    (w n : ℂ) * (starRingEnd ℂ (airyBeam (εs n) (X - x / 2) z) *
      airyBeam (εs n) (X + x / 2) z) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
  have h1 : wdfOfCSD (discreteCSD w εs) X k z = ∫ x : ℝ, ∑' n : ℕ, G n x := by
    rw [wdfOfCSD_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [discreteCSD_def]
    have hm : (∑' n : ℕ, G n x) = (∑' n : ℕ, (w n : ℂ) *
        (starRingEnd ℂ (airyBeam (εs n) (X - x / 2) z) * airyBeam (εs n) (X + x / 2) z)) *
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
      simpa [G, mul_assoc] using tsum_mul_right (a := Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)))
        (f := fun n ↦ (w n : ℂ) *
          (starRingEnd ℂ (airyBeam (εs n) (X - x / 2) z) * airyBeam (εs n) (X + x / 2) z))
    exact hm.symm
  have hG_meas (n : ℕ) : AEStronglyMeasurable (G n) volume := by
    have hc : Continuous (G n) :=
      ((continuous_const.mul ((Complex.continuous_conj.comp
        ((continuous_airyBeam_x (εs n) z).comp
          (continuous_const.sub (continuous_id.div_const 2)))).mul
        ((continuous_airyBeam_x (εs n) z).comp
          (continuous_const.add (continuous_id.div_const 2))))).mul
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))))
    exact hc.aestronglyMeasurable
  have hG_norm (n : ℕ) (x : ℝ) :
      ‖G n x‖ = |w n| * |Real.airyAi (c * (X - z ^ 2 / 2 - εs n) - c * (x / 2)) *
        Real.airyAi (c * (X - z ^ 2 / 2 - εs n) + c * (x / 2))| := by
    have hrw : G n x = (w n : ℂ) *
        ((starRingEnd ℂ (airyBeam (εs n) (X - x / 2) z) *
          airyBeam (εs n) (X + x / 2) z) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) := by
      dsimp only [G]; ring
    rw [hrw, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_airyBeam_wigner_integrand_eq]
  have hG_norm_sum : (∑' n : ℕ, ∫⁻ x : ℝ, ‖G n x‖ₑ) ≠ ⊤ := by
    let K : ℝ := d * M * (1 + c * |X - z ^ 2 / 2| + c)
    have hK_nonneg : 0 ≤ K := by
      have hM_nonneg : 0 ≤ M := by
        have h0 := hM_bd 0
        simp only [neg_zero, max_self, add_zero, mul_one] at h0
        exact (integral_nonneg fun _ ↦ abs_nonneg _).trans h0
      dsimp only [K]; positivity
    have hbd_n (n : ℕ) : ∫⁻ x : ℝ, ‖G n x‖ₑ ≤
        ENNReal.ofReal (K * ((1 + |εs n|) * |w n|)) := by
      have hint_n : Integrable (G n) :=
        ((integrable_airyAi_wigner_x (c * (X - z ^ 2 / 2 - εs n))).const_mul |w n|).mono'
          (hG_meas n) (Eventually.of_forall fun x ↦ by
            dsimp only [c]
            exact (hG_norm n x).le)
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_n]
      apply ENNReal.ofReal_le_ofReal
      simp_rw [hG_norm]
      rw [integral_const_mul]
      calc |w n| * ∫ x : ℝ, |Real.airyAi (c * (X - z ^ 2 / 2 - εs n) - c * (x / 2)) *
              Real.airyAi (c * (X - z ^ 2 / 2 - εs n) + c * (x / 2))|
          ≤ |w n| * (K * (1 + |εs n|)) :=
            mul_le_mul_of_nonneg_left (integral_airyAi_wigner_abs_le X z (εs n) M hM_bd)
              (abs_nonneg _)
        _ = K * ((1 + |εs n|) * |w n|) := by ring
    have hsum_enn : (∑' n : ℕ, ENNReal.ofReal (K * ((1 + |εs n|) * |w n|))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hw.mul_left K)]
      exact ENNReal.ofReal_lt_top
    exact ((tsum_le_tsum hbd_n).trans_lt hsum_enn).ne
  rw [h1, integral_tsum hG_meas hG_norm_sum]
  have hterm : (fun n : ℕ ↦ ∫ x : ℝ, G n x) =
      fun n : ℕ ↦ ((w n * airyBeamWigner (X - z ^ 2 / 2 - εs n) (k - z) : ℝ) : ℂ) := by
    ext n
    have hid : G n = fun x : ℝ ↦ (w n : ℂ) *
        ((starRingEnd ℂ (airyBeam (εs n) (X - x / 2) z) * airyBeam (εs n) (X + x / 2) z) *
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) := by
      ext x; dsimp only [G]; ring
    have hwdf : (∫ x : ℝ, (starRingEnd ℂ (airyBeam (εs n) (X - x / 2) z) *
          airyBeam (εs n) (X + x / 2) z) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
        wdfOfCSD (fun x₁ x₂ t ↦ starRingEnd ℂ (airyBeam (εs n) x₁ t) *
          airyBeam (εs n) x₂ t) X k z := by
      rw [wdfOfCSD_def]
    rw [hid, integral_const_mul, hwdf, wdf_airyBeam_eq, ← Complex.ofReal_mul]
  rw [hterm, ← Complex.ofReal_tsum]

/-- **Free-space phase-space shear for general accelerating WDF (Eq. 16)**:
`W(X, k, z) = W(X - k z, k, 0)`. -/
theorem accelWigner_shear (p : ℝ → ℝ) (X k z : ℝ) :
    accelWigner p X k z = accelWigner p (X - k * z) k 0 := by
  rw [accelWigner_def, accelWigner_def]
  refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  rw [airyBeamWigner_def, airyBeamWigner_def]
  congr 3
  ring

/-! ### 2. Finite-Power Accelerating Beams and Marginals (Eqs. 15, 17, 18, 19) -/

/-- Finite-power accelerating beam WDF obtained by momentum-space cutoff `f(k)` (Eqs. 15, 17):
`W_FP(X, k, z) = f(k) * W(X, k, z)`. -/
def finitePowerWigner (f p : ℝ → ℝ) (X k z : ℝ) : ℝ :=
  f k * accelWigner p X k z

theorem finitePowerWigner_def (f p : ℝ → ℝ) (X k z : ℝ) :
    finitePowerWigner f p X k z = f k * accelWigner p X k z := by
  rfl

/-- At `z = 0`, `W_FP(X, k, 0) = f(k) W(X, k, 0)` (Eq. 15). -/
@[simp]
theorem finitePowerWigner_zero (f p : ℝ → ℝ) (X k : ℝ) :
    finitePowerWigner f p X k 0 = f k * accelWigner p X k 0 := by
  rfl

/-- Free-space evolution law of the finite-power accelerating WDF (Eq. 17):
`W_FP(X, k, z) = f(k) * W(X - k z, k, 0) = W_FP(X - k z, k, 0)`. -/
theorem finitePowerWigner_eq_shear (f p : ℝ → ℝ) (X k z : ℝ) :
    finitePowerWigner f p X k z = finitePowerWigner f p (X - k * z) k 0 := by
  rw [finitePowerWigner_def, finitePowerWigner_def, accelWigner_shear]

private lemma intervalIntegral_airyBeamWigner_eq (ε k z a b : ℝ) :
    ∫ X in a..b, airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z) =
      (2 : ℝ) ^ (-2 / 3 : ℝ) *
        ∫ u in (2 * a + (-z ^ 2 - 2 * ε + (k - z) ^ 2))..
          (2 * b + (-z ^ 2 - 2 * ε + (k - z) ^ 2)), Real.airyAi u := by
  have hcomp := intervalIntegral.integral_comp_mul_add (f := Real.airyAi) (a := a) (b := b)
    (by norm_num : (2 : ℝ) ≠ 0) (-z ^ 2 - 2 * ε + (k - z) ^ 2)
  have hlin : (fun X : ℝ ↦ airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z)) =
      fun X : ℝ ↦ (2 : ℝ) ^ (1 / 3 : ℝ) *
        Real.airyAi (2 * X + (-z ^ 2 - 2 * ε + (k - z) ^ 2)) := by
    ext X; rw [airyBeamWigner_def]; congr 2; ring
  rw [hlin, intervalIntegral.integral_const_mul, hcomp, smul_eq_mul, ← mul_assoc]
  congr 1
  calc (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ)⁻¹
      = (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    _ = (2 : ℝ) ^ ((1 / 3 : ℝ) + (-1 : ℝ)) := (Real.rpow_add two_pos _ _).symm
    _ = (2 : ℝ) ^ (-2 / 3 : ℝ) := by norm_num

/-- Improper spatial integral of a coherent Airy beam WDF gives the flat momentum density
`2^(-2/3)`. -/
theorem tendsto_momentumMarginal_airyBeamWigner (ε k z : ℝ) :
    Tendsto (fun R : ℝ × ℝ ↦ ∫ X in (-R.1)..R.2, airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z))
      (atTop ×ˢ atTop) (𝓝 ((2 : ℝ) ^ (-2 / 3 : ℝ))) := by
  have h1 : Tendsto (fun R : ℝ × ℝ ↦ -(2 * (-R.1) + (-z ^ 2 - 2 * ε + (k - z) ^ 2)))
      (atTop ×ˢ atTop) atTop := by
    have h_eq : (fun R : ℝ × ℝ ↦ -(2 * (-R.1) + (-z ^ 2 - 2 * ε + (k - z) ^ 2))) =
        fun R : ℝ × ℝ ↦ 2 * R.1 + -(-z ^ 2 - 2 * ε + (k - z) ^ 2) := by ext R; ring
    rw [h_eq]
    exact tendsto_atTop_add_const_right _ _
      (tendsto_fst.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h2 : Tendsto (fun R : ℝ × ℝ ↦ 2 * R.2 + (-z ^ 2 - 2 * ε + (k - z) ^ 2))
      (atTop ×ˢ atTop) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_snd.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlim : Tendsto (fun R : ℝ × ℝ ↦
      ∫ x in (2 * (-R.1) + (-z ^ 2 - 2 * ε + (k - z) ^ 2))..
        (2 * R.2 + (-z ^ 2 - 2 * ε + (k - z) ^ 2)), Real.airyAi x)
      (atTop ×ˢ atTop) (𝓝 1) := by
    refine (Real.tendsto_intervalIntegral_airyAi.comp (h1.prodMk h2)).congr fun R ↦ ?_
    dsimp only [Function.comp_def]
    rw [neg_neg]
  have hmul : Tendsto (fun R : ℝ × ℝ ↦ (2 : ℝ) ^ (-2 / 3 : ℝ) *
      ∫ u in (2 * (-R.1) + (-z ^ 2 - 2 * ε + (k - z) ^ 2))..
        (2 * R.2 + (-z ^ 2 - 2 * ε + (k - z) ^ 2)), Real.airyAi u)
      (atTop ×ˢ atTop) (𝓝 ((2 : ℝ) ^ (-2 / 3 : ℝ) * 1)) :=
    tendsto_const_nhds.mul hlim
  rw [mul_one] at hmul
  exact hmul.congr fun R ↦ (intervalIntegral_airyBeamWigner_eq ε k z (-R.1) R.2).symm

/-- **Momentum marginal of a finite-power accelerating beam (Eq. 18)**: for any normalized
spectrum `p ∈ L¹(ℝ)` with `∫ p = 1`, the improper spatial integral `∫ X, W_FP(X, k, z)` equals
`2^(-2 / 3) * f(k)` independently of the propagation distance `z`. -/
theorem tendsto_momentumMarginal_finitePowerWigner (f : ℝ → ℝ) {p : ℝ → ℝ}
    (hp_int : Integrable p) (hp_norm : ∫ ε : ℝ, p ε = 1) (k z : ℝ) :
    Tendsto (fun R : ℝ × ℝ ↦ ∫ X in (-R.1)..R.2, finitePowerWigner f p X k z)
      (atTop ×ˢ atTop) (𝓝 ((2 : ℝ) ^ (-2 / 3 : ℝ) * f k)) := by
  obtain ⟨C₀, _, hC₀⟩ := Real.exists_abs_airyAi_le
  obtain ⟨M, _, hM_bd⟩ := Real.exists_abs_intervalIntegral_airyAi_le
  have hswap (R : ℝ × ℝ) :
      ∫ X in (-R.1)..R.2, accelWigner p X k z =
        ∫ ε : ℝ, p ε * ∫ X in (-R.1)..R.2, airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z) := by
    have hint_prod : Integrable
        (Function.uncurry fun X ε : ℝ ↦ p ε * airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z))
        ((volume.restrict (Set.uIoc (-R.1) R.2)).prod volume) := by
      have hmeas : AEStronglyMeasurable
          (fun q : ℝ × ℝ ↦ p q.2 * airyBeamWigner (q.1 - z ^ 2 / 2 - q.2) (k - z))
          ((volume.restrict (Set.uIoc (-R.1) R.2)).prod volume) :=
        (hp_int.aestronglyMeasurable.comp_snd).mul
          ((continuous_airyBeamWigner.comp ((continuous_fst.sub continuous_const |>.sub
            continuous_snd).prodMk continuous_const)).aestronglyMeasurable)
      have hdom : Integrable (fun q : ℝ × ℝ ↦ ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) * |p q.2|)
          ((volume.restrict (Set.uIoc (-R.1) R.2)).prod volume) :=
        ((integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne)
          (C := (2 : ℝ) ^ (1 / 3 : ℝ) * C₀)).mul_prod hp_int.norm)
      refine hdom.mono' hmeas (Eventually.of_forall fun ⟨X, ε⟩ ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, airyBeamWigner_def, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ))]
      calc |p ε| * ((2 : ℝ) ^ (1 / 3 : ℝ) * |Real.airyAi _|)
          ≤ |p ε| * ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) := by gcongr; exact hC₀ _
        _ = ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) * |p ε| := by ring
    simp_rw [accelWigner_def]
    rw [intervalIntegral_integral_swap hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_const_mul]
  let P_Ai : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, Real.airyAi u
  have hP_cont : Continuous P_Ai := intervalIntegral.continuous_primitive
    (fun a b ↦ Real.continuous_airyAi.intervalIntegrable a b) 0
  have h_eq_P (R : ℝ × ℝ) (ε : ℝ) :
      ∫ X in (-R.1)..R.2, airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z) =
        (2 : ℝ) ^ (-2 / 3 : ℝ) *
          (P_Ai (2 * R.2 + (-z ^ 2 - 2 * ε + (k - z) ^ 2)) -
            P_Ai (2 * (-R.1) + (-z ^ 2 - 2 * ε + (k - z) ^ 2))) := by
    rw [intervalIntegral_airyBeamWigner_eq]
    congr 1
    dsimp only [P_Ai]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_airyAi.intervalIntegrable (μ := volume) 0
        (2 * (-R.1) + (-z ^ 2 - 2 * ε + (k - z) ^ 2)))
      (Real.continuous_airyAi.intervalIntegrable (μ := volume)
        (2 * (-R.1) + (-z ^ 2 - 2 * ε + (k - z) ^ 2))
        (2 * R.2 + (-z ^ 2 - 2 * ε + (k - z) ^ 2)))]
  have hlim_accel :
      Tendsto (fun R : ℝ × ℝ ↦ ∫ ε : ℝ, p ε *
          ∫ X in (-R.1)..R.2, airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z))
        (atTop ×ˢ atTop) (𝓝 ((2 : ℝ) ^ (-2 / 3 : ℝ))) := by
    have hdom_int : Integrable (fun ε : ℝ ↦ ((2 : ℝ) ^ (-2 / 3 : ℝ) * M) * |p ε|) :=
      hp_int.norm.const_mul _
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (fun ε : ℝ ↦ ((2 : ℝ) ^ (-2 / 3 : ℝ) * M) * |p ε|)
      (Eventually.of_forall fun R ↦ by
        simp_rw [h_eq_P R]
        refine hp_int.aestronglyMeasurable.mul ((continuous_const.mul ?_).aestronglyMeasurable)
        exact (hP_cont.comp (by fun_prop)).sub (hP_cont.comp (by fun_prop)))
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun ε ↦ by
        rw [Real.norm_eq_abs, abs_mul, intervalIntegral_airyBeamWigner_eq, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-2 / 3 : ℝ))]
        calc |p ε| * ((2 : ℝ) ^ (-2 / 3 : ℝ) * |∫ u in _.._, Real.airyAi u|)
            ≤ |p ε| * ((2 : ℝ) ^ (-2 / 3 : ℝ) * M) := by gcongr; exact hM_bd _ _
          _ = ((2 : ℝ) ^ (-2 / 3 : ℝ) * M) * |p ε| := by ring)
      hdom_int
      (Eventually.of_forall fun ε ↦
        tendsto_const_nhds.mul (tendsto_momentumMarginal_airyBeamWigner ε k z))
    simpa [hp_norm, integral_mul_const] using hlim
  have hmul := tendsto_const_nhds (x := f k) |>.mul hlim_accel
  rw [mul_comm (f k) ((2 : ℝ) ^ (-2 / 3 : ℝ))] at hmul
  refine hmul.congr fun R ↦ ?_
  simp only [finitePowerWigner_def, intervalIntegral.integral_const_mul, hswap R]

/-- **Intensity marginal of a finite-power accelerating beam (Eq. 19, )**:
`I(X, z) = (2π)⁻¹ ∫ W_FP(X, k, z) dk`. -/
def intensityMarginal (f p : ℝ → ℝ) (X z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ k : ℝ, finitePowerWigner f p X k z

theorem intensityMarginal_def (f p : ℝ → ℝ) (X z : ℝ) :
    intensityMarginal f p X z = (2 * Real.pi)⁻¹ * ∫ k : ℝ, finitePowerWigner f p X k z := by
  rfl

/-- Integrability of `k ↦ W_FP(X, k, z)` whenever `f ∈ L¹(ℝ)` and `p ∈ L¹(ℝ)`. -/
theorem integrable_finitePowerWigner_k {f p : ℝ → ℝ} (hf : Integrable f) (hp : Integrable p)
    (X z : ℝ) : Integrable (fun k : ℝ ↦ finitePowerWigner f p X k z) := by
  obtain ⟨C₀, _, hC₀⟩ := Real.exists_abs_airyAi_le
  let B : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) * C₀ * ∫ ε : ℝ, |p ε|
  refine (hf.norm.const_mul B).mono' ?_ (Eventually.of_forall fun k ↦ ?_)
  · have hm_acc : Continuous (fun k : ℝ ↦ accelWigner p X k z) := by
      refine continuous_of_dominated
        (bound := fun ε : ℝ ↦ ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) * |p ε|)
        (fun k ↦ hp.aestronglyMeasurable.mul
          (continuous_airyBeamWigner.comp
            ((continuous_const.sub continuous_id).prodMk continuous_const)).aestronglyMeasurable)
        (fun k ↦ Eventually.of_forall fun ε ↦ by
          rw [Real.norm_eq_abs, abs_mul, airyBeamWigner_def, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ))]
          calc |p ε| * ((2 : ℝ) ^ (1 / 3 : ℝ) * |Real.airyAi _|)
              ≤ |p ε| * ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) := by gcongr; exact hC₀ _
            _ = ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) * |p ε| := by ring)
        (hp.norm.const_mul _)
        (Eventually.of_forall fun ε ↦
          continuous_const.mul (continuous_airyBeamWigner.comp
            (continuous_const.prodMk (continuous_id.sub continuous_const))))
    exact hf.aestronglyMeasurable.mul hm_acc.aestronglyMeasurable
  · rw [Real.norm_eq_abs, finitePowerWigner_def, abs_mul]
    have hacc_le : |accelWigner p X k z| ≤ B := by
      rw [accelWigner_def]
      calc |∫ ε : ℝ, p ε * airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z)|
          ≤ ∫ ε : ℝ, ‖p ε * airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z)‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm _
        _ ≤ ∫ ε : ℝ, ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) * |p ε| := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hp.norm.const_mul _) (Eventually.of_forall fun ε ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, airyBeamWigner_def, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ))]
            calc |p ε| * ((2 : ℝ) ^ (1 / 3 : ℝ) * |Real.airyAi _|)
                ≤ |p ε| * ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) := by gcongr; exact hC₀ _
              _ = ((2 : ℝ) ^ (1 / 3 : ℝ) * C₀) * |p ε| := by ring
        _ = B := by rw [integral_const_mul]
    calc |f k| * |accelWigner p X k z| ≤ |f k| * B := by gcongr
      _ = B * ‖f k‖ := by rw [Real.norm_eq_abs]; ring

end Papers.arxiv_2601_11416
