/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.RealConvolution

import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# WT-Triples and Square-Integrable Convolution Regularity

Formalization of square-integrable convolution regularity, adjoint and autocorrelation identities
without uniform boundedness, and the definitions and projection API for WT-triples and strong
WT-triples for `arXiv:2610.36207`.

## Main declarations

* `Papers.arxiv_2610_36207.abs_realConv_le_sqrt`,
  `Papers.arxiv_2610_36207.abs_realConv_tilde_le_sqrt`,
  `Papers.arxiv_2610_36207.continuous_realConv_of_sq_integrable`: pointwise Cauchy--Schwarz
  bounds and continuity of `Real.realConv f g` for square-integrable `f, g`.
* `Papers.arxiv_2610_36207.integral_realConv_tilde_mul_of_sq_integrable`,
  `Papers.arxiv_2610_36207.realConv_assoc_of_sq_integrable`,
  `Papers.arxiv_2610_36207.integral_realConv_tilde_sq_eq_of_sq_integrable`: $L^2$ convolution
  adjoint formula, associativity, and autocorrelation identity without uniform boundedness.
* `Papers.arxiv_2610_36207.IsWTTripleWitness`,
  `Papers.arxiv_2610_36207.IsStrongWTTripleWitness`,
  `Papers.arxiv_2610_36207.IsWTTriple`,
  `Papers.arxiv_2610_36207.IsStrongWTTriple`: WT-triple and strong WT-triple predicates,
  witness projections, integrability and continuity of expected convolutions, and monotonicity in
  `(α, β)`.

## Source correspondence

Corresponds to Subsections 2.1 and 2.2 of `main.tex`
(`arXiv:2610.36207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

open MeasureTheory Filter Set
open scoped Topology

section SqIntegrableConvolution

/-- Pointwise Cauchy--Schwarz--Bunyakovsky bound on `Real.realConv f g x` for square-integrable
functions `f` and `g`. -/
theorem abs_realConv_le_sqrt {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x ↦ f x ^ 2)) (hg2 : Integrable (fun x ↦ g x ^ 2)) (x : ℝ) :
    |Real.realConv f g x| ≤ √(∫ t : ℝ, f t ^ 2) * √(∫ t : ℝ, g t ^ 2) := by
  have hg_shift : AEStronglyMeasurable (fun y : ℝ ↦ g (x - y)) volume :=
    hg_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hsq := sq_integral_mul_le hf_meas hg_shift hf2 (hg2.comp_sub_left x)
  rw [integral_sub_left_eq_self (fun y : ℝ ↦ g y ^ 2) volume x, ← Real.realConv_def] at hsq
  rw [← Real.sqrt_mul (integral_nonneg fun t ↦ sq_nonneg (f t))]
  exact Real.abs_le_sqrt hsq

/-- Pointwise Cauchy--Schwarz--Bunyakovsky bound on `|Real.realConv f (tilde g) x|` for
square-integrable functions `f` and `g`. -/
theorem abs_realConv_tilde_le_sqrt {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x ↦ f x ^ 2)) (hg2 : Integrable (fun x ↦ g x ^ 2)) (x : ℝ) :
    |Real.realConv f (tilde g) x| ≤ √(∫ t : ℝ, f t ^ 2) * √(∫ t : ℝ, g t ^ 2) := by
  have h := abs_realConv_le_sqrt hf_meas (aestronglyMeasurable_tilde_iff.mpr hg_meas)
    hf2 (by simpa [tilde_apply] using hg2.comp_neg) x
  simpa only [← tilde_def, integral_tilde_sq] using h

private lemma integral_sq_eq_eLpNorm_two_sq_toReal {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf2 : Integrable (fun x ↦ f x ^ 2)) :
    ∫ x : ℝ, f x ^ 2 = ((eLpNorm f 2 volume).toReal) ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg (f x))
    hf2.aestronglyMeasurable]
  have heq : (fun x : ℝ ↦ ENNReal.ofReal (f x ^ 2)) = fun x : ℝ ↦ ‖f x‖ₑ ^ (2 : ℝ) := by
    ext x
    rw [← sq_abs (f x), ← Real.norm_eq_abs, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    norm_cast
  rw [heq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_meas]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (2⁻¹ : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]

private lemma integrable_sub_sq {u v : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hv_meas : AEStronglyMeasurable v volume) (hu2 : Integrable (fun x ↦ u x ^ 2))
    (hv2 : Integrable (fun x ↦ v x ^ 2)) : Integrable (fun x ↦ (u x - v x) ^ 2) := by
  refine ((hu2.add hv2).const_mul 2).mono' ((hu_meas.sub hv_meas).pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (u x - v x) ^ 2 ≤ 2 * (u x ^ 2 + v x ^ 2)
  nlinarith [sq_nonneg (u x + v x)]

/-- Continuity of `Real.realConv f g` when both `f` and `g` are square-integrable on `ℝ`. -/
theorem continuous_realConv_of_sq_integrable {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x ↦ f x ^ 2)) (hg2 : Integrable (fun x ↦ g x ^ 2)) :
    Continuous (Real.realConv f g) := by
  have hgt_meas : AEStronglyMeasurable (tilde g) volume :=
    aestronglyMeasurable_tilde_iff.mpr hg_meas
  have hgt2 : Integrable (fun x ↦ tilde g x ^ 2) := by simpa [tilde_apply] using hg2.comp_neg
  have hmem : MemLp (tilde g) 2 volume :=
    (memLp_two_iff_integrable_sq hgt_meas).mpr (by simpa [Real.norm_eq_abs, sq_abs] using hgt2)
  have htend_toReal : Tendsto
      (fun h : ℝ ↦ ((eLpNorm (fun y : ℝ ↦ tilde g (y + h) - tilde g y) 2 volume).toReal) ^ 2)
      (𝓝 0) (𝓝 0) :=
    by simpa using ((ENNReal.continuousAt_toReal (by simp)).tendsto.comp
      (MemLp.tendsto_eLpNorm_comp_add_sub hmem (by norm_num) (by norm_num))).pow 2
  rw [continuous_iff_continuousAt]; intro u; rw [Metric.continuousAt_iff']; intro ε hε
  have htend_v : Tendsto
      (fun v : ℝ ↦ (∫ x : ℝ, f x ^ 2) *
        ((eLpNorm (fun y : ℝ ↦ tilde g (y + (u - v)) - tilde g y) 2 volume).toReal) ^ 2)
      (𝓝 u) (𝓝 0) := by
    have hsub : Tendsto (fun v : ℝ ↦ u - v) (𝓝 u) (𝓝 0) := by
      simpa using (tendsto_const_nhds.sub tendsto_id : Tendsto (fun v ↦ u - v) (𝓝 u) (𝓝 (u - u)))
    simpa using tendsto_const_nhds.mul (htend_toReal.comp hsub)
  filter_upwards [htend_v.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with v hv
  have hint_sub (w : ℝ) : Integrable (fun x : ℝ ↦ f x * g (w - x)) :=
    integrable_mul_of_sq_integrable hf_meas (hg_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume w).quasiMeasurePreserving) hf2
      (hg2.comp_sub_left w)
  have hdiff_eq : Real.realConv f g v - Real.realConv f g u =
      ∫ x : ℝ, f x * (tilde g (x - v) - tilde g (x - u)) := by
    rw [Real.realConv_def, Real.realConv_def, ← integral_sub (hint_sub v) (hint_sub u)]
    congr 1; ext x; simp [tilde_apply, mul_sub]
  have hsv : AEStronglyMeasurable (fun x : ℝ ↦ tilde g (x - v)) volume :=
    hgt_meas.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume v).quasiMeasurePreserving
  have hsu : AEStronglyMeasurable (fun x : ℝ ↦ tilde g (x - u)) volume :=
    hgt_meas.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume u).quasiMeasurePreserving
  have hshift_meas : AEStronglyMeasurable (fun x : ℝ ↦ tilde g (x - v) - tilde g (x - u)) volume :=
    hsv.sub hsu
  have hcs := sq_integral_mul_le hf_meas hshift_meas hf2
    (integrable_sub_sq hsv hsu (hgt2.comp_sub_right v) (hgt2.comp_sub_right u))
  rw [← hdiff_eq] at hcs
  have htrans : ∫ x : ℝ, (tilde g (x - v) - tilde g (x - u)) ^ 2 =
      ∫ y : ℝ, (tilde g (y + (u - v)) - tilde g y) ^ 2 := by
    rw [← integral_sub_right_eq_self (fun y : ℝ ↦ (tilde g (y + (u - v)) - tilde g y) ^ 2) u]
    congr 1; ext x; ring_nf
  have hinc_meas : AEStronglyMeasurable (fun y : ℝ ↦ tilde g (y + (u - v))) volume :=
    hgt_meas.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (u - v)).quasiMeasurePreserving
  have hinc_sub : AEStronglyMeasurable (fun y : ℝ ↦ tilde g (y + (u - v)) - tilde g y) volume :=
    hinc_meas.sub hgt_meas
  rw [htrans, integral_sq_eq_eLpNorm_two_sq_toReal hinc_sub
    (integrable_sub_sq hinc_meas hgt_meas (hgt2.comp_add_right (u - v)) hgt2)] at hcs
  rw [Real.dist_eq]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (hcs.trans_lt hv) hε.le)

/-- Adjoint formula `∫ (f * ~g) * h = ∫ f * (h * g)` for square-integrable `f, g` and integrable
`h` on `ℝ`, without assuming uniform boundedness. -/
theorem integral_realConv_tilde_mul_of_sq_integrable {f g h : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x ↦ f x ^ 2)) (hg2 : Integrable (fun x ↦ g x ^ 2))
    (hh : Integrable h) :
    ∫ x : ℝ, Real.realConv f (tilde g) x * h x = ∫ y : ℝ, f y * Real.realConv h g y := by
  let C : ℝ := √(∫ t : ℝ, f t ^ 2) * √(∫ t : ℝ, g t ^ 2)
  have hF_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ f p.2 * g (p.2 - p.1) * h p.1) (volume.prod volume) :=
    (hf_meas.comp_snd.mul (hg_meas.comp_fst.comp_quasiMeasurePreserving
      ((measurePreserving_sub_prod volume volume).comp
        Measure.measurePreserving_swap).quasiMeasurePreserving)).mul
      hh.aestronglyMeasurable.comp_fst
  have hF_x_int (x : ℝ) : Integrable (fun y : ℝ ↦ f y * g (y - x) * h x) :=
    (integrable_mul_of_sq_integrable hf_meas (hg_meas.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume x).quasiMeasurePreserving) hf2
      (hg2.comp_sub_right x)).mul_const (h x)
  have hF_int_norm : Integrable (fun x : ℝ ↦ ∫ y : ℝ, ‖f y * g (y - x) * h x‖) := by
    refine (hh.abs.const_mul C).mono' hF_meas.norm.integral_prod_right' (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _),
      show (fun y : ℝ ↦ ‖f y * g (y - x) * h x‖) = fun y : ℝ ↦ |h x| * (|f y| * |g (y - x)|) by
        ext y; rw [Real.norm_eq_abs, abs_mul, abs_mul]; ring,
      integral_const_mul, mul_comm C |h x|]
    have hconv := abs_realConv_tilde_le_sqrt (continuous_abs.comp_aestronglyMeasurable hf_meas)
      (continuous_abs.comp_aestronglyMeasurable hg_meas)
      (by simpa [sq_abs] using hf2) (by simpa [sq_abs] using hg2) x
    rw [show Real.realConv (fun y ↦ |f y|) (tilde (fun y ↦ |g y|)) x =
          ∫ y : ℝ, |f y| * |g (y - x)| by simp [Real.realConv_def, tilde_apply],
      show √(∫ t : ℝ, |f t| ^ 2) * √(∫ t : ℝ, |g t| ^ 2) = C by simp [C, sq_abs]] at hconv
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hconv) (abs_nonneg _)
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g (p.2 - p.1) * h p.1)
      (volume.prod volume) :=
    (integrable_prod_iff hF_meas).mpr ⟨ae_of_all _ hF_x_int, hF_int_norm⟩
  calc ∫ x : ℝ, Real.realConv f (tilde g) x * h x
      = ∫ x : ℝ, ∫ y : ℝ, f y * g (y - x) * h x := by
          congr 1; ext x; rw [Real.realConv_def, ← integral_mul_const]
          congr 1; ext y; simp [tilde_apply]
    _ = ∫ y : ℝ, ∫ x : ℝ, f y * g (y - x) * h x := integral_integral_swap hF_int
    _ = ∫ y : ℝ, f y * Real.realConv h g y := by
          congr 1; ext y; rw [Real.realConv_def, ← integral_const_mul]; congr 1; ext x; ring

/-- Pointwise associativity of `Real.realConv` when `f` is integrable and `g, h` are
square-integrable on `ℝ`. -/
theorem realConv_assoc_of_sq_integrable {f g h : ℝ → ℝ} (hf : Integrable f)
    (hg_meas : AEStronglyMeasurable g volume) (hh_meas : AEStronglyMeasurable h volume)
    (hg2 : Integrable (fun x ↦ g x ^ 2)) (hh2 : Integrable (fun x ↦ h x ^ 2)) :
    Real.realConv (Real.realConv f g) h = Real.realConv f (Real.realConv g h) := by
  ext u
  let C : ℝ := √(∫ t : ℝ, g t ^ 2) * √(∫ t : ℝ, h t ^ 2)
  have hF_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ f p.1 * g (p.2 - p.1) * h (u - p.2)) (volume.prod volume) :=
    (hf.aestronglyMeasurable.comp_fst.mul (hg_meas.comp_fst.comp_quasiMeasurePreserving
      ((measurePreserving_sub_prod volume volume).comp
        Measure.measurePreserving_swap).quasiMeasurePreserving)).mul
      ((hh_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume u).quasiMeasurePreserving).comp_snd)
  have hF_x_int (x : ℝ) : Integrable (fun y : ℝ ↦ f x * g (y - x) * h (u - y)) := by
    have h1 := integrable_mul_of_sq_integrable
      (hg_meas.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume x).quasiMeasurePreserving)
      (hh_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume u).quasiMeasurePreserving)
      (hg2.comp_sub_right x) (hh2.comp_sub_left u)
    simpa only [Function.comp_def, mul_assoc] using h1.const_mul (f x)
  have hF_int_norm : Integrable (fun x : ℝ ↦ ∫ y : ℝ, ‖f x * g (y - x) * h (u - y)‖) := by
    refine (hf.abs.const_mul C).mono' hF_meas.norm.integral_prod_right' (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _),
      show (fun y : ℝ ↦ ‖f x * g (y - x) * h (u - y)‖) =
          fun y : ℝ ↦ |f x| * (|g (y - x)| * |h (u - y)|) by
        ext y; rw [Real.norm_eq_abs, abs_mul, abs_mul]; ring,
      integral_const_mul, mul_comm C |f x|]
    have hconv := abs_realConv_le_sqrt (continuous_abs.comp_aestronglyMeasurable hg_meas)
      (continuous_abs.comp_aestronglyMeasurable hh_meas)
      (by simpa [sq_abs] using hg2) (by simpa [sq_abs] using hh2) (u - x)
    have heq : Real.realConv (fun z ↦ |g z|) (fun z ↦ |h z|) (u - x) =
        ∫ y : ℝ, |g (y - x)| * |h (u - y)| := by
      rw [Real.realConv_def,
        ← integral_add_right_eq_self (fun z : ℝ ↦ |g z| * |h (u - x - z)|) (-x)]
      congr 1; ext y; simp only [sub_eq_add_neg]; ring_nf
    rw [heq, show √(∫ t : ℝ, |g t| ^ 2) * √(∫ t : ℝ, |h t| ^ 2) = C by simp [C, sq_abs]] at hconv
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hconv) (abs_nonneg _)
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g (p.2 - p.1) * h (u - p.2))
      (volume.prod volume) := (integrable_prod_iff hF_meas).mpr ⟨ae_of_all _ hF_x_int, hF_int_norm⟩
  calc Real.realConv (Real.realConv f g) h u
      = ∫ y : ℝ, ∫ x : ℝ, f x * g (y - x) * h (u - y) := by
          simp only [Real.realConv_def]; congr 1; ext y; exact (integral_mul_const _ _).symm
    _ = ∫ x : ℝ, ∫ y : ℝ, f x * g (y - x) * h (u - y) := (integral_integral_swap hF_int).symm
    _ = ∫ x : ℝ, ∫ z : ℝ, f x * g z * h (u - (z + x)) := by
          congr 1; ext x
          rw [← integral_add_right_eq_self (fun y ↦ f x * g (y - x) * h (u - y)) x]
          simp [add_sub_cancel_right]
    _ = Real.realConv f (Real.realConv g h) u := by
          simp only [Real.realConv_def]; congr 1; ext x; rw [← integral_const_mul]
          congr 1; ext z; rw [show u - (z + x) = (u - x) - z by ring, mul_assoc]

/-- Autocorrelation $L^2$ identity `∫ (f * ~g)^2 = ∫ (f * ~f) * (g * ~g)` for integrable and
square-integrable functions `f` and `g` on `ℝ`. -/
theorem integral_realConv_tilde_sq_eq_of_sq_integrable {f g : ℝ → ℝ}
    (hf : Integrable f) (hf2 : Integrable (fun x ↦ f x ^ 2))
    (hg : Integrable g) (hg2 : Integrable (fun x ↦ g x ^ 2)) :
    ∫ x : ℝ, Real.realConv f (tilde g) x ^ 2 =
      ∫ x : ℝ, Real.realConv f (tilde f) x * Real.realConv g (tilde g) x := by
  have hg_til : Integrable (tilde g) := integrable_tilde hg
  have hg_til_meas := aestronglyMeasurable_tilde_iff.mpr hg.aestronglyMeasurable
  have hg_til2 : Integrable (fun x ↦ tilde g x ^ 2) := by simpa [tilde_apply] using hg2.comp_neg
  calc ∫ x : ℝ, Real.realConv f (tilde g) x ^ 2
      = ∫ x : ℝ, Real.realConv f (tilde g) x * Real.realConv f (tilde g) x := by
          congr 1; ext x; ring
    _ = ∫ y : ℝ, f y * Real.realConv (Real.realConv f (tilde g)) g y :=
          integral_realConv_tilde_mul_of_sq_integrable hf.aestronglyMeasurable
            hg.aestronglyMeasurable hf2 hg2 (Real.integrable_realConv hf hg_til)
    _ = ∫ y : ℝ, f y * Real.realConv (Real.realConv g (tilde g)) f y := by
          congr 1; ext y; congr 1
          rw [realConv_assoc_of_sq_integrable hf hg_til_meas hg.aestronglyMeasurable hg_til2 hg2,
            Real.realConv_comm (tilde g) g, Real.realConv_comm f]
    _ = ∫ x : ℝ, Real.realConv f (tilde f) x * Real.realConv g (tilde g) x :=
          (integral_realConv_tilde_mul_of_sq_integrable hf.aestronglyMeasurable
            hf.aestronglyMeasurable hf2 hf2 (Real.integrable_realConv hg hg_til)).symm

/-- Left additivity of `Real.realConv` for square-integrable functions on `ℝ`. -/
theorem realConv_add_left_of_sq_integrable {f₁ f₂ g : ℝ → ℝ}
    (hf₁_meas : AEStronglyMeasurable f₁ volume) (hf₂_meas : AEStronglyMeasurable f₂ volume)
    (hg_meas : AEStronglyMeasurable g volume)
    (hf₁2 : Integrable (fun x ↦ f₁ x ^ 2)) (hf₂2 : Integrable (fun x ↦ f₂ x ^ 2))
    (hg2 : Integrable (fun x ↦ g x ^ 2)) (x : ℝ) :
    Real.realConv (fun y ↦ f₁ y + f₂ y) g x = Real.realConv f₁ g x + Real.realConv f₂ g x := by
  have hg_shift : AEStronglyMeasurable (fun y : ℝ ↦ g (x - y)) volume :=
    hg_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have h1 : Integrable (fun y : ℝ ↦ f₁ y * g (x - y)) :=
    integrable_mul_of_sq_integrable hf₁_meas hg_shift hf₁2 (hg2.comp_sub_left x)
  have h2 : Integrable (fun y : ℝ ↦ f₂ y * g (x - y)) :=
    integrable_mul_of_sq_integrable hf₂_meas hg_shift hf₂2 (hg2.comp_sub_left x)
  rw [Real.realConv_def, Real.realConv_def, Real.realConv_def, ← integral_add h1 h2]
  congr 1; ext y; ring

/-- Right additivity of `Real.realConv` for square-integrable functions on `ℝ`. -/
theorem realConv_add_right_of_sq_integrable {f g₁ g₂ : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hg₁_meas : AEStronglyMeasurable g₁ volume) (hg₂_meas : AEStronglyMeasurable g₂ volume)
    (hf2 : Integrable (fun x ↦ f x ^ 2))
    (hg₁2 : Integrable (fun x ↦ g₁ x ^ 2)) (hg₂2 : Integrable (fun x ↦ g₂ x ^ 2)) (x : ℝ) :
    Real.realConv f (fun y ↦ g₁ y + g₂ y) x = Real.realConv f g₁ x + Real.realConv f g₂ x := by
  rw [Real.realConv_comm,
    realConv_add_left_of_sq_integrable hg₁_meas hg₂_meas hf_meas hg₁2 hg₂2 hf2 x,
    Real.realConv_comm f g₁, Real.realConv_comm f g₂]

/-- Every square-integrable measurable function supported in `[a, b]` is integrable on `ℝ`. -/
theorem integrable_of_sq_integrable_of_support_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf2 : Integrable (fun x ↦ f x ^ 2))
    (hsupp : ∀ x, x ∉ Set.Icc a b → f x = 0) : Integrable f := by
  let ind : ℝ → ℝ := Set.indicator (Set.Icc a b) (1 : ℝ → ℝ)
  have hind2 : Integrable (fun x ↦ ind x ^ 2) := by
    have hsq : (fun x ↦ ind x ^ 2) = ind := by
      ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [ind, hx]
    rw [hsq, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hmul : (fun x ↦ f x * ind x) = f := by
    ext x; dsimp only [ind]; by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hx, mul_zero, hsupp x hx]
  rw [← hmul]
  exact integrable_mul_of_sq_integrable hf_meas
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable hf2 hind2

end SqIntegrableConvolution

section WTTripleDefs

/-- Witness predicate for a WT-triple `(υ, α, β)` with table scale `σ ≥ 2υ`, finite probability
weights `p : Fin K → ℝ`, window atoms `w : Fin K → ℝ → ℝ`, and table atoms `t : Fin K → ℝ → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsWTTripleWitness (υ α β σ : ℝ) {K : ℕ} (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ) :
    Prop :=
  0 < K ∧ 0 < υ ∧ 0 < α ∧ 0 < β ∧ 2 * υ ≤ σ ∧
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, AEStronglyMeasurable (w i) volume ∧ Integrable (fun x ↦ w i x ^ 2) ∧
      (∀ x, x ∉ Set.Icc 0 υ → w i x = 0) ∧ ∫ x : ℝ, w i x = 1) ∧
    (∀ i, AEStronglyMeasurable (t i) volume ∧ Integrable (fun x ↦ t i x ^ 2) ∧
      (∀ x, x ∉ Set.Icc (-υ) σ → t i x = 0) ∧ (∀ x ∈ Set.Ioo 0 (σ - υ), t i x = 1)) ∧
    (∑ i, p i * ∫ x : ℝ, t i x ^ 2 ≤ σ + α) ∧ (∑ i, p i * ∫ x : ℝ, w i x ^ 2 ≤ β) ∧
    (∀ x : ℝ, 0 ≤ ∑ i, p i * Real.realConv (w i) (tilde (w i)) x) ∧
    (∀ x ∈ Set.Ioo 0 σ, 1 ≤ ∑ i, p i * Real.realConv (w i) (t i) x)

/-- Definitional unfolding of `IsWTTripleWitness`. -/
lemma isWTTripleWitness_def (υ α β σ : ℝ) {K : ℕ} (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ) :
    IsWTTripleWitness υ α β σ p w t =
      (0 < K ∧ 0 < υ ∧ 0 < α ∧ 0 < β ∧ 2 * υ ≤ σ ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
        (∀ i, AEStronglyMeasurable (w i) volume ∧ Integrable (fun x ↦ w i x ^ 2) ∧
          (∀ x, x ∉ Set.Icc 0 υ → w i x = 0) ∧ ∫ x : ℝ, w i x = 1) ∧
        (∀ i, AEStronglyMeasurable (t i) volume ∧ Integrable (fun x ↦ t i x ^ 2) ∧
          (∀ x, x ∉ Set.Icc (-υ) σ → t i x = 0) ∧ (∀ x ∈ Set.Ioo 0 (σ - υ), t i x = 1)) ∧
        (∑ i, p i * ∫ x : ℝ, t i x ^ 2 ≤ σ + α) ∧ (∑ i, p i * ∫ x : ℝ, w i x ^ 2 ≤ β) ∧
        (∀ x : ℝ, 0 ≤ ∑ i, p i * Real.realConv (w i) (tilde (w i)) x) ∧
        (∀ x ∈ Set.Ioo 0 σ, 1 ≤ ∑ i, p i * Real.realConv (w i) (t i) x)) := rfl

/-- Strong WT-triple witness predicate: a WT-triple witness whose window atoms `w i` and table
atoms `t i` are pointwise nonnegative on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsStrongWTTripleWitness (υ α β σ : ℝ) {K : ℕ} (p : Fin K → ℝ)
    (w t : Fin K → ℝ → ℝ) : Prop :=
  IsWTTripleWitness υ α β σ p w t ∧ (∀ i x, 0 ≤ w i x) ∧ (∀ i x, 0 ≤ t i x)

/-- Definitional unfolding of `IsStrongWTTripleWitness`. -/
lemma isStrongWTTripleWitness_def (υ α β σ : ℝ) {K : ℕ} (p : Fin K → ℝ)
    (w t : Fin K → ℝ → ℝ) :
    IsStrongWTTripleWitness υ α β σ p w t =
      (IsWTTripleWitness υ α β σ p w t ∧ (∀ i x, 0 ≤ w i x) ∧ (∀ i x, 0 ≤ t i x)) := rfl

/-- A triple `(υ, α, β)` is a WT-triple if it admits a finite ensemble witness `(σ; p, w, t)`. -/
@[expose, nolint defsWithUnderscore]
def IsWTTriple (υ α β : ℝ) : Prop :=
  ∃ (σ : ℝ) (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ), IsWTTripleWitness υ α β σ p w t

/-- Definitional unfolding of `IsWTTriple`. -/
lemma isWTTriple_def (υ α β : ℝ) :
    IsWTTriple υ α β =
      (∃ (σ : ℝ) (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
        IsWTTripleWitness υ α β σ p w t) := rfl

/-- A triple `(υ, α, β)` is a strong WT-triple if it admits a pointwise nonnegative ensemble
witness `(σ; p, w, t)`. -/
@[expose, nolint defsWithUnderscore]
def IsStrongWTTriple (υ α β : ℝ) : Prop :=
  ∃ (σ : ℝ) (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
    IsStrongWTTripleWitness υ α β σ p w t

/-- Definitional unfolding of `IsStrongWTTriple`. -/
lemma isStrongWTTriple_def (υ α β : ℝ) :
    IsStrongWTTriple υ α β =
      (∃ (σ : ℝ) (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
        IsStrongWTTripleWitness υ α β σ p w t) := rfl

section WitnessAPI
variable {υ α β σ : ℝ} {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}

lemma IsStrongWTTripleWitness.isWTTripleWitness
    (h : IsStrongWTTripleWitness υ α β σ p w t) : IsWTTripleWitness υ α β σ p w t := h.1
lemma IsStrongWTTripleWitness.w_nonneg
    (h : IsStrongWTTripleWitness υ α β σ p w t) (i : Fin K) (x : ℝ) : 0 ≤ w i x := h.2.1 i x
lemma IsStrongWTTripleWitness.t_nonneg
    (h : IsStrongWTTripleWitness υ α β σ p w t) (i : Fin K) (x : ℝ) : 0 ≤ t i x := h.2.2 i x

/-- Every strong WT-triple is a WT-triple. -/
theorem IsStrongWTTriple.isWTTriple (h : IsStrongWTTriple υ α β) : IsWTTriple υ α β := by
  obtain ⟨σ, K, p, w, t, hw⟩ := h; exact ⟨σ, K, p, w, t, hw.isWTTripleWitness⟩

lemma IsWTTripleWitness.pos_k (h : IsWTTripleWitness υ α β σ p w t) : 0 < K := h.1
lemma IsWTTripleWitness.pos_upsilon (h : IsWTTripleWitness υ α β σ p w t) : 0 < υ := h.2.1
lemma IsWTTripleWitness.pos_alpha (h : IsWTTripleWitness υ α β σ p w t) : 0 < α := h.2.2.1
lemma IsWTTripleWitness.pos_beta (h : IsWTTripleWitness υ α β σ p w t) : 0 < β := h.2.2.2.1
lemma IsWTTripleWitness.two_mul_le_sigma (h : IsWTTripleWitness υ α β σ p w t) : 2 * υ ≤ σ :=
  h.2.2.2.2.1
lemma IsWTTripleWitness.pos_sigma (h : IsWTTripleWitness υ α β σ p w t) : 0 < σ := by
  linarith [h.pos_upsilon, h.two_mul_le_sigma]
lemma IsWTTripleWitness.p_nonneg (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) : 0 ≤ p i :=
  h.2.2.2.2.2.1 i
lemma IsWTTripleWitness.sum_p_eq_one (h : IsWTTripleWitness υ α β σ p w t) : ∑ i, p i = 1 :=
  h.2.2.2.2.2.2.1
lemma IsWTTripleWitness.w_meas (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) :
    AEStronglyMeasurable (w i) volume := (h.2.2.2.2.2.2.2.1 i).1
lemma IsWTTripleWitness.w_sq_int (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) :
    Integrable (fun x ↦ w i x ^ 2) := (h.2.2.2.2.2.2.2.1 i).2.1
lemma IsWTTripleWitness.w_supp (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) {x : ℝ}
    (hx : x ∉ Set.Icc 0 υ) : w i x = 0 := (h.2.2.2.2.2.2.2.1 i).2.2.1 x hx
lemma IsWTTripleWitness.w_int1 (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) :
    ∫ x : ℝ, w i x = 1 := (h.2.2.2.2.2.2.2.1 i).2.2.2
lemma IsWTTripleWitness.t_meas (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) :
    AEStronglyMeasurable (t i) volume := (h.2.2.2.2.2.2.2.2.1 i).1
lemma IsWTTripleWitness.t_sq_int (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) :
    Integrable (fun x ↦ t i x ^ 2) := (h.2.2.2.2.2.2.2.2.1 i).2.1
lemma IsWTTripleWitness.t_supp (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) {x : ℝ}
    (hx : x ∉ Set.Icc (-υ) σ) : t i x = 0 := (h.2.2.2.2.2.2.2.2.1 i).2.2.1 x hx
lemma IsWTTripleWitness.t_flat (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (σ - υ)) : t i x = 1 := (h.2.2.2.2.2.2.2.2.1 i).2.2.2 x hx
lemma IsWTTripleWitness.sum_t_sq_le (h : IsWTTripleWitness υ α β σ p w t) :
    ∑ i, p i * ∫ x : ℝ, t i x ^ 2 ≤ σ + α := h.2.2.2.2.2.2.2.2.2.1
lemma IsWTTripleWitness.sum_w_sq_le (h : IsWTTripleWitness υ α β σ p w t) :
    ∑ i, p i * ∫ x : ℝ, w i x ^ 2 ≤ β := h.2.2.2.2.2.2.2.2.2.2.1
lemma IsWTTripleWitness.expected_ww_nonneg (h : IsWTTripleWitness υ α β σ p w t) (x : ℝ) :
    0 ≤ ∑ i, p i * Real.realConv (w i) (tilde (w i)) x := h.2.2.2.2.2.2.2.2.2.2.2.1 x
lemma IsWTTripleWitness.one_le_expected_wt (h : IsWTTripleWitness υ α β σ p w t) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 σ) : 1 ≤ ∑ i, p i * Real.realConv (w i) (t i) x :=
  h.2.2.2.2.2.2.2.2.2.2.2.2 x hx

/-- Every WT-triple has positive window width `υ > 0`. -/
theorem IsWTTriple.pos_upsilon (h : IsWTTriple υ α β) : 0 < υ := by
  obtain ⟨_, _, _, _, _, hw⟩ := h; exact hw.pos_upsilon
/-- Every WT-triple has positive excess table parameter `α > 0`. -/
theorem IsWTTriple.pos_alpha (h : IsWTTriple υ α β) : 0 < α := by
  obtain ⟨_, _, _, _, _, hw⟩ := h; exact hw.pos_alpha
/-- Every WT-triple has positive window $L^2$ parameter `β > 0`. -/
theorem IsWTTriple.pos_beta (h : IsWTTriple υ α β) : 0 < β := by
  obtain ⟨_, _, _, _, _, hw⟩ := h; exact hw.pos_beta
/-- Every strong WT-triple has positive window width `υ > 0`. -/
theorem IsStrongWTTriple.pos_upsilon (h : IsStrongWTTriple υ α β) : 0 < υ :=
  h.isWTTriple.pos_upsilon
/-- Every strong WT-triple has positive excess table parameter `α > 0`. -/
theorem IsStrongWTTriple.pos_alpha (h : IsStrongWTTriple υ α β) : 0 < α :=
  h.isWTTriple.pos_alpha
/-- Every strong WT-triple has positive window $L^2$ parameter `β > 0`. -/
theorem IsStrongWTTriple.pos_beta (h : IsStrongWTTriple υ α β) : 0 < β :=
  h.isWTTriple.pos_beta

/-- Each window atom `w i` in a WT-triple witness is integrable on `ℝ`. -/
theorem IsWTTripleWitness.integrable_w (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) :
    Integrable (w i) :=
  integrable_of_sq_integrable_of_support_Icc (h.w_meas i) (h.w_sq_int i) fun _ ↦ h.w_supp i

/-- Each table atom `t i` in a WT-triple witness is integrable on `ℝ`. -/
theorem IsWTTripleWitness.integrable_t (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) :
    Integrable (t i) :=
  integrable_of_sq_integrable_of_support_Icc (h.t_meas i) (h.t_sq_int i) fun _ ↦ h.t_supp i

/-- Continuity of the expected window-table convolution `x ↦ ∑ i, p i * (w i * t i) x`. -/
theorem IsWTTripleWitness.continuous_expected_realConv_w_t
    (h : IsWTTripleWitness υ α β σ p w t) :
    Continuous fun x : ℝ ↦ ∑ i : Fin K, p i * Real.realConv (w i) (t i) x :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul <|
    continuous_realConv_of_sq_integrable (h.w_meas i) (h.t_meas i) (h.w_sq_int i) (h.t_sq_int i)

/-- Extension of `1 ≤ ∑ i, p i * (w i * t i) x` from `(0, σ)` to `[0, σ]` by continuity. -/
theorem IsWTTripleWitness.one_le_expected_realConv_w_t_Icc
    (h : IsWTTripleWitness υ α β σ p w t) {x : ℝ} (hx : x ∈ Set.Icc 0 σ) :
    1 ≤ ∑ i : Fin K, p i * Real.realConv (w i) (t i) x := by
  let g : ℝ → ℝ := fun y ↦ ∑ i : Fin K, p i * Real.realConv (w i) (t i) y
  have hclosed : IsClosed {y : ℝ | 1 ≤ g y} :=
    isClosed_Ici.preimage h.continuous_expected_realConv_w_t
  have hcl : Set.Icc 0 σ ⊆ {y : ℝ | 1 ≤ g y} := by
    rw [← closure_Ioo h.pos_sigma.ne]
    exact hclosed.closure_subset_iff.mpr fun _ hy ↦ h.one_le_expected_wt hy
  exact hcl hx

/-- Continuity of the expected window autocorrelation `x ↦ ∑ i, p i * (w i * ~w i) x`. -/
theorem IsWTTripleWitness.continuous_expected_realConv_w_tilde_w
    (h : IsWTTripleWitness υ α β σ p w t) :
    Continuous fun x : ℝ ↦ ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul <|
    continuous_realConv_of_sq_integrable (h.w_meas i)
      (aestronglyMeasurable_tilde_iff.mpr (h.w_meas i))
      (h.w_sq_int i) (by simpa [tilde_apply] using (h.w_sq_int i).comp_neg)

/-- Total integral of the expected window autocorrelation equals `1`. -/
theorem IsWTTripleWitness.integral_expected_realConv_w_tilde_w
    (h : IsWTTripleWitness υ α β σ p w t) :
    ∫ x : ℝ, (∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x) = 1 := by
  have hint (i : Fin K) : Integrable (fun x : ℝ ↦ p i * Real.realConv (w i) (tilde (w i)) x) :=
    (Real.integrable_realConv (h.integrable_w i)
      (integrable_tilde (h.integrable_w i))).const_mul (p i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hterm (i : Fin K) : ∫ x : ℝ, p i * Real.realConv (w i) (tilde (w i)) x = p i := by
    rw [integral_const_mul, integral_realConv_self_tilde (h.integrable_w i),
      h.w_int1 i, one_pow, mul_one]
  simp_rw [hterm, h.sum_p_eq_one]

/-- Pointwise upper bound `∑ i, p i * (w i * ~w i) x ≤ β` on the expected window
autocorrelation. -/
theorem IsWTTripleWitness.expected_realConv_w_tilde_w_le
    (h : IsWTTripleWitness υ α β σ p w t) (x : ℝ) :
    ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x ≤ β := by
  have hle (i : Fin K) : p i * Real.realConv (w i) (tilde (w i)) x ≤ p i * ∫ y : ℝ, w i y ^ 2 :=
    mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_realConv_tilde_le (h.w_meas i) (h.w_sq_int i) x)) (h.p_nonneg i)
  exact (Finset.sum_le_sum fun i _ ↦ hle i).trans h.sum_w_sq_le

/-- Each window autocorrelation `w i * ~w i` vanishes outside `[-υ, υ]`. -/
theorem IsWTTripleWitness.realConv_w_tilde_w_eq_zero_of_notMem
    (h : IsWTTripleWitness υ α β σ p w t) (i : Fin K) {x : ℝ} (hx : x ∉ Set.Icc (-υ) υ) :
    Real.realConv (w i) (tilde (w i)) x = 0 := by
  rw [Real.realConv_def]
  have hzero : (fun y : ℝ ↦ w i y * tilde (w i) (x - y)) = 0 := by
    ext y
    by_cases hy : y ∈ Set.Icc 0 υ
    · have hyx : y - x ∉ Set.Icc 0 υ := fun hm ↦ hx ⟨by linarith [hy.1, hm.2],
        by linarith [hy.2, hm.1]⟩
      simp [tilde_apply, h.w_supp i hyx]
    · simp [h.w_supp i hy]
  rw [hzero]; simp

/-- Monotonicity of `IsWTTripleWitness` in `(α, β)`. -/
theorem IsWTTripleWitness.mono {α' β' : ℝ} (h : IsWTTripleWitness υ α β σ p w t)
    (hα : α ≤ α') (hβ : β ≤ β') : IsWTTripleWitness υ α' β' σ p w t :=
  ⟨h.pos_k, h.pos_upsilon, h.pos_alpha.trans_le hα, h.pos_beta.trans_le hβ, h.two_mul_le_sigma,
    h.p_nonneg, h.sum_p_eq_one, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.sum_t_sq_le.trans (by linarith), h.sum_w_sq_le.trans hβ,
    h.expected_ww_nonneg, fun _ hx ↦ h.one_le_expected_wt hx⟩

/-- Monotonicity of `IsStrongWTTripleWitness` in `(α, β)`. -/
theorem IsStrongWTTripleWitness.mono {α' β' : ℝ} (h : IsStrongWTTripleWitness υ α β σ p w t)
    (hα : α ≤ α') (hβ : β ≤ β') : IsStrongWTTripleWitness υ α' β' σ p w t :=
  ⟨h.1.mono hα hβ, h.2⟩

/-- Monotonicity of `IsWTTriple` in `(α, β)`. -/
theorem IsWTTriple.mono {υ α β α' β' : ℝ} (h : IsWTTriple υ α β)
    (hα : α ≤ α') (hβ : β ≤ β') : IsWTTriple υ α' β' := by
  obtain ⟨σ, K, p, w, t, hw⟩ := h; exact ⟨σ, K, p, w, t, hw.mono hα hβ⟩

/-- Monotonicity of `IsStrongWTTriple` in `(α, β)`. -/
theorem IsStrongWTTriple.mono {υ α β α' β' : ℝ} (h : IsStrongWTTriple υ α β)
    (hα : α ≤ α') (hβ : β ≤ β') : IsStrongWTTriple υ α' β' := by
  obtain ⟨σ, K, p, w, t, hw⟩ := h; exact ⟨σ, K, p, w, t, hw.mono hα hβ⟩

end WitnessAPI

end WTTripleDefs

end Papers.arxiv_2610_36207
