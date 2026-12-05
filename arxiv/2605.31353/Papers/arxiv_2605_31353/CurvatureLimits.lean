module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Geng, Wenyi Zhang, "Sensing with Random
   Signals: The Role of Time Sharing", arXiv:2605.31353 (v1), https://arxiv.org/abs/2605.31353v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2605_31353.BPSKDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2605_31353.BPSKConvexity
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Probability.Distributions.FoldedNormal.Basic

/-!
# Normalized Frontier Curvature, Chord Deviations, and Curvature Ratio Limits (App. F)

Formalization of Appendix F (`full_v1.tex`, lines 1586–1751) of `arXiv:2605.31353v1`
(*Sensing with Random Signals: The Role of Time Sharing*):

1. **Low-SNR and high-SNR limits and sharp bounds of `bpskCurvatureRatio p γ` (Eqs. 72–74)**:
   - `bpskCurvatureRatio_strict_bounds` and `bpskCurvatureRatio_bounds`: for every fixed
     `p ∈ (1/2, 1)` and `γ > 0`,
     `2 / (2 * p - 1) < κ_p(γ) < 1 / (p * (1 - p) * log (p / (1 - p)))`.
   - `tendsto_bpskCurvatureRatio_nhdsGT_zero`: `lim_{γ → 0⁺} κ_p(γ) = 2 / (2 * p - 1)`.
   - `tendsto_bpskCurvatureRatio_atTop`:
     `lim_{γ → ∞} κ_p(γ) = 1 / (p * (1 - p) * log (p / (1 - p)))`.
2. **Normalized coordinates, signed curvature, and chord deviations (Eqs. 58–66, 70–71)**:
   - `normSensCoord_eq_one_sub_div`, `normCommCoord_eq_div`, and their first and second derivative
     formulas `deriv_normSensCoord_eq`, `deriv_deriv_normSensCoord_eq`, `deriv_normCommCoord_eq`,
     `deriv_deriv_normCommCoord_eq`.
   - `normSignedCurvature_eq_mul_neg_deriv_marginalCommCost` and `normSignedCurvature_sign_iff`:
     exact algebraic relation between `normSignedCurvature R G p` and
     `C_0''(G(p)) = -η'(p) / G'(p)`.
   - Endpoint identities (`normSensCoord_half`, `normSensCoord_one`, `normCommCoord_half`,
     `normCommCoord_one`) and regime characterizations (`normChordDev_concave_regime`,
     `normChordDev_strictConvex_regime`, `normChordDev_linear_regime`), plus a non-degenerate
     instantiation `witness_curvature_limits`.

## Main declarations

- `Papers.arxiv_2605_31353.bpskCurvatureRatio_strict_bounds`,
  `Papers.arxiv_2605_31353.bpskCurvatureRatio_bounds`,
  `Papers.arxiv_2605_31353.tendsto_bpskCurvatureRatio_nhdsGT_zero`,
  `Papers.arxiv_2605_31353.tendsto_bpskCurvatureRatio_atTop`.
- `Papers.arxiv_2605_31353.normSensCoord_eq_one_sub_div`,
  `Papers.arxiv_2605_31353.normCommCoord_eq_div`,
  `Papers.arxiv_2605_31353.deriv_normSensCoord_eq`,
  `Papers.arxiv_2605_31353.deriv_deriv_normSensCoord_eq`,
  `Papers.arxiv_2605_31353.deriv_normCommCoord_eq`,
  `Papers.arxiv_2605_31353.deriv_deriv_normCommCoord_eq`,
  `Papers.arxiv_2605_31353.normSignedCurvature_eq_mul_neg_deriv_marginalCommCost`,
  `Papers.arxiv_2605_31353.normSignedCurvature_sign_iff`.
- `Papers.arxiv_2605_31353.normSensCoord_half`, `Papers.arxiv_2605_31353.normSensCoord_one`,
  `Papers.arxiv_2605_31353.normCommCoord_half`, `Papers.arxiv_2605_31353.normCommCoord_one`,
  `Papers.arxiv_2605_31353.normChordDev_concave_regime`,
  `Papers.arxiv_2605_31353.normChordDev_strictConvex_regime`,
  `Papers.arxiv_2605_31353.normChordDev_linear_regime`,
  `Papers.arxiv_2605_31353.witness_curvature_limits`.

## Source correspondence

`full_v1.tex` (`arXiv:2605.31353v1`):
- App. F (`\label{app:numerical_curvature}`, L1586–1751): normalized coordinates `(x(p), y(p))`,
  normalized signed curvature `\widetilde{\mathcal{K}}(p)`, endpoint chord deviations
  `\Delta_{\mathrm{TS,n}}` and `\Delta_{\mathrm{ch,n}}`, and low/high-SNR limits & bounds of
  `\kappa_p(\gamma)` (Eqs. 72–74).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_31353

open scoped Topology
open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter

/-! ### 1. Low-SNR and High-SNR Bounds and Limits of `bpskCurvatureRatio` (Eqs. 72–74) -/

section CurvatureRatioLimits

private lemma abs_tanh_lt_one' (x : ℝ) : |Real.tanh x| < 1 := abs_lt.mpr
  ⟨by linarith [Real.one_add_tanh x, div_pos (Real.exp_pos x) (Real.cosh_pos x)],
   by linarith [Real.one_sub_tanh x, div_pos (Real.exp_pos (-x)) (Real.cosh_pos x)]⟩

private lemma tanh_mem_Ioo' {v : ℝ} (hv : 0 < v) : Real.tanh v ∈ Ioo (0 : ℝ) 1 :=
  ⟨by simpa only [Real.tanh_zero] using Real.tanh_strictMono hv, (abs_lt.mp (abs_tanh_lt_one' v)).2⟩

private lemma mul_mem_Ioo' {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    a * b ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos ha.1 hb.1, by simpa only [mul_one] using mul_lt_mul' ha.2.le hb.2 hb.1.le zero_lt_one⟩

private lemma artanh_pos' {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < Real.artanh x :=
  lt_of_lt_of_le hx.1 (Real.self_le_artanh hx.1.le hx.2)

private lemma artanh_mono_Ico {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    Real.artanh x ≤ Real.artanh y := by
  have hmono : StrictMonoOn Real.artanh (Ioo (-1 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1) Real.continuousOn_artanh fun z hz ↦ ?_
    rw [interior_Ioo] at hz
    rw [(Real.hasDerivAt_artanh hz).deriv]
    exact inv_pos.mpr (by nlinarith [hz.1, hz.2])
  exact hmono.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hy1⟩ hxy

private lemma artanh_two_mul_sub_one {p : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    Real.artanh (2 * p - 1) = Real.log (p / (1 - p)) / 2 := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have h2p : 2 - 2 * p ≠ 0 := by linarith
  have hdiv : (1 + (2 * p - 1)) / (1 - (2 * p - 1)) = p / (1 - p) := by
    calc (1 + (2 * p - 1)) / (1 - (2 * p - 1)) = (2 * p) / (2 * (1 - p)) := by ring
      _ = p / (1 - p) := by field_simp [hp1.ne']
  rw [Real.artanh, hdiv, Real.log_sqrt (div_pos hp0 hp1).le]

private lemma two_mul_inv_one_sub_sq_artanh_eq {p : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    2 * (1 / ((1 - (2 * p - 1) ^ 2) * Real.artanh (2 * p - 1))) =
      1 / (p * (1 - p) * Real.log (p / (1 - p))) := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hlog : 0 < Real.log (p / (1 - p)) :=
    Real.log_pos ((one_lt_div hp1).mpr (by linarith [hp.1]))
  have hsq : 1 - (2 * p - 1) ^ 2 = 4 * p * (1 - p) := by ring
  rw [hsq, artanh_two_mul_sub_one hp]
  field_simp [hp0.ne', hp1.ne', hlog.ne']; norm_num

private lemma foldedNormalPDFReal_diag_le_gauss' {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    foldedNormalPDFReal γ (Real.sqrt γ) v ≤
      (Real.sqrt (2 / Real.pi) / Real.sqrt γ * Real.exp (γ / 2)) *
        Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2) := by
  rw [foldedNormalPDFReal_eq_cosh (Real.sqrt_pos.mpr hγ) hv, Real.sq_sqrt hγ.le,
    mul_div_cancel_left₀ v hγ.ne']
  have hcosh : Real.cosh v ≤ Real.exp v := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -v ≤ v by linarith)]
  have hexp : Real.exp (-(v ^ 2 + γ ^ 2) / (2 * γ)) * Real.exp v ≤
      Real.exp (γ / 2) * Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2g : (2 * γ : ℝ) ≠ 0 := by positivity
    have h1 : -(v ^ 2 + γ ^ 2) / (2 * γ) + v = (-v ^ 2 - γ ^ 2 + 2 * γ * v) / (2 * γ) := by
      calc -(v ^ 2 + γ ^ 2) / (2 * γ) + v
          = -(v ^ 2 + γ ^ 2) / (2 * γ) + (2 * γ * v) / (2 * γ) := by
            rw [mul_div_cancel_left₀ v h2g]
        _ = (-v ^ 2 - γ ^ 2 + 2 * γ * v) / (2 * γ) := by rw [← add_div]; congr 1; ring
    have h2 : γ / 2 + -(1 / (2 * γ)) * (v - γ) ^ 2 = (-v ^ 2 + 2 * γ * v) / (2 * γ) := by
      calc γ / 2 + -(1 / (2 * γ)) * (v - γ) ^ 2
          = (γ * γ) / (2 * γ) + -(v - γ) ^ 2 / (2 * γ) := by
            rw [mul_comm 2 γ, mul_div_mul_left γ 2 hγ.ne']; ring
        _ = (-v ^ 2 + 2 * γ * v) / (2 * γ) := by rw [← add_div]; congr 1; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg γ]) (by positivity)
  calc Real.sqrt (2 / Real.pi) / Real.sqrt γ * Real.exp (-(v ^ 2 + γ ^ 2) / (2 * γ)) * Real.cosh v
      ≤ Real.sqrt (2 / Real.pi) / Real.sqrt γ *
        (Real.exp (-(v ^ 2 + γ ^ 2) / (2 * γ)) * Real.exp v) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le) (by positivity)
    _ ≤ Real.sqrt (2 / Real.pi) / Real.sqrt γ *
        (Real.exp (γ / 2) * Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 / Real.pi) / Real.sqrt γ * Real.exp (γ / 2)) *
        Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2) := by rw [mul_assoc]

private lemma integrableOn_foldedNormalPDFReal_Ioi' {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (foldedNormalPDFReal γ (Real.sqrt γ)) (Ioi 0) volume := by
  have hg : Integrable (fun v : ℝ ↦ Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * γ))).comp_sub_right γ
  refine (hg.const_mul (Real.sqrt (2 / Real.pi) / Real.sqrt γ *
    Real.exp (γ / 2))).integrableOn.mono'
    (measurable_foldedNormalPDFReal γ (Real.sqrt γ)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (foldedNormalPDFReal_nonneg _ _ _)]
  exact foldedNormalPDFReal_diag_le_gauss' hγ hv

private lemma bpskBM_tanh_pos' {m v : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hv : 0 < v) :
    0 < bpskBM m (Real.tanh v) := by
  have ht := tanh_mem_Ioo' hv
  rw [bpskBM_def]; exact mul_pos ht.1 (artanh_pos' (mul_mem_Ioo' hm ht))

private lemma bpskBM_tanh_le_artanh {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (v : ℝ) :
    |bpskBM m (Real.tanh v)| ≤ Real.artanh m := by
  rw [bpskBM_def, abs_mul, ← Real.artanh_abs, abs_mul, abs_of_pos hm.1]
  have hprod : m * |Real.tanh v| ≤ m :=
    mul_le_of_le_one_right hm.1.le (abs_tanh_lt_one' v).le
  have hnn : 0 ≤ m * |Real.tanh v| := mul_nonneg hm.1.le (abs_nonneg _)
  have hle : Real.artanh (m * |Real.tanh v|) ≤ Real.artanh m :=
    artanh_mono_Ico hnn hprod hm.2
  have ha_nn : 0 ≤ Real.artanh (m * |Real.tanh v|) :=
    le_trans hnn (Real.self_le_artanh hnn (lt_of_le_of_lt hprod hm.2))
  exact (mul_le_mul (abs_tanh_lt_one' v).le hle ha_nn zero_le_one).trans (by rw [one_mul])

private lemma bpskAM_tanh_le_inv_one_sub_sq {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (v : ℝ) :
    |bpskAM m (Real.tanh v)| ≤ 1 / (1 - m ^ 2) := by
  have h1m2 : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  have ht2 : Real.tanh v ^ 2 ≤ 1 := by
    rw [← sq_abs (Real.tanh v)]; nlinarith [abs_nonneg (Real.tanh v), abs_tanh_lt_one' v]
  have hden_ge : 1 - m ^ 2 ≤ 1 - (m * Real.tanh v) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg m]
  rw [bpskAM_def, abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le h1m2 hden_ge).le)]
  exact div_le_div₀ zero_le_one ht2 h1m2 hden_ge

private lemma continuousOn_bpskBM_tanh' {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun v ↦ bpskBM m (Real.tanh v)) (Ioi 0) := by
  have hfn : (fun v ↦ bpskBM m (Real.tanh v)) =
      fun v ↦ Real.tanh v * Real.artanh (m * Real.tanh v) := funext fun v ↦ bpskBM_def m _
  rw [hfn]
  refine Real.continuous_tanh.continuousOn.mul
    (Real.continuousOn_artanh.comp (continuous_const.mul Real.continuous_tanh).continuousOn
      fun v _ ↦ abs_lt.mp ?_)
  change |m * Real.tanh v| < 1
  rw [abs_mul, abs_of_pos hm.1]
  exact (mul_le_of_le_one_right hm.1.le (abs_tanh_lt_one' v).le).trans_lt hm.2

private lemma continuousOn_bpskAM_tanh' {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun v ↦ bpskAM m (Real.tanh v)) (Ioi 0) := by
  have hfn : (fun v ↦ bpskAM m (Real.tanh v)) =
      fun v ↦ Real.tanh v ^ 2 / (1 - (m * Real.tanh v) ^ 2) := funext fun v ↦ bpskAM_def m _
  rw [hfn]
  refine (Real.continuous_tanh.pow 2).continuousOn.div
    (continuousOn_const.sub ((continuous_const.mul Real.continuous_tanh).pow 2).continuousOn)
    fun v _ ↦ ?_
  have ht2 : Real.tanh v ^ 2 ≤ 1 := by
    rw [← sq_abs (Real.tanh v)]; nlinarith [abs_nonneg (Real.tanh v), abs_tanh_lt_one' v]
  rw [mul_pow]; nlinarith [hm.1, hm.2, sq_nonneg m]

private lemma integrableOn_bpskBM_fn {m γ : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    IntegrableOn (fun v ↦ bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v)
      (Ioi 0) volume := by
  refine ((integrableOn_foldedNormalPDFReal_Ioi' hγ).const_mul (Real.artanh m)).mono'
    (((continuousOn_bpskBM_tanh' hm).aestronglyMeasurable measurableSet_Ioi).mul
      (measurable_foldedNormalPDFReal γ (Real.sqrt γ)).aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (foldedNormalPDFReal_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (bpskBM_tanh_le_artanh hm v) (foldedNormalPDFReal_nonneg _ _ _)

private lemma integrableOn_bpskAM_fn {m γ : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    IntegrableOn (fun v ↦ bpskAM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v)
      (Ioi 0) volume := by
  refine ((integrableOn_foldedNormalPDFReal_Ioi' hγ).const_mul (1 / (1 - m ^ 2))).mono'
    (((continuousOn_bpskAM_tanh' hm).aestronglyMeasurable measurableSet_Ioi).mul
      (measurable_foldedNormalPDFReal γ (Real.sqrt γ)).aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (foldedNormalPDFReal_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (bpskAM_tanh_le_inv_one_sub_sq hm v)
    (foldedNormalPDFReal_nonneg _ _ _)

private lemma setIntegral_Ioi_pos' {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0) volume)
    (hpos : ∀ v ∈ Ioi (0 : ℝ), 0 < f v) : 0 < ∫ v in Ioi (0 : ℝ), f v := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hv ↦ (hpos _ hv).le) hint]
  have hvol : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  exact lt_of_lt_of_le hvol (measure_mono fun _ hv ↦ (hpos _ hv).ne')

private lemma integral_bpskBM_fn_pos {m γ : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    0 < ∫ v in Ioi (0 : ℝ), bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v :=
  setIntegral_Ioi_pos' (integrableOn_bpskBM_fn hm hγ) fun _ hv ↦
    mul_pos (bpskBM_tanh_pos' hm hv) ((foldedNormalPDFReal_pos_iff (Real.sqrt_pos.mpr hγ)).mpr hv)

/-- Sharp strict bounds on the BPSK-AWGN kernel curvature ratio `κ_p(γ)` for `p ∈ (1/2, 1)`
and `γ > 0` (App. F, Eq. 74). -/
theorem bpskCurvatureRatio_strict_bounds {p γ : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) (hγ : 0 < γ) :
    2 / (2 * p - 1) < bpskCurvatureRatio p γ ∧
      bpskCurvatureRatio p γ < 1 / (p * (1 - p) * Real.log (p / (1 - p))) := by
  set m := 2 * p - 1
  have hm : m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  set L := 1 / m
  set U := 1 / ((1 - m ^ 2) * Real.artanh m)
  set g : ℝ → ℝ := fun v ↦ bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v
  set h : ℝ → ℝ := fun v ↦ bpskAM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v
  have hint_g : IntegrableOn g (Ioi 0) volume := integrableOn_bpskBM_fn hm hγ
  have hint_h : IntegrableOn h (Ioi 0) volume := integrableOn_bpskAM_fn hm hγ
  have hg_pos : ∀ v ∈ Ioi (0 : ℝ), 0 < g v := fun v hv ↦
    mul_pos (bpskBM_tanh_pos' hm hv) ((foldedNormalPDFReal_pos_iff (Real.sqrt_pos.mpr hγ)).mpr hv)
  have hh_eq : ∀ v ∈ Ioi (0 : ℝ), h v = bpskPsi m (Real.tanh v) * g v := fun v hv ↦ by
    dsimp only [h, g]; rw [bpskPsi_def, ← mul_assoc,
      div_mul_cancel₀ _ (bpskBM_tanh_pos' hm hv).ne']
  have hlow_lt : L * ∫ v in Ioi (0 : ℝ), g v < ∫ v in Ioi (0 : ℝ), h v := by
    have hpos := setIntegral_Ioi_pos' (hint_h.sub (hint_g.const_mul L)) fun v hv ↦ by
      dsimp only [Pi.sub_apply]
      have hψ := (bpskPsi_bounds hm (tanh_mem_Ioo' hv)).1
      rw [hh_eq v hv]; nlinarith [hg_pos v hv]
    change 0 < ∫ v in Ioi (0 : ℝ), (h v - L * g v) at hpos
    rw [integral_sub hint_h (hint_g.const_mul L), integral_const_mul] at hpos; linarith
  have hhigh_lt : ∫ v in Ioi (0 : ℝ), h v < U * ∫ v in Ioi (0 : ℝ), g v := by
    have hpos := setIntegral_Ioi_pos' ((hint_g.const_mul U).sub hint_h) fun v hv ↦ by
      dsimp only [Pi.sub_apply]
      have hψ := (bpskPsi_bounds hm (tanh_mem_Ioo' hv)).2
      rw [hh_eq v hv]; nlinarith [hg_pos v hv]
    change 0 < ∫ v in Ioi (0 : ℝ), (U * g v - h v) at hpos
    rw [integral_sub (hint_g.const_mul U) hint_h, integral_const_mul] at hpos; linarith
  have hden_pos : 0 < ∫ v in Ioi (0 : ℝ), g v := integral_bpskBM_fn_pos hm hγ
  rw [bpskCurvatureRatio_eq_foldedNormal_ratio hp hγ]
  change 2 / (2 * p - 1) < 2 * (∫ v in Ioi (0 : ℝ), h v) / (∫ v in Ioi (0 : ℝ), g v) ∧
    2 * (∫ v in Ioi (0 : ℝ), h v) / (∫ v in Ioi (0 : ℝ), g v) <
      1 / (p * (1 - p) * Real.log (p / (1 - p)))
  refine ⟨?_, ?_⟩
  · have h1 : L < (∫ v in Ioi (0 : ℝ), h v) / (∫ v in Ioi (0 : ℝ), g v) :=
      (lt_div_iff₀ hden_pos).mpr (by linarith)
    have h2 : 2 / (2 * p - 1) = 2 * L := by dsimp only [L, m]; ring
    rw [h2, mul_div_assoc]; exact mul_lt_mul_of_pos_left h1 (by norm_num)
  · have h1 : (∫ v in Ioi (0 : ℝ), h v) / (∫ v in Ioi (0 : ℝ), g v) < U :=
      (div_lt_iff₀ hden_pos).mpr (by linarith)
    have h2 : 1 / (p * (1 - p) * Real.log (p / (1 - p))) = 2 * U :=
      (two_mul_inv_one_sub_sq_artanh_eq hp).symm
    rw [h2, mul_div_assoc]; exact mul_lt_mul_of_pos_left h1 (by norm_num)

/-- Non-strict bounds on the BPSK-AWGN kernel curvature ratio `κ_p(γ)` for `p ∈ (1/2, 1)`
and `γ > 0` (App. F, Eq. 74). -/
theorem bpskCurvatureRatio_bounds {p γ : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) (hγ : 0 < γ) :
    2 / (2 * p - 1) ≤ bpskCurvatureRatio p γ ∧
      bpskCurvatureRatio p γ ≤ 1 / (p * (1 - p) * Real.log (p / (1 - p))) :=
  ⟨(bpskCurvatureRatio_strict_bounds hp hγ).1.le, (bpskCurvatureRatio_strict_bounds hp hγ).2.le⟩

private lemma bpskPsi_sub_inv_le {m u : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    bpskPsi m u - 1 / m ≤ (m / (1 - m ^ 2)) * u ^ 2 := by
  have hmu := mul_mem_Ioo' hm hu
  have h1mu2 : 0 < 1 - (m * u) ^ 2 := by nlinarith [hmu.1, hmu.2]
  have h1m2 : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  have hart : m * u ≤ Real.artanh (m * u) := Real.self_le_artanh hmu.1.le hmu.2
  have hψ_le : bpskPsi m u ≤ 1 / (m * (1 - (m * u) ^ 2)) := by
    rw [bpskPsi_def, bpskAM_def, bpskBM_def]
    have heq : u ^ 2 / (1 - (m * u) ^ 2) / (u * Real.artanh (m * u)) =
        u / ((1 - (m * u) ^ 2) * Real.artanh (m * u)) := by
      field_simp [hu.1.ne', h1mu2.ne', (artanh_pos' hmu).ne']
    rw [heq]
    have hmul_le : (1 - (m * u) ^ 2) * (m * u) ≤ (1 - (m * u) ^ 2) * Real.artanh (m * u) :=
      mul_le_mul_of_nonneg_left hart h1mu2.le
    have hdiv_le := div_le_div_of_nonneg_left hu.1.le (mul_pos h1mu2 hmu.1) hmul_le
    have heq2 : u / ((1 - (m * u) ^ 2) * (m * u)) = 1 / (m * (1 - (m * u) ^ 2)) := by
      field_simp [hu.1.ne', hm.1.ne', h1mu2.ne']
    linarith
  have hdiff : 1 / (m * (1 - (m * u) ^ 2)) - 1 / m = (m / (1 - (m * u) ^ 2)) * u ^ 2 := by
    have h1mu2' : 1 - m ^ 2 * u ^ 2 ≠ 0 := by nlinarith [hmu.1, hmu.2]
    field_simp [hm.1.ne', h1mu2.ne', h1mu2']; ring
  have hden_le : 1 - m ^ 2 ≤ 1 - (m * u) ^ 2 := by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith [sq_nonneg m]
  have hfrac : m / (1 - (m * u) ^ 2) ≤ m / (1 - m ^ 2) :=
    div_le_div_of_nonneg_left hm.1.le h1m2 hden_le
  nlinarith [sq_nonneg u]

private lemma bpskBM_bounds_sq {m u : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    m * u ^ 2 ≤ bpskBM m u ∧ bpskBM m u ≤ (m / (1 - m ^ 2)) * u ^ 2 := by
  have hmu := mul_mem_Ioo' hm hu
  have h1m2 : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  refine ⟨?_, ?_⟩
  · rw [bpskBM_def]
    calc m * u ^ 2 = u * (m * u) := by ring
      _ ≤ u * Real.artanh (m * u) :=
          mul_le_mul_of_nonneg_left (Real.self_le_artanh hmu.1.le hmu.2) hu.1.le
  · rw [bpskBM_def]
    have hle :=
      mul_le_mul_of_nonneg_left (Real.artanh_le_self_div_one_sub_sq hmu.1.le hmu.2) hu.1.le
    have hden_le : 1 - m ^ 2 ≤ 1 - (m * u) ^ 2 := by
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith [sq_nonneg m]
    have hfrac : m / (1 - (m * u) ^ 2) ≤ m / (1 - m ^ 2) :=
      div_le_div_of_nonneg_left hm.1.le h1m2 hden_le
    calc u * Real.artanh (m * u) ≤ u * (m * u / (1 - (m * u) ^ 2)) := hle
      _ = (m / (1 - (m * u) ^ 2)) * u ^ 2 := by ring
      _ ≤ (m / (1 - m ^ 2)) * u ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg u)

private lemma hasDerivAt_tanh_zero : HasDerivAt Real.tanh 1 0 := by
  have hneg : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) (0 : ℝ) := by
    have h := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hfn : (Real.exp ∘ fun x : ℝ ↦ -x) = fun x : ℝ ↦ Real.exp (-x) := rfl
    rw [hfn, neg_zero, Real.exp_zero, mul_neg, mul_one] at h
    exact h
  have hexp0 : HasDerivAt (fun x : ℝ ↦ Real.exp x) 1 (0 : ℝ) := by
    simpa only [Real.exp_zero] using Real.hasDerivAt_exp (0 : ℝ)
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp x - Real.exp (-x)) 2 (0 : ℝ) := by
    have h := hexp0.sub hneg
    have hfn : ((fun x : ℝ ↦ Real.exp x) - fun x : ℝ ↦ Real.exp (-x)) =
        fun x : ℝ ↦ Real.exp x - Real.exp (-x) := rfl
    rw [hfn, sub_neg_eq_add, one_add_one_eq_two] at h
    exact h
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp x + Real.exp (-x)) 0 (0 : ℝ) := by
    have h := hexp0.add hneg
    have hfn : ((fun x : ℝ ↦ Real.exp x) + fun x : ℝ ↦ Real.exp (-x)) =
        fun x : ℝ ↦ Real.exp x + Real.exp (-x) := rfl
    rw [hfn, add_neg_cancel] at h
    exact h
  have hdiv := h1.div h2 (by norm_num : Real.exp 0 + Real.exp (-0) ≠ 0)
  have hval : (2 * (Real.exp 0 + Real.exp (-0)) - (Real.exp 0 - Real.exp (-0)) * 0) /
      (Real.exp 0 + Real.exp (-0)) ^ 2 = 1 := by norm_num
  have hfn_div : ((fun x : ℝ ↦ Real.exp x - Real.exp (-x)) /
      fun x : ℝ ↦ Real.exp x + Real.exp (-x)) = Real.tanh := by
    ext x
    rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ two_ne_zero]
  rw [hfn_div, hval] at hdiv
  exact hdiv

private lemma tendsto_sqrt_div_tanh_sqrt_nhdsGT_zero :
    Tendsto (fun γ : ℝ ↦ Real.sqrt γ / Real.tanh (Real.sqrt γ))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hslope0 : Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.tanh (0 + t) - Real.tanh 0))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) :=
    hasDerivAt_tanh_zero.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ hx.ne')
  have hslope : Tendsto (fun x : ℝ ↦ Real.tanh x / x)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    refine hslope0.congr' (eventually_nhdsWithin_of_forall fun x _ ↦ ?_)
    rw [zero_add, Real.tanh_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hinv : Tendsto (fun x : ℝ ↦ x / Real.tanh x) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    simpa only [inv_div, inv_one] using hslope.inv₀ one_ne_zero
  have hsqrt : Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans
        (by rw [Real.sqrt_zero]),
        eventually_nhdsWithin_of_forall fun _ hγ ↦ Real.sqrt_pos.mpr hγ⟩
  exact hinv.comp hsqrt

private lemma pow_four_mul_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) (y : ℝ) :
    y ^ 4 * Real.exp (-c * y ^ 2) ≤ (16 / c ^ 2) * Real.exp (-(c / 2) * y ^ 2) := by
  have hx : 0 ≤ (c / 2) * y ^ 2 / 2 := by positivity
  have h1 : (c / 2) * y ^ 2 / 2 + 1 ≤ Real.exp ((c / 2) * y ^ 2 / 2) := Real.add_one_le_exp _
  have h2 : ((c / 2) * y ^ 2 / 2) ^ 2 ≤ Real.exp ((c / 2) * y ^ 2 / 2) ^ 2 :=
    pow_le_pow_left₀ hx (by linarith) 2
  rw [← Real.exp_nat_mul] at h2
  have hexp : Real.exp (-(c / 2) * y ^ 2) * Real.exp ((2 : ℕ) * ((c / 2) * y ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add,
      show -(c / 2) * y ^ 2 + (2 : ℕ) * ((c / 2) * y ^ 2 / 2) = 0 by norm_num; ring,
      Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(c / 2) * y ^ 2)).le
  have hle1 : Real.exp (-(c / 2) * y ^ 2) * ((c / 2) * y ^ 2 / 2) ^ 2 ≤ 1 := hmul.trans_eq hexp
  have h3 : (16 / c ^ 2) * (Real.exp (-(c / 2) * y ^ 2) * ((c / 2) * y ^ 2 / 2) ^ 2) =
      y ^ 4 * Real.exp (-(c / 2) * y ^ 2) := by field_simp [hc.ne']; ring
  have h5 := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 16 / c ^ 2)
  rw [h3, mul_one] at h5
  have hexp_le : Real.exp (-c * y ^ 2) ≤ Real.exp (-(c / 2) * y ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
  have hmul_y : y ^ 4 * Real.exp (-c * y ^ 2) ≤ y ^ 4 * Real.exp (-(c / 2) * y ^ 2) :=
    mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have h6 : y ^ 4 * Real.exp (-c * y ^ 2) ≤ 16 / c ^ 2 := hmul_y.trans h5
  calc y ^ 4 * Real.exp (-c * y ^ 2)
      = (y ^ 4 * Real.exp (-(c / 2) * y ^ 2)) * Real.exp (-(c / 2) * y ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (16 / c ^ 2) * Real.exp (-(c / 2) * y ^ 2) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le

private lemma integrable_pow_four_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ y ^ 4 * Real.exp (-c * y ^ 2)) volume := by
  refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul (16 / c ^ 2)).mono'
    (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_four_mul_exp_neg_mul_sq_le hc y

private lemma integral_pow_four_mul_foldedNormal_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∫ v in Ioi (0 : ℝ), v ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) v ≤
      (∫ y in Ioi (0 : ℝ),
        (2 * (Real.sqrt (2 / Real.pi) * Real.exp 1)) *
          (y ^ 4 * Real.exp (-(1 / 4) * y ^ 2))) * γ ^ 2 := by
  have hspos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hcov := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun v ↦ v ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) v) (0 : ℝ) hspos
  rw [mul_zero, smul_eq_mul] at hcov
  have hint_rhs : IntegrableOn (fun y : ℝ ↦
      (2 * (Real.sqrt (2 / Real.pi) * Real.exp 1)) *
        (y ^ 4 * Real.exp (-(1 / 4) * y ^ 2))) (Ioi 0) volume :=
    ((integrable_pow_four_mul_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).integrableOn
  have hpt : ∀ y ∈ Ioi (0 : ℝ),
      Real.sqrt γ * ((Real.sqrt γ * y) ^ 4 *
        foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y)) ≤
      γ ^ 2 * ((2 * (Real.sqrt (2 / Real.pi) * Real.exp 1)) *
        (y ^ 4 * Real.exp (-(1 / 4) * y ^ 2))) := fun y hy ↦ by
    have hdiag := foldedNormalPDFReal_diag_le_gauss' hγ0 (mul_pos hspos hy)
    have hexp : Real.exp (-(1 / (2 * γ)) * (Real.sqrt γ * y - γ) ^ 2) ≤
        Real.exp (1 / 2) * Real.exp (-(1 / 4) * y ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
      have h1 : -(1 / (2 * γ)) * (Real.sqrt γ * y - γ) ^ 2 =
          -(1 / 2) * y ^ 2 + Real.sqrt γ * y - γ / 2 := by
        have hexpand : (Real.sqrt γ * y - γ) ^ 2 =
            γ * y ^ 2 - 2 * γ * (Real.sqrt γ * y) + γ ^ 2 := by
          calc (Real.sqrt γ * y - γ) ^ 2 =
                Real.sqrt γ ^ 2 * y ^ 2 - 2 * γ * (Real.sqrt γ * y) + γ ^ 2 := by ring
            _ = γ * y ^ 2 - 2 * γ * (Real.sqrt γ * y) + γ ^ 2 := by rw [hsq]
        rw [hexpand]
        have hg1 : (γ * y ^ 2) / (2 * γ) = y ^ 2 / 2 := by
          rw [mul_comm 2 γ, mul_div_mul_left _ 2 hγ0.ne']
        have hg2 : (2 * γ * (Real.sqrt γ * y)) / (2 * γ) = Real.sqrt γ * y :=
          mul_div_cancel_left₀ _ (by positivity)
        have hg3 : (γ * γ) / (2 * γ) = γ / 2 := by
          rw [mul_comm 2 γ, mul_div_mul_left γ 2 hγ0.ne']
        rw [show -(1 / (2 * γ)) * (γ * y ^ 2 - 2 * γ * (Real.sqrt γ * y) + γ ^ 2) =
          -((γ * y ^ 2) / (2 * γ)) + (2 * γ * (Real.sqrt γ * y)) / (2 * γ) -
            (γ * γ) / (2 * γ) by ring, hg1, hg2, hg3]
        ring
      have h2 : Real.sqrt γ * y ≤ (1 / 4) * y ^ 2 + γ := by
        have hsq' : (y / 2 - Real.sqrt γ) ^ 2 = y ^ 2 / 4 - Real.sqrt γ * y + γ := by
          calc (y / 2 - Real.sqrt γ) ^ 2 = y ^ 2 / 4 - Real.sqrt γ * y + Real.sqrt γ ^ 2 := by ring
            _ = y ^ 2 / 4 - Real.sqrt γ * y + γ := by rw [hsq]
        linarith [sq_nonneg (y / 2 - Real.sqrt γ)]
      linarith [h1, h2, hγ1]
    have hpref : Real.sqrt (2 / Real.pi) / Real.sqrt γ * Real.exp (γ / 2) ≤
        Real.sqrt (2 / Real.pi) * Real.exp (1 / 2) / Real.sqrt γ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _))
        hspos.le
    have hpow : (Real.sqrt γ * y) ^ 4 = γ ^ 2 * y ^ 4 := by
      rw [mul_pow, show Real.sqrt γ ^ 4 = (Real.sqrt γ ^ 2) ^ 2 by ring, Real.sq_sqrt hγ0.le]
    have hmul := mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
    have hexp1 : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hfn : Real.sqrt γ * foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y) ≤
        Real.sqrt (2 / Real.pi) * Real.exp 1 * Real.exp (-(1 / 4) * y ^ 2) := by
      calc Real.sqrt γ * foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y)
          ≤ Real.sqrt γ * (Real.sqrt (2 / Real.pi) * Real.exp (1 / 2) / Real.sqrt γ *
              (Real.exp (1 / 2) * Real.exp (-(1 / 4) * y ^ 2))) :=
            mul_le_mul_of_nonneg_left (hdiag.trans hmul) hspos.le
        _ = Real.sqrt (2 / Real.pi) * (Real.exp (1 / 2) * Real.exp (1 / 2)) *
              Real.exp (-(1 / 4) * y ^ 2) := by
            field_simp [hspos.ne']
        _ = Real.sqrt (2 / Real.pi) * Real.exp 1 * Real.exp (-(1 / 4) * y ^ 2) := by
            rw [hexp1]
    have hnn : 0 ≤ γ ^ 2 * y ^ 4 := by positivity
    calc Real.sqrt γ * ((Real.sqrt γ * y) ^ 4 *
          foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y))
        = (γ ^ 2 * y ^ 4) * (Real.sqrt γ *
            foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y)) := by rw [hpow]; ring
      _ ≤ (γ ^ 2 * y ^ 4) * (Real.sqrt (2 / Real.pi) * Real.exp 1 *
            Real.exp (-(1 / 4) * y ^ 2)) := mul_le_mul_of_nonneg_left hfn hnn
      _ ≤ γ ^ 2 * ((2 * (Real.sqrt (2 / Real.pi) * Real.exp 1)) *
            (y ^ 4 * Real.exp (-(1 / 4) * y ^ 2))) := by
          have : 0 ≤ Real.sqrt (2 / Real.pi) * Real.exp 1 *
              (y ^ 4 * Real.exp (-(1 / 4) * y ^ 2)) * γ ^ 2 := by positivity
          linarith [show (γ ^ 2 * y ^ 4) * (Real.sqrt (2 / Real.pi) * Real.exp 1 *
              Real.exp (-(1 / 4) * y ^ 2)) =
              Real.sqrt (2 / Real.pi) * Real.exp 1 *
                (y ^ 4 * Real.exp (-(1 / 4) * y ^ 2)) * γ ^ 2 by ring,
            show γ ^ 2 * ((2 * (Real.sqrt (2 / Real.pi) * Real.exp 1)) *
              (y ^ 4 * Real.exp (-(1 / 4) * y ^ 2))) =
              2 * (Real.sqrt (2 / Real.pi) * Real.exp 1 *
                (y ^ 4 * Real.exp (-(1 / 4) * y ^ 2)) * γ ^ 2) by ring]
  have hint_lhs : IntegrableOn (fun y : ℝ ↦ Real.sqrt γ * ((Real.sqrt γ * y) ^ 4 *
      foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y))) (Ioi 0) volume := by
    refine (hint_rhs.const_mul (γ ^ 2)).mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    · have hm1 : Measurable (fun y : ℝ ↦ Real.sqrt γ * (Real.sqrt γ * y) ^ 4) := by fun_prop
      have hm2 : Measurable (fun y : ℝ ↦ foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y)) :=
        (measurable_foldedNormalPDFReal γ (Real.sqrt γ)).comp (by fun_prop)
      refine (hm1.mul hm2).aestronglyMeasurable.congr (Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.mul_apply]; ring
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hspos.le (mul_nonneg (by positivity)
        (foldedNormalPDFReal_nonneg _ _ _)))]
      exact hpt y hy
  have hmono := setIntegral_mono_on hint_lhs (hint_rhs.const_mul (γ ^ 2)) measurableSet_Ioi hpt
  rw [integral_const_mul (γ ^ 2)] at hmono
  have hcov' : ∫ x in Ioi (0 : ℝ), Real.sqrt γ *
      ((Real.sqrt γ * x) ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * x)) =
      ∫ v in Ioi (0 : ℝ), v ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) v := by
    rw [integral_const_mul (Real.sqrt γ)]; exact hcov
  rw [hcov', mul_comm (γ ^ 2)] at hmono
  exact hmono

private lemma integral_bpskBM_fn_ge_lowSNR {m γ : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (m * (Real.sqrt (2 / Real.pi) * Real.exp (-9 / 2))) * Real.tanh (Real.sqrt γ) ^ 2 ≤
      ∫ v in Ioi (0 : ℝ), bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v := by
  have hspos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hcov := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun v ↦ bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v) (0 : ℝ) hspos
  rw [mul_zero, smul_eq_mul] at hcov
  have hint_integrand : IntegrableOn (fun y : ℝ ↦ Real.sqrt γ *
      (bpskBM m (Real.tanh (Real.sqrt γ * y)) *
        foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y))) (Ioi 0) volume := by
    have h1 := (integrableOn_Ioi_comp_mul_left_iff
      (fun v ↦ bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v) 0 hspos).mpr
      (by simpa only [mul_zero] using integrableOn_bpskBM_fn hm hγ0)
    exact h1.const_mul (Real.sqrt γ)
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun y hy ↦ lt_trans zero_lt_one hy.1
  have hmono_int := setIntegral_mono_set hint_integrand
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      mul_nonneg hspos.le (mul_nonneg (bpskBM_tanh_pos' hm (mul_pos hspos hy)).le
        (foldedNormalPDFReal_nonneg _ _ _))) hsub.eventuallySubset
  have hpt : ∀ y ∈ Ioc (1 : ℝ) 2,
      (m * (Real.sqrt (2 / Real.pi) * Real.exp (-9 / 2))) * Real.tanh (Real.sqrt γ) ^ 2 ≤
      Real.sqrt γ * (bpskBM m (Real.tanh (Real.sqrt γ * y)) *
        foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y)) := fun y hy ↦ by
    have hy0 : 0 < y := lt_trans zero_lt_one hy.1
    have hvy : 0 < Real.sqrt γ * y := mul_pos hspos hy0
    have hbm : m * Real.tanh (Real.sqrt γ) ^ 2 ≤ bpskBM m (Real.tanh (Real.sqrt γ * y)) := by
      have h1 := (bpskBM_bounds_sq hm (tanh_mem_Ioo' hvy)).1
      have h2 : Real.tanh (Real.sqrt γ) ≤ Real.tanh (Real.sqrt γ * y) :=
        Real.tanh_strictMono.monotone (le_mul_of_one_le_right hspos.le hy.1.le)
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (tanh_mem_Ioo' hspos).1.le h2 2) hm.1.le).trans h1
    have hpdf : Real.sqrt (2 / Real.pi) * Real.exp (-9 / 2) ≤
        Real.sqrt γ * foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y) := by
      rw [foldedNormalPDFReal_eq_cosh hspos hvy, Real.sq_sqrt hγ0.le,
        mul_div_cancel_left₀ _ hγ0.ne']
      have hcosh : 1 ≤ Real.cosh (Real.sqrt γ * y) := Real.one_le_cosh _
      have hexp : Real.exp (-9 / 2) ≤ Real.exp (-((Real.sqrt γ * y) ^ 2 + γ ^ 2) / (2 * γ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (Real.sqrt γ * y) ^ 2 = γ * y ^ 2 := by rw [mul_pow, Real.sq_sqrt hγ0.le]
        have heq : -((Real.sqrt γ * y) ^ 2 + γ ^ 2) / (2 * γ) = -(y ^ 2 + γ) / 2 := by
          rw [hsq]; field_simp [hγ0.ne']
        rw [heq]; nlinarith [hy.2]
      calc Real.sqrt (2 / Real.pi) * Real.exp (-9 / 2)
          ≤ Real.sqrt (2 / Real.pi) *
              (Real.exp (-((Real.sqrt γ * y) ^ 2 + γ ^ 2) / (2 * γ)) *
                Real.cosh (Real.sqrt γ * y)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos (-9 / 2)]) (Real.sqrt_nonneg _)
        _ = Real.sqrt γ * (Real.sqrt (2 / Real.pi) / Real.sqrt γ *
              Real.exp (-((Real.sqrt γ * y) ^ 2 + γ ^ 2) / (2 * γ)) *
              Real.cosh (Real.sqrt γ * y)) := by field_simp [hspos.ne']
    calc (m * (Real.sqrt (2 / Real.pi) * Real.exp (-9 / 2))) * Real.tanh (Real.sqrt γ) ^ 2
        = (m * Real.tanh (Real.sqrt γ) ^ 2) * (Real.sqrt (2 / Real.pi) * Real.exp (-9 / 2)) := by
          ring
      _ ≤ bpskBM m (Real.tanh (Real.sqrt γ * y)) *
            (Real.sqrt γ * foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y)) :=
          mul_le_mul hbm hpdf (by positivity) (bpskBM_tanh_pos' hm hvy).le
      _ = Real.sqrt γ * (bpskBM m (Real.tanh (Real.sqrt γ * y)) *
            foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y)) := by ring
  have hconst_int : ∫ _ in Ioc (1 : ℝ) 2,
      (m * (Real.sqrt (2 / Real.pi) * Real.exp (-9 / 2))) * Real.tanh (Real.sqrt γ) ^ 2 =
      (m * (Real.sqrt (2 / Real.pi) * Real.exp (-9 / 2))) * Real.tanh (Real.sqrt γ) ^ 2 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1), smul_eq_mul]
    norm_num
  have hmono_pt := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hint_integrand.mono_set hsub) measurableSet_Ioc hpt
  rw [hconst_int] at hmono_pt
  have hcov' : ∫ x in Ioi (0 : ℝ), Real.sqrt γ *
      (bpskBM m (Real.tanh (Real.sqrt γ * x)) *
        foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * x)) =
      ∫ v in Ioi (0 : ℝ), bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v := by
    rw [integral_const_mul (Real.sqrt γ)]; exact hcov
  exact hmono_pt.trans (hmono_int.trans_eq hcov')

/-- Low-SNR limit `lim_{γ → 0⁺} κ_p(γ) = 2 / (2 * p - 1)` for every fixed `p ∈ (1/2, 1)`
(App. F, Eq. 72). -/
theorem tendsto_bpskCurvatureRatio_nhdsGT_zero {p : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    Tendsto (bpskCurvatureRatio p) (nhdsWithin 0 (Ioi 0)) (nhds (2 / (2 * p - 1))) := by
  set m := 2 * p - 1
  have hm : m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h1m2 : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  set C4 : ℝ := ∫ y in Ioi (0 : ℝ),
    (2 * (Real.sqrt (2 / Real.pi) * Real.exp 1)) *
      (y ^ 4 * Real.exp (-(1 / 4) * y ^ 2))
  set c0 : ℝ := m * (Real.sqrt (2 / Real.pi) * Real.exp (-9 / 2))
  have hc0 : 0 < c0 := mul_pos hm.1 (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _))
  set K : ℝ := 2 * ((m / (1 - m ^ 2)) ^ 2 * C4 / c0)
  have hupper : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Ioi 0),
      bpskCurvatureRatio p γ ≤
        2 / (2 * p - 1) + K * (γ * (Real.sqrt γ / Real.tanh (Real.sqrt γ)) ^ 2) := by
    have hmem : Ioc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio 1, Iio_mem_nhds zero_lt_one, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
    filter_upwards [hmem] with γ hγ
    have hγ0 : 0 < γ := hγ.1
    have hγ1 : γ ≤ 1 := hγ.2
    set g : ℝ → ℝ := fun v ↦ bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v
    set h : ℝ → ℝ := fun v ↦ bpskAM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v
    have hdiff_pt : ∀ v ∈ Ioi (0 : ℝ), h v - (1 / m) * g v =
        (bpskPsi m (Real.tanh v) - 1 / m) * g v := fun v hv ↦ by
      have hh : h v = bpskPsi m (Real.tanh v) * g v := by
        dsimp only [h, g]
        rw [bpskPsi_def, ← mul_assoc, div_mul_cancel₀ _ (bpskBM_tanh_pos' hm hv).ne']
      rw [hh, sub_mul]
    have hnum_le : ∫ v in Ioi (0 : ℝ), (h v - (1 / m) * g v) ≤
        ((m / (1 - m ^ 2)) ^ 2 * C4) * γ ^ 2 := by
      have hint_rhs : IntegrableOn (fun v ↦ (m / (1 - m ^ 2)) ^ 2 *
          (v ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) v)) (Ioi 0) volume := by
        have hv4 : IntegrableOn (fun v ↦ v ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) v)
            (Ioi 0) volume := by
          have hg1 : Integrable (fun v : ℝ ↦ (v - γ) ^ 4 *
              Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2)) volume :=
            (integrable_pow_four_mul_exp_neg_mul_sq
              (by positivity : (0 : ℝ) < 1 / (2 * γ))).comp_sub_right γ
          have hg0 : Integrable (fun v : ℝ ↦
              Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2)) volume :=
            (integrable_exp_neg_mul_sq
              (by positivity : (0 : ℝ) < 1 / (2 * γ))).comp_sub_right γ
          have hdom : Integrable (fun v : ℝ ↦
              (Real.sqrt (2 / Real.pi) / Real.sqrt γ * Real.exp (γ / 2)) *
                (8 * ((v - γ) ^ 4 * Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2)) +
                  (8 * γ ^ 4) * Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2))) volume :=
            ((hg1.const_mul 8).add (hg0.const_mul (8 * γ ^ 4))).const_mul _
          refine hdom.integrableOn.mono' ?_
              (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
          · exact ((by fun_prop : Measurable fun v : ℝ ↦ v ^ 4).mul
              (measurable_foldedNormalPDFReal γ (Real.sqrt γ))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
              (foldedNormalPDFReal_nonneg _ _ _))]
            have hv4_le : v ^ 4 ≤ 8 * (v - γ) ^ 4 + 8 * γ ^ 4 := by
              have hsq1 : v ^ 2 ≤ 2 * (v - γ) ^ 2 + 2 * γ ^ 2 := by
                nlinarith [sq_nonneg (v - 2 * γ)]
              nlinarith [sq_nonneg v, sq_nonneg (v - γ), sq_nonneg γ,
                sq_nonneg (2 * (v - γ) ^ 2 - 2 * γ ^ 2)]
            have hle1 : v ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) v ≤
                (Real.sqrt (2 / Real.pi) / Real.sqrt γ * Real.exp (γ / 2)) *
                  (v ^ 4 * Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2)) :=
              (mul_le_mul_of_nonneg_left (foldedNormalPDFReal_diag_le_gauss' hγ0 hv)
                (by positivity)).trans_eq (by rw [mul_left_comm])
            refine hle1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            calc v ^ 4 * Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2)
                ≤ (8 * (v - γ) ^ 4 + 8 * γ ^ 4) *
                    Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2) :=
                  mul_le_mul_of_nonneg_right hv4_le (Real.exp_pos _).le
              _ = 8 * ((v - γ) ^ 4 * Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2)) +
                    (8 * γ ^ 4) * Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2) := by ring
        exact hv4.const_mul _
      have hpt : ∀ v ∈ Ioi (0 : ℝ), h v - (1 / m) * g v ≤
          (m / (1 - m ^ 2)) ^ 2 * (v ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) v) := fun v hv ↦ by
        have ht := tanh_mem_Ioo' hv
        have h1 := bpskPsi_sub_inv_le hm ht
        have h2 := (bpskBM_bounds_sq hm ht).2
        have h3 : Real.tanh v ^ 2 ≤ v ^ 2 :=
          pow_le_pow_left₀ ht.1.le (Real.tanh_le_self hv.le) 2
        have hpdf := foldedNormalPDFReal_nonneg γ (Real.sqrt γ) v
        have hprod : (bpskPsi m (Real.tanh v) - 1 / m) * bpskBM m (Real.tanh v) ≤
            (m / (1 - m ^ 2)) ^ 2 * v ^ 4 := by
          have hnn_rhs : 0 ≤ (m / (1 - m ^ 2)) * Real.tanh v ^ 2 :=
            mul_nonneg (div_nonneg hm.1.le h1m2.le) (sq_nonneg _)
          calc (bpskPsi m (Real.tanh v) - 1 / m) * bpskBM m (Real.tanh v)
              ≤ ((m / (1 - m ^ 2)) * Real.tanh v ^ 2) * ((m / (1 - m ^ 2)) * Real.tanh v ^ 2) :=
                mul_le_mul h1 h2 (bpskBM_tanh_pos' hm hv).le hnn_rhs
            _ = (m / (1 - m ^ 2)) ^ 2 * (Real.tanh v ^ 2) ^ 2 := by ring
            _ ≤ (m / (1 - m ^ 2)) ^ 2 * (v ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h3 2) (by positivity)
            _ = (m / (1 - m ^ 2)) ^ 2 * v ^ 4 := by ring
        rw [hdiff_pt v hv]; dsimp only [g]
        calc (bpskPsi m (Real.tanh v) - 1 / m) *
              (bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v)
            = ((bpskPsi m (Real.tanh v) - 1 / m) * bpskBM m (Real.tanh v)) *
                foldedNormalPDFReal γ (Real.sqrt γ) v := by ring
          _ ≤ ((m / (1 - m ^ 2)) ^ 2 * v ^ 4) * foldedNormalPDFReal γ (Real.sqrt γ) v :=
              mul_le_mul_of_nonneg_right hprod hpdf
          _ = (m / (1 - m ^ 2)) ^ 2 * (v ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) v) := by ring
      calc ∫ v in Ioi (0 : ℝ), (h v - (1 / m) * g v)
          ≤ ∫ v in Ioi (0 : ℝ), (m / (1 - m ^ 2)) ^ 2 *
              (v ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) v) :=
            setIntegral_mono_on ((integrableOn_bpskAM_fn hm hγ0).sub
              ((integrableOn_bpskBM_fn hm hγ0).const_mul (1 / m))) hint_rhs measurableSet_Ioi hpt
        _ = (m / (1 - m ^ 2)) ^ 2 *
              ∫ v in Ioi (0 : ℝ), v ^ 4 * foldedNormalPDFReal γ (Real.sqrt γ) v :=
            integral_const_mul _ _
        _ ≤ (m / (1 - m ^ 2)) ^ 2 * (C4 * γ ^ 2) :=
            mul_le_mul_of_nonneg_left (integral_pow_four_mul_foldedNormal_le hγ0 hγ1)
              (by positivity)
        _ = ((m / (1 - m ^ 2)) ^ 2 * C4) * γ ^ 2 := by ring
    have hden_ge : c0 * Real.tanh (Real.sqrt γ) ^ 2 ≤ ∫ v in Ioi (0 : ℝ), g v :=
      integral_bpskBM_fn_ge_lowSNR hm hγ0 hγ1
    have hden_pos : 0 < c0 * Real.tanh (Real.sqrt γ) ^ 2 :=
      mul_pos hc0 (sq_pos_of_pos (tanh_mem_Ioo' (Real.sqrt_pos.mpr hγ0)).1)
    have hnonneg : 0 ≤ ∫ v in Ioi (0 : ℝ), (h v - (1 / m) * g v) :=
      setIntegral_nonneg measurableSet_Ioi fun v hv ↦ by
        rw [hdiff_pt v hv]
        exact mul_nonneg (by linarith [(bpskPsi_bounds hm (tanh_mem_Ioo' hv)).1])
          (mul_nonneg (bpskBM_tanh_pos' hm hv).le (foldedNormalPDFReal_nonneg _ _ _))
    have hratio : (∫ v in Ioi (0 : ℝ), (h v - (1 / m) * g v)) / (∫ v in Ioi (0 : ℝ), g v) ≤
        ((m / (1 - m ^ 2)) ^ 2 * C4 / c0) * (γ * (Real.sqrt γ / Real.tanh (Real.sqrt γ)) ^ 2) := by
      have hdiv1 : (∫ v in Ioi (0 : ℝ), (h v - (1 / m) * g v)) / (∫ v in Ioi (0 : ℝ), g v) ≤
          (((m / (1 - m ^ 2)) ^ 2 * C4) * γ ^ 2) / (∫ v in Ioi (0 : ℝ), g v) :=
        div_le_div_of_nonneg_right hnum_le (integral_bpskBM_fn_pos hm hγ0).le
      have hdiv2 : (((m / (1 - m ^ 2)) ^ 2 * C4) * γ ^ 2) / (∫ v in Ioi (0 : ℝ), g v) ≤
          (((m / (1 - m ^ 2)) ^ 2 * C4) * γ ^ 2) / (c0 * Real.tanh (Real.sqrt γ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
      have ht_ne : Real.tanh (Real.sqrt γ) ≠ 0 :=
        (tanh_mem_Ioo' (Real.sqrt_pos.mpr hγ0)).1.ne'
      have heq_r : (((m / (1 - m ^ 2)) ^ 2 * C4) * γ ^ 2) / (c0 * Real.tanh (Real.sqrt γ) ^ 2) =
          ((m / (1 - m ^ 2)) ^ 2 * C4 / c0) *
            (γ * (Real.sqrt γ / Real.tanh (Real.sqrt γ)) ^ 2) := by
        have hγsq : γ ^ 2 = γ * Real.sqrt γ ^ 2 := by rw [hsq]; ring
        rw [hγsq]
        field_simp [hc0.ne', ht_ne]
      linarith
    rw [bpskCurvatureRatio_eq_foldedNormal_ratio hp hγ0]
    change 2 * (∫ v in Ioi (0 : ℝ), h v) / (∫ v in Ioi (0 : ℝ), g v) ≤
      2 / (2 * p - 1) + K * (γ * (Real.sqrt γ / Real.tanh (Real.sqrt γ)) ^ 2)
    have hsplit : (∫ v in Ioi (0 : ℝ), h v) / (∫ v in Ioi (0 : ℝ), g v) =
        1 / m + (∫ v in Ioi (0 : ℝ), (h v - (1 / m) * g v)) / (∫ v in Ioi (0 : ℝ), g v) := by
      have hint_sub : ∫ v in Ioi (0 : ℝ), (h v - (1 / m) * g v) =
          (∫ v in Ioi (0 : ℝ), h v) - (1 / m) * (∫ v in Ioi (0 : ℝ), g v) := by
        rw [integral_sub (integrableOn_bpskAM_fn hm hγ0)
          ((integrableOn_bpskBM_fn hm hγ0).const_mul (1 / m)), integral_const_mul]
      have hden_ne : ∫ v in Ioi (0 : ℝ), g v ≠ 0 := (integral_bpskBM_fn_pos hm hγ0).ne'
      rw [hint_sub]
      field_simp [hm.1.ne', hden_ne]; ring
    rw [mul_div_assoc, hsplit]
    have h2m : 2 * (1 / m) = 2 / (2 * p - 1) := by dsimp only [m]; ring
    dsimp only [K]; linarith
  have hlim_rhs : Tendsto
      (fun γ : ℝ ↦ 2 / (2 * p - 1) + K * (γ * (Real.sqrt γ / Real.tanh (Real.sqrt γ)) ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (2 / (2 * p - 1))) := by
    have h1 : Tendsto (fun γ : ℝ ↦ γ * (Real.sqrt γ / Real.tanh (Real.sqrt γ)) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (0 * 1 ^ 2)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul
        (tendsto_sqrt_div_tanh_sqrt_nhdsGT_zero.pow 2)
    simpa only [zero_mul, mul_zero, add_zero] using tendsto_const_nhds.add (h1.const_mul K)
  have hlower : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Ioi 0),
      2 / (2 * p - 1) ≤ bpskCurvatureRatio p γ := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (bpskCurvatureRatio_bounds hp hγ).1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs hlower hupper

private lemma tendsto_tanh_atTop' : Tendsto Real.tanh atTop (nhds 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 - 2 * Real.exp (-x)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    (Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ (abs_lt.mp (abs_tanh_lt_one' x)).2.le)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right₀ two_ne_zero]
  have hpos : 0 < Real.exp x + Real.exp (-x) := by positivity
  rw [le_div_iff₀ hpos]
  have hexp : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [sq_nonneg (Real.exp (-x)), Real.exp_pos (-x)]

private lemma tendsto_bpskPsi_tanh_atTop {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun M : ℝ ↦ bpskPsi m (Real.tanh M)) atTop
      (nhds (1 / ((1 - m ^ 2) * Real.artanh m))) := by
  have h1m2 : 1 - m ^ 2 ≠ 0 := by nlinarith [hm.1, hm.2]
  have hart : Real.artanh m ≠ 0 := (artanh_pos' hm).ne'
  have hm1_abs : |m * 1| < 1 := by rw [abs_mul, abs_of_pos hm.1, abs_one, mul_one]; exact hm.2
  have hcont : ContinuousAt (fun u : ℝ ↦ u / ((1 - (m * u) ^ 2) * Real.artanh (m * u))) 1 := by
    refine continuousAt_id.div
      ((continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).pow 2)).mul
        ((Real.continuousAt_artanh (abs_lt.mp hm1_abs)).comp
          (continuousAt_const.mul continuousAt_id))) ?_
    simpa only [mul_one] using mul_ne_zero h1m2 hart
  have hlim : Tendsto (fun M : ℝ ↦ Real.tanh M /
      ((1 - (m * Real.tanh M) ^ 2) * Real.artanh (m * Real.tanh M)))
      atTop (nhds (1 / ((1 - m ^ 2) * Real.artanh m))) := by
    simpa only [Function.comp_def, mul_one] using hcont.tendsto.comp tendsto_tanh_atTop'
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have ht := tanh_mem_Ioo' hM
  have hmu := mul_mem_Ioo' hm ht
  rw [bpskPsi_def, bpskAM_def, bpskBM_def]
  field_simp [ht.1.ne', (by nlinarith [hmu.1, hmu.2] : 1 - (m * Real.tanh M) ^ 2 ≠ 0),
    (artanh_pos' hmu).ne']

private lemma integral_bpskBM_fn_Ioc_le {m M γ : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hM : 0 < M) (hγ : 2 * M ≤ γ) :
    ∫ v in Ioc (0 : ℝ) M, bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v ≤
      M * Real.artanh m * (2 / Real.sqrt (2 * Real.pi * γ)) * Real.exp (-γ / 8) := by
  have hγ0 : 0 < γ := by linarith
  have hspos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hpt : ∀ v ∈ Ioc (0 : ℝ) M,
      bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v ≤
        Real.artanh m * ((2 / Real.sqrt (2 * Real.pi * γ)) * Real.exp (-γ / 8)) := fun v hv ↦ by
    have hbm : bpskBM m (Real.tanh v) ≤ Real.artanh m :=
      le_trans (le_abs_self _) (bpskBM_tanh_le_artanh hm v)
    have hpdf : foldedNormalPDFReal γ (Real.sqrt γ) v ≤
        (2 / Real.sqrt (2 * Real.pi * γ)) * Real.exp (-γ / 8) := by
      rw [foldedNormalPDFReal_of_pos hspos hv.1, Real.sq_sqrt hγ0.le]
      have h1 : Real.exp (-(v - γ) ^ 2 / (2 * γ)) ≤ Real.exp (-γ / 8) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hv.2]
      have h2 : Real.exp (-(v + γ) ^ 2 / (2 * γ)) ≤ Real.exp (-γ / 8) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hv.1]
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt γ = Real.sqrt (2 * Real.pi * γ) :=
        (Real.sqrt_mul (by positivity) γ).symm
      rw [hsq]
      calc (Real.sqrt (2 * Real.pi * γ))⁻¹ *
            (Real.exp (-(v - γ) ^ 2 / (2 * γ)) + Real.exp (-(v + γ) ^ 2 / (2 * γ)))
          ≤ (Real.sqrt (2 * Real.pi * γ))⁻¹ * (2 * Real.exp (-γ / 8)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 / Real.sqrt (2 * Real.pi * γ)) * Real.exp (-γ / 8) := by ring
    exact mul_le_mul hbm hpdf (foldedNormalPDFReal_nonneg _ _ _) (artanh_pos' hm).le
  have hint : IntegrableOn
      (fun v ↦ bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v)
      (Ioc (0 : ℝ) M) volume :=
    (integrableOn_bpskBM_fn hm hγ0).mono_set Ioc_subset_Ioi_self
  have hconst : ∫ _ in Ioc (0 : ℝ) M,
      Real.artanh m * ((2 / Real.sqrt (2 * Real.pi * γ)) * Real.exp (-γ / 8)) =
      M * Real.artanh m * (2 / Real.sqrt (2 * Real.pi * γ)) * Real.exp (-γ / 8) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), sub_zero, smul_eq_mul]; ring
  linarith [hconst, setIntegral_mono_on hint
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt]

private lemma integral_bpskBM_fn_Ioi_ge {m M γ : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hM1 : 1 ≤ M) (hγ : M ≤ γ) :
    bpskBM m (Real.tanh 1) * (Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi)) ≤
      ∫ v in Ioi M, bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v := by
  have hγ0 : 0 < γ := by linarith
  have hspos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hsub : Ioc γ (γ + Real.sqrt γ) ⊆ Ioi M := fun v hv ↦ lt_of_le_of_lt hγ hv.1
  have hint := integrableOn_bpskBM_fn hm hγ0
  have hmono := setIntegral_mono_set (hint.mono_set (Ioi_subset_Ioi (by linarith)))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
      mul_nonneg (bpskBM_tanh_pos' hm (lt_trans (by linarith) hv)).le
        (foldedNormalPDFReal_nonneg _ _ _)) hsub.eventuallySubset
  have hpt : ∀ v ∈ Ioc γ (γ + Real.sqrt γ),
      (bpskBM m (Real.tanh 1) * (Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi))) / Real.sqrt γ ≤
        bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v := fun v hv ↦ by
    have hv0 : 0 < v := lt_trans hγ0 hv.1
    have hv1 : 1 ≤ v := by linarith [hv.1]
    have hbm : bpskBM m (Real.tanh 1) ≤ bpskBM m (Real.tanh v) := by
      have ht1 := tanh_mem_Ioo' zero_lt_one
      have htv := tanh_mem_Ioo' hv0
      have ht_le : Real.tanh 1 ≤ Real.tanh v := Real.tanh_strictMono.monotone hv1
      have ha_le : Real.artanh (m * Real.tanh 1) ≤ Real.artanh (m * Real.tanh v) :=
        artanh_mono_Ico (mul_mem_Ioo' hm ht1).1.le
          (mul_le_mul_of_nonneg_left ht_le hm.1.le) (mul_mem_Ioo' hm htv).2
      rw [bpskBM_def, bpskBM_def]
      exact mul_le_mul ht_le ha_le (artanh_pos' (mul_mem_Ioo' hm ht1)).le htv.1.le
    have hpdf : Real.exp (-1 / 2) / (Real.sqrt (2 * Real.pi) * Real.sqrt γ) ≤
        foldedNormalPDFReal γ (Real.sqrt γ) v := by
      rw [foldedNormalPDFReal_of_pos hspos hv0, Real.sq_sqrt hγ0.le]
      have hexp : Real.exp (-1 / 2) ≤ Real.exp (-(v - γ) ^ 2 / (2 * γ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hsq : (v - γ) ^ 2 ≤ γ := by
          have : 0 ≤ v - γ := by linarith [hv.1]
          nlinarith [hv.2, Real.sq_sqrt hγ0.le]
        linarith
      calc Real.exp (-1 / 2) / (Real.sqrt (2 * Real.pi) * Real.sqrt γ)
          = (Real.sqrt (2 * Real.pi) * Real.sqrt γ)⁻¹ * Real.exp (-1 / 2) := by ring
        _ ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt γ)⁻¹ *
              (Real.exp (-(v - γ) ^ 2 / (2 * γ)) + Real.exp (-(v + γ) ^ 2 / (2 * γ))) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(v + γ) ^ 2 / (2 * γ))])
              (by positivity)
    calc (bpskBM m (Real.tanh 1) * (Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi))) / Real.sqrt γ
        = bpskBM m (Real.tanh 1) * (Real.exp (-1 / 2) / (Real.sqrt (2 * Real.pi) * Real.sqrt γ))
          := by
          ring
      _ ≤ bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v :=
          mul_le_mul hbm hpdf (by positivity) (bpskBM_tanh_pos' hm hv0).le
  have hconst : ∫ _ in Ioc γ (γ + Real.sqrt γ),
      (bpskBM m (Real.tanh 1) * (Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi))) / Real.sqrt γ =
      bpskBM m (Real.tanh 1) * (Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi)) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), add_sub_cancel_left, smul_eq_mul]
    field_simp [hspos.ne']
  linarith [hconst, hmono, setIntegral_mono_on
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hγ0.le))) measurableSet_Ioc hpt]

/-- High-SNR limit `lim_{γ → ∞} κ_p(γ) = 1 / (p * (1 - p) * log (p / (1 - p)))` for every fixed
`p ∈ (1/2, 1)` (App. F, Eq. 73). -/
theorem tendsto_bpskCurvatureRatio_atTop {p : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    Tendsto (bpskCurvatureRatio p) atTop
      (nhds (1 / (p * (1 - p) * Real.log (p / (1 - p))))) := by
  set m := 2 * p - 1
  have hm : m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  set U := 1 / ((1 - m ^ 2) * Real.artanh m)
  rw [← two_mul_inv_one_sub_sq_artanh_eq hp]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (tendsto_bpskPsi_tanh_atTop hm) (ε / 4) (by linarith)
  set M := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hψM : U - ε / 4 < bpskPsi m (Real.tanh M) := by
    have hdist := hM₀ M (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hdist; linarith [hdist.1]
  have hψM_pos : 0 < bpskPsi m (Real.tanh M) :=
    lt_trans (one_div_pos.mpr hm.1) (bpskPsi_bounds hm (tanh_mem_Ioo' hM0)).1
  set c_tail : ℝ := bpskBM m (Real.tanh 1) * (Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi))
  have hc_tail : 0 < c_tail := mul_pos (bpskBM_tanh_pos' hm zero_lt_one) (by positivity)
  set C_head : ℝ := M * Real.artanh m * (2 / Real.sqrt (2 * Real.pi))
  have hC_head : 0 < C_head :=
    mul_pos (mul_pos hM0 (artanh_pos' hm)) (by positivity)
  have hdecay : Tendsto (fun γ : ℝ ↦ (C_head / c_tail) * Real.exp (-γ / 8)) atTop (nhds 0) := by
    have hexp : Tendsto (fun γ : ℝ ↦ Real.exp (-γ / 8)) atTop (nhds 0) := by
      have hlin : Tendsto (fun γ : ℝ ↦ γ / 8) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    simpa only [mul_zero] using hexp.const_mul (C_head / c_tail)
  obtain ⟨Γ₀, hΓ₀⟩ := Metric.tendsto_atTop.mp hdecay
    (ε / (4 * (2 * bpskPsi m (Real.tanh M)))) (by positivity)
  refine ⟨max Γ₀ (max (2 * M) 1), fun γ hγ ↦ ?_⟩
  have hγ_Γ₀ : Γ₀ ≤ γ := le_trans (le_max_left _ _) hγ
  have hγ_2M : 2 * M ≤ γ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hγ
  have hγ_1 : 1 ≤ γ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hγ
  have hγ0 : 0 < γ := by linarith
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · set g : ℝ → ℝ := fun v ↦ bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v
    set h : ℝ → ℝ := fun v ↦ bpskAM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v
    have hh_eq : ∀ v ∈ Ioi (0 : ℝ), h v = bpskPsi m (Real.tanh v) * g v := fun v hv ↦ by
      dsimp only [h, g]; rw [bpskPsi_def, ← mul_assoc,
        div_mul_cancel₀ _ (bpskBM_tanh_pos' hm hv).ne']
    have hsplit_union : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi hM0.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) M) (Ioi M) := Ioc_disjoint_Ioi_same
    have hint_g := integrableOn_bpskBM_fn hm hγ0
    have hint_h := integrableOn_bpskAM_fn hm hγ0
    have hnum_ge : bpskPsi m (Real.tanh M) * ∫ v in Ioi M, g v ≤ ∫ v in Ioi (0 : ℝ), h v := by
      rw [hsplit_union, setIntegral_union hdisj measurableSet_Ioi
        (hint_h.mono_set Ioc_subset_Ioi_self) (hint_h.mono_set (Ioi_subset_Ioi hM0.le))]
      have hhead_nn : 0 ≤ ∫ v in Ioc (0 : ℝ) M, h v :=
        setIntegral_nonneg measurableSet_Ioc fun v hv ↦ by
          have hψ := (bpskPsi_bounds hm (tanh_mem_Ioo' hv.1)).1
          rw [hh_eq v hv.1]
          exact mul_nonneg (lt_trans (one_div_pos.mpr hm.1) hψ).le
            (mul_nonneg (bpskBM_tanh_pos' hm hv.1).le (foldedNormalPDFReal_nonneg _ _ _))
      have htail_le : bpskPsi m (Real.tanh M) * ∫ v in Ioi M, g v ≤ ∫ v in Ioi M, h v := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on ((hint_g.mono_set (Ioi_subset_Ioi hM0.le)).const_mul _)
          (hint_h.mono_set (Ioi_subset_Ioi hM0.le)) measurableSet_Ioi fun v hv ↦ ?_
        have hlt : bpskPsi m (Real.tanh M) ≤ bpskPsi m (Real.tanh v) :=
          (strictMonoOn_bpskPsi hm (tanh_mem_Ioo' hM0) (tanh_mem_Ioo' (lt_trans hM0 hv))
            (Real.tanh_strictMono hv)).le
        rw [hh_eq v (lt_trans hM0 hv)]
        exact mul_le_mul_of_nonneg_right hlt (mul_nonneg
          (bpskBM_tanh_pos' hm (lt_trans hM0 hv)).le (foldedNormalPDFReal_nonneg _ _ _))
      linarith
    have hden_split : ∫ v in Ioi (0 : ℝ), g v =
        (∫ v in Ioc (0 : ℝ) M, g v) + (∫ v in Ioi M, g v) := by
      rw [hsplit_union, setIntegral_union hdisj measurableSet_Ioi
        (hint_g.mono_set Ioc_subset_Ioi_self) (hint_g.mono_set (Ioi_subset_Ioi hM0.le))]
    have hhead_le : ∫ v in Ioc (0 : ℝ) M, g v ≤ C_head * Real.exp (-γ / 8) := by
      have h1 := integral_bpskBM_fn_Ioc_le hm hM0 hγ_2M
      have hsq : Real.sqrt (2 * Real.pi * γ) = Real.sqrt (2 * Real.pi) * Real.sqrt γ :=
        Real.sqrt_mul (by positivity) γ
      have h2 : M * Real.artanh m * (2 / Real.sqrt (2 * Real.pi * γ)) * Real.exp (-γ / 8) ≤
          C_head * Real.exp (-γ / 8) := by
        rw [hsq]; dsimp only [C_head]
        have hdiv : 2 / (Real.sqrt (2 * Real.pi) * Real.sqrt γ) ≤ 2 / Real.sqrt (2 * Real.pi) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hγ_1))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv (mul_nonneg hM0.le (artanh_pos' hm).le))
          (Real.exp_pos _).le
      exact h1.trans h2
    have htail_ge : c_tail ≤ ∫ v in Ioi M, g v :=
      integral_bpskBM_fn_Ioi_ge hm hM1 (by linarith)
    have hden_pos : 0 < ∫ v in Ioi (0 : ℝ), g v := integral_bpskBM_fn_pos hm hγ0
    have htail_pos : 0 < ∫ v in Ioi M, g v := lt_of_lt_of_le hc_tail htail_ge
    set r : ℝ := (C_head / c_tail) * Real.exp (-γ / 8)
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt : r < ε / (4 * (2 * bpskPsi m (Real.tanh M))) := by
      have hd := hΓ₀ γ hγ_Γ₀
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn] at hd; exact hd
    have hfrac_den : ∫ v in Ioi (0 : ℝ), g v ≤ (1 + r) * ∫ v in Ioi M, g v := by
      have h1 : ∫ v in Ioc (0 : ℝ) M, g v ≤ r * ∫ v in Ioi M, g v := by
        calc ∫ v in Ioc (0 : ℝ) M, g v ≤ C_head * Real.exp (-γ / 8) := hhead_le
          _ = r * c_tail := by dsimp only [r]; field_simp [hc_tail.ne']
          _ ≤ r * ∫ v in Ioi M, g v := mul_le_mul_of_nonneg_left htail_ge hr_nn
      linarith
    have hkap_ge : 2 * bpskPsi m (Real.tanh M) / (1 + r) ≤ bpskCurvatureRatio p γ := by
      rw [bpskCurvatureRatio_eq_foldedNormal_ratio hp hγ0]
      change 2 * bpskPsi m (Real.tanh M) / (1 + r) ≤
        2 * (∫ v in Ioi (0 : ℝ), h v) / (∫ v in Ioi (0 : ℝ), g v)
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith
    have hgap : 2 * bpskPsi m (Real.tanh M) - 2 * bpskPsi m (Real.tanh M) / (1 + r) < ε / 2 := by
      have h1 : 2 * bpskPsi m (Real.tanh M) - 2 * bpskPsi m (Real.tanh M) / (1 + r) =
          (2 * bpskPsi m (Real.tanh M)) * r / (1 + r) := by
        field_simp [(by positivity : 1 + r ≠ 0)]; ring
      have heq4 : (2 * bpskPsi m (Real.tanh M)) *
          (ε / (4 * (2 * bpskPsi m (Real.tanh M)))) = ε / 4 := by
        field_simp [hψM_pos.ne']
      have hlt4 : (2 * bpskPsi m (Real.tanh M)) * r / (1 + r) < ε / 4 := by
        calc (2 * bpskPsi m (Real.tanh M)) * r / (1 + r)
            ≤ (2 * bpskPsi m (Real.tanh M)) * r :=
              div_le_self (by positivity) (by linarith)
          _ < (2 * bpskPsi m (Real.tanh M)) * (ε / (4 * (2 * bpskPsi m (Real.tanh M)))) :=
              mul_lt_mul_of_pos_left hr_lt (by positivity)
          _ = ε / 4 := heq4
      rw [h1]; linarith
    linarith
  · have hup := (bpskCurvatureRatio_strict_bounds hp hγ0).2
    rw [← two_mul_inv_one_sub_sq_artanh_eq hp] at hup
    linarith

end CurvatureRatioLimits

/-! ### 2. Normalized Coordinates, Signed Curvature, and Chord Deviations (Eqs. 58–66, 70–71) -/

section NormalizedCoordinates

/-- Normalized sensing coordinate `x(p) = 1 - A_s(p) / A_s(1/2)` when `G(p) = C_s - A_s(p)`
and `A_s(1) = 0` (App. F, Eq. 58). -/
theorem normSensCoord_eq_one_sub_div {G A_s : ℝ → ℝ} {C_s : ℝ}
    (hG : ∀ x, G x = C_s - A_s x) (hAs1 : A_s 1 = 0) (hAs_half : 0 < A_s (1 / 2)) (p : ℝ) :
    normSensCoord G p = 1 - A_s p / A_s (1 / 2) := by
  rw [normSensCoord_def, hG p, hG 1, hG (1 / 2), hAs1]
  have hden : C_s - 0 - (C_s - A_s (1 / 2)) = A_s (1 / 2) := by ring
  rw [hden]
  field_simp [hAs_half.ne']; ring

/-- Normalized communication coordinate `y(p) = A_c(p) / A_c(1/2)` when `R(p) = A_c(p)`
(App. F, Eq. 59). -/
theorem normCommCoord_eq_div {R A_c : ℝ → ℝ} (hR : ∀ x, R x = A_c x) (p : ℝ) :
    normCommCoord R p = A_c p / A_c (1 / 2) := by
  rw [normCommCoord_def, hR p, hR (1 / 2)]

/-- First derivative of `normSensCoord G` expressed via `A_s'` (App. F, Eq. 61). -/
theorem deriv_normSensCoord_eq {G A_s : ℝ → ℝ} {C_s : ℝ}
    (hG : ∀ x, G x = C_s - A_s x) (hAs1 : A_s 1 = 0) (hAs_half : 0 < A_s (1 / 2)) (p : ℝ) :
    deriv (normSensCoord G) p = -deriv A_s p / A_s (1 / 2) := by
  have hfn : normSensCoord G = fun x ↦ 1 - A_s x / A_s (1 / 2) :=
    funext (normSensCoord_eq_one_sub_div hG hAs1 hAs_half)
  rw [hfn, deriv_const_sub, deriv_div_const, neg_div]

/-- Second derivative of `normSensCoord G` expressed via `A_s''` (App. F, Eq. 62). -/
theorem deriv_deriv_normSensCoord_eq {G A_s : ℝ → ℝ} {C_s : ℝ}
    (hG : ∀ x, G x = C_s - A_s x) (hAs1 : A_s 1 = 0) (hAs_half : 0 < A_s (1 / 2)) (p : ℝ) :
    deriv (deriv (normSensCoord G)) p = -deriv (deriv A_s) p / A_s (1 / 2) := by
  have hfn : deriv (normSensCoord G) = fun x ↦ -deriv A_s x / A_s (1 / 2) :=
    funext (deriv_normSensCoord_eq hG hAs1 hAs_half)
  have hneg : (fun x ↦ -deriv A_s x) = -deriv A_s := rfl
  rw [hfn, deriv_div_const, hneg, deriv.neg, neg_div]

/-- First derivative of `normCommCoord R` expressed via `A_c'` (App. F, Eq. 63). -/
theorem deriv_normCommCoord_eq {R A_c : ℝ → ℝ} (hR : ∀ x, R x = A_c x) (p : ℝ) :
    deriv (normCommCoord R) p = deriv A_c p / A_c (1 / 2) := by
  have hfn : normCommCoord R = fun x ↦ A_c x / A_c (1 / 2) :=
    funext (normCommCoord_eq_div hR)
  rw [hfn, deriv_div_const]

/-- Second derivative of `normCommCoord R` expressed via `A_c''` (App. F, Eq. 64). -/
theorem deriv_deriv_normCommCoord_eq {R A_c : ℝ → ℝ} (hR : ∀ x, R x = A_c x) (p : ℝ) :
    deriv (deriv (normCommCoord R)) p = deriv (deriv A_c) p / A_c (1 / 2) := by
  have hfn : deriv (normCommCoord R) = fun x ↦ deriv A_c x / A_c (1 / 2) :=
    funext (deriv_normCommCoord_eq hR)
  rw [hfn, deriv_div_const]

/-- Exact algebraic relation between normalized signed geometric curvature
`normSignedCurvature R G p` and `C_0''(G(p)) = -η'(p) / G'(p)` (App. F, Eq. 60). -/
theorem normSignedCurvature_eq_mul_neg_deriv_marginalCommCost {R G : ℝ → ℝ} {p : ℝ}
    (hR2 : DifferentiableAt ℝ (deriv R) p) (hG2 : DifferentiableAt ℝ (deriv G) p)
    (hG' : deriv G p ≠ 0) (hΔG : G 1 - G (1 / 2) ≠ 0) (hRhalf : R (1 / 2) ≠ 0) :
    normSignedCurvature R G p =
      (deriv G p ^ 3 /
        ((G 1 - G (1 / 2)) * R (1 / 2) *
          (deriv (normSensCoord G) p ^ 2 + deriv (normCommCoord R) p ^ 2) ^ ((3 : ℝ) / 2))) *
        (-deriv (marginalCommCost R G) p / deriv G p) := by
  have hx1 : deriv (normSensCoord G) p = deriv G p / (G 1 - G (1 / 2)) := by
    have hfn : normSensCoord G = fun q ↦ (G q - G (1 / 2)) / (G 1 - G (1 / 2)) :=
      funext (normSensCoord_def G)
    rw [hfn, deriv_div_const, deriv_sub_const]
  have hx2 : deriv (deriv (normSensCoord G)) p = deriv (deriv G) p / (G 1 - G (1 / 2)) := by
    have hfn : deriv (normSensCoord G) = fun q ↦ deriv G q / (G 1 - G (1 / 2)) :=
      funext fun q ↦ by
        have hfn' : normSensCoord G = fun t ↦ (G t - G (1 / 2)) / (G 1 - G (1 / 2)) :=
          funext (normSensCoord_def G)
        rw [hfn', deriv_div_const, deriv_sub_const]
    rw [hfn, deriv_div_const]
  have hy1 : deriv (normCommCoord R) p = deriv R p / R (1 / 2) := by
    have hfn : normCommCoord R = fun q ↦ R q / R (1 / 2) := funext (normCommCoord_def R)
    rw [hfn, deriv_div_const]
  have hy2 : deriv (deriv (normCommCoord R)) p = deriv (deriv R) p / R (1 / 2) := by
    have hfn : deriv (normCommCoord R) = fun q ↦ deriv R q / R (1 / 2) :=
      funext fun q ↦ by
        have hfn' : normCommCoord R = fun t ↦ R t / R (1 / 2) := funext (normCommCoord_def R)
        rw [hfn', deriv_div_const]
    rw [hfn, deriv_div_const]
  have hη' : deriv (marginalCommCost R G) p =
      -((deriv (deriv R) p * deriv G p - deriv R p * deriv (deriv G) p) / deriv G p ^ 2) := by
    have hfn : marginalCommCost R G = fun q ↦ -(deriv R q / deriv G q) :=
      funext (marginalCommCost_def R G)
    rw [hfn]
    exact ((hR2.hasDerivAt.div hG2.hasDerivAt hG').neg).deriv
  have hsq_pos : 0 < deriv (normSensCoord G) p ^ 2 + deriv (normCommCoord R) p ^ 2 := by
    rw [hx1]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero hG' hΔG)) (sq_nonneg _)
  have hpow_ne : (deriv (normSensCoord G) p ^ 2 + deriv (normCommCoord R) p ^ 2) ^ ((3 : ℝ) / 2) ≠
    0 :=
    (Real.rpow_pos_of_pos hsq_pos _).ne'
  rw [normSignedCurvature_def]
  dsimp only
  rw [hx1, hx2, hy1, hy2, hη']
  field_simp [hG', hΔG, hRhalf, hpow_ne]

/-- Normalized signed geometric curvature `normSignedCurvature R G p` has the exact same sign
(`< 0`, `> 0`, or `= 0`) as `C_0''(G(p)) = -η'(p) / G'(p)` when `G'(p) > 0` and `R'(p) < 0`
(App. F, Eq. 60). -/
theorem normSignedCurvature_sign_iff {R G : ℝ → ℝ} {p : ℝ}
    (hR2 : DifferentiableAt ℝ (deriv R) p) (hG2 : DifferentiableAt ℝ (deriv G) p)
    (hG' : 0 < deriv G p) (hR' : deriv R p < 0)
    (hΔG : 0 < G 1 - G (1 / 2)) (hRhalf : 0 < R (1 / 2)) :
    (normSignedCurvature R G p < 0 ↔ -deriv (marginalCommCost R G) p / deriv G p < 0) ∧
      (0 < normSignedCurvature R G p ↔ 0 < -deriv (marginalCommCost R G) p / deriv G p) ∧
      (normSignedCurvature R G p = 0 ↔ -deriv (marginalCommCost R G) p / deriv G p = 0) := by
  have hx' : 0 < deriv (normSensCoord G) p := by
    have hfn : normSensCoord G = fun q ↦ (G q - G (1 / 2)) / (G 1 - G (1 / 2)) :=
      funext (normSensCoord_def G)
    rw [hfn, deriv_div_const, deriv_sub_const]; exact div_pos hG' hΔG
  have hy' : deriv (normCommCoord R) p < 0 := by
    have hfn : normCommCoord R = fun q ↦ R q / R (1 / 2) := funext (normCommCoord_def R)
    rw [hfn, deriv_div_const]; exact div_neg_of_neg_of_pos hR' hRhalf
  have hsq : 0 < deriv (normSensCoord G) p ^ 2 + deriv (normCommCoord R) p ^ 2 :=
    add_pos (sq_pos_of_pos hx') (sq_pos_of_neg hy')
  set c := deriv G p ^ 3 /
    ((G 1 - G (1 / 2)) * R (1 / 2) *
      (deriv (normSensCoord G) p ^ 2 + deriv (normCommCoord R) p ^ 2) ^ ((3 : ℝ) / 2))
  have hc : 0 < c := div_pos (pow_pos hG' 3)
    (mul_pos (mul_pos hΔG hRhalf) (Real.rpow_pos_of_pos hsq _))
  have heq :=
    normSignedCurvature_eq_mul_neg_deriv_marginalCommCost hR2 hG2 hG'.ne' hΔG.ne' hRhalf.ne'
  change normSignedCurvature R G p = c * (-deriv (marginalCommCost R G) p / deriv G p) at heq
  rw [heq]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ mul_neg_of_pos_of_neg hc h⟩,
    ⟨fun h ↦ ?_, fun h ↦ mul_pos hc h⟩, mul_eq_zero_iff_left hc.ne'⟩
  · rcases mul_neg_iff.mp h with ⟨_, hy⟩ | ⟨hc', _⟩
    · exact hy
    · linarith
  · rcases mul_pos_iff.mp h with ⟨_, hy⟩ | ⟨hc', _⟩
    · exact hy
    · linarith

/-- Normalized sensing coordinate at `p = 1/2` equals `0` (App. F, Eq. 58). -/
theorem normSensCoord_half (G : ℝ → ℝ) : normSensCoord G (1 / 2) = 0 := by
  rw [normSensCoord_def, sub_self, zero_div]

/-- Normalized sensing coordinate at `p = 1` equals `1` when `G(1/2) ≠ G(1)` (App. F, Eq. 58). -/
theorem normSensCoord_one {G : ℝ → ℝ} (hG : G (1 / 2) ≠ G 1) : normSensCoord G 1 = 1 := by
  rw [normSensCoord_def]; exact div_self (sub_ne_zero.mpr hG.symm)

/-- Normalized communication coordinate at `p = 1/2` equals `1` when `R(1/2) ≠ 0`
(App. F, Eq. 59). -/
theorem normCommCoord_half {R : ℝ → ℝ} (hR : R (1 / 2) ≠ 0) : normCommCoord R (1 / 2) = 1 := by
  rw [normCommCoord_def]; exact div_self hR

/-- Normalized communication coordinate at `p = 1` equals `0` when `R(1) = 0` (App. F, Eq. 59). -/
theorem normCommCoord_one {R : ℝ → ℝ} (hR1 : R 1 = 0) : normCommCoord R 1 = 0 := by
  rw [normCommCoord_def, hR1, zero_div]

/-- Concave regime: when `x(p) + y(p) ≥ 1` on `[1/2, 1]`, the normalized time-sharing gain
vanishes (`Δ_{TS,n} = 0`) while `Δ_{ch,n} ≥ 0` (App. F, Eqs. 70–71). -/
theorem normChordDev_concave_regime {R G : ℝ → ℝ}
    (hconc : ∀ p ∈ Icc (1 / 2 : ℝ) 1, 1 ≤ normSensCoord G p + normCommCoord R p) :
    normTSGain R G = 0 ∧ 0 ≤ normChordDev R G := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  refine ⟨?_, ?_⟩
  · have himg : ((fun p : ℝ ↦ max (1 - normSensCoord G p - normCommCoord R p) 0) ''
        Icc (1 / 2) 1) = {0} := by
      ext z; simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact max_eq_right (by linarith [hconc p hp])
      · rintro rfl
        exact ⟨1 / 2, hhalf, max_eq_right (by linarith [hconc (1 / 2) hhalf])⟩
    rw [normTSGain_def, himg, csSup_singleton]
  · rw [normChordDev_def]
    by_cases hbdd : BddAbove ((fun p : ℝ ↦ |1 - normSensCoord G p - normCommCoord R p|) ''
        Icc (1 / 2) 1)
    · exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨1 / 2, hhalf, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Strict convex regime: when `(x(p), y(p))` lies on or below the endpoint chord on `[1/2, 1]`
and strictly below at some point, `Δ_{TS,n} = Δ_{ch,n} > 0` (App. F, Eqs. 70–71). -/
theorem normChordDev_strictConvex_regime {R G : ℝ → ℝ}
    (hR : ContinuousOn R (Icc (1 / 2 : ℝ) 1)) (hG : ContinuousOn G (Icc (1 / 2 : ℝ) 1))
    (hconv : ∀ p ∈ Icc (1 / 2 : ℝ) 1, normSensCoord G p + normCommCoord R p ≤ 1)
    (hstrict : ∃ p ∈ Icc (1 / 2 : ℝ) 1, normSensCoord G p + normCommCoord R p < 1) :
    normTSGain R G = normChordDev R G ∧ 0 < normTSGain R G := by
  have hpt : ∀ p ∈ Icc (1 / 2 : ℝ) 1,
      max (1 - normSensCoord G p - normCommCoord R p) 0 =
        |1 - normSensCoord G p - normCommCoord R p| := fun p hp ↦ by
    have hnn : 0 ≤ 1 - normSensCoord G p - normCommCoord R p := by linarith [hconv p hp]
    rw [max_eq_left hnn, abs_of_nonneg hnn]
  have heq : normTSGain R G = normChordDev R G := by
    rw [normTSGain_def, normChordDev_def]
    congr 1; exact image_congr hpt
  have hx_cont : ContinuousOn (normSensCoord G) (Icc (1 / 2) 1) := by
    have hfn : normSensCoord G = fun p ↦ (G p - G (1 / 2)) / (G 1 - G (1 / 2)) :=
      funext (normSensCoord_def G)
    rw [hfn]; exact (hG.sub continuousOn_const).div_const _
  have hy_cont : ContinuousOn (normCommCoord R) (Icc (1 / 2) 1) := by
    have hfn : normCommCoord R = fun p ↦ R p / R (1 / 2) := funext (normCommCoord_def R)
    rw [hfn]; exact hR.div_const _
  have hf_cont : ContinuousOn
      (fun p : ℝ ↦ max (1 - normSensCoord G p - normCommCoord R p) 0) (Icc (1 / 2) 1) :=
    ContinuousOn.sup ((continuousOn_const.sub hx_cont).sub hy_cont) continuousOn_const
  have hbdd : BddAbove ((fun p : ℝ ↦ max (1 - normSensCoord G p - normCommCoord R p) 0) ''
      Icc (1 / 2) 1) :=
    (isCompact_Icc.image_of_continuousOn hf_cont).bddAbove
  obtain ⟨p₀, hp₀, hp₀_lt⟩ := hstrict
  have hpos : 0 < normTSGain R G := by
    rw [normTSGain_def]
    refine lt_csSup_of_lt hbdd ⟨p₀, hp₀, rfl⟩ ?_
    exact lt_max_of_lt_left (by linarith)
  exact ⟨heq, hpos⟩

/-- Linear regime: when `x(p) + y(p) = 1` on `[1/2, 1]`, both `Δ_{TS,n} = 0` and `Δ_{ch,n} = 0`
(App. F, Eqs. 70–71). -/
theorem normChordDev_linear_regime {R G : ℝ → ℝ}
    (hlin : ∀ p ∈ Icc (1 / 2 : ℝ) 1, normSensCoord G p + normCommCoord R p = 1) :
    normTSGain R G = 0 ∧ normChordDev R G = 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hzero : ∀ p ∈ Icc (1 / 2 : ℝ) 1, 1 - normSensCoord G p - normCommCoord R p = 0 :=
    fun p hp ↦ by linarith [hlin p hp]
  refine ⟨?_, ?_⟩
  · have himg : ((fun p : ℝ ↦ max (1 - normSensCoord G p - normCommCoord R p) 0) ''
        Icc (1 / 2) 1) = {0} := by
      ext z; simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨p, hp, rfl⟩; rw [hzero p hp, max_self]
      · rintro rfl; exact ⟨1 / 2, hhalf, by rw [hzero (1 / 2) hhalf, max_self]⟩
    rw [normTSGain_def, himg, csSup_singleton]
  · have himg : ((fun p : ℝ ↦ |1 - normSensCoord G p - normCommCoord R p|) ''
        Icc (1 / 2) 1) = {0} := by
      ext z; simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨p, hp, rfl⟩; rw [hzero p hp, abs_zero]
      · rintro rfl; exact ⟨1 / 2, hhalf, by rw [hzero (1 / 2) hhalf, abs_zero]⟩
    rw [normChordDev_def, himg, csSup_singleton]

/-- Non-degenerate witness instantiating `bpskCurvatureRatio_strict_bounds` at `(p, γ) = (3/4, 1)`
and the concave, strict convex, and linear chord-deviation regimes on smooth explicit `(R, G)`
frontier curves. -/
theorem witness_curvature_limits :
    (4 < bpskCurvatureRatio (3 / 4) 1 ∧
      bpskCurvatureRatio (3 / 4) 1 <
        1 / ((3 / 4 : ℝ) * (1 - 3 / 4) * Real.log ((3 / 4 : ℝ) / (1 - 3 / 4)))) ∧
    (normTSGain (fun p : ℝ ↦ 1 - (2 * p - 1) ^ 2) (fun p : ℝ ↦ 2 * p - 1) = 0 ∧
      0 ≤ normChordDev (fun p : ℝ ↦ 1 - (2 * p - 1) ^ 2) (fun p : ℝ ↦ 2 * p - 1)) ∧
    (normTSGain (fun p : ℝ ↦ (2 - 2 * p) ^ 2) (fun p : ℝ ↦ 2 * p - 1) =
      normChordDev (fun p : ℝ ↦ (2 - 2 * p) ^ 2) (fun p : ℝ ↦ 2 * p - 1) ∧
      0 < normTSGain (fun p : ℝ ↦ (2 - 2 * p) ^ 2) (fun p : ℝ ↦ 2 * p - 1)) ∧
    (normTSGain (fun p : ℝ ↦ 2 - 2 * p) (fun p : ℝ ↦ 2 * p - 1) = 0 ∧
      normChordDev (fun p : ℝ ↦ 2 - 2 * p) (fun p : ℝ ↦ 2 * p - 1) = 0) := by
  have hκ := bpskCurvatureRatio_strict_bounds
    (show (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 by constructor <;> norm_num) zero_lt_one
  have hκ' : 4 < bpskCurvatureRatio (3 / 4) 1 ∧
      bpskCurvatureRatio (3 / 4) 1 <
        1 / ((3 / 4 : ℝ) * (1 - 3 / 4) * Real.log ((3 / 4 : ℝ) / (1 - 3 / 4))) := by
    convert hκ using 2; norm_num
  have hx : ∀ p : ℝ, normSensCoord (fun q : ℝ ↦ 2 * q - 1) p = 2 * p - 1 := fun p ↦ by
    rw [normSensCoord_def]; norm_num
  have hconc := normChordDev_concave_regime
    (R := fun p : ℝ ↦ 1 - (2 * p - 1) ^ 2) (G := fun p : ℝ ↦ 2 * p - 1) fun p hp ↦ by
      rw [hx p, normCommCoord_def]; norm_num; nlinarith [hp.1, hp.2]
  have hconv := normChordDev_strictConvex_regime
    (R := fun p : ℝ ↦ (2 - 2 * p) ^ 2) (G := fun p : ℝ ↦ 2 * p - 1)
    (by fun_prop) (by fun_prop)
    (fun p hp ↦ by rw [hx p, normCommCoord_def]; norm_num; nlinarith [hp.1, hp.2])
    ⟨3 / 4, ⟨by norm_num, by norm_num⟩, by rw [hx (3 / 4), normCommCoord_def]; norm_num⟩
  have hlin := normChordDev_linear_regime
    (R := fun p : ℝ ↦ 2 - 2 * p) (G := fun p : ℝ ↦ 2 * p - 1) fun p _ ↦ by
      rw [hx p, normCommCoord_def]; norm_num
  exact ⟨hκ', hconc, hconv, hlin⟩

end NormalizedCoordinates

end Papers.arxiv_2605_31353

end
