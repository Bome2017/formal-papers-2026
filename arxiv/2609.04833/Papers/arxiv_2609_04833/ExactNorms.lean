module
/- Source paper attribution (adapted work):
Authors: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
Title: Norm of the generalized Hilbert operator on weighted Bergman spaces.
Source: arXiv:2609.04833v1, https://arxiv.org/abs/2609.04833v1.
Copyright (c) 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed WITHOUT WARRANTY OF ANY KIND (CC BY 4.0 Section 5).
Modifications: Adapted and formalized in Lean 4 by Formal Papers; no endorsement by the original
authors is implied. -/

public import Papers.arxiv_2609_04833.UpperBounds
public import Papers.arxiv_2609_04833.LowerBound
import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
import PaperLib.Analysis.SpecialFunctions.BetaBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Norm Characterizations of $\mathcal{H}_b$ on $A_\alpha^p(\mathbb{D})$ ($\alpha \ge 0$)

Formalizes Corollary 3.1 (`\label{cor1}`, `norm_genHilbertCLM_eq_beta_of_two_mul_le`), radial
circle-mean crossing infrastructure (`radialCircleMean`, `rpow_one_div_sub_le`,
`norm_genHilbertCLM_le_beta_of_radial_gap`), Theorem 3.3 (`\label{thm3.1}`,
`norm_genHilbertCLM_eq_beta_of_threshold_cases`), and Corollaries 3.2--3.5 (`\label{cor-0615}`,
lines 1272--1281, `\label{cor3.07}`, `\label{cor3.7}`:
`norm_genHilbertCLM_alpha_one_eq_beta_of_refined_beta`,
`remark_3_3_cor_3_2_fails`, `remark_3_3_thm_3_3_iii_fails`,
`norm_genHilbertCLM_alpha_zero_eq_beta_of_refined_beta`,
`norm_genHilbertCLM_eq_beta_of_beta_ratio_le`, `norm_genHilbertCLM_eq_beta_of_weak_beta_le`) from
Section 3, lines 1110--1375 (including Remark 3.3 at lines 1268--1270) of
`GeneralizedhilbertOperators+20260802.tex`.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2609_04833
/-- Scoped `Fact` witness for `-1 < (0 : ℝ)`. -/
scoped instance instFactNegOneLtZero : Fact (-1 < (0 : ℝ)) := ⟨by norm_num⟩
/-- Scoped `Fact` witness for `-1 < (1 : ℝ)`. -/
scoped instance instFactNegOneLtOne : Fact (-1 < (1 : ℝ)) := ⟨by norm_num⟩
private lemma integral_Ioo_zero_one_eq (f : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
private lemma integrableOn_Ioo_rpow_sub_one_en {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun s : ℝ ↦ s ^ (u - 1) * (1 - s) ^ (v - 1)) (Ioo (0 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hu hv ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one,
    le_rfl⟩)
/-! ### 1. Exact Norm for $p \ge 2(\alpha + 2)$ (Corollary 3.1) -/
/-- Exact operator norm when `0 ≤ α`, `0 ≤ b`, `1 < p`, and `2 * (α + 2) ≤ p`. -/
theorem norm_genHilbertCLM_eq_beta_of_two_mul_le {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) (hb : 0 ≤ b) (hp : 1 < p) (hpα : 2 * (α + 2) ≤ p) : ‖genHilbertCLM b p α hp (by
    nlinarith)‖ = beta ((α + 2) / p) (b + 1 - (α + 2) / p) :=
  le_antisymm (norm_genHilbertCLM_le_of_two_mul_le hα hp (by nlinarith) hpα)
    (beta_le_norm_genHilbertCLM b p α hb hp (by nlinarith))

/-! ### 2. Reusable Radial-Mean Crossing Infrastructure -/
section RadialCrossing
/-- Radial $L^p$-mean $\varphi(r) = 2 M_p^p(r, f)$ of `f : DiskWeightedBergmanSpace p α`. -/
def radialCircleMean (p : ℝ) {α : ℝ} (f : DiskWeightedBergmanSpace p α) (r : ℝ) : ℝ :=
  2 * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
/-- Definitional expansion of `radialCircleMean`. -/
theorem radialCircleMean_def (p : ℝ) {α : ℝ} (f : DiskWeightedBergmanSpace p α) (r : ℝ) :
    radialCircleMean p f r = 2 * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := rfl
/-- Nonnegativity of `radialCircleMean`. -/
theorem radialCircleMean_nonneg (p : ℝ) {α : ℝ} (f : DiskWeightedBergmanSpace p α) (r : ℝ) :
    0 ≤ radialCircleMean p f r := mul_nonneg zero_le_two
  (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
/-- Monotonicity of `radialCircleMean p f` on `[0, 1)`. -/
theorem radialCircleMean_monoOn {p α : ℝ} [Fact (1 ≤ p)] (f : DiskWeightedBergmanSpace p α) :
    MonotoneOn (radialCircleMean p f) (Ico (0 : ℝ) 1) := fun _ hr₁ _ hr₂ h12 ↦
  mul_le_mul_of_nonneg_left (DiskBergmanSpace.circleAverage_norm_rpow_mono f.differentiableOn hr₁.1
    h12 hr₂.2) zero_le_two
private lemma two_rpow_mul_one_sub_mul_rpow_le {α r : ℝ} (hα : 0 ≤ α) (hr : r ∈ Ioo (0 : ℝ) 1) :
    2 ^ α * ((1 - r) ^ α * r ^ (1 + α / 2)) ≤ r * (1 - r ^ 2) ^ α := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have h2α : 2 ^ α * r ^ (α / 2) ≤ (1 + r) ^ α := by
    rw [show r ^ (α / 2) = (Real.sqrt r) ^ α by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.1.le]; ring_nf, ← Real.mul_rpow zero_le_two
      (Real.sqrt_nonneg r)]
    exact Real.rpow_le_rpow (by positivity)
      (by nlinarith [sq_nonneg (1 - Real.sqrt r), Real.sq_sqrt hr.1.le]) hα
  rw [Real.rpow_add hr.1, Real.rpow_one, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, Real.mul_rpow
    h1r.le (by linarith [hr.1])]
  nlinarith [mul_nonneg hr.1.le (Real.rpow_nonneg h1r.le α)]
/-- Integrability of `r ↦ radialCircleMean p f r * (1 - r) ^ α * r ^ (1 + α / 2)` on `(0, 1)`. -/
theorem integrableOn_radialCircleMean_weighted {p α : ℝ} [Fact (1 ≤ p)]
    (hα : 0 ≤ α) (f : DiskWeightedBergmanSpace p α) : IntegrableOn (fun r : ℝ ↦ radialCircleMean p f
      r * (1 - r) ^ α * r ^ (1 + α / 2)) (Ioo 0 1) volume := by
  have hmeas_w : AEStronglyMeasurable (fun r : ℝ ↦ (1 - r) ^ α * r ^ (1 + α / 2)) (volume.restrict
      (Ioo (0 : ℝ) 1)) := (((continuousOn_const.sub continuousOn_id).rpow_const fun r (hr : r ∈ Ioo
      (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr hr.2).ne').mul (continuousOn_id.rpow_const fun r (hr : r ∈
      Ioo (0 : ℝ) 1) ↦ Or.inl hr.1.ne')).aestronglyMeasurable measurableSet_Ioo
  refine ((integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow).const_mul ((2 : ℝ) ^
    (-α))).mono' (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo ((radialCircleMean_monoOn
    f).mono Ioo_subset_Ico_self)).aestronglyMeasurable.mul hmeas_w).congr (Eventually.of_forall fun
    _ ↦ by rw [Pi.mul_apply, ← mul_assoc])) ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
  have h2p : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos _
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (radialCircleMean_nonneg p f r) (Real.rpow_nonneg
    (sub_pos.mpr hr.2).le _)) (Real.rpow_nonneg hr.1.le _)), Real.rpow_neg zero_le_two]
  exact le_of_eq_of_le (by field_simp [h2p.ne']) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (two_rpow_mul_one_sub_mul_rpow_le hα hr) (radialCircleMean_nonneg p f
    r)) (inv_nonneg.mpr h2p.le)).trans_eq (by rw [radialCircleMean_def]; ring))
/-- Lower estimate `2 ^ α * (α + 1) * J ≤ weightedBergmanNorm p α f ^ p` for `0 ≤ α`. -/
theorem two_rpow_mul_radialCircleMean_integral_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) (f : DiskWeightedBergmanSpace p α) : 2 ^ α * (α + 1) * ∫ r in Ioo (0 : ℝ) 1,
      radialCircleMean p f r * (1 - r) ^ α * r ^ (1 + α / 2) ≤ weightedBergmanNorm p α f ^ p := by
  have hmono : 2 ^ α * ∫ r in Ioo (0 : ℝ) 1, radialCircleMean p f r * (1 - r) ^ α * r ^ (1 + α / 2)
      ≤ ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
    rw [integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real f.integrable_norm_rpow, ←
      integral_const_mul]
    exact setIntegral_mono_on ((integrableOn_radialCircleMean_weighted hα f).const_mul _)
      (integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow) measurableSet_Ioo fun r hr
      ↦ le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left (two_rpow_mul_one_sub_mul_rpow_le hα
      hr) (radialCircleMean_nonneg p f r)).trans_eq (by rw [radialCircleMean_def]; ring))
  exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left hmono (by linarith [(Fact.out : -1 <
    α)])).trans_eq (weightedBergmanNorm_rpow_eq_integral f).symm)
/-- Strict positivity of the weighted radial-mean integral for nonzero `f` when `0 ≤ α`. -/
theorem radialCircleMean_weighted_integral_pos {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) {f : DiskWeightedBergmanSpace p α} (hf : f ≠ 0) : 0 < ∫ r in Ioo (0 : ℝ) 1,
    radialCircleMean p f r * (1 - r) ^ α * r ^ (1 + α / 2) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hg_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ radialCircleMean p f r * (1 - r) ^ α * r ^ (1 + α / 2) :=
      fun r hr ↦ mul_nonneg (mul_nonneg (radialCircleMean_nonneg p f r) (Real.rpow_nonneg
      (sub_pos.mpr hr.2).le _)) (Real.rpow_nonneg hr.1.le _)
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioo hg_nn) fun hJ0 ↦ ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioo).mono hg_nn)
    (integrableOn_radialCircleMean_weighted hα f)).mp hJ0.symm
  simp only [EventuallyEq, ae_iff, Pi.zero_apply, Measure.restrict_apply' measurableSet_Ioo] at hae
  have hrcm0 : ∀ r ∈ Ioo (0 : ℝ) 1, radialCircleMean p f r = 0 := fun r₀ hr₀ ↦ by
    refine le_antisymm ?_ (radialCircleMean_nonneg p f r₀); by_contra hlt; push Not at hlt
    have hsub : Ioo r₀ 1 ⊆ {a | ¬radialCircleMean p f a * (1 - a) ^ α * a ^ (1 + α / 2) = 0} ∩ Ioo 0
        1 := fun r hr ↦ ⟨(mul_pos (mul_pos (hlt.trans_le ((radialCircleMean_monoOn f) ⟨hr₀.1.le,
        hr₀.2⟩ ⟨(hr₀.1.trans hr.1).le, hr.2⟩ hr.1.le)) (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) α))
        (Real.rpow_pos_of_pos (hr₀.1.trans hr.1) (1 + α / 2))).ne', hr₀.1.trans hr.1, hr.2⟩
    have hvol0 := measure_mono_null hsub hae
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0; linarith [hr₀.2]
  have hnorm0 : weightedBergmanNorm p α f ^ p = 0 := by
    rw [weightedBergmanNorm_rpow_eq_integral f,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real f.integrable_norm_rpow,
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ (by rw [radialCircleMean_def]; ring : 2 * r *
      (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = r * (1 - r ^ 2) ^ α *
      radialCircleMean p f r).trans (by rw [hrcm0 r hr, mul_zero]), mul_zero]
  exact hf ((weightedBergmanNorm_eq_zero_iff f).mp ((Real.rpow_eq_zero (weightedBergmanNorm_nonneg
    f) hp0.ne').mp hnorm0))
/-- Concavity linearization `x ^ (1 / p) - y ^ (1 / p) ≤ (1 / p) * y ^ (1 / p - 1) * (x - y)`. -/
theorem rpow_one_div_sub_le {p x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 < y) :
    x ^ (1 / p) - y ^ (1 / p) ≤ (1 / p) * y ^ (1 / p - 1) * (x - y) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmul := mul_le_mul_of_nonneg_right (Real.geom_mean_le_arith_mean2_weighted (div_nonneg
    zero_le_one hp0.le) (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)) hx hy.le (by ring))
    (Real.rpow_nonneg hy.le (1 / p - 1))
  have hy1 : y ^ (1 - 1 / p) * y ^ (1 / p - 1) = 1 := by rw [← Real.rpow_add hy]; norm_num
  have hy2 : y * y ^ (1 / p - 1) = y ^ (1 / p) := by
    conv_lhs => lhs; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy]; ring_nf
  rw [mul_assoc, hy1, mul_one, show (1 / p * x + (1 - 1 / p) * y) * y ^ (1 / p - 1) = 1 / p * y ^ (1
    / p - 1) * x + (1 - 1 / p) * (y * y ^ (1 / p - 1)) by ring, hy2] at hmul
  linarith [show 1 / p * y ^ (1 / p - 1) * x + (1 - 1 / p) * y ^ (1 / p) - y ^ (1 / p) = 1 / p * y ^
    (1 / p - 1) * (x - y) by rw [← hy2]; ring]
/-- Reusable radial-gap upper bound for `genHilbertCLM` via concavity linearization. -/
theorem norm_genHilbertCLM_le_beta_of_radial_gap {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (hgap : ∀ f : DiskWeightedBergmanSpace p
    α, f ≠ 0 → ∃ I_slice : ℝ → ℝ, IntegrableOn (fun s ↦ betaKernel b p α s * I_slice s) (Ioo (0 : ℝ)
    1) volume ∧ (∀ {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1), (weightedBergmanNorm p α (genHilbertSliceCLM b
    p α hs f) / betaKernel b p α s) ^ p ≤ 2 ^ α * (α + 1) * I_slice s) ∧ ∫ s in Ioo (0 : ℝ) 1,
    betaKernel b p α s * (I_slice s - ∫ r in Ioo (0 : ℝ) 1, radialCircleMean p f r * (1 - r) ^ α * r
    ^ (1 + α / 2)) ≤ 0) :
    ‖genHilbertCLM b p α hp hbp‖ ≤ beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hα' : -1 < α := Fact.out
  let C := 2 ^ α * (α + 1); let k := betaKernel b p α
  let B := beta ((α + 2) / p) (b + 1 - (α + 2) / p)
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos two_pos _) (by linarith)
  have hβ_int := integrableOn_Ioo_betaKernel (b := b) hα' hp0 hbp
  have hB_eq : ∫ s in Ioo (0 : ℝ) 1, k s = B := by
    rw [integral_Ioo_zero_one_eq, integral_betaKernel_zero_one hα' hp0 hbp]
  have hB_nn : 0 ≤ B := hB_eq ▸ setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    betaKernel_nonneg b p α hs.1.le hs.2.le
  refine (opNorm_le_iff_weightedBergmanNorm (genHilbertCLM b p α hp hbp) hB_nn).mpr fun f ↦ ?_
  by_cases hf : f = 0; · subst hf; simp
  obtain ⟨I_slice, hI_int, hI_bd, hI_gap⟩ := hgap f hf
  let J := ∫ r in Ioo (0 : ℝ) 1, radialCircleMean p f r * (1 - r) ^ α * r ^ (1 + α / 2)
  have hJ_pos : 0 < J := radialCircleMean_weighted_integral_pos hα hf
  have hI_nn : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → 0 ≤ I_slice s := fun {s} hs ↦
    nonneg_of_mul_nonneg_right ((Real.rpow_nonneg (div_nonneg (weightedBergmanNorm_nonneg _)
      (betaKernel_pos b p α hs.1 hs.2).le) _).trans (hI_bd hs)) hC_pos
  have hI_aem : AEStronglyMeasurable I_slice (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((((continuousOn_betaKernel b p α).inv₀ fun s hs ↦ (betaKernel_pos b p α hs.1
    hs.2).ne').aestronglyMeasurable measurableSet_Ioo).mul hI_int.aestronglyMeasurable).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      rw [Pi.mul_apply, Pi.inv_apply, ← mul_assoc, inv_mul_cancel₀ (betaKernel_pos b p α hs.1
        hs.2).ne', one_mul])
  let c := (1 / p) * J ^ (1 / p - 1)
  have hc_pos : 0 < c := mul_pos (one_div_pos.mpr hp0) (Real.rpow_pos_of_pos hJ_pos _)
  have hlin : ∀ s ∈ Ioo (0 : ℝ) 1, I_slice s ^ (1 / p) - J ^ (1 / p) ≤ c * (I_slice s - J) := fun s
    hs ↦ rpow_one_div_sub_le hp (hI_nn hs) hJ_pos
  have hg_int : IntegrableOn (fun s ↦ k s * I_slice s ^ (1 / p)) (Ioo (0 : ℝ) 1) volume :=
    ((hβ_int.mul_const (J ^ (1 / p))).add (hI_int.const_mul c)).mono' (((continuousOn_betaKernel b p
    α).aestronglyMeasurable measurableSet_Ioo).mul (hI_aem.aemeasurable.pow_const (1 /
    p)).aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        have hβp := betaKernel_pos b p α hs.1 hs.2
        have hpt : I_slice s ^ (1 / p) ≤ J ^ (1 / p) + c * I_slice s := by
          linarith [hlin s hs, mul_nonneg hc_pos.le hJ_pos.le]
        rw [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg hβp.le (Real.rpow_nonneg (hI_nn hs) _))]
        exact (mul_le_mul_of_nonneg_left hpt hβp.le).trans_eq (by ring))
  have hpow1p : ∀ {a : ℝ}, 0 ≤ a → (a ^ (1 / p)) ^ p = a := fun ha ↦ by
    rw [← Real.rpow_mul ha, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hslice_bd : ∀ s (hs : s ∈ Ioo (0 : ℝ) 1), weightedBergmanNorm p α (genHilbertSliceCLM b p α
      hs f) ≤ C ^ (1 / p) * (k s * I_slice s ^ (1 / p)) := fun s hs ↦ by
    have hβp := betaKernel_pos b p α hs.1 hs.2; have hdiv := hI_bd hs
    rw [Real.div_rpow (weightedBergmanNorm_nonneg _) hβp.le, div_le_iff₀ (Real.rpow_pos_of_pos hβp
      _)] at hdiv
    refine (Real.rpow_le_rpow_iff (weightedBergmanNorm_nonneg _) (mul_nonneg (Real.rpow_nonneg
      hC_pos.le _) (mul_nonneg hβp.le (Real.rpow_nonneg (hI_nn hs) _))) hp0).mp ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) (mul_nonneg hβp.le (Real.rpow_nonneg (hI_nn hs)
      _)), Real.mul_rpow hβp.le (Real.rpow_nonneg (hI_nn hs) _), hpow1p hC_pos.le, hpow1p (hI_nn
      hs)]; linarith
  have hg_le : ∫ s in Ioo (0 : ℝ) 1, k s * I_slice s ^ (1 / p) ≤ B * J ^ (1 / p) := by
    have hsub := (setIntegral_mono_on (IntegrableOn.congr_fun (hg_int.sub (hβ_int.mul_const (J ^ (1
        / p)))) (fun _ _ ↦ by rw [Pi.sub_apply]; ring) measurableSet_Ioo) (IntegrableOn.congr_fun
        ((hI_int.sub (hβ_int.mul_const J)).const_mul c) (fun _ _ ↦ by rw [Pi.sub_apply]; ring)
        measurableSet_Ioo) measurableSet_Ioo fun s hs ↦
      (mul_le_mul_of_nonneg_left (hlin s hs) (betaKernel_pos b p α hs.1 hs.2).le).trans_eq (by
        ring)).trans ((integral_const_mul c _).le.trans (mul_nonpos_of_nonneg_of_nonpos hc_pos.le
        hI_gap))
    rw [setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ mul_sub (k s) _ _), integral_sub hg_int
      (hβ_int.mul_const (J ^ (1 / p))), integral_mul_const, hB_eq] at hsub; linarith
  have hCJ_le : C ^ (1 / p) * J ^ (1 / p) ≤ weightedBergmanNorm p α f := by
    refine (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg hC_pos.le _) (Real.rpow_nonneg
      hJ_pos.le _)) (weightedBergmanNorm_nonneg f) hp0).mp ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) (Real.rpow_nonneg hJ_pos.le _), hpow1p
      hC_pos.le, hpow1p hJ_pos.le]; exact two_rpow_mul_radialCircleMean_integral_le hα f
  exact (weightedBergmanNorm_genHilbertCLM_le_integral_of_bound hp hbp f (hg_int.const_mul _)
    hslice_bd).trans ((integral_const_mul _ _).le.trans ((mul_le_mul_of_nonneg_left hg_le
    (Real.rpow_nonneg hC_pos.le _)).trans ((mul_le_mul_of_nonneg_left hCJ_le hB_nn).trans_eq' (by
    ring))))
end RadialCrossing

/-! ### 3. Threshold Norm Characterization (Theorem 3.3) -/
section Theorem34
private lemma integrableOn_betaKernel_mul_Ioo_sq_of_add_two_lt {b p α : ℝ} (hα : 0 ≤ α)
    (hp_lo : α + 2 < p) (hbp : α + 2 < p * (b + 1)) : IntegrableOn (fun s : ℝ ↦
      betaKernel b p α s * ∫ r in Ioo (s ^ 2) 1, (1 - r) ^ α * r ^ (p - α - 3)) (Ioo 0 1) volume :=
      by
  have hfull : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ α * r ^ (p - α - 3)) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_Ioo_rpow_sub_one_en (u := p - α - 2) (v := 1 + α) (by linarith) (by
    linarith)).congr_fun (fun _ _ ↦ by dsimp only; ring_nf) measurableSet_Ioo
  have hanti : AntitoneOn (fun s : ℝ ↦ ∫ r in Ioo (s ^ 2) 1, (1 - r) ^ α * r ^ (p - α - 3)) (Ioo (0
      : ℝ) 1) := fun s₁ hs₁ _ _ _ ↦ setIntegral_mono_set (hfull.mono_set (Ioo_subset_Ioo_left
      (sq_nonneg s₁))) ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _) (Real.rpow_nonneg ((sq_pos_of_pos
        hs₁.1).trans hr.1).le _))
    (Eventually.of_forall (Ioo_subset_Ioo_left (by nlinarith [hs₁.1])))
  refine ((integrableOn_Ioo_betaKernel (by linarith) (by linarith) hbp).mul_const (∫ r in Ioo (0 :
    ℝ) 1, (1 - r) ^ α * r ^ (p - α - 3))).mono' (((continuousOn_betaKernel b p
    α).aestronglyMeasurable measurableSet_Ioo).mul (((aemeasurable_restrict_of_monotoneOn
    measurableSet_Ioo fun _ h₁ _ h₂ h12 ↦
        neg_le_neg (hanti h₁ h₂ h12)).aestronglyMeasurable.neg).congr (Eventually.of_forall fun _ ↦
        neg_neg _))) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (betaKernel_nonneg b p α hs.1.le hs.2.le) (setIntegral_nonneg
    measurableSet_Ioo fun r hr ↦ mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
    (Real.rpow_nonneg ((sq_pos_of_pos hs.1).trans hr.1).le _)))]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hfull ((ae_restrict_mem
    measurableSet_Ioo).mono fun r hr ↦ mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
    (Real.rpow_nonneg hr.1.le _)) (Eventually.of_forall (Ioo_subset_Ioo_left (sq_nonneg s))))
    (betaKernel_nonneg b p α hs.1.le hs.2.le)
/-- Exact operator norm characterization under the three threshold-crossing regimes. -/
theorem norm_genHilbertCLM_eq_beta_of_threshold_cases {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hp : 1 < p) (hcases : (pThreshold α ≤ p ∧ p < 2 * (α + 2) ∧ b ≤ (α +
    2) / p) ∨ (pThreshold α ≤ p ∧ 0 ≤ 2 * p - 3 * α - 8 ∧ (α + 2) / p < b) ∨ ((α + 2) / (b + 1) < p
    ∧ p < pThreshold α ∧ b < (α + 2) / p ∧ IntegrableOn (fun s : ℝ ↦
        betaKernel b p α s * ∫ r in Ioo (s ^ 2) 1, (1 - r) ^ α * r ^ (p - α - 3)) (Ioo 0 1) volume ∧
        ∫ s in (0 : ℝ)..1, betaKernel b p α s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^ (p - α - 3)
        ≤ beta (1 + α) (2 + α / 2) * beta ((α + 2) / p) (b + 1 - (α + 2) / p))) :
    ‖genHilbertCLM b p α hp (by
        rcases hcases with ⟨hp_ge, _⟩ | ⟨hp_ge, _⟩ | ⟨hbp, _⟩ <;> [have := (add_two_lt_pThreshold
          hα).trans_le hp_ge;
           have := (add_two_lt_pThreshold hα).trans_le hp_ge;
           exact (div_lt_iff₀ (by linarith)).mp hbp] <;> nlinarith)‖ =
      beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hα' : -1 < α := Fact.out
  have hbp : α + 2 < p * (b + 1) := by
    rcases hcases with ⟨hp_ge, _⟩ | ⟨hp_ge, _⟩ | ⟨hbp, _⟩ <;> [have := (add_two_lt_pThreshold
      hα).trans_le hp_ge;
       have := (add_two_lt_pThreshold hα).trans_le hp_ge;
       exact (div_lt_iff₀ (by linarith)).mp hbp] <;> nlinarith
  refine le_antisymm ?_ (beta_le_norm_genHilbertCLM b p α hb hp hbp)
  have hInt : IntegrableOn (fun s : ℝ ↦ betaKernel b p α s * ∫ r in Ioo (s ^ 2) 1, (1 - r) ^ α * r ^
      (p - α - 3)) (Ioo 0 1) volume := by
    rcases hcases with ⟨hp_ge, _⟩ | ⟨hp_ge, _⟩ | ⟨_, _, _, hInt, _⟩
    · exact integrableOn_betaKernel_mul_Ioo_sq_of_add_two_lt hα ((add_two_lt_pThreshold hα).trans_le
        hp_ge) hbp
    · exact integrableOn_betaKernel_mul_Ioo_sq_of_add_two_lt hα ((add_two_lt_pThreshold hα).trans_le
        hp_ge) hbp
    · exact hInt
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1); let k := betaKernel b p α
  let w (r : ℝ) := (1 - r) ^ α * r ^ (1 + α / 2); let ker (r : ℝ) := (1 - r) ^ α * r ^ (p - α - 3)
  have hswap : ∀ ψ : ℝ → ℝ, Integrable (Function.uncurry fun s r : ℝ ↦
        if s ^ 2 < r then k s * (ψ r * ker r) else 0) (μ.prod μ) →
      IntegrableOn (fun s ↦ k s * ∫ r in Ioo (s ^ 2) 1, ψ r * ker r) (Ioo 0 1) volume ∧ IntegrableOn
      (fun r ↦ ψ r * (ker r * ∫ s in (0 : ℝ)..(Real.sqrt r), k s)) (Ioo 0 1) volume ∧ ∫ s in Ioo (0
      : ℝ) 1, k s * ∫ r in Ioo (s ^ 2) 1, ψ r * ker r = ∫ r in Ioo (0 : ℝ) 1, ψ r * (ker r * ∫ s in
      (0 : ℝ)..(Real.sqrt r), k s) := fun ψ hK ↦ by
    let K (s r : ℝ) := if s ^ 2 < r then k s * (ψ r * ker r) else 0
    have hL : ∀ s ∈ Ioo (0 : ℝ) 1, (∫ r in Ioo (0 : ℝ) 1, K s r) = k s * ∫ r in Ioo (s ^ 2) 1, ψ r *
        ker r := fun s _ ↦ by
      trans ∫ r in Ioo (0 : ℝ) 1, (Ioo (s ^ 2) 1).indicator (fun r ↦ k s * (ψ r * ker r)) r
      · exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          dsimp only [K]; split_ifs with h
          · rw [indicator_of_mem (⟨h, hr.2⟩ : r ∈ Ioo (s ^ 2) 1)]
          · rw [indicator_of_notMem fun hr' : r ∈ Ioo (s ^ 2) 1 ↦ h hr'.1]
      · rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_left
          (sq_nonneg s)), integral_const_mul]
    have hR : ∀ r ∈ Ioo (0 : ℝ) 1, (∫ s in Ioo (0 : ℝ) 1, K s r) = ψ r * (ker r * ∫ s in (0 :
        ℝ)..(Real.sqrt r), k s) := fun r hr ↦ by
      trans ∫ s in Ioo (0 : ℝ) 1, (Ioo 0 (Real.sqrt r)).indicator (fun s ↦ k s * (ψ r * ker r)) s
      · refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have heq : s < Real.sqrt r ↔ s ^ 2 < r := by
          rw [← Real.sqrt_lt_sqrt_iff (sq_nonneg s), Real.sqrt_sq hs.1.le]
        dsimp only [K]; split_ifs with h
        · rw [indicator_of_mem (⟨hs.1, heq.mpr h⟩ : s ∈ Ioo 0 (Real.sqrt r))]
        · rw [indicator_of_notMem fun hs' : s ∈ Ioo 0 (Real.sqrt r) ↦ h (heq.mp hs'.2)]
      · rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_right
            ((Real.sqrt_lt' one_pos).mpr (by linarith [hr.2])).le), integral_mul_const, ←
            integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (Real.sqrt_pos.mpr
            hr.1).le]; ring
    exact ⟨IntegrableOn.congr_fun hK.integral_prod_left hL measurableSet_Ioo, IntegrableOn.congr_fun
      hK.integral_prod_right hR measurableSet_Ioo, (setIntegral_congr_fun measurableSet_Ioo
      hL).symm.trans ((integral_integral_swap hK).trans (setIntegral_congr_fun measurableSet_Ioo
      hR))⟩
  have hk_meas : Measurable k := by
    change Measurable (betaKernel b p α); rw [funext (betaKernel_def b p α)]; fun_prop
  have hk_nn : ∀ {s}, s ∈ Ioo (0 : ℝ) 1 → 0 ≤ k s := fun h ↦ betaKernel_nonneg b p α h.1.le h.2.le
  have hker_nn : ∀ {r}, 0 < r → r < 1 → 0 ≤ ker r := fun hr0 hr1 ↦ mul_nonneg (Real.rpow_nonneg
    (sub_pos.mpr hr1).le _) (Real.rpow_nonneg hr0.le _)
  have hsq_int : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → IntegrableOn ker (Ioo (s ^ 2) 1) volume := fun {s}
    hs ↦ by
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
      refine (integrableOn_const (C := max 1 ((s ^ 2) ^ (p - α - 3))) (hs :=
        measure_Ioo_lt_top.ne)).mono' ((((continuousOn_const.sub continuousOn_id).rpow_const fun r
        (hr : r ∈ Ioo (s ^ 2) 1) ↦ Or.inl (sub_pos.mpr hr.2).ne').mul (continuousOn_id.rpow_const
        fun r (hr : r ∈ Ioo (s ^ 2) 1) ↦
            Or.inl (hs2.trans hr.1).ne')).aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
      have hr0 := hs2.trans hr.1; rw [Real.norm_of_nonneg (hker_nn hr0 hr.2)]
      exact (mul_le_mul (Real.rpow_le_one (sub_pos.mpr hr.2).le (by linarith) hα) ((le_or_gt 0
        _).elim (fun h ↦ (Real.rpow_le_one hr0.le hr.2.le h).trans (le_max_left _ _)) (fun h ↦
        (Real.rpow_le_rpow_of_nonpos hs2 hr.1.le h.le).trans (le_max_right _ _))) (Real.rpow_nonneg
        hr0.le _) zero_le_one).trans_eq (one_mul _)
  have hprod_ae : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [show μ.prod μ = (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) from
      Measure.prod_restrict (Ioo 0 1) (Ioo 0 1)]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  let G (s r : ℝ) := if s ^ 2 < r then k s * ((1 : ℝ) * ker r) else 0
  have hG_meas : Measurable (Function.uncurry G) := Measurable.ite (isOpen_lt (continuous_fst.pow 2)
    continuous_snd).measurableSet ((hk_meas.comp measurable_fst).mul (measurable_const.mul
    (((continuous_const.sub continuous_snd).measurable.pow_const α).mul (measurable_snd.pow_const (p
    - α - 3))))) measurable_const
  have hG_nn : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → q.2 ∈ Ioo (0 : ℝ) 1 → 0 ≤ G q.1 q.2 := fun q h1 h2
    ↦ by
      dsimp only [G]; split_ifs
      · rw [one_mul]; exact mul_nonneg (hk_nn h1) (hker_nn h2.1 h2.2)
      · exact le_rfl
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae (hprod_ae.mono fun q hq ↦ by
      rw [Function.uncurry_apply_pair, Real.eNorm_eq_ofReal_abs, abs_of_nonneg
        (hG_nn q hq.1 hq.2)])]
    change ∫⁻ q, ENNReal.ofReal (Function.uncurry G q) ∂(μ.prod μ) < ∞
    rw [lintegral_prod _ hG_meas.ennreal_ofReal.aemeasurable]; simp_rw [Function.uncurry_apply_pair]
    rw [show ∫⁻ s, ∫⁻ r, ENNReal.ofReal (G s r) ∂μ ∂μ = ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (k s *
        ∫ r in Ioo (s ^ 2) 1, ker r) from setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [setLIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ by
          dsimp only [G]; split_ifs with h
          · rw [one_mul, indicator_of_mem (⟨h, hr.2⟩ : r ∈ Ioo (s ^ 2) 1)]
          · rw [ENNReal.ofReal_zero, indicator_of_notMem fun hr' : r ∈ Ioo (s ^ 2) 1 ↦ h hr'.1] :
          EqOn _ ((Ioo (s ^ 2) 1).indicator fun r ↦ ENNReal.ofReal (k s * ker r)) (Ioo 0 1)),
          setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo_left
          (sq_nonneg s)), ← ofReal_integral_eq_lintegral_ofReal ((hsq_int hs).const_mul _)
          ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ mul_nonneg (hk_nn hs) (hker_nn
          ((sq_pos_of_pos hs.1).trans hr.1) hr.2)), integral_const_mul],
      ← ofReal_integral_eq_lintegral_ofReal hInt ((ae_restrict_mem measurableSet_Ioo).mono fun s hs
        ↦ mul_nonneg (hk_nn hs) (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
          hker_nn ((sq_pos_of_pos hs.1).trans hr.1) hr.2))]; exact ENNReal.ofReal_lt_top
  obtain ⟨_, hG_r_int, hG_swap⟩ := hswap (fun _ ↦ 1) hG_int
  have hG_r_int' : IntegrableOn (fun r ↦ ker r * ∫ s in (0 : ℝ)..(Real.sqrt r), k s) (Ioo 0 1)
      volume := by simpa only [one_mul] using hG_r_int
  have hbeta_r_int : IntegrableOn w (Ioo 0 1) volume := IntegrableOn.congr_fun
    (integrableOn_Ioo_rpow_sub_one_en (u := 2 + α / 2) (v := 1 + α) (by linarith) (by linarith))
    (fun _ _ ↦ by dsimp only [w]; ring_nf) measurableSet_Ioo
  have hgap_pt : ∀ r ∈ Ioo (0 : ℝ) 1, w r * kernelGapFun b p α (Real.sqrt r) = ker r * (∫ s in (0 :
      ℝ)..(Real.sqrt r), k s) - w r * ∫ s in (0 : ℝ)..1, k s := fun r hr ↦ by
    have hrpow : r ^ (1 + α / 2) * (Real.sqrt r) ^ (2 * p - 3 * α - 8) = r ^ (p - α - 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.1.le, ← Real.rpow_add hr.1]; congr 1; ring
    dsimp only [w, ker, k]
    rw [kernelGapFun_def, mul_sub, ← mul_assoc, mul_assoc ((1 - r) ^ α), hrpow]
  have hg0_int : IntegrableOn (fun r ↦ w r * kernelGapFun b p α (Real.sqrt r)) (Ioo 0 1) volume :=
    IntegrableOn.congr_fun (hG_r_int'.sub (hbeta_r_int.mul_const _)) (fun r hr ↦ by rw
    [Pi.sub_apply, hgap_pt r hr]) measurableSet_Ioo
  have hg0_eq : ∫ r in Ioo (0 : ℝ) 1, w r * kernelGapFun b p α (Real.sqrt r) = (∫ s in (0 : ℝ)..1, k
      s * ∫ r in (s ^ 2 : ℝ)..1, ker r) - beta (1 + α) (2 + α / 2) * beta ((α + 2) / p) (b + 1 - (α
      + 2) / p) := by
    have hc2 : ∫ s in Ioo (0 : ℝ) 1, k s * ∫ r in Ioo (s ^ 2) 1, (1 : ℝ) * ker r = ∫ s in Ioo (0 :
        ℝ) 1, k s * ∫ r in (s ^ 2 : ℝ)..1, ker r := setIntegral_congr_fun measurableSet_Ioo fun s hs
        ↦ by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sq_le_one_iff₀
          hs.1.le |>.mpr hs.2.le)]; simp_rw [one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hgap_pt, integral_sub hG_r_int'
        (hbeta_r_int.mul_const _), integral_mul_const, show ∫ r in Ioo (0 : ℝ) 1, ker r * ∫ s in (0
        : ℝ)..(Real.sqrt r), k s = ∫ s in Ioo (0 : ℝ) 1, k s * ∫ r in (s ^ 2 : ℝ)..1, ker r from by
        simpa only [one_mul] using (hG_swap.symm.trans hc2), integral_Ioo_zero_one_eq,
        integral_betaKernel_zero_one hα' hp0 hbp, setIntegral_congr_fun measurableSet_Ioo (fun (r :
        ℝ) _ ↦ (by dsimp only [w]; ring_nf : r ^ (2 + α / 2 - 1) * (1 - r) ^ (1 + α - 1) = w
        r).symm), integral_Ioo_zero_one_eq, TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by
        linarith), beta_comm]
  refine norm_genHilbertCLM_le_beta_of_radial_gap hα hp hbp fun f _ ↦ ?_
  let φ := radialCircleMean p f; let J := ∫ r in Ioo (0 : ℝ) 1, φ r * (1 - r) ^ α * r ^ (1 + α / 2)
  let I_slice (s : ℝ) := ∫ r in Ioo (s ^ 2) 1, φ r * (1 - r) ^ α * r ^ (p - α - 3)
  let F (s r : ℝ) := if s ^ 2 < r then k s * (φ r * ker r) else 0
  have hF_eq : ∀ s r : ℝ, F s r = φ r * G s r := fun _ _ ↦ by dsimp only [F, G]; split_ifs <;> ring
  let C₂ : ℝ := max 1 ((1 / 2 : ℝ) ^ (p - α - 3 - (1 + α / 2)))
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine ((hG_int.const_mul (φ (1 / 2))).add (((integrableOn_Ioo_betaKernel hα' hp0
      hbp).integrable.mul_prod (integrableOn_radialCircleMean_weighted hα f).integrable).const_mul
      C₂)).mono' ((((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo ((radialCircleMean_monoOn
      f).mono Ioo_subset_Ico_self)).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul hG_meas.aestronglyMeasurable).congr
      (Eventually.of_forall fun q ↦ (hF_eq q.1 q.2).symm)) (hprod_ae.mono fun q hq ↦ ?_)
    have hGnn := hG_nn q hq.1 hq.2
    have hM₂_nn : 0 ≤ C₂ * (k q.1 * (φ q.2 * (1 - q.2) ^ α * q.2 ^ (1 + α / 2))) := mul_nonneg
      (le_max_of_le_left zero_le_one) (mul_nonneg (hk_nn hq.1) (mul_nonneg (mul_nonneg
      (radialCircleMean_nonneg p f q.2) (Real.rpow_nonneg (sub_pos.mpr hq.2.2).le _))
      (Real.rpow_nonneg hq.2.1.le _)))
    rw [Function.uncurry_apply_pair, Pi.add_apply, Function.uncurry_apply_pair, Real.norm_of_nonneg
      (hF_eq q.1 q.2 ▸ mul_nonneg (radialCircleMean_nonneg p f q.2) hGnn)]
    rcases le_or_gt q.2 (1 / 2) with hq2 | hq2
    · have := (hF_eq q.1 q.2).symm ▸ mul_le_mul_of_nonneg_right ((radialCircleMean_monoOn f)
        ⟨hq.2.1.le, hq.2.2⟩ ⟨by norm_num, by norm_num⟩ hq2) hGnn
      change _ ≤ φ (1 / 2) * G q.1 q.2 + _; linarith
    · have hpow : q.2 ^ (p - α - 3) ≤ C₂ * q.2 ^ (1 + α / 2) := by
        rw [show q.2 ^ (p - α - 3) = q.2 ^ (p - α - 3 - (1 + α / 2)) * q.2 ^ (1 + α / 2) by
          rw [← Real.rpow_add hq.2.1]; ring_nf]
        exact mul_le_mul_of_nonneg_right ((le_or_gt 0 _).elim (fun he ↦ (Real.rpow_le_one hq.2.1.le
          hq.2.2.le he).trans (le_max_left _ _)) (fun he ↦ (Real.rpow_le_rpow_of_nonpos (by
          norm_num) hq2.le he.le).trans (le_max_right _ _))) (Real.rpow_nonneg hq.2.1.le _)
      have hG_bd : G q.1 q.2 ≤ k q.1 * ker q.2 := by
        dsimp only [G]; split_ifs
        · rw [one_mul]
        · exact mul_nonneg (hk_nn hq.1) (hker_nn hq.2.1 hq.2.2)
      have hle₂ : F q.1 q.2 ≤ C₂ * (k q.1 * (φ q.2 * (1 - q.2) ^ α * q.2 ^ (1 + α / 2))) := by
        rw [hF_eq]; exact (mul_le_mul_of_nonneg_left (hG_bd.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (sub_pos.mpr hq.2.2).le _)) (hk_nn
          hq.1))) (radialCircleMean_nonneg p f q.2)).trans_eq (show φ q.2 * (k q.1 * ((1 - q.2) ^ α
          * (C₂ * q.2 ^ (1 + α / 2)))) = C₂ * (k q.1 * (φ q.2 * (1 - q.2) ^ α * q.2 ^ (1 + α / 2)))
          by ring)
      change _ ≤ φ (1 / 2) * G q.1 q.2 + _
      linarith [mul_nonneg (radialCircleMean_nonneg p f (1 / 2)) hGnn]
  obtain ⟨hslice_int', hF_r_int, hF_swap⟩ := hswap φ hF_int
  have hslice_int : IntegrableOn (fun s ↦ k s * I_slice s) (Ioo 0 1) volume := hslice_int'.congr_fun
    (fun _ _ ↦ by dsimp only [I_slice, ker]; simp_rw [mul_assoc]) measurableSet_Ioo
  have hrcm_J_int : IntegrableOn (fun r ↦ φ r * (w r * ∫ s in (0 : ℝ)..1, k s)) (Ioo 0 1) volume :=
    IntegrableOn.congr_fun ((integrableOn_radialCircleMean_weighted hα f).mul_const _) (fun _ _ ↦ by
    dsimp only [w]; ring) measurableSet_Ioo
  have hfg_int : IntegrableOn (fun r ↦ φ r * (w r * kernelGapFun b p α (Real.sqrt r))) (Ioo 0 1)
      volume := IntegrableOn.congr_fun (hF_r_int.sub hrcm_J_int)
    (fun r hr ↦ by rw [Pi.sub_apply, hgap_pt r hr]; ring) measurableSet_Ioo
  refine ⟨I_slice, hslice_int, fun {s} hs ↦ ?_, ?_⟩
  · have hβp := betaKernel_pos b p α hs.1 hs.2
    have hrad := weightedBergmanNorm_rpow_genHilbertSliceCLM_le_radial b hα hs f
    rw [setIntegral_congr_fun measurableSet_Ioo (fun r _ ↦ by
      dsimp only [φ]; rw [radialCircleMean_def, show p - 3 - α = p - α - 3 by ring]; ring : ∀ r ∈
      Ioo (s ^ 2) 1, 2 * r ^ (p - 3 - α) * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
      = φ r * (1 - r) ^ α * r ^ (p - α - 3))] at hrad
    rw [Real.div_rpow (weightedBergmanNorm_nonneg _) hβp.le, div_le_iff₀ (Real.rpow_pos_of_pos hβp
      _)]; linarith
  · have hL : ∫ s in Ioo (0 : ℝ) 1, k s * (I_slice s - J) = (∫ s in Ioo (0 : ℝ) 1, k s * I_slice s)
        - beta ((α + 2) / p) (b + 1 - (α + 2) / p) * J := by
      rw [setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ mul_sub (k s) _ _), integral_sub
        hslice_int ((integrableOn_Ioo_betaKernel hα' hp0 hbp).mul_const J), integral_mul_const, show
        ∫ s in Ioo (0 : ℝ) 1, k s = ∫ s in (0 : ℝ)..1, k s from integral_Ioo_zero_one_eq k,
        integral_betaKernel_zero_one hα' hp0 hbp]
    have hR : ∫ r in Ioo (0 : ℝ) 1, φ r * (w r * kernelGapFun b p α (Real.sqrt r)) = (∫ r in Ioo (0
        : ℝ) 1, φ r * (ker r * ∫ s in (0 : ℝ)..(Real.sqrt r), k s)) - beta ((α + 2) / p) (b + 1 - (α
        + 2) / p) * J := by
      rw [setIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ by rw [hgap_pt r hr]; ring : ∀ r ∈ Ioo
          (0 : ℝ) 1, _ = φ r * (ker r * ∫ s in (0 : ℝ)..(Real.sqrt r), k s) - φ r * (w r * ∫ s in (0
          : ℝ)..1, k s)), integral_sub hF_r_int hrcm_J_int, setIntegral_congr_fun measurableSet_Ioo
          (fun r _ ↦ by dsimp only [w]; ring : ∀ r ∈ Ioo (0 : ℝ) 1, φ r * (w r * ∫ s in (0 : ℝ)..1,
          k s) = (φ r * (1 - r) ^ α * r ^ (1 + α / 2)) * ∫ s in (0 : ℝ)..1, k s),
          integral_mul_const, integral_betaKernel_zero_one hα' hp0 hbp, mul_comm J]
    rw [hL, show ∫ s in Ioo (0 : ℝ) 1, k s * I_slice s = ∫ s in Ioo (0 : ℝ) 1, k s * ∫ r in Ioo (s ^
        2) 1, φ r * ker r from setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        dsimp only [I_slice, ker]; simp_rw [mul_assoc], hF_swap, ← hR]
    have hnonpos : (∀ r ∈ Ioo (0 : ℝ) 1, kernelGapFun b p α (Real.sqrt r) ≤ 0) → ∫ r in Ioo (0 : ℝ)
        1, φ r * (w r * kernelGapFun b p α (Real.sqrt r)) ≤ 0 := fun hk ↦
      setIntegral_nonpos measurableSet_Ioo fun r hr ↦ mul_nonpos_of_nonneg_of_nonpos
        (radialCircleMean_nonneg p f r) (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
        (Real.rpow_nonneg (sub_pos.mpr hr.2).le _) (Real.rpow_nonneg hr.1.le _)) (hk r hr))
    rcases hcases with ⟨hp_ge, _, hb_le⟩ | ⟨hp_ge, hp_lin, hb_gt⟩ | ⟨_, hp_lt, hb_lt, _, hIneq⟩
    · exact hnonpos fun r hr ↦ kernelGapFun_nonpos_of_le hα hp hbp hp_ge hb_le (Real.sqrt_pos.mpr
        hr.1) ((Real.sqrt_lt' one_pos).mpr (by linarith [hr.2])).le
    · exact hnonpos fun r hr ↦ kernelGapFun_nonpos_of_gt hα hp hbp hp_ge hp_lin hb_gt
        (Real.sqrt_pos.mpr hr.1) ((Real.sqrt_lt' one_pos).mpr (by linarith [hr.2])).le
    · obtain ⟨c, hc_mem, hc_pos, hc_neg⟩ := kernelGapFun_crossing hα hp hbp hp_lt hb_lt
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_mem.1
      have hc2_lt : c ^ 2 < 1 := by nlinarith [hc_mem.1, hc_mem.2]
      refine integral_mul_nonpos_of_crossing hc2_pos hc2_lt (fun r _ ↦ radialCircleMean_nonneg p f
        r) (radialCircleMean_monoOn f) hg0_int (by linarith [hg0_eq, hIneq]) hfg_int (fun r hr ↦ ?_)
        (fun r hr ↦ ?_)
      · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr (hr.2.trans hc2_lt)).le _)
          (Real.rpow_nonneg hr.1.le _)) (hc_pos _ ⟨Real.sqrt_pos.mpr hr.1, by
            rw [← Real.sqrt_sq hc_mem.1.le]; exact Real.sqrt_lt_sqrt hr.1.le hr.2⟩).le
      · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
          (Real.rpow_nonneg (hc2_pos.trans_le hr.1).le _)) (hc_neg _ ⟨by
            rw [← Real.sqrt_sq hc_mem.1.le]; exact Real.sqrt_le_sqrt hr.1, Real.sqrt_le_one.mpr
            hr.2.le⟩)
end Theorem34

/-! ### 4. Explicit Beta-Function Criteria (Corollaries 3.2--3.5) -/
section ExplicitCorollaries
private lemma intervalIntegral_sq_rpow {s γ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hγ : γ ≠ -1) :
    ∫ r in (s ^ 2 : ℝ)..1, r ^ γ = (1 - s ^ (2 * (γ + 1))) / (γ + 1) := by
  have h0mem : (0 : ℝ) ∉ uIcc (s ^ 2) 1 := fun h0 ↦ by
    rw [uIcc_of_le (sq_le_one_iff₀ hs0.le |>.mpr hs1.le)] at h0; nlinarith [h0.1]
  rw [integral_rpow (Or.inr ⟨hγ, h0mem⟩), Real.one_rpow, ← Real.rpow_natCast s 2, ← Real.rpow_mul
    hs0.le, Nat.cast_ofNat]
private lemma integral_betaKernel_mul_three_terms_le {b p α c₀ c₁ c₂ γ₁ γ₂ : ℝ} (hα : 0 ≤ α)
    (hp_lo : α + 2 < p) (hbp : α + 2 < p * (b + 1)) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hinner : ∀ {s :
    ℝ}, s ∈ Ioo (0 : ℝ) 1 → ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^ (p - α - 3) ≤ c₀ - c₁ * s ^ γ₁
    + c₂ * s ^ γ₂) : ∫ s in (0 : ℝ)..1, betaKernel b p α s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r
    ^ (p - α - 3) ≤ (c₀ - c₁ * beta γ₁ (b + 1) / beta ((α + 2) / p) γ₁ + c₂ * beta γ₂ (b + 1) / beta
    ((α + 2) / p) γ₂) * beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hp : 0 < p := (by linarith); have hα' : -1 < α := (by linarith)
  have hx : 0 < (α + 2) / p := div_pos (by linarith) hp
  have hxb : (α + 2) / p < b + 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hpow : ∀ {γ : ℝ}, 0 < γ → IntervalIntegrable (fun s : ℝ ↦ betaKernel b p α s * s ^ γ) volume
      0 1 ∧ ∫ s in (0 : ℝ)..1, betaKernel b p α s * s ^ γ = beta ((α + 2) / p) (b + 1 - (α + 2) / p)
      * beta γ (b + 1) / beta ((α + 2) / p) γ := fun {γ} hγ ↦ by
    have heqOn : EqOn (fun s : ℝ ↦ betaKernel b p α s * s ^ γ) (fun s : ℝ ↦ s ^ (((α + 2) / p + γ) -
        1) * (1 - s) ^ ((b + 1 - (α + 2) / p) - 1)) (Ioo (0 : ℝ) 1) := fun s hs ↦ by
      dsimp only; rw [betaKernel_def, mul_right_comm, ← Real.rpow_add hs.1]; congr 2 <;> ring
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((integrableOn_Ioo_rpow_sub_one_en (add_pos hx hγ) (sub_pos.mpr hxb)).congr_fun heqOn.symm
      measurableSet_Ioo), ?_⟩
    rw [← integral_Ioo_zero_one_eq, setIntegral_congr_fun measurableSet_Ioo heqOn,
      integral_Ioo_zero_one_eq, TauCeti.integral_rpow_mul_one_sub_rpow (add_pos hx hγ)
      (sub_pos.mpr hxb)]; exact beta_add_sub_eq_mul_div hx hxb hγ
  have hK0 := (intervalIntegrable_betaKernel (b := b) (p := p) (α := α) hα' hp hbp ⟨le_rfl,
    zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul c₀
  obtain ⟨hK1, hK1_eq⟩ := hpow hγ₁; obtain ⟨hK2, hK2_eq⟩ := hpow hγ₂
  have hii : IntervalIntegrable (fun s ↦ betaKernel b p α s * (c₀ - c₁ * s ^ γ₁ + c₂ * s ^ γ₂))
      volume 0 1 := ((hK0.sub (hK1.const_mul c₁)).add (hK2.const_mul c₂)).congr_ae
      (Eventually.of_forall fun _ ↦ by ring)
  have hInt : IntegrableOn (fun s : ℝ ↦ betaKernel b p α s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r
      ^ (p - α - 3)) (Ioo 0 1) volume := (integrableOn_betaKernel_mul_Ioo_sq_of_add_two_lt (b := b)
      hα hp_lo hbp).congr_fun (fun s hs ↦ by
        dsimp only; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
          (sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le)]) measurableSet_Ioo
  have hmono := setIntegral_mono_on hInt ((intervalIntegrable_iff_integrableOn_Ioo_of_le
    zero_le_one).mp hii) measurableSet_Ioo fun s hs ↦ mul_le_mul_of_nonneg_left (hinner hs)
    (betaKernel_nonneg b p α hs.1.le hs.2.le)
  rw [integral_Ioo_zero_one_eq, integral_Ioo_zero_one_eq, intervalIntegral.integral_congr (fun (s :
    ℝ) _ ↦ (by ring : betaKernel b p α s * (c₀ - c₁ * s ^ γ₁ + c₂ * s ^ γ₂) = c₀ * betaKernel b p α
    s - c₁ * (betaKernel b p α s * s ^ γ₁) + c₂ * (betaKernel b p α s * s ^ γ₂))),
    intervalIntegral.integral_add (hK0.sub (hK1.const_mul c₁)) (hK2.const_mul c₂),
    intervalIntegral.integral_sub hK0 (hK1.const_mul c₁), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_betaKernel_zero_one hα' hp hbp, hK1_eq, hK2_eq] at hmono
  exact hmono.trans_eq (by ring)
private lemma integral_betaKernel_mul_inner_le {b p α : ℝ} (hα : 0 ≤ α) (hp_lo : α + 2 < p)
    (hbp : α + 2 < p * (b + 1)) : ∫ s in (0 : ℝ)..1, betaKernel b p α s * ∫ r in (s ^ 2 : ℝ)..1, (1
    - r) ^ α * r ^ (p - α - 3) ≤ (1 / (p - α - 2) - beta (2 * (p - 2 - α)) (b + 1) / ((p - α - 2) *
    beta ((α + 2) / p) (2 * (p - α - 2)))) * beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  refine (integral_betaKernel_mul_three_terms_le (b := b) (p := p) (α := α) (c₀ := 1 / (p - α - 2))
    (c₁ := 1 / (p - α - 2)) (c₂ := 0) (γ₁ := 2 * (p - α - 2)) (γ₂ := 1) hα hp_lo hbp (by linarith)
    zero_lt_one fun {s} hs ↦ ?_).trans_eq ?_
  · have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hs2_le : s ^ 2 ≤ 1 := sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le
    have hc_l : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ α * r ^ (p - α - 3)) (uIcc (s ^ 2) 1) := by
      rw [uIcc_of_le hs2_le]; exact (((continuousOn_const.sub continuousOn_id).rpow_const fun r (hr
        : r ∈ Icc (s ^ 2) 1) ↦ (eq_or_lt_of_le hr.2).elim (fun h1 ↦ h1 ▸ Or.inr hα) (fun h1 ↦ Or.inl
        (sub_pos.mpr h1).ne')).mul (continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
        Or.inl (hs2.trans_le hr.1).ne'))
    have hc_r : ContinuousOn (fun r : ℝ ↦ r ^ (p - α - 3)) (uIcc (s ^ 2) 1) := by
      rw [uIcc_of_le hs2_le]; exact continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
        Or.inl (hs2.trans_le hr.1).ne'
    have hsub := intervalIntegral.integral_mono_on (μ := volume) hs2_le (hc_l.intervalIntegrable (μ
      := volume)) (hc_r.intervalIntegrable (μ := volume)) fun r hr ↦ mul_le_of_le_one_left
      (Real.rpow_nonneg (hs2.trans_le hr.1).le _) (Real.rpow_le_one (sub_nonneg.mpr hr.2) (by
      linarith [hs2.trans_le hr.1]) hα)
    rw [intervalIntegral_sq_rpow hs.1 hs.2 (by linarith),
      show p - α - 3 + 1 = p - α - 2 by ring] at hsub; exact hsub.trans_eq (by ring)
  · rw [show 2 * (p - 2 - α) = 2 * (p - α - 2) by ring]
    congr 1; simp only [div_eq_mul_inv, mul_inv]; ring
private lemma integral_betaKernel_mul_three_terms_eq {b p α c₀ c₁ c₂ γ₁ γ₂ : ℝ} (hα : 0 ≤ α)
    (hp_lo : α + 2 < p) (hbp : α + 2 < p * (b + 1)) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hinner : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^ (p - α - 3) =
        c₀ - c₁ * s ^ γ₁ + c₂ * s ^ γ₂) :
    ∫ s in (0 : ℝ)..1, betaKernel b p α s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^ (p - α - 3) =
      (c₀ - c₁ * beta γ₁ (b + 1) / beta ((α + 2) / p) γ₁ +
        c₂ * beta γ₂ (b + 1) / beta ((α + 2) / p) γ₂) *
        beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hp : 0 < p := (by linarith); have hα' : -1 < α := (by linarith)
  have hx : 0 < (α + 2) / p := div_pos (by linarith) hp
  have hxb : (α + 2) / p < b + 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hpow : ∀ {γ : ℝ}, 0 < γ → IntervalIntegrable (fun s : ℝ ↦ betaKernel b p α s * s ^ γ) volume
      0 1 ∧ ∫ s in (0 : ℝ)..1, betaKernel b p α s * s ^ γ = beta ((α + 2) / p) (b + 1 - (α + 2) / p)
      * beta γ (b + 1) / beta ((α + 2) / p) γ := fun {γ} hγ ↦ by
    have heqOn : EqOn (fun s : ℝ ↦ betaKernel b p α s * s ^ γ) (fun s : ℝ ↦ s ^ (((α + 2) / p + γ) -
        1) * (1 - s) ^ ((b + 1 - (α + 2) / p) - 1)) (Ioo (0 : ℝ) 1) := fun s hs ↦ by
      dsimp only; rw [betaKernel_def, mul_right_comm, ← Real.rpow_add hs.1]; congr 2 <;> ring
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((integrableOn_Ioo_rpow_sub_one_en (add_pos hx hγ) (sub_pos.mpr hxb)).congr_fun heqOn.symm
      measurableSet_Ioo), ?_⟩
    rw [← integral_Ioo_zero_one_eq, setIntegral_congr_fun measurableSet_Ioo heqOn,
      integral_Ioo_zero_one_eq, TauCeti.integral_rpow_mul_one_sub_rpow (add_pos hx hγ)
      (sub_pos.mpr hxb)]; exact beta_add_sub_eq_mul_div hx hxb hγ
  have hK0 := (intervalIntegrable_betaKernel (b := b) (p := p) (α := α) hα' hp hbp ⟨le_rfl,
    zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul c₀
  obtain ⟨hK1, hK1_eq⟩ := hpow hγ₁; obtain ⟨hK2, hK2_eq⟩ := hpow hγ₂
  have hcongr : EqOn (fun s : ℝ ↦ betaKernel b p α s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^
      (p - α - 3)) (fun s ↦ c₀ * betaKernel b p α s - c₁ * (betaKernel b p α s * s ^ γ₁) +
      c₂ * (betaKernel b p α s * s ^ γ₂)) (Ioo (0 : ℝ) 1) := fun s hs ↦ by
    dsimp only; rw [hinner hs]; ring
  rw [← integral_Ioo_zero_one_eq, setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_Ioo_zero_one_eq,
    intervalIntegral.integral_add (hK0.sub (hK1.const_mul c₁)) (hK2.const_mul c₂),
    intervalIntegral.integral_sub hK0 (hK1.const_mul c₁), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_betaKernel_zero_one hα' hp hbp, hK1_eq, hK2_eq]
  ring
private lemma integral_sq_one_sub_rpow_alpha_one {p s : ℝ} (hp : 3 < p) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ (1 : ℝ) * r ^ (p - 1 - 3) =
      1 / ((p - 3) * (p - 2)) - (1 / (p - 3)) * s ^ (2 * p - 6) +
        (1 / (p - 2)) * s ^ (2 * p - 4) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
  have hs2_le : s ^ 2 ≤ 1 := sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le
  have hc : ∀ e : ℝ, ContinuousOn (fun r : ℝ ↦ r ^ e) (uIcc (s ^ 2) 1) := fun _ ↦ by
    rw [uIcc_of_le hs2_le]; exact continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
      Or.inl (hs2.trans_le hr.1).ne'
  rw [intervalIntegral.integral_congr (fun r hr ↦ by
    rw [uIcc_of_le hs2_le] at hr; dsimp only; rw [Real.rpow_one, sub_mul, one_mul,
      show r * r ^ (p - 1 - 3) = r ^ (p - 3) by
        rw [← Real.rpow_one_add' (hs2.trans_le hr.1).le (by linarith)]; ring_nf]; ring_nf :
    EqOn _ (fun r : ℝ ↦ r ^ (p - 4) - r ^ (p - 3)) (uIcc (s ^ 2) 1)),
    intervalIntegral.integral_sub ((hc _).intervalIntegrable (μ := volume))
      ((hc _).intervalIntegrable (μ := volume)),
    intervalIntegral_sq_rpow hs.1 hs.2 (by linarith),
    intervalIntegral_sq_rpow hs.1 hs.2 (by linarith), show p - 4 + 1 = p - 3 by ring,
    show p - 3 + 1 = p - 2 by ring, show 2 * (p - 3) = 2 * p - 6 by ring,
    show 2 * (p - 2) = 2 * p - 4 by ring]
  field_simp [(by linarith : p - 3 ≠ 0), (by linarith : p - 2 ≠ 0)]; ring
private lemma beta_one_one_add_half : beta (1 + 1) (2 + (1 : ℝ) / 2) = 4 / 35 := by
  have hG52 : Real.Gamma (5 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [beta, show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num,
    show (2 : ℝ) + 5 / 2 = 7 / 2 + 1 by norm_num, Real.Gamma_two, Real.Gamma_add_one (by norm_num),
    show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  field_simp [hG52]; norm_num
/-- Exact operator norm when `α = 1`, `3 < p < (11 + √97) / 4`, `0 ≤ b < 3 / p`, and the
explicit Beta-ratio bound holds. -/
theorem norm_genHilbertCLM_alpha_one_eq_beta_of_refined_beta {b p : ℝ} [Fact (1 ≤ p)] (hp3 : 3 < p)
    (hp_hi : p < (11 + Real.sqrt 97) / 4) (hb : 0 ≤ b) (hb_lt : b < 3 / p) (hle : 1 / ((p - 3) * (p
    - 2)) - beta (2 * p - 6) (b + 1) / ((p - 3) * beta (3 / p) (2 * p - 6)) + beta (2 * p - 4) (b +
    1) / ((p - 2) * beta (3 / p) (2 * p - 4)) ≤ 4 / 35) : ‖genHilbertCLM b p 1 (by linarith) (by
    nlinarith)‖ = beta (3 / p) (b + 1 - 3 / p) := by
  have hp0 : 0 < p := (by linarith); have hbp : (1 : ℝ) + 2 < p * (b + 1) := (by nlinarith)
  have hB_pos : 0 < beta (3 / p) (b + 1 - 3 / p) :=
    beta_pos (div_pos (by norm_num) hp0) (by rw [sub_pos, div_lt_iff₀ hp0]; linarith)
  simpa [show ((1 : ℝ) + 2) / p = 3 / p by norm_num] using
    norm_genHilbertCLM_eq_beta_of_threshold_cases hb zero_le_one (by linarith) (Or.inr (Or.inr
    ⟨(div_lt_iff₀ (by linarith)).mpr hbp, by simpa [pThreshold_one] using hp_hi, by norm_num; exact
    hb_lt, integrableOn_betaKernel_mul_Ioo_sq_of_add_two_lt zero_le_one (by linarith) hbp,
    (integral_betaKernel_mul_three_terms_eq (c₀ := 1 / ((p - 3) * (p - 2))) (c₁ := 1 / (p - 3)) (c₂
    := 1 / (p - 2)) (γ₁ := 2 * p - 6) (γ₂ := 2 * p - 4) zero_le_one (by linarith) hbp (by linarith)
    (by linarith) fun {s} hs ↦ integral_sq_one_sub_rpow_alpha_one hp3 hs).le.trans
    (by rw [beta_one_one_add_half, show ((1 : ℝ) + 2) / p = 3 / p by norm_num]
        exact le_of_eq_of_le (by congr 1; simp only [div_eq_mul_inv, mul_inv]; ring)
          (mul_le_mul_of_nonneg_right hle hB_pos.le))⟩))
private lemma beta_three_fourths_values :
    beta (3 / 4 : ℝ) 2 = 16 / 21 ∧ beta (3 / 4 : ℝ) 4 = 512 / 1155 := by
  have hG34 : Real.Gamma (3 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hb2 : beta (3 / 4 : ℝ) 2 = 16 / 21 := by
    rw [beta, Real.Gamma_two,
      show (3 / 4 : ℝ) + 2 = (7 / 4 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (7 / 4 : ℝ) = (3 / 4 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    field_simp [hG34]; norm_num
  have hb4 : beta (3 / 4 : ℝ) 4 = 512 / 1155 := by
    have h4 : Real.Gamma (4 : ℝ) = 6 := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_two]; norm_num
    have h19 : Real.Gamma (3 / 4 + 4 : ℝ) = (15 / 4) * (11 / 4) * (7 / 4) * (3 / 4) *
        Real.Gamma (3 / 4 : ℝ) := by
      rw [show (3 / 4 : ℝ) + 4 = (15 / 4 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (15 / 4 : ℝ) = (11 / 4 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (11 / 4 : ℝ) = (7 / 4 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (7 / 4 : ℝ) = (3 / 4 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; ring
    rw [beta, h4, h19]; field_simp [hG34]; norm_num
  exact ⟨hb2, hb4⟩
/-- **Remark 3.3(a)**: at `α = 1`, `b = 0`, and `p = 4 < (11 + √97) / 4`, the explicit
three-term Beta-ratio hypothesis of Corollary 3.2 fails (`515 / 4096 > 4 / 35`). -/
theorem remark_3_3_cor_3_2_fails :
    (3 : ℝ) < 4 ∧ (4 : ℝ) < (11 + Real.sqrt 97) / 4 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 3 / 4 ∧
      (4 / 35 : ℝ) < 1 / (((4 : ℝ) - 3) * (4 - 2)) -
        beta (2 * 4 - 6) (0 + 1) / ((4 - 3) * beta (3 / 4) (2 * 4 - 6)) +
        beta (2 * 4 - 4) (0 + 1) / ((4 - 2) * beta (3 / 4) (2 * 4 - 4)) := by
  have hlt_hi : (4 : ℝ) < (11 + Real.sqrt 97) / 4 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (5 : ℝ) ^ 2 < 97)]
  obtain ⟨hb2, hb4⟩ := beta_three_fourths_values
  have hb21 : beta 2 (1 : ℝ) = 1 / 2 := by rw [beta_one_right zero_lt_two]
  have hb41 : beta 4 (1 : ℝ) = 1 / 4 := by rw [beta_one_right (by norm_num)]
  have hval : 1 / (((4 : ℝ) - 3) * (4 - 2)) -
      beta (2 * 4 - 6) (0 + 1) / ((4 - 3) * beta (3 / 4) (2 * 4 - 6)) +
      beta (2 * 4 - 4) (0 + 1) / ((4 - 2) * beta (3 / 4) (2 * 4 - 4)) = 515 / 4096 := by
    rw [show (2 * (4 : ℝ) - 6) = 2 by norm_num, show (2 * (4 : ℝ) - 4) = 4 by norm_num,
      show (0 + 1 : ℝ) = 1 by norm_num, hb21, hb41, hb2, hb4]
    norm_num
  refine ⟨by norm_num, hlt_hi, le_rfl, by norm_num, ?_⟩
  rw [hval]; norm_num
/-- **Remark 3.3(b)**: the sufficient integral inequality of Theorem 3.3(iii) fails in general
over `0 ≤ α`, `0 ≤ b < (α + 2) / p`, `(α + 2) / (b + 1) < p < pThreshold α`, instantiated at
`(α, b, p) = (1, 0, 4)`. -/
theorem remark_3_3_thm_3_3_iii_fails :
    ¬ (∀ α b p : ℝ, 0 ≤ α → 0 ≤ b → (α + 2) / (b + 1) < p → p < pThreshold α →
      b < (α + 2) / p →
      ∫ s in (0 : ℝ)..1, betaKernel b p α s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^ (p - α - 3)
        ≤ beta (1 + α) (2 + α / 2) * beta ((α + 2) / p) (b + 1 - (α + 2) / p)) := by
  intro hall
  have hp_lt : (4 : ℝ) < pThreshold 1 := by
    rw [pThreshold_one]; linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (5 : ℝ) ^ 2 < 97)]
  have hineq := hall 1 0 4 zero_le_one le_rfl (by norm_num) hp_lt (by norm_num)
  have heq := integral_betaKernel_mul_three_terms_eq (b := 0) (p := 4) (α := 1)
    (c₀ := 1 / ((4 - 3) * (4 - 2))) (c₁ := 1 / (4 - 3)) (c₂ := 1 / (4 - 2))
    (γ₁ := 2 * 4 - 6) (γ₂ := 2 * 4 - 4) zero_le_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fun {s} hs ↦ integral_sq_one_sub_rpow_alpha_one (by norm_num) hs
  have hB_pos : 0 < beta (((1 : ℝ) + 2) / 4) (0 + 1 - ((1 : ℝ) + 2) / 4) :=
    beta_pos (by norm_num) (by norm_num)
  have h14 := remark_3_3_cor_3_2_fails.2.2.2.2
  rw [heq, beta_one_one_add_half] at hineq
  have hmul : 4 / 35 * beta (((1 : ℝ) + 2) / 4) (0 + 1 - ((1 : ℝ) + 2) / 4) <
      (1 / (((4 : ℝ) - 3) * (4 - 2)) -
        1 / (4 - 3) * beta (2 * 4 - 6) (0 + 1) / beta (((1 : ℝ) + 2) / 4) (2 * 4 - 6) +
        1 / (4 - 2) * beta (2 * 4 - 4) (0 + 1) / beta (((1 : ℝ) + 2) / 4) (2 * 4 - 4)) *
        beta (((1 : ℝ) + 2) / 4) (0 + 1 - ((1 : ℝ) + 2) / 4) := by
    refine mul_lt_mul_of_pos_right (h14.trans_eq ?_) hB_pos
    rw [show ((1 : ℝ) + 2) / 4 = 3 / 4 by norm_num]; ring
  linarith
/-- Exact operator norm when `α = 0`, `2 < p < 2 + √3`, `0 ≤ b < 2 / p`, and the
explicit Beta-ratio bound holds. -/
theorem norm_genHilbertCLM_alpha_zero_eq_beta_of_refined_beta {b p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 < p)
    (hp_hi : p < 2 + Real.sqrt 3) (hb : 0 ≤ b) (hb_lt : b < 2 / p) (hle : 1 / (p - 2) - beta (2 * p
    - 4) (b + 1) / ((p - 2) * beta (2 / p) (2 * p - 4)) ≤ 1 / 2) : ‖genHilbertCLM b p 0 (by
    linarith) (by nlinarith)‖ = beta (2 / p) (b + 1 - 2 / p) := by
  have hp0 : 0 < p := (by linarith); have hbp : (0 : ℝ) + 2 < p * (b + 1) := (by nlinarith)
  have hB_pos : 0 < beta (2 / p) (b + 1 - 2 / p) :=
    beta_pos (div_pos (by norm_num) hp0) (by rw [sub_pos, div_lt_iff₀ hp0]; linarith)
  have hbeta12 : beta (1 + (0 : ℝ)) (2 + 0 / 2) = 1 / 2 := by
    rw [beta, show (1 + (0 : ℝ)) = 1 by norm_num, show (2 : ℝ) + 0 / 2 = 2 by norm_num, show (1 : ℝ)
      + 2 = 3 by norm_num, Real.Gamma_one, Real.Gamma_two, show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by
      norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  simpa [show ((0 : ℝ) + 2) / p = 2 / p by norm_num] using
    norm_genHilbertCLM_eq_beta_of_threshold_cases hb le_rfl (by linarith) (Or.inr (Or.inr
    ⟨(div_lt_iff₀ (by linarith)).mpr hbp, by simpa [pThreshold_zero] using hp_hi, by norm_num; exact
    hb_lt, integrableOn_betaKernel_mul_Ioo_sq_of_add_two_lt le_rfl (by linarith) hbp,
    (integral_betaKernel_mul_inner_le (b := b) (p := p) (α := 0) le_rfl (by linarith) hbp).trans (by
      rw [hbeta12, show ((0 : ℝ) + 2) / p = 2 / p by norm_num, show p - (0 : ℝ) - 2 = p - 2 by ring,
        show 2 * (p - 2 - (0 : ℝ)) = 2 * p - 4 by ring, show 2 * (p - 2) = 2 * p - 4 by ring]
      exact mul_le_mul_of_nonneg_right hle hB_pos.le)⟩))
/-- General Beta-ratio sufficient condition for `0 ≤ α`, `α + 2 < p < pThreshold α`, and
`0 ≤ b < (α + 2) / p`. -/
theorem norm_genHilbertCLM_eq_beta_of_beta_ratio_le {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) (hp_lo : α + 2 < p) (hp_hi : p < pThreshold α) (hb : 0 ≤ b) (hb_lt : b < (α + 2) /
    p) (hle : 1 / (p - α - 2) - beta (2 * (p - 2 - α)) (b + 1) / ((p - α - 2) * beta ((α + 2) / p)
    (2 * (p - α - 2))) ≤ beta (1 + α) (2 + α / 2)) : ‖genHilbertCLM b p α (by linarith) (by
    nlinarith)‖ = beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hbp : α + 2 < p * (b + 1) := by nlinarith
  have hB_pos : 0 < beta ((α + 2) / p) (b + 1 - (α + 2) / p) := beta_pos (div_pos (by linarith) (by
    linarith)) (by rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith)
  exact norm_genHilbertCLM_eq_beta_of_threshold_cases hb hα (by linarith) (Or.inr (Or.inr
    ⟨(div_lt_iff₀ (by linarith)).mpr hbp, hp_hi, hb_lt,
    integrableOn_betaKernel_mul_Ioo_sq_of_add_two_lt hα hp_lo hbp, (integral_betaKernel_mul_inner_le
    hα hp_lo hbp).trans (mul_le_mul_of_nonneg_right hle hB_pos.le)⟩))
/-- Weaker Beta-ratio sufficient condition independent of `b` inside the Beta denominator, for
`0 ≤ α`, `α + 2 < p < pThreshold α`, and `0 ≤ b < (α + 2) / p`. -/
theorem norm_genHilbertCLM_eq_beta_of_weak_beta_le {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) (hp_lo : α + 2 < p) (hp_hi : p < pThreshold α) (hb : 0 ≤ b) (hb_lt : b < (α + 2) /
    p) (hle : (p * (b + 1) - α - 2) / (p - α - 2) ^ 2 - (p * (b + 1) - α - 2) / (2 * (p - 2 - α) ^ 3
    * beta ((α + 2) / p) (2 * (p - α - 2))) ≤ beta (1 + α) (2 + α / 2)) : ‖genHilbertCLM b p α (by
    linarith) (by nlinarith)‖ = beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hp0 : 0 < p := (by linarith); have hbp : α + 2 < p * (b + 1) := (by nlinarith)
  have hInt := integrableOn_betaKernel_mul_Ioo_sq_of_add_two_lt (b := b) hα hp_lo hbp
  have hInt0 := integrableOn_betaKernel_mul_Ioo_sq_of_add_two_lt (b := 0) hα hp_lo (by linarith)
  let x : ℝ := (α + 2) / p; let c : ℝ := p - α - 2; let D : ℝ := p * (b + 1) - α - 2
  have hx0 : 0 < x := div_pos (by linarith) hp0; have hx1 : x < 1 := (div_lt_one hp0).mpr hp_lo
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hratio := beta_add_sub_eq_mul_div (x := x) (y := 1 - x) (b := b) hx0 (hx1.trans_le (by
    linarith)) h1x
  rw [add_sub_cancel, beta_one_left (by linarith : 0 < b + 1 - x), one_div] at hratio
  have hbeta_ub : beta (1 - x) (b + 1) ≤ (1 - x)⁻¹ := by
    rw [← one_div, ← beta_one_right h1x, ← TauCeti.integral_rpow_mul_one_sub_rpow h1x (by linarith :
      0 < b + 1), ← TauCeti.integral_rpow_mul_one_sub_rpow h1x zero_lt_one]
    refine intervalIntegral.integral_mono_on zero_le_one
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow h1x (by linarith : 0 < b + 1) ⟨le_rfl,
      zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow h1x
      zero_lt_one ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) fun t ht ↦ ?_
    rw [sub_self, Real.rpow_zero, mul_one]; exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
      (Real.rpow_le_one (sub_nonneg.mpr ht.2) (by linarith [ht.1]) (by linarith))
  have hbeta_pos2 : 0 < beta x (1 - x) := beta_pos hx0 h1x
  have hbeta_lb : beta x (1 - x) * (c / D) ≤ beta x (b + 1 - x) := by
    have h1 : (b + 1 - x)⁻¹ * beta x (1 - x) = beta x (b + 1 - x) * beta (1 - x) (b + 1) := by
      rw [hratio, div_mul_cancel₀ _ hbeta_pos2.ne']
    calc beta x (1 - x) * (c / D) = (b + 1 - x)⁻¹ * beta x (1 - x) * (1 - x) := by
          dsimp only [x, c, D]; field_simp [hp0.ne', (by linarith : p * (b + 1) - α - 2 ≠ 0)]; ring
      _ ≤ (beta x (b + 1 - x) * (1 - x)⁻¹) * (1 - x) := by
          rw [h1]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbeta_ub (beta_pos
            hx0 (by linarith : 0 < b + 1 - x)).le) h1x.le
      _ = beta x (b + 1 - x) := by field_simp [h1x.ne']
  have hB₂ : beta x (2 * c) ≠ 0 := (beta_pos hx0 (by dsimp [c]; linarith)).ne'
  have h0_le : ∫ s in (0 : ℝ)..1, betaKernel 0 p α s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^ (p -
      α - 3) ≤ (1 / c - 1 / (2 * c ^ 2 * beta x (2 * c))) * beta x (1 - x) := by
    have hbase := integral_betaKernel_mul_inner_le (b := 0) hα hp_lo (by linarith)
    rw [show (0 : ℝ) + 1 = 1 by ring, beta_one_right (by linarith), show 2 * (p - 2 - α) = 2 * c by
      dsimp [c]; ring, show 2 * (p - α - 2) = 2 * c from rfl] at hbase
    rwa [show 1 / (p - α - 2) - 1 / (2 * c) / ((p - α - 2) * beta x (2 * c)) = 1 / c - 1 / (2 * c ^
      2 * beta x (2 * c)) by dsimp [c]; field_simp [(by linarith : p - α - 2 ≠ 0), hB₂]] at hbase
  have hcongr_sq : ∀ {b' : ℝ}, IntegrableOn (fun s : ℝ ↦ betaKernel b' p α s * ∫ r in Ioo (s ^ 2) 1,
      (1 - r) ^ α * r ^ (p - α - 3)) (Ioo 0 1) volume → IntegrableOn (fun s : ℝ ↦ betaKernel b' p α
      s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^ (p - α - 3)) (Ioo 0 1) volume := fun h ↦
      h.congr_fun (fun s hs ↦ by
    dsimp only; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le)]) measurableSet_Ioo
  have hbk_mono : ∫ s in (0 : ℝ)..1, betaKernel b p α s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^
      (p - α - 3) ≤ ∫ s in (0 : ℝ)..1, betaKernel 0 p α s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^
      (p - α - 3) := by
    rw [← integral_Ioo_zero_one_eq, ← integral_Ioo_zero_one_eq]
    refine setIntegral_mono_on (hcongr_sq hInt) (hcongr_sq hInt0) measurableSet_Ioo fun s hs ↦
      mul_le_mul_of_nonneg_right (by
        rw [betaKernel_def, betaKernel_def]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hs.2) (by
          linarith [hs.1]) (by linarith)) (Real.rpow_nonneg hs.1.le _))
          (intervalIntegral.integral_nonneg (sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le) fun r hr ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [hr.2]) _) (Real.rpow_nonneg ((sq_pos_of_pos
            hs.1).trans_le hr.1).le _))
  have hlhs : (1 / c - 1 / (2 * c ^ 2 * beta x (2 * c))) * beta x (1 - x) = (D / c ^ 2 - D / (2 * (p
      - 2 - α) ^ 3 * beta x (2 * c))) * (beta x (1 - x) * (c / D)) := by
    dsimp [c, D]; rw [show p - 2 - α = p - α - 2 by ring]
    field_simp [(by linarith : p - α - 2 ≠ 0), (by linarith : p * (b + 1) - α - 2 ≠ 0), hB₂]
  have hIneq : ∫ s in (0 : ℝ)..1, betaKernel b p α s * ∫ r in (s ^ 2 : ℝ)..1, (1 - r) ^ α * r ^ (p -
      α - 3) ≤ beta (1 + α) (2 + α / 2) * beta x (b + 1 - x) := (hbk_mono.trans h0_le).trans ((hlhs
      ▸ mul_le_mul_of_nonneg_right hle (mul_nonneg hbeta_pos2.le (div_pos (by dsimp [c]; linarith)
      (by dsimp [D]; linarith)).le)).trans (mul_le_mul_of_nonneg_left hbeta_lb (beta_pos (by
      linarith) (by linarith)).le))
  exact norm_genHilbertCLM_eq_beta_of_threshold_cases hb hα (by linarith) (Or.inr (Or.inr
    ⟨(div_lt_iff₀ (by linarith)).mpr hbp, hp_hi, hb_lt, hInt, hIneq⟩))
end ExplicitCorollaries
end Papers.arxiv_2609_04833
end
