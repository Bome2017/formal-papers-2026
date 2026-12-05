module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_11813.UnconstrainedPotential

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Unconstrained Equilibrium Measure for Quadratic Potentials (Proposition 2.1)

Formalizes the logarithmic case (`s = 0` via `s → 0+` dominated convergence), Proposition 2.1
(`Prop_eq msr unconstrained`, lines 712–723 and 1050–1148) for all `d ≥ 1`, `s ∈ (d - 3, d)`,
and `C > 0`, and the wall-measure specializations (`wallMeasure`, `wallPotentialF`) of
*Confinement transitions in half-space constrained Riesz gases* (`arXiv:2608.11813v1`).

## Main declarations

- `Papers.«arxiv-2608.11813».rieszPotential_unconstrainedMeasure_ne_top`
- `Papers.«arxiv-2608.11813».rieszEnergy_unconstrainedMeasure_ne_top`
- `Papers.«arxiv-2608.11813».isRieszEquilibriumMeasure_unconstrainedMeasure`
- `Papers.«arxiv-2608.11813».eq_unconstrainedMeasure_of_isRieszEquilibriumMeasure`
- `Papers.«arxiv-2608.11813».isProbabilityMeasure_wallMeasure`,
  `Papers.«arxiv-2608.11813».wallMeasure_support_subset`,
  `Papers.«arxiv-2608.11813».rieszEnergy_wallMeasure_ne_top`,
  `Papers.«arxiv-2608.11813».isRieszEquilibriumMeasure_wallMeasure`,
  `Papers.«arxiv-2608.11813».rieszPotential_wallMeasure_ne_top`
- `Papers.«arxiv-2608.11813».wallPotentialF_zero_at_zero`,
  `Papers.«arxiv-2608.11813».wallPotentialF_eq_on_ball`,
  `Papers.«arxiv-2608.11813».wallPotentialF_ge_at_zero`

## Source correspondence & errata

- `main.tex` (`arXiv:2608.11813v1`): Proposition 2.1
  (`Prop_eq msr unconstrained`, lines 712–723 and 1050–1148). Errata: None.
-/

public section

namespace Papers.arxiv_2608_11813

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def robinConst (d : ℕ) (s : ℝ) : ℝ :=
  2 * Real.Gamma (s / 2 + 2) * Real.Gamma (((d : ℝ) - s) / 2) / (s * Real.Gamma ((d : ℝ) / 2))

private lemma euc_nontrivial {d : ℕ} (hd : 1 ≤ d) : Nontrivial (Euc d) :=
  Module.nontrivial_of_finrank_pos (by rwa [finrank_euclideanSpace_fin])

private lemma ae_ne_self {d : ℕ} (hd : 1 ≤ d) (y : Euc d) : ∀ᵐ x : Euc d ∂volume, x ≠ y := by
  have := euc_nontrivial hd; rw [ae_iff]
  convert (measure_singleton y : (volume : Measure (Euc d)) {y} = 0) using 2; ext x; simp

private lemma ae_norm_ne_one {d : ℕ} (hd : 1 ≤ d) : ∀ᵐ x : Euc d ∂volume, ‖x‖ ≠ 1 := by
  have := euc_nontrivial hd; rw [ae_iff]
  convert Measure.addHaar_sphere (volume : Measure (Euc d)) 0 1 using 2
  ext x; simp [Metric.sphere, dist_zero_right]

private lemma rieszPotential_unconstrained_eq_coe_of_integrable {d : ℕ} (hd : 1 ≤ d)
    {s C : ℝ} {y : Euc d}
    (hint : Integrable (fun x ↦ rieszKernelReal s (x - y)) (unconstrainedMeasure d s C)) :
    rieszPotential s (unconstrainedMeasure d s C) y ≠ ⊤ ∧
      (rieszPotential s (unconstrainedMeasure d s C) y).toReal =
        ∫ x, rieszKernelReal s (x - y) ∂unconstrainedMeasure d s C := by
  have := euc_nontrivial hd; set μ := unconstrainedMeasure d s C
  have h0 : μ {y} = 0 := by
    rw [show μ = unconstrainedMeasure d s C from rfl, unconstrainedMeasure_def,
      withDensity_apply _ (measurableSet_singleton y)]
    exact setLIntegral_measure_zero _ _ (measure_singleton y)
  have htop : ∀ᵐ x ∂μ, rieszKernel s (x - y) ≠ ⊤ :=
    (ae_iff.mpr (by convert h0 using 2; ext x; simp : μ {x | ¬x ≠ y} = 0)).mono fun x hxy ↦
      (rieszKernel_of_ne_zero s (sub_ne_zero.mpr hxy)).symm ▸ EReal.coe_ne_top _
  have hcon : (fun x ↦ (rieszKernel s (x - y)).toReal) =ᵐ[μ] fun x ↦ rieszKernelReal s (x - y) :=
    htop.mono fun x hx ↦ by dsimp only; rw [rieszKernel_eq_coe_of_ne_top hx, EReal.toReal_coe]
  have heq : rieszPotential s μ y = ((∫ x, rieszKernelReal s (x - y) ∂μ : ℝ) : EReal) := by
    rw [rieszPotential_def, erealIntegral_of_integrable μ
      (ae_of_all _ fun _ ↦ rieszKernel_ne_bot _ _) htop (hint.congr hcon.symm),
      integral_congr_ae hcon]
  exact ⟨heq ▸ EReal.coe_ne_top _, by rw [heq, EReal.toReal_coe]⟩


/-! ### Section 4: Logarithmic Potential (`s = 0`) via `s → 0+` Dominated Convergence -/

private noncomputable def robinNum (d : ℕ) (s : ℝ) : ℝ :=
  2 * Real.Gamma (s / 2 + 2) * Real.Gamma (((d : ℝ) - s) / 2) / Real.Gamma ((d : ℝ) / 2)

private lemma gamma_pair_differentiableAt {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < d) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ Real.Gamma (t / 2 + 2) * Real.Gamma (((d : ℝ) - t) / 2)) s := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  exact ((Real.differentiableAt_Gamma (s := s / 2 + 2) fun m _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      (((differentiableAt_id (𝕜 := ℝ)).div_const 2).add_const 2)).mul
    ((Real.differentiableAt_Gamma (s := ((d : ℝ) - s) / 2) fun m _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      (((differentiableAt_const (d : ℝ)).sub (differentiableAt_id (𝕜 := ℝ))).div_const 2))

private lemma log_neg_le_four_rpow {r : ℝ} (hr0 : 0 < r) :
    -Real.log r ≤ 4 * r ^ (-1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr0 (-1 / 4 : ℝ))
  rw [Real.log_rpow hr0] at h; linarith

private lemma rpow_sub_one_div_le {s r Rmax : ℝ} (hs0 : 0 < s) (hs14 : s ≤ 1 / 4)
    (hr0 : 0 < r) (hr_le : r ≤ Rmax) (hR1 : 1 ≤ Rmax) :
    |(r ^ (-s) - 1) / s| ≤ Real.log Rmax + 4 * r ^ (-1 / 2 : ℝ) := by
  rcases le_or_gt 1 r with hr1 | hr1
  · have hexp : 1 - s * Real.log r ≤ r ^ (-s) := by
      rw [Real.rpow_def_of_pos hr0, mul_comm (Real.log r) (-s), neg_mul]
      linarith [Real.add_one_le_exp (-(s * Real.log r))]
    rw [abs_div, abs_of_pos hs0,
      abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith))),
      div_le_iff₀ hs0]
    nlinarith [Real.log_le_log hr0 hr_le, Real.rpow_nonneg hr0.le (-1 / 2 : ℝ)]
  · have h2 := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-(-s * Real.log r))] :
        1 - (-s * Real.log r) ≤ Real.exp (-(-s * Real.log r)))
      (Real.rpow_pos_of_pos hr0 (-s)).le
    have h3 : r ^ (-s) * Real.exp (-(-s * Real.log r)) = 1 := by
      rw [Real.rpow_def_of_pos hr0, ← Real.exp_add, mul_comm (Real.log r) (-s),
        add_neg_cancel, Real.exp_zero]
    have hprod : r ^ (-s) * (-Real.log r) ≤ 4 * r ^ (-1 / 2 : ℝ) :=
      (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le
          (show (-1 / 4 : ℝ) ≤ -s by linarith)) (log_neg_le_four_rpow hr0)
        (neg_nonneg.mpr (Real.log_neg hr0 hr1).le) (Real.rpow_nonneg hr0.le _)).trans_eq
        (by rw [mul_left_comm, ← Real.rpow_add hr0]; congr 1; norm_num)
    rw [abs_div, abs_of_pos hs0, abs_of_nonneg (sub_nonneg.mpr
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by linarith))), div_le_iff₀ hs0]
    nlinarith [Real.log_nonneg hR1]

private lemma rieszPotential_unconstrained_zero {d : ℕ} (hd : 1 ≤ d)
    (hs_low : (d : ℝ) - 3 < 0) (y : Euc d) :
    rieszPotential 0 (unconstrainedMeasure d 0 (quadConst d 0)) y ≠ ⊤ ∧
      (‖y‖ ≤ 1 → 2 * (rieszPotential 0 (unconstrainedMeasure d 0 (quadConst d 0)) y).toReal +
          quadConst d 0 * ‖y‖ ^ 2 = deriv (robinNum d) 0) ∧
      (1 < ‖y‖ → deriv (robinNum d) 0 ≤
          2 * (rieszPotential 0 (unconstrainedMeasure d 0 (quadConst d 0)) y).toReal +
            quadConst d 0 * ‖y‖ ^ 2) := by
  have := euc_nontrivial hd; have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd_le2r : (d : ℝ) ≤ 2 := by
    have : d < 3 := by exact_mod_cast (by linarith : (d : ℝ) < 3)
    exact_mod_cast Nat.le_of_lt_succ this
  have hd_pos : (0 : ℝ) < d := by positivity
  have hC0 : 0 < quadConst d 0 := quadConst_pos (by norm_num) hd_pos
  have hR1 : unconstrainedRadius d 0 (quadConst d 0) = 1 := unconstrainedRadius_quadConst hC0
  set μ₀ := unconstrainedMeasure d 0 (quadConst d 0)
  let cfun : ℝ → ℝ := fun s ↦
    Real.Gamma (s / 2 + 2) / (Real.Gamma (2 - ((d : ℝ) - s) / 2) * (Real.sqrt Real.pi) ^ d)
  have hcfun_cont : ContinuousOn cfun (Icc 0 (1 / 4)) := fun s hs ↦ by
    have h1 := ((Real.differentiableAt_Gamma (s := s / 2 + 2) fun m _ ↦ by
      linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]).comp s
      (((differentiableAt_id (𝕜 := ℝ)).div_const 2).add_const 2)).continuousAt
    have h2 := ((Real.differentiableAt_Gamma (s := 2 - ((d : ℝ) - s) / 2) fun m _ ↦ by
      linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]).comp s ((differentiableAt_const (2 : ℝ)).sub
        (((differentiableAt_const (d : ℝ)).sub (differentiableAt_id (𝕜 := ℝ))).div_const
          2))).continuousAt
    have h2_ne : Real.Gamma (2 - ((d : ℝ) - s) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [hs.1])).ne'
    exact (h1.div (h2.mul continuousAt_const)
      (mul_ne_zero h2_ne (by positivity))).continuousWithinAt
  obtain ⟨Mc, hMc_bd⟩ := (isCompact_Icc.image_of_continuousOn hcfun_cont).bddAbove
  have hρ_bound : ∀ {s : ℝ} {x : Euc d}, 0 ≤ s → s ≤ 1 / 4 → ‖x‖ ≤ 1 →
      unconstrainedDensity d s (quadConst d s) x ≤ Mc := fun {s x} hs0 hs14 hx1 ↦ by
    rw [unconstrainedDensity_def,
      unconstrainedRadius_quadConst (quadConst_pos (by linarith) (by linarith))]
    simp only [hx1, ↓reduceIte, one_pow, div_one, mul_one]
    have hpow := Real.rpow_le_one (x := 1 - ‖x‖ ^ 2) (by nlinarith [norm_nonneg x])
      (by nlinarith [norm_nonneg x]) (by linarith : 1 - ((d : ℝ) - s) / 2 ≥ 0)
    have hcfun_nn : 0 ≤ cfun s := div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (by positivity))
    exact (mul_le_mul_of_nonneg_left hpow hcfun_nn).trans
      ((mul_one (cfun s)).le.trans (hMc_bd ⟨s, ⟨hs0, hs14⟩, rfl⟩))
  let dom : Euc d → ℝ := (Metric.closedBall (0 : Euc d) 1).indicator
    (fun x ↦ Mc * (Real.log (1 + ‖y‖) + 4 * ‖x - y‖ ^ (-1 / 2 : ℝ)))
  have hdom_int : Integrable dom := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_closedBall
    have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) • r ^ (-1 / 2 : ℝ))
        (Ioo 0 (2 + ‖y‖)) := by
      have hint_p : IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) - 3 / 2)) (Ioo 0 (2 + ‖y‖)) := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [norm_nonneg y])]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < (d : ℝ) - 3 / 2)
      exact hint_p.congr_fun (fun r hr ↦ by
        dsimp only; rw [smul_eq_mul, ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr.1,
          Nat.cast_sub hd, Nat.cast_one]; congr 1; ring) measurableSet_Ioo
    have hrp_int : IntegrableOn (fun x : Euc d ↦ ‖x - y‖ ^ (-1 / 2 : ℝ))
        (Metric.closedBall 0 1) :=
      ((TauCeti.integrableOn_fun_norm_sub_addHaar (μ := (volume : Measure (Euc d)))
        (f := fun r ↦ r ^ (-1 / 2 : ℝ)) (c := y) (r := 2 + ‖y‖)).mpr
        (by rwa [finrank_euclideanSpace_fin])).mono_set fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          rw [Metric.mem_ball, dist_eq_norm]; linarith [norm_sub_le x y]
    exact ((integrableOn_const (C := Real.log (1 + ‖y‖))
      (hs := measure_closedBall_lt_top.ne)).add (hrp_int.const_mul 4)).const_mul Mc
  have hint_log : Integrable (fun x : Euc d ↦ rieszKernelReal 0 (x - y)) μ₀ := by
    rw [show μ₀ = unconstrainedMeasure d 0 (quadConst d 0) from rfl, unconstrainedMeasure_def,
      integrable_withDensity_iff_integrable_smul'
        (measurable_unconstrainedDensity d 0 (quadConst d 0)).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hdom_int.mono'
      ((measurable_unconstrainedDensity _ _ _).ennreal_ofReal.ennreal_toReal.smul
        ((measurable_rieszKernelReal 0).comp
          (measurable_id.sub measurable_const))).aestronglyMeasurable
      ((ae_ne_self hd y).mono fun x hxy ↦ ?_)
    have hu_nn := unconstrainedDensity_nonneg hd hs_low hd_pos hC0 x
    rw [ENNReal.toReal_ofReal hu_nn, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_nn,
      rieszKernelReal_zero, mul_comm (unconstrainedDensity _ _ _ _)]
    by_cases hx : x ∈ Metric.closedBall (0 : Euc d) 1
    · have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hr0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hlog_le : |-Real.log ‖x - y‖| ≤ Real.log (1 + ‖y‖) + 4 * ‖x - y‖ ^ (-1 / 2 : ℝ) := by
        rw [abs_neg]; rcases le_or_gt 1 ‖x - y‖ with hr1 | hr1
        · rw [abs_of_nonneg (Real.log_nonneg hr1)]
          linarith [Real.log_le_log hr0 ((norm_sub_le x y).trans (add_le_add hx1 le_rfl)),
            Real.rpow_nonneg hr0.le (-1 / 2 : ℝ)]
        · rw [abs_of_neg (Real.log_neg hr0 hr1)]
          have h2 := Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le
            (by norm_num : (-1 / 2 : ℝ) ≤ -1 / 4)
          linarith [log_neg_le_four_rpow hr0,
            Real.log_nonneg (by linarith [norm_nonneg y] : 1 ≤ 1 + ‖y‖)]
      have h1y : 0 ≤ Real.log (1 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
      dsimp only [dom]; rw [indicator_of_mem hx, mul_comm Mc _]
      exact mul_le_mul hlog_le (hρ_bound le_rfl (by norm_num) hx1) hu_nn
        (by have := Real.rpow_nonneg hr0.le (-1 / 2 : ℝ); positivity)
    · have hnot : ¬ ‖x‖ ≤ unconstrainedRadius d 0 (quadConst d 0) := by
        rw [hR1]; simpa [Metric.mem_closedBall, dist_zero_right] using hx
      simp [dom, hx, unconstrainedDensity_def, hnot]
  obtain ⟨hpot0_nt, hpot0_eq⟩ := rieszPotential_unconstrained_eq_coe_of_integrable hd hint_log
  refine ⟨hpot0_nt, ?_⟩
  let sn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 4)
  have hsn_pos : ∀ n : ℕ, 0 < sn n := fun n ↦ by dsimp only [sn]; positivity
  have hsn_le : ∀ n : ℕ, sn n ≤ 1 / 4 := fun n ↦
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsn_lo : ∀ n : ℕ, (d : ℝ) - 3 < sn n := fun n ↦ by linarith [hsn_pos n]
  have hsn_hi : ∀ n : ℕ, sn n < d := fun n ↦ by linarith [hsn_le n]
  have hC_pos : ∀ n : ℕ, 0 < quadConst d (sn n) := fun n ↦
    quadConst_pos (by linarith [hsn_pos n]) (hsn_hi n)
  have hsn_lim : Tendsto sn atTop (𝓝 0) := by
    simpa [sn] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let fn : ℕ → Euc d → ℝ := fun n x ↦
    ((‖x - y‖ ^ (-sn n) - 1) / sn n) * unconstrainedDensity d (sn n) (quadConst d (sn n)) x
  let f0 : Euc d → ℝ := fun x ↦ (-Real.log ‖x - y‖) * unconstrainedDensity d 0 (quadConst d 0) x
  have hfn_lim : ∀ᵐ x : Euc d ∂volume, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f0 x)) := by
    filter_upwards [ae_ne_self hd y, ae_norm_ne_one hd] with x hxy hx1
    rcases lt_or_gt_of_ne hx1 with hx_lt | hx_gt
    · have hderiv : HasDerivAt (fun s : ℝ ↦ ‖x - y‖ ^ (-s)) (-Real.log ‖x - y‖) 0 := by
        simpa [neg_zero, Real.rpow_zero] using
          ((hasDerivAt_neg (0 : ℝ)).const_rpow (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
      have hquot : Tendsto (fun n ↦ (‖x - y‖ ^ (-sn n) - 1) / sn n) atTop
          (𝓝 (-Real.log ‖x - y‖)) :=
        ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn_lim
            (Eventually.of_forall fun n ↦ (hsn_pos n).ne'))).congr
              fun n ↦ by simp [slope_def_field, sub_zero, Real.rpow_zero]
      have hdens_eq : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 / 4 →
          unconstrainedDensity d s (quadConst d s) x =
            cfun s * (1 - ‖x‖ ^ 2) ^ (1 - ((d : ℝ) - s) / 2) := fun {s} hs0 hs14 ↦ by
        rw [unconstrainedDensity_def,
          unconstrainedRadius_quadConst (quadConst_pos (by linarith) (by linarith))]
        simp only [cfun, hx_lt.le, ↓reduceIte, one_pow, div_one, mul_one]
      have hc_lim := (hcfun_cont 0 ⟨le_rfl, by norm_num⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn_lim
          (Eventually.of_forall fun n ↦ ⟨(hsn_pos n).le, hsn_le n⟩))
      have hp_lim := (Real.continuousAt_const_rpow (a := 1 - ‖x‖ ^ 2)
        (b := 1 - ((d : ℝ) - 0) / 2) (by nlinarith [norm_nonneg x])).tendsto.comp
        (tendsto_const_nhds.sub ((tendsto_const_nhds.sub hsn_lim).div_const 2))
      have hdens_lim : Tendsto (fun n ↦ unconstrainedDensity d (sn n) (quadConst d (sn n)) x)
          atTop (𝓝 (unconstrainedDensity d 0 (quadConst d 0) x)) := by
        rw [hdens_eq le_rfl (by norm_num)]
        exact (hc_lim.mul hp_lim).congr fun n ↦ (hdens_eq (hsn_pos n).le (hsn_le n)).symm
      simpa only [fn, f0] using hquot.mul hdens_lim
    · have hzero : ∀ n, fn n x = 0 := fun n ↦ by
        have hnot : ¬ ‖x‖ ≤ unconstrainedRadius d (sn n) (quadConst d (sn n)) := by
          rw [unconstrainedRadius_quadConst (hC_pos n)]; linarith
        simp [fn, unconstrainedDensity_def, hnot]
      have hf0 : f0 x = 0 := by
        have hnot : ¬ ‖x‖ ≤ unconstrainedRadius d 0 (quadConst d 0) := by rw [hR1]; linarith
        simp [f0, unconstrainedDensity_def, hnot]
      simp [hzero, hf0]
  have hfn_bd : ∀ n : ℕ, ∀ᵐ x : Euc d ∂volume, ‖fn n x‖ ≤ dom x := fun n ↦
    (ae_ne_self hd y).mono fun x hxy ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : Euc d) 1
      · have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        have hr0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hdiff := rpow_sub_one_div_le (hsn_pos n) (hsn_le n) hr0
          ((norm_sub_le x y).trans (add_le_add hx1 le_rfl)) (by linarith [norm_nonneg y])
        have hdn := unconstrainedDensity_nonneg hd (hsn_lo n) (hsn_hi n) (hC_pos n) x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdn]; dsimp only [dom]
        rw [indicator_of_mem hx, mul_comm Mc _]
        exact mul_le_mul hdiff (hρ_bound (hsn_pos n).le (hsn_le n) hx1) hdn
          (by have := Real.log_nonneg (by linarith [norm_nonneg y] : 1 ≤ 1 + ‖y‖)
              have := Real.rpow_nonneg hr0.le (-1 / 2 : ℝ); positivity)
      · have hnot : ¬ ‖x‖ ≤ unconstrainedRadius d (sn n) (quadConst d (sn n)) := by
          rw [unconstrainedRadius_quadConst (hC_pos n)]
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        simp [fn, dom, hx, unconstrainedDensity_def, hnot]
  have hlim_int : Tendsto (fun n ↦ ∫ x, fn n x ∂volume) atTop (𝓝 (∫ x, f0 x ∂volume)) :=
    tendsto_integral_of_dominated_convergence dom
      (fun n ↦ ((((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const
        _ |>.sub measurable_const |>.div measurable_const).mul
        (measurable_unconstrainedDensity d (sn n) (quadConst d (sn n))))).aestronglyMeasurable)
      hdom_int hfn_bd hfn_lim
  have hf0_eq : ∫ x, f0 x ∂volume = (rieszPotential 0 μ₀ y).toReal := by
    rw [hpot0_eq, unconstrainedMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_unconstrainedDensity d 0 (quadConst d 0)).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [f0]
    rw [ENNReal.toReal_ofReal (unconstrainedDensity_nonneg hd hs_low hd_pos hC0 x), smul_eq_mul,
      rieszKernelReal_zero]; ring
  have hpair_diff := gamma_pair_differentiableAt hd le_rfl hd_pos
  have hrob_fn : robinNum d = fun t ↦
      2 * (Real.Gamma (t / 2 + 2) * Real.Gamma (((d : ℝ) - t) / 2)) / Real.Gamma ((d : ℝ) / 2) :=
    funext fun _ ↦ by dsimp only [robinNum]; ring
  have hrob_lim : Tendsto (fun n ↦ (robinNum d (sn n) - robinNum d 0) / sn n) atTop
      (𝓝 (deriv (robinNum d) 0)) := by
    rw [hrob_fn]
    exact ((hasDerivAt_iff_tendsto_slope.mp
      (((hpair_diff.const_mul 2).div_const (Real.Gamma ((d : ℝ) / 2))).hasDerivAt)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn_lim
        (Eventually.of_forall fun n ↦ (hsn_pos n).ne'))).congr fun n ↦ by simp [slope_def_field]
  have hrob_zero : robinNum d 0 = 2 := by
    dsimp only [robinNum]
    rw [zero_div, zero_add, sub_zero, show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, mul_one,
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by positivity)).ne']
  have hC_lim : Tendsto (fun n ↦ quadConst d (sn n) * ‖y‖ ^ 2) atTop
      (𝓝 (quadConst d 0 * ‖y‖ ^ 2)) :=
    ((hpair_diff.continuousAt.div_const ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2))).congr
      (Eventually.of_forall fun t ↦ by
        rw [quadConst_def, Real.Gamma_add_one (by positivity)]; ring)
      |>.tendsto.comp hsn_lim).mul_const (‖y‖ ^ 2)
  have hdiff_lim : Tendsto (fun n ↦ 2 * ∫ x, fn n x ∂volume + quadConst d (sn n) * ‖y‖ ^ 2 -
        (robinNum d (sn n) - robinNum d 0) / sn n) atTop
      (𝓝 (2 * (rieszPotential 0 μ₀ y).toReal + quadConst d 0 * ‖y‖ ^ 2 -
        deriv (robinNum d) 0)) := by
    simpa only [hf0_eq] using (((hlim_int.const_mul 2).add hC_lim).sub hrob_lim)
  have hterm_eq : ∀ n : ℕ, 2 * ∫ x, fn n x ∂volume + quadConst d (sn n) * ‖y‖ ^ 2 -
        (robinNum d (sn n) - robinNum d 0) / sn n =
      2 * (rieszPotential (sn n) (unconstrainedMeasure d (sn n) (quadConst d (sn n))) y).toReal +
        quadConst d (sn n) * ‖y‖ ^ 2 - robinConst d (sn n) := fun n ↦ by
    set μn := unconstrainedMeasure d (sn n) (quadConst d (sn n))
    have := isProbabilityMeasure_unconstrainedMeasure hd (hsn_lo n) (hsn_hi n) (hC_pos n)
    have hpot_nt : rieszPotential (sn n) μn y ≠ ⊤ := by
      rcases lt_trichotomy ‖y‖ 1 with hy' | hy' | hy'
      · exact (rieszPotential_unconstrained_eq_of_norm_lt_one hd (hsn_lo n) (hsn_hi n)
          (hsn_pos n).ne' hy').1
      · exact (rieszPotential_unconstrained_eq_of_norm_eq_one hd (hsn_lo n) (hsn_hi n)
          (hsn_pos n).ne' hy').1
      · exact (rieszPotential_unconstrained_ne_top_of_norm_gt_one hd (hsn_lo n) (hsn_hi n) hy').1
    obtain ⟨_, hint_n, hcoe_n⟩ :=
      rieszPotential_eq_coe_integral_of_ne_top (by linarith [hsn_pos n])
        (integrable_norm_sq_unconstrainedMeasure hd (hsn_lo n) (hsn_hi n) (hC_pos n)) hpot_nt
    have h1_int : ∫ x, fn n x ∂volume = ∫ x, (‖x - y‖ ^ (-sn n) - 1) / sn n ∂μn := by
      rw [show μn = unconstrainedMeasure d (sn n) (quadConst d (sn n)) from rfl,
        unconstrainedMeasure_def, integral_withDensity_eq_integral_toReal_smul
          (measurable_unconstrainedDensity d (sn n) (quadConst d (sn n))).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [fn]
      rw [ENNReal.toReal_ofReal (unconstrainedDensity_nonneg hd (hsn_lo n) (hsn_hi n)
        (hC_pos n) x), smul_eq_mul]; ring
    have h2_int : ∫ x, (‖x - y‖ ^ (-sn n) - 1) / sn n ∂μn =
        (rieszPotential (sn n) μn y).toReal - 1 / sn n := by
      have hsub := integral_sub hint_n (integrable_const (1 / sn n) : Integrable _ μn)
      rw [show (fun x ↦ (‖x - y‖ ^ (-sn n) - 1) / sn n) =
          fun x ↦ rieszKernelReal (sn n) (x - y) - 1 / sn n from funext fun x ↦ by
            rw [rieszKernelReal_of_ne_zero (hsn_pos n).ne']; ring, hsub, integral_const,
        probReal_univ, smul_eq_mul, one_mul, hcoe_n, EReal.toReal_coe]
    rw [h1_int, h2_int, hrob_zero]; dsimp only [robinConst, robinNum]
    field_simp [(hsn_pos n).ne']; ring
  refine ⟨fun hy_le ↦ ?_, fun hy_gt ↦ ?_⟩
  · have hzero : (fun n ↦ 2 * ∫ x, fn n x ∂volume + quadConst d (sn n) * ‖y‖ ^ 2 -
        (robinNum d (sn n) - robinNum d 0) / sn n) = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
      rw [hterm_eq n]; rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt
      · have h := (rieszPotential_unconstrained_eq_of_norm_eq_one hd (hsn_lo n) (hsn_hi n)
          (hsn_pos n).ne' hy_eq).2; change _ = robinConst d (sn n) at h; linarith
      · have h := (rieszPotential_unconstrained_eq_of_norm_lt_one hd (hsn_lo n) (hsn_hi n)
          (hsn_pos n).ne' hy_lt).2; change _ = robinConst d (sn n) at h; linarith
    rw [hzero] at hdiff_lim; linarith [tendsto_nhds_unique hdiff_lim tendsto_const_nhds]
  · have hnonneg : ∀ n : ℕ, 0 ≤ 2 * ∫ x, fn n x ∂volume + quadConst d (sn n) * ‖y‖ ^ 2 -
        (robinNum d (sn n) - robinNum d 0) / sn n := fun n ↦ by
      rw [hterm_eq n]; have h := (rieszPotential_unconstrained_gt_of_norm_gt_one hd (hsn_lo n)
        (hsn_hi n) (hsn_pos n).ne' hy_gt).2; change robinConst d (sn n) < _ at h; linarith
    linarith [ge_of_tendsto hdiff_lim (Eventually.of_forall hnonneg)]

/-! ### Section 5: Proposition 2.1 (`Prop_eq msr unconstrained`) and Wall Specializations -/

private noncomputable def robinValue (d : ℕ) (s : ℝ) : ℝ :=
  if s = 0 then deriv (robinNum d) 0 else robinConst d s

private lemma rieszPotential_unconstrained_eulerLagrange {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (y : Euc d) :
    rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y ≠ ⊤ ∧
      (‖y‖ ≤ 1 → 2 * (rieszPotential s (unconstrainedMeasure d s (quadConst d s)) y).toReal +
          quadConst d s * ‖y‖ ^ 2 = robinValue d s) ∧
      (1 < ‖y‖ → robinValue d s ≤ 2 * (rieszPotential s
          (unconstrainedMeasure d s (quadConst d s)) y).toReal + quadConst d s * ‖y‖ ^ 2) := by
  by_cases hs0 : s = 0
  · subst hs0; simpa [robinValue] using rieszPotential_unconstrained_zero hd hs_low y
  · simp only [robinValue, hs0, ↓reduceIte]
    refine ⟨?_, fun hy ↦ (eq_or_lt_of_le hy).elim
        (fun h ↦ (rieszPotential_unconstrained_eq_of_norm_eq_one hd hs_low hs_high hs0 h).2)
        (fun h ↦ (rieszPotential_unconstrained_eq_of_norm_lt_one hd hs_low hs_high hs0 h).2),
      fun hy ↦ (rieszPotential_unconstrained_gt_of_norm_gt_one hd hs_low hs_high hs0 hy).2.le⟩
    rcases lt_trichotomy ‖y‖ 1 with h | h | h
    · exact (rieszPotential_unconstrained_eq_of_norm_lt_one hd hs_low hs_high hs0 h).1
    · exact (rieszPotential_unconstrained_eq_of_norm_eq_one hd hs_low hs_high hs0 h).1
    · exact (rieszPotential_unconstrained_ne_top_of_norm_gt_one hd hs_low hs_high h).1

private lemma unconstrained_scaled_eulerLagrange {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C) (y : Euc d) :
    let R := unconstrainedRadius d s C
    let c := if s = 0 then robinValue d 0 - 2 * Real.log R else R ^ (-s) * robinValue d s
    rieszPotential s (unconstrainedMeasure d s C) y ≠ ⊤ ∧
      (‖y‖ ≤ R → 2 * (rieszPotential s (unconstrainedMeasure d s C) y).toReal + C * ‖y‖ ^ 2 = c) ∧
      (R < ‖y‖ →
        c ≤ 2 * (rieszPotential s (unconstrainedMeasure d s C) y).toReal + C * ‖y‖ ^ 2) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; have hs2 : -2 < s := by linarith
  set R := unconstrainedRadius d s C; have hR : 0 < R := unconstrainedRadius_pos hs2 hs_high hC
  have hC₀ : 0 < quadConst d s := quadConst_pos hs2 hs_high
  have := isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high hC₀
  have hscal_C : C * R ^ 2 = R ^ (-s) * quadConst d s := by
    rw [← unconstrainedRadius_rpow_mul hs2 hs_high hC, ← mul_assoc, ← Real.rpow_add hR,
      show -s + (s + 2) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, mul_comm C]
  have hni : ‖R⁻¹ • y‖ = R⁻¹ * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have hiff_le : ‖R⁻¹ • y‖ ≤ 1 ↔ ‖y‖ ≤ R := by rw [hni, inv_mul_le_iff₀ hR, mul_one]
  have hiff_gt : 1 < ‖R⁻¹ • y‖ ↔ R < ‖y‖ := by rw [hni, one_lt_inv_mul₀ hR]
  have hnorm_sc : C * ‖y‖ ^ 2 = R ^ (-s) * quadConst d s * ‖R⁻¹ • y‖ ^ 2 := by
    rw [hni, mul_pow, inv_pow, ← hscal_C]; field_simp [hR.ne']
  obtain ⟨hnt, heq, hgt⟩ := rieszPotential_unconstrained_eulerLagrange hd hs_low hs_high (R⁻¹ • y)
  have hbot := rieszPotential_ne_bot hs2
    (integrable_norm_sq_unconstrainedMeasure hd hs_low hs_high hC₀) (R⁻¹ • y)
  rcases eq_or_ne s 0 with rfl | hs0
  · have hsc := rieszPotential_unconstrainedMeasure_scaling_zero hd hs_low hs_high hC y
    rw [← EReal.coe_toReal hnt hbot, ← EReal.coe_add] at hsc
    rw [hsc, EReal.toReal_coe, hnorm_sc, neg_zero, Real.rpow_zero, one_mul]
    simp only [↓reduceIte]
    exact ⟨EReal.coe_ne_top _, fun hy ↦ by linarith [heq (hiff_le.mpr hy)],
      fun hy ↦ by linarith [hgt (hiff_gt.mpr hy)]⟩
  · have hsc := rieszPotential_unconstrainedMeasure_scaling_ne_zero hd hs_low hs_high hs0 hC y
    rw [← EReal.coe_toReal hnt hbot, ← EReal.coe_mul] at hsc
    rw [hsc, EReal.toReal_coe, hnorm_sc]; simp only [hs0, ↓reduceIte]
    exact ⟨EReal.coe_ne_top _, fun hy ↦ by linear_combination R ^ (-s) * heq (hiff_le.mpr hy),
      fun hy ↦ by
        have hle := mul_le_mul_of_nonneg_left (hgt (hiff_gt.mpr hy))
          (Real.rpow_pos_of_pos hR (-s)).le
        dsimp only [R] at hle ⊢; linarith⟩

/-- `unconstrainedMeasure d s C` has finite Riesz potential at every point `y : ℝ^d` for
`d ≥ 1`, `s ∈ (d - 3, d)`, and `C > 0`. -/
theorem rieszPotential_unconstrainedMeasure_ne_top {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C)
    (y : EuclideanSpace ℝ (Fin d)) :
    rieszPotential s (unconstrainedMeasure d s C) y ≠ ⊤ :=
  (unconstrained_scaled_eulerLagrange hd hs_low hs_high hC y).1

/-- `unconstrainedMeasure d s C` has finite weighted Riesz energy for all `d ≥ 1`,
`s ∈ (d - 3, d)`, and `C > 0`. -/
theorem rieszEnergy_unconstrainedMeasure_ne_top {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C) :
    rieszEnergy s (quadPotential C) (unconstrainedMeasure d s C) ≠ ⊤ := by
  refine rieszEnergy_unconstrainedMeasure_scaling_ne_top hd hs_low hs_high hC ?_
  have := euc_nontrivial hd; have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hs2 : -2 < s := by linarith
  set C₀ := quadConst d s; have hC₀ : 0 < C₀ := quadConst_pos hs2 hs_high
  have hR1 : unconstrainedRadius d s C₀ = 1 := unconstrainedRadius_quadConst hC₀
  set μ := unconstrainedMeasure d s C₀
  have := isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high hC₀
  obtain ⟨_, _, c₂, _, hcoerc⟩ :=
    rieszKernel_add_potential_coercive (d := d) hs2 hC₀ (fun _ ↦ le_rfl)
  let K : Euc d × Euc d → EReal := fun p ↦ rieszKernel s (p.1 - p.2) +
    ((1 / 2 : ℝ) : EReal) * (quadPotential C₀ p.1 + quadPotential C₀ p.2)
  have hK_meas : Measurable K := measurable_symmKernel s (measurable_quadPotential C₀)
  have hK_lb : ∀ p, ((-c₂ : ℝ) : EReal) ≤ K p := fun p ↦ (EReal.coe_le_coe_iff.mpr
    (by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖])).trans (hcoerc p.1 p.2)
  have hae_ball : ∀ᵐ x ∂μ, x ∈ Metric.ball (0 : Euc d) 1 := by
    rw [ae_iff]; convert unconstrainedMeasure_ball_compl_eq_zero hd s C₀ using 2
    ext x; simp [hR1]
  have hae_prod : ∀ᵐ p ∂(μ.prod μ), p ∈ Metric.ball (0 : Euc d) 1 ×ˢ Metric.ball 0 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_ball.prod measurableSet_ball)).mpr
      (hae_ball.mono fun _ h1 ↦ hae_ball.mono fun _ h2 ↦ ⟨h1, h2⟩)
  have hpt_le : ∀ᵐ p ∂(μ.prod μ), (K p - ((-c₂ : ℝ) : EReal)).toENNReal ≤
      (rieszKernel s (p.1 - p.2)).toENNReal + ENNReal.ofReal (C₀ + c₂) :=
    hae_prod.mono fun p ⟨hp1, hp2⟩ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hp1 hp2
      have h1 : ‖p.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p.1]
      have h2 : ‖p.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p.2]
      have hsub : K p - ((-c₂ : ℝ) : EReal) ≤
          rieszKernel s (p.1 - p.2) + ((C₀ + c₂ : ℝ) : EReal) := by
        dsimp only [K]; rw [sub_eq_add_neg, ← EReal.coe_neg]
        induction rieszKernel s (p.1 - p.2) using EReal.rec with
        | bot | top => simp [quadPotential_def, ← EReal.coe_add, ← EReal.coe_mul]
        | coe r =>
          simp only [quadPotential_def, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
          nlinarith
      refine (EReal.toENNReal_le_toENNReal hsub).trans ?_
      induction hker : rieszKernel s (p.1 - p.2) using EReal.rec with
      | bot => exact absurd hker (rieszKernel_ne_bot _ _)
      | top => simp
      | coe r =>
        rw [← EReal.coe_add, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_add_le
  set B : ℝ≥0∞ := ENNReal.ofReal ((|robinValue d s| + C₀) / 2 + Real.log 2)
  have hker_inner : ∀ y ∈ Metric.ball (0 : Euc d) 1,
      ∫⁻ x, (rieszKernel s (x - y)).toENNReal ∂μ ≤ B := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy
    rcases lt_or_ge s 0 with hs_neg | hs_nn
    · have h0 : ∀ x, (rieszKernel s (x - y)).toENNReal = 0 := fun x ↦ by
        rw [rieszKernel_of_neg hs_neg, rieszKernelReal_of_ne_zero hs_neg.ne,
          EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (one_div_nonpos.mpr hs_neg.le) (Real.rpow_nonneg (norm_nonneg _) _))
      simp [h0]
    · obtain ⟨hpot_nt, hpot_eq, _⟩ :=
        rieszPotential_unconstrained_eulerLagrange hd hs_low hs_high y
      obtain ⟨htop, hint, hcoe⟩ := rieszPotential_eq_coe_integral_of_ne_top hs2
        (integrable_norm_sq_unconstrainedMeasure hd hs_low hs_high hC₀) hpot_nt
      have hae_le : (fun x ↦ (rieszKernel s (x - y)).toENNReal) ≤ᵐ[μ]
          fun x ↦ ENNReal.ofReal (rieszKernelReal s (x - y) + Real.log 2) :=
        htop.mono fun x hx ↦ by
          dsimp only; rw [rieszKernel_eq_coe_of_ne_top hx, EReal.real_coe_toENNReal]
          exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_nonneg one_le_two])
      have hnn : 0 ≤ᵐ[μ] fun x ↦ rieszKernelReal s (x - y) + Real.log 2 := by
        filter_upwards [htop, hae_ball] with x hx hxb
        rw [Metric.mem_ball, dist_zero_right] at hxb; dsimp only [Pi.zero_apply]
        rcases eq_or_lt_of_le hs_nn with rfl | hs_pos
        · have hne : x - y ≠ 0 := fun h ↦ hx (by rw [h, rieszKernel_zero_of_nonneg le_rfl])
          have hle2 : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith [hy, hxb])
          rw [rieszKernelReal_zero]; linarith [Real.log_le_log (norm_pos_iff.mpr hne) hle2]
        · rw [rieszKernelReal_of_ne_zero hs_pos.ne']
          exact add_nonneg (by positivity) (Real.log_nonneg one_le_two)
      have hadd : ∫ x, (rieszKernelReal s (x - y) + Real.log 2) ∂μ =
          (∫ x, rieszKernelReal s (x - y) ∂μ) + Real.log 2 := by
        simpa [integral_const, probReal_univ] using integral_add hint (integrable_const _)
      have hint' : Integrable (fun x ↦ rieszKernelReal s (x - y) + Real.log 2) μ :=
        hint.add (integrable_const _)
      refine (lintegral_mono_ae hae_le).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hint' hnn, hadd]
      apply ENNReal.ofReal_le_ofReal
      have hpot_val : (rieszPotential s μ y).toReal = ∫ x, rieszKernelReal s (x - y) ∂μ := by
        rw [hcoe, EReal.toReal_coe]
      rw [← hpot_val, show (rieszPotential s μ y).toReal = (robinValue d s - C₀ * ‖y‖ ^ 2) / 2 by
        linarith [hpot_eq hy.le]]
      nlinarith [norm_nonneg y, le_abs_self (robinValue d s)]
  have hm_ker : Measurable (fun p : Euc d × Euc d ↦ (rieszKernel s (p.1 - p.2)).toENNReal) :=
    ((measurable_rieszKernel s).comp (measurable_fst.sub measurable_snd)).ereal_toENNReal
  have hprod_ker : ∫⁻ p, (rieszKernel s (p.1 - p.2)).toENNReal ∂(μ.prod μ) ≤ B := by
    rw [lintegral_prod_symm _ hm_ker.aemeasurable]
    exact (lintegral_mono_ae (hae_ball.mono hker_inner)).trans_eq (by simp)
  have hfin : ∫⁻ p, (K p - ((-c₂ : ℝ) : EReal)).toENNReal ∂(μ.prod μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (b := B + ENNReal.ofReal (C₀ + c₂))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      ((lintegral_mono_ae hpt_le).trans (by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        exact add_le_add hprod_ker le_rfl))
  rw [rieszEnergy_def, erealIntegral_eq_add_lintegral_sub (μ.prod μ) hK_meas.aemeasurable hK_lb]
  exact EReal.add_ne_top (by simpa using hfin) (EReal.coe_ne_top _)

/-- **Proposition 2.1 (`Prop_eq msr unconstrained`, forward direction)**: for `d ≥ 1`,
`s ∈ (d - 3, d)`, and `C > 0`, `unconstrainedMeasure d s C` is the Riesz equilibrium measure for
`V(x) = C ‖x‖^2`. -/
theorem isRieszEquilibriumMeasure_unconstrainedMeasure {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C) :
    IsRieszEquilibriumMeasure s (quadPotential C) (unconstrainedMeasure d s C) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; set R := unconstrainedRadius d s C
  let c : ℝ := if s = 0 then robinValue d 0 - 2 * Real.log R else R ^ (-s) * robinValue d s
  have := isProbabilityMeasure_unconstrainedMeasure hd hs_low hs_high hC
  refine isRieszEquilibriumMeasure_of_eulerLagrange_support (by linarith) hC
    (measurable_quadPotential C) (fun _ ↦ le_rfl)
    (rieszEnergy_unconstrainedMeasure_ne_top hd hs_low hs_high hC)
    (S := Metric.closedBall 0 R) (unconstrainedMeasure_support_subset d s C) (c := c)
    (fun y hy ↦ ?_) (fun y ↦ ?_)
  · rw [Metric.mem_closedBall, dist_zero_right] at hy; rw [quadPotential_def, EReal.toReal_coe]
    exact (unconstrained_scaled_eulerLagrange hd hs_low hs_high hC y).2.1 hy
  · obtain ⟨hnt, heq, hgt⟩ := unconstrained_scaled_eulerLagrange hd hs_low hs_high hC y
    have hbot := rieszPotential_ne_bot (by linarith : -2 < s)
      (integrable_norm_sq_unconstrainedMeasure hd hs_low hs_high hC) y
    rw [← EReal.coe_toReal hnt hbot, quadPotential_def, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact (le_or_gt ‖y‖ R).elim (fun h ↦ (heq h).ge) (fun h ↦ hgt h)

/-- **Proposition 2.1 (`Prop_eq msr unconstrained`, uniqueness)**: any equilibrium measure for
`V(x) = C ‖x‖^2` equals `unconstrainedMeasure d s C` (`d ≥ 1`, `s ∈ (d - 3, d)`, `C > 0`). -/
theorem eq_unconstrainedMeasure_of_isRieszEquilibriumMeasure {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : (d : ℝ) - 3 < s) (hs_high : s < d) (hC : 0 < C)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsRieszEquilibriumMeasure s (quadPotential C) μ) :
    μ = unconstrainedMeasure d s C :=
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  isRieszEquilibriumMeasure_unique (by linarith) hC (measurable_quadPotential C)
    (fun _ ↦ le_rfl) hμ (isRieszEquilibriumMeasure_unconstrainedMeasure hd hs_low hs_high hC)

private lemma wall_quadConst_pos {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) :
    0 < quadConst (m + 1) s :=
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  quadConst_pos (by linarith) (by push_cast; linarith)

private lemma wallRadius_eq_unconstrainedRadius (m : ℕ) (s : ℝ) :
    wallRadius (m + 1) s = unconstrainedRadius m s (quadConst (m + 1) s) := by
  rw [wallRadius_def, unconstrainedRadius_def, Nat.add_sub_cancel]

/-- `wallMeasure m s` is a probability measure on `ℝ^m` for `s ∈ ((m + 1) - 3, (m + 1) - 1)`. -/
theorem isProbabilityMeasure_wallMeasure {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) :
    IsProbabilityMeasure (wallMeasure m s) := by
  have hC := wall_quadConst_pos hs_low hs_high; rw [wallMeasure_eq_unconstrainedMeasure]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.cast_zero] at hs_low hs_high
    exact isProbabilityMeasure_unconstrainedMeasure_zero_dim (by linarith) (by linarith) hC
  · exact isProbabilityMeasure_unconstrainedMeasure (Nat.pos_of_ne_zero hm0)
      (by linarith) (by linarith) hC

/-- `wallMeasure m s` puts zero mass outside `Metric.closedBall 0 (wallRadius (m + 1) s)`. -/
theorem wallMeasure_support_subset (m : ℕ) (s : ℝ) :
    wallMeasure m s (Metric.closedBall 0 (wallRadius (m + 1) s))ᶜ = 0 := by
  rw [wallMeasure_eq_unconstrainedMeasure, wallRadius_eq_unconstrainedRadius]
  exact unconstrainedMeasure_support_subset m s (quadConst (m + 1) s)

/-- `wallMeasure m s` has finite weighted Riesz energy for `1 ≤ m` and
`s ∈ ((m + 1) - 3, (m + 1) - 1)`. -/
theorem rieszEnergy_wallMeasure_ne_top {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) :
    rieszEnergy s (quadPotential (quadConst (m + 1) s)) (wallMeasure m s) ≠ ⊤ := by
  rw [wallMeasure_eq_unconstrainedMeasure]
  exact rieszEnergy_unconstrainedMeasure_ne_top hm (by linarith) (by linarith)
    (wall_quadConst_pos hs_low hs_high)

/-- `wallMeasure m s` is the Riesz equilibrium measure on `ℝ^m` for `V(x) = C_{m+1, s} ‖x‖^2`. -/
theorem isRieszEquilibriumMeasure_wallMeasure {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) :
    IsRieszEquilibriumMeasure s (quadPotential (quadConst (m + 1) s)) (wallMeasure m s) := by
  rw [wallMeasure_eq_unconstrainedMeasure]
  exact isRieszEquilibriumMeasure_unconstrainedMeasure hm (by linarith) (by linarith)
    (wall_quadConst_pos hs_low hs_high)

/-- `rieszPotential s (wallMeasure m s) y ≠ ⊤` for all `y : ℝ^m` when `1 ≤ m` and
`s ∈ ((m + 1) - 3, (m + 1) - 1)`. -/
theorem rieszPotential_wallMeasure_ne_top {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1)
    (y : EuclideanSpace ℝ (Fin m)) :
    rieszPotential s (wallMeasure m s) y ≠ ⊤ := by
  rw [wallMeasure_eq_unconstrainedMeasure]
  exact rieszPotential_unconstrainedMeasure_ne_top hm (by linarith) (by linarith)
    (wall_quadConst_pos hs_low hs_high) y

private lemma wallPotentialF_eq_two_rieszPotential {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ) (xhat : Euc m) :
    wallPotentialF m s a xhat 0 =
      (2 * (rieszPotential s (wallMeasure m s) xhat).toReal + quadConst (m + 1) s * ‖xhat‖ ^ 2) +
        quadConst (m + 1) s * a ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; have hs2 : -2 < s := by linarith
  have hC := wall_quadConst_pos hs_low hs_high
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  have hsq : Integrable (fun x : Euc m ↦ ‖x‖ ^ 2) (wallMeasure m s) := by
    rw [wallMeasure_eq_unconstrainedMeasure]
    exact integrable_norm_sq_unconstrainedMeasure hm (by linarith) (by linarith) hC
  obtain ⟨_, _, hcoe⟩ := rieszPotential_eq_coe_integral_of_ne_top hs2 hsq
    (rieszPotential_wallMeasure_ne_top hm hs_low hs_high xhat)
  have hker : ∀ y : Euc m,
      rieszKernelReal s (appendCoord m (xhat - y) 0) = rieszKernelReal s (y - xhat) := fun y ↦ by
    have hn : ‖appendCoord m (xhat - y) 0‖ = ‖y - xhat‖ := (sq_eq_sq₀ (norm_nonneg _)
      (norm_nonneg _)).mp (by rw [norm_sq_appendCoord, norm_sub_rev]; ring)
    simp [rieszKernelReal_def, hn]
  rw [wallPotentialF_def, hcoe, EReal.toReal_coe]; simp_rw [hker]; ring

/-- Value of `wallPotentialF m s a 0 0` for `m : ℕ`, `s ∈ ((m + 1) - 3, (m + 1) - 1)`, `s ≠ 0`
(Eq. `eq:F(0,0)`). -/
theorem wallPotentialF_zero_at_zero {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (hs0 : s ≠ 0) (a : ℝ) :
    wallPotentialF m s a 0 0 =
      quadConst (m + 1) s * (a ^ 2 + (m : ℝ) / s * wallRadius (m + 1) s ^ 2) := by
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.cast_zero] at hs_low hs_high
    rw [wallPotentialF_zero_dim (by linarith) (by linarith) 0 le_rfl,
      Real.zero_rpow (neg_ne_zero.mpr hs0)]; simp
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; have hs2 : -2 < s := by linarith
    set C := quadConst (m + 1) s; have hC : 0 < C := wall_quadConst_pos hs_low hs_high
    set R := wallRadius (m + 1) s
    have hR : 0 < R := wallRadius_pos (by omega) (by rw [hm_cast]; exact hs_low)
      (by rw [hm_cast]; exact hs_high)
    obtain ⟨_, heq, _⟩ :=
      unconstrained_scaled_eulerLagrange hm (s := s) (by linarith) (by linarith) hC (0 : Euc m)
    have h0 := heq (by rw [norm_zero]; exact (unconstrainedRadius_pos hs2 (by linarith) hC).le)
    rw [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
      ← wallMeasure_eq_unconstrainedMeasure, ← wallRadius_eq_unconstrainedRadius] at h0
    simp only [hs0, ↓reduceIte] at h0
    have hGm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
    have hrob_quad : robinValue m s = (m : ℝ) / s * quadConst m s := by
      simp only [robinValue, hs0, ↓reduceIte, robinConst, quadConst_def,
        Real.Gamma_add_one hGm_pos.ne']
      field_simp [hs0, (Real.Gamma_pos_of_pos hGm_pos).ne']
    have hR_add2 : R ^ (s + 2) = quadConst m s / C := by
      simpa using wallRadius_rpow_add_two (by omega : 1 ≤ m + 1)
        (by rw [hm_cast]; exact hs_low) (by rw [hm_cast]; exact hs_high)
    have hR_cancel : R ^ (-s) * quadConst m s = C * R ^ 2 := by
      rw [show quadConst m s = C * R ^ (s + 2) by rw [hR_add2]; field_simp [hC.ne'],
        mul_left_comm, ← Real.rpow_add hR,
        show -s + (s + 2) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [wallPotentialF_eq_two_rieszPotential hm hs_low hs_high a 0, norm_zero,
      zero_pow two_ne_zero, mul_zero, add_zero, h0, hrob_quad, ← mul_assoc,
      mul_comm (R ^ (-s)), mul_assoc, hR_cancel]; ring

/-- Constancy of `wallPotentialF m s a xhat 0` on the wall ball `‖xhat‖ ≤ wallRadius (m + 1) s`
for `1 ≤ m` and `s ∈ ((m + 1) - 3, (m + 1) - 1)`. -/
theorem wallPotentialF_eq_on_ball {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ)
    {xhat : EuclideanSpace ℝ (Fin m)} (hx : ‖xhat‖ ≤ wallRadius (m + 1) s) :
    wallPotentialF m s a xhat 0 = wallPotentialF m s a 0 0 := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; set C := quadConst (m + 1) s
  have hC : 0 < C := wall_quadConst_pos hs_low hs_high
  have hR0 : 0 ≤ unconstrainedRadius m s C :=
    (unconstrainedRadius_pos (by linarith : -2 < s) (by linarith) hC).le
  obtain ⟨_, hx_eq, _⟩ :=
    unconstrained_scaled_eulerLagrange hm (s := s) (by linarith) (by linarith) hC xhat
  obtain ⟨_, h0_eq, _⟩ :=
    unconstrained_scaled_eulerLagrange hm (s := s) (by linarith) (by linarith) hC 0
  rw [wallPotentialF_eq_two_rieszPotential hm hs_low hs_high a xhat,
    wallPotentialF_eq_two_rieszPotential hm hs_low hs_high a 0,
    wallMeasure_eq_unconstrainedMeasure, hx_eq ((wallRadius_eq_unconstrainedRadius m s).symm ▸ hx),
    h0_eq (by rw [norm_zero]; exact hR0)]

/-- Global Euler–Lagrange minimum on the wall:
`wallPotentialF m s a 0 0 ≤ wallPotentialF m s a xhat 0` for all `m : ℕ`,
`s ∈ ((m + 1) - 3, (m + 1) - 1)`, and `xhat : ℝ^m`. -/
theorem wallPotentialF_ge_at_zero {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ)
    (xhat : EuclideanSpace ℝ (Fin m)) :
    wallPotentialF m s a 0 0 ≤ wallPotentialF m s a xhat 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Subsingleton.elim xhat 0]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; set C := quadConst (m + 1) s
    have hC := wall_quadConst_pos hs_low hs_high; set R := unconstrainedRadius m s C
    have hR0 : 0 ≤ R := (unconstrainedRadius_pos (by linarith) (by linarith) hC).le
    obtain ⟨_, hx_eq, hx_gt⟩ :=
      unconstrained_scaled_eulerLagrange hm (s := s) (by linarith) (by linarith) hC xhat
    obtain ⟨_, h0_eq, _⟩ :=
      unconstrained_scaled_eulerLagrange hm (s := s) (by linarith) (by linarith) hC 0
    have hge :
        2 * (rieszPotential s (unconstrainedMeasure m s C) 0).toReal + C * ‖(0 : Euc m)‖ ^ 2 ≤
          2 * (rieszPotential s (unconstrainedMeasure m s C) xhat).toReal + C * ‖xhat‖ ^ 2 := by
      rw [h0_eq (by rw [norm_zero]; exact hR0)]
      exact (le_or_gt ‖xhat‖ R).elim (fun h ↦ (hx_eq h).ge) (fun h ↦ hx_gt h)
    rw [wallPotentialF_eq_two_rieszPotential hm hs_low hs_high a xhat,
      wallPotentialF_eq_two_rieszPotential hm hs_low hs_high a 0,
      wallMeasure_eq_unconstrainedMeasure]
    linarith

end Papers.arxiv_2608_11813
