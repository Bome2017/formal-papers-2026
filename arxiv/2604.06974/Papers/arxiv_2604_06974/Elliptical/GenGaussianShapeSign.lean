module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2604_06974.Elliptical.GenGaussianShapeScore

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Generalized Gaussian Shape Score Sign Characterization and Joint FIM

Formalizes the strict sign characterization `genGaussianCrossW_eq_zero_iff` and
`genGaussianShapeA3_lt_zero_iff` (with Case-1 Gaussian refutation
`not_forall_genGaussianShapeA3_lt_zero`), strict positivity of the unknown-$s$ Schur information
`genGaussianIIDFIUnknownS_pos`, the exact $2 \times 2$ univariate generalized Gaussian joint FIM
`genGaussianUnivJointFIM_eq`, and the Schur-complement CRB identification
`genGaussianIIDCRBUnknownS_eq_schur` (`arXiv:2604.06974v2`, `paper4.tex`).
-/

public section
noncomputable section

namespace Papers.arxiv_2604_06974

open MeasureTheory Real Set Filter
open scoped Topology Matrix Kronecker MatrixOrder ENNReal InnerProductSpace

section GenGaussianCrossAndShapeFIM

private lemma nonempty_unitSphere' {ι : Type*} [Fintype ι] [Nonempty ι] :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨⟨EuclideanSpace.single i₀ (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩⟩


/-! ### 4. Trigamma Integral Identity and Zero Characterization `genGaussianCrossW n s = 0 ↔
  s = 1` -/

private def trigammaGapKernel (t : ℝ) : ℝ :=
  Real.exp (-t) * (1 - t - Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2

private lemma trigammaGapKernel_neg {t : ℝ} (ht : 0 < t) : trigammaGapKernel t < 0 := by
  have hlt : 1 - t < Real.exp (-t) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')]
  have hden : 0 < (1 - Real.exp (-t)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne')
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hlt)) hden

private lemma neg_one_lt_trigammaGapKernel {t : ℝ} (ht : 0 < t) : -1 < trigammaGapKernel t := by
  have hden : 0 < (1 - Real.exp (-t)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne')
  rw [trigammaGapKernel, lt_div_iff₀ hden]
  have h1 : t + 1 < Real.exp t := Real.add_one_lt_exp ht.ne'
  have h2 : 0 < (Real.exp t - (t + 1)) * Real.exp (-t) := mul_pos (sub_pos.mpr h1) (Real.exp_pos _)
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hid : (1 - Real.exp (-t)) ^ 2 + Real.exp (-t) * (1 - t - Real.exp (-t)) =
      (Real.exp t - (t + 1)) * Real.exp (-t) := by
    linear_combination -hexp
  linarith

private lemma integrableOn_trigammaGapKernel_mul_exp {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ trigammaGapKernel t * Real.exp (-x * t)) (Set.Ioi (0 : ℝ)) := by
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t)) (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hx).congr_fun
      (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
  refine hexp.mono' (Measurable.aestronglyMeasurable (by
    change Measurable (fun t : ℝ ↦
      (Real.exp (-t) * (1 - t - Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2) * Real.exp (-x * t))
    fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs : |trigammaGapKernel t| ≤ 1 := by
    rw [abs_of_neg (trigammaGapKernel_neg ht)]
    linarith [neg_one_lt_trigammaGapKernel ht]
  exact mul_le_of_le_one_left (Real.exp_pos _).le habs

private lemma mul_polygamma_one_sub_one_sub_inv {x : ℝ} (hx : 0 < x) :
    x * Real.polygamma 1 x - 1 - 1 / x =
      ∫ t in Set.Ioi (0 : ℝ), trigammaGapKernel t * Real.exp (-x * t) := by
  let F : ℝ → ℝ := fun t ↦ if 0 < t then -t * Real.exp (-x * t) / (1 - Real.exp (-t)) else -1
  let F' : ℝ → ℝ := fun t ↦
    x * (t * Real.exp (-x * t) / (1 - Real.exp (-t))) - Real.exp (-x * t) -
      trigammaGapKernel t * Real.exp (-x * t)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp (-t) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    have hd0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).neg.exp).congr_deriv (by simp)
    simpa [Real.exp_zero, smul_eq_mul] using hd0.tendsto_slope_zero_right
  have hlim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    have hinv : Tendsto (fun t : ℝ ↦ (t⁻¹ * (Real.exp (-t) - 1))⁻¹ * Real.exp (-x * t))
        (𝓝[>] (0 : ℝ)) (𝓝 ((-1 : ℝ)⁻¹ * 1)) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-x * t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : ContinuousAt (fun t : ℝ ↦ Real.exp (-x * t)) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact (hslope.inv₀ (by norm_num)).mul hexp0
    rw [show ((-1 : ℝ)⁻¹ * 1 : ℝ) = -1 by norm_num] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1e : 1 - Real.exp (-t) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    have h1e' : Real.exp (-t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne
    simp only [F, ht, ↓reduceIte]
    field_simp [ht.ne', h1e, h1e']
    ring
  have hcont0 : ContinuousWithinAt F (Set.Ici (0 : ℝ)) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    simpa [ContinuousWithinAt, F] using hlim0
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t (ht : 0 < t)
    have hu : HasDerivAt (fun u : ℝ ↦ -u * Real.exp (-x * u))
        ((x * t - 1) * Real.exp (-x * t)) t := by
      have h1 := ((hasDerivAt_id' t).neg).mul (((hasDerivAt_id' t).const_mul (-x)).exp)
      exact h1.congr_deriv (by dsimp only [Pi.neg_apply]; ring)
    have hv : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).neg.exp)
      exact h1.congr_deriv (by simp)
    have hden : 1 - Real.exp (-t) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    have hquot := hu.div hv hden
    have hev : (fun u : ℝ ↦ -u * Real.exp (-x * u) / (1 - Real.exp (-u))) =ᶠ[𝓝 t] F := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu' : 0 < u)
      simp [F, hu']
    refine (hquot.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    dsimp only [F', trigammaGapKernel]
    field_simp [hden]
    ring
  have h1_int : IntegrableOn (fun t : ℝ ↦ x * (t * Real.exp (-x * t) / (1 - Real.exp (-t))))
      (Set.Ioi (0 : ℝ)) := by
    have h : IntegrableOn _ (Set.Ioi (0 : ℝ)) :=
      (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (le_refl 1) hx).const_mul x
    exact h.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  have h2_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t)) (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hx).congr_fun
      (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have h3_int := integrableOn_trigammaGapKernel_mul_exp hx
  have hF'_int : IntegrableOn F' (Set.Ioi (0 : ℝ)) := (h1_int.sub h2_int).sub h3_int
  have hlim_top : Tendsto F atTop (𝓝 0) := by
    have hnum : Tendsto (fun t : ℝ ↦ t * Real.exp (-x * t)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 x hx
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      simp [Real.rpow_one, neg_mul]
    have hc : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (hnum.const_mul (-(1 - Real.exp (-1))⁻¹))) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
      have hden_ge : 1 - Real.exp (-1) ≤ 1 - Real.exp (-t) := by
        linarith [Real.exp_le_exp.mpr (neg_le_neg ht)]
      have hinv_le : (1 - Real.exp (-t))⁻¹ ≤ (1 - Real.exp (-1))⁻¹ :=
        inv_anti₀ hc hden_ge
      simp only [F, ht_pos, ↓reduceIte]
      rw [neg_mul, neg_div, neg_le_neg_iff, div_eq_mul_inv, mul_comm (1 - Real.exp (-1))⁻¹,
        ← neg_mul]
      exact mul_le_mul_of_nonneg_left hinv_le (mul_nonneg ht_pos.le (Real.exp_pos _).le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
      have hden : 0 < 1 - Real.exp (-t) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
      simp only [F, ht, ↓reduceIte]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Real.exp_pos _).le) hden.le
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hF'_int hlim_top
  simp only [F, lt_irrefl, ↓reduceIte, sub_neg_eq_add, zero_add] at hibp
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t =
      x * Real.polygamma 1 x - 1 / x -
        ∫ t in Set.Ioi (0 : ℝ), trigammaGapKernel t * Real.exp (-x * t) := by
    dsimp only [F']
    have h12_int : IntegrableOn (fun t : ℝ ↦
        x * (t * Real.exp (-x * t) / (1 - Real.exp (-t))) - Real.exp (-x * t))
        (Set.Ioi (0 : ℝ)) :=
      (h1_int.sub h2_int).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply])
    rw [integral_sub h12_int h3_int, integral_sub h1_int h2_int, integral_const_mul]
    have hp1 : (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-x * t) / (1 - Real.exp (-t))) =
        Real.polygamma 1 x := by
      simpa using (Real.neg_one_pow_mul_polygamma_eq_integral (le_refl 1) hx).symm
    have he1 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t)) = 1 / x := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hx
      simpa [Real.Gamma_one, neg_mul] using h
    rw [hp1, he1]
  linarith

private lemma strictMonoOn_mul_polygamma_one_sub_inv :
    StrictMonoOn (fun x : ℝ ↦ x * Real.polygamma 1 x - 1 / x) (Set.Ioi (0 : ℝ)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have h1 := mul_polygamma_one_sub_one_sub_inv hx₁
  have h2 := mul_polygamma_one_sub_one_sub_inv hx₂
  let diff : ℝ → ℝ := fun t ↦ (-trigammaGapKernel t) * (Real.exp (-x₁ * t) - Real.exp (-x₂ * t))
  have hdiff_int : IntegrableOn diff (Set.Ioi (0 : ℝ)) := by
    have hint1 := integrableOn_trigammaGapKernel_mul_exp hx₁
    have hint2 := integrableOn_trigammaGapKernel_mul_exp hx₂
    exact (hint2.sub hint1).congr_fun (fun t _ ↦ by dsimp [diff]; ring) measurableSet_Ioi
  have hval : (x₂ * Real.polygamma 1 x₂ - 1 / x₂) - (x₁ * Real.polygamma 1 x₁ - 1 / x₁) =
      ∫ t in Set.Ioi (0 : ℝ), diff t := by
    have hsub_int : ∫ t in Set.Ioi (0 : ℝ), diff t =
        (∫ t in Set.Ioi (0 : ℝ), trigammaGapKernel t * Real.exp (-x₂ * t)) -
          ∫ t in Set.Ioi (0 : ℝ), trigammaGapKernel t * Real.exp (-x₁ * t) := by
      rw [← integral_sub (integrableOn_trigammaGapKernel_mul_exp hx₂)
        (integrableOn_trigammaGapKernel_mul_exp hx₁)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [diff]; ring
    linarith
  have hpos_pt : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < diff t := by
    intro t (ht : 0 < t)
    have hw : 0 < -trigammaGapKernel t := neg_pos.mpr (trigammaGapKernel_neg ht)
    have hexp : Real.exp (-x₂ * t) < Real.exp (-x₁ * t) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact mul_pos hw (sub_pos.mpr hexp)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] diff :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hpos_pt t ht).le
  have hsup : Set.Ioi (0 : ℝ) ⊆ Function.support diff ∩ Set.Ioi (0 : ℝ) :=
    fun t ht ↦ ⟨(hpos_pt t ht).ne', ht⟩
  have hpos_int : 0 < ∫ t in Set.Ioi (0 : ℝ), diff t := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hdiff_int]
    exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume ⟨1, one_pos⟩) (measure_mono hsup)
  linarith

private lemma hasDerivAt_digamma_of_pos {k : ℝ} (hk : 0 < k) :
    HasDerivAt Real.digamma (Real.polygamma 1 k) k := by
  have hdiff : DifferentiableAt ℝ (Real.polygamma 0) k :=
    Real.differentiableAt_polygamma 0 fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa [funext Real.polygamma_zero, Real.polygamma_succ] using hdiff.hasDerivAt

private lemma hasDerivAt_crossWNumerator {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    let f : ℝ → ℝ := fun u ↦
      (n : ℝ) * ((n : ℝ) + 2) *
        (Real.digamma ((n : ℝ) / (2 * u)) - Real.digamma (((n : ℝ) + 2) / (2 * u))) +
        2 * (n : ℝ) + 4 * u
    let x := (n : ℝ) / (2 * s)
    let y := ((n : ℝ) + 2) / (2 * s)
    HasDerivAt f
      (((n : ℝ) * ((n : ℝ) + 2) / s) *
        ((y * Real.polygamma 1 y - 1 / y) - (x * Real.polygamma 1 x - 1 / x))) s := by
  intro f x y
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hda : HasDerivAt (fun u : ℝ ↦ Real.digamma ((n : ℝ) / (2 * u)))
      (Real.polygamma 1 x * (-(n : ℝ) / (2 * s ^ 2))) s := by
    have hinv : HasDerivAt (fun u : ℝ ↦ (n : ℝ) / (2 * u)) (-(n : ℝ) / (2 * s ^ 2)) s := by
      have h1 := (hasDerivAt_inv hs.ne').const_mul ((n : ℝ) / 2)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
      · dsimp; ring
      · field_simp [hs.ne']
    exact (hasDerivAt_digamma_of_pos hx).comp s hinv
  have hdb : HasDerivAt (fun u : ℝ ↦ Real.digamma (((n : ℝ) + 2) / (2 * u)))
      (Real.polygamma 1 y * (-((n : ℝ) + 2) / (2 * s ^ 2))) s := by
    have hinv : HasDerivAt (fun u : ℝ ↦ ((n : ℝ) + 2) / (2 * u))
        (-((n : ℝ) + 2) / (2 * s ^ 2)) s := by
      have h1 := (hasDerivAt_inv hs.ne').const_mul (((n : ℝ) + 2) / 2)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
      · dsimp; ring
      · field_simp [hs.ne']
    exact (hasDerivAt_digamma_of_pos hy).comp s hinv
  have hd_all := ((((hda.sub hdb).const_mul ((n : ℝ) * ((n : ℝ) + 2))).add_const
    (2 * (n : ℝ))).add ((hasDerivAt_id' s).const_mul 4))
  refine hd_all.congr_deriv ?_
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp only [x, y]
  field_simp [hs.ne', hnR, show (n : ℝ) + 2 ≠ 0 by positivity]
  ring

/-- **Zero characterization of `genGaussianCrossW`**: for $n > 0$ and $s > 0$,
$w_n(s) = 0 \iff s = 1$. -/
theorem genGaussianCrossW_eq_zero_iff {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    genGaussianCrossW n s = 0 ↔ s = 1 := by
  constructor
  · intro hw
    let f : ℝ → ℝ := fun u ↦
      (n : ℝ) * ((n : ℝ) + 2) *
        (Real.digamma ((n : ℝ) / (2 * u)) - Real.digamma (((n : ℝ) + 2) / (2 * u))) +
        2 * (n : ℝ) + 4 * u
    have hf1 : f 1 = 0 := by
      have h1 := genGaussianCrossW_one hn
      rw [genGaussianCrossW_eq_digamma hn one_pos] at h1
      have hden : 4 * (n : ℝ) * 1 ≠ 0 := by positivity
      have hneg := (div_eq_zero_iff.mp h1).resolve_right hden
      dsimp only [f]
      linarith
    have hcont : ContinuousOn f (Set.Ioi (0 : ℝ)) := fun u (hu : 0 < u) ↦
      (hasDerivAt_crossWNumerator hn hu).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn f (Set.Ioi (0 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun u hu ↦ ?_
      rw [interior_Ioi] at hu
      have hu' : 0 < u := hu
      rw [(hasDerivAt_crossWNumerator hn hu').deriv]
      have hx : 0 < (n : ℝ) / (2 * u) := by positivity
      have hy : 0 < ((n : ℝ) + 2) / (2 * u) := by positivity
      have hxy : (n : ℝ) / (2 * u) < ((n : ℝ) + 2) / (2 * u) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      have hdiff := sub_pos.mpr (strictMonoOn_mul_polygamma_one_sub_inv hx hy hxy)
      exact mul_pos (by positivity) hdiff
    have hfs : f s = 0 := by
      rw [genGaussianCrossW_eq_digamma hn hs] at hw
      have hden : 4 * (n : ℝ) * s ≠ 0 := by positivity
      have hneg := (div_eq_zero_iff.mp hw).resolve_right hden
      dsimp only [f]
      linarith
    exact hmono.injOn hs one_pos (hfs.trans hf1.symm)
  · rintro rfl
    exact genGaussianCrossW_one hn

/-- **Strict negativity characterization of $a_{3,n}(s)$ (`paper4.tex:556`)**:
for all $n > 0$ and $s > 0$, $a_{3,n}(s) < 0 \iff s \ne 1$. -/
theorem genGaussianShapeA3_lt_zero_iff {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    genGaussianShapeA3 n s < 0 ↔ s ≠ 1 := by
  have hI33 := genGaussianShapeFIM_pos hn hs
  rw [genGaussianShapeA3_def, neg_div, neg_lt_zero, div_pos_iff_of_pos_right hI33, sq_pos_iff,
    ne_eq, genGaussianCrossW_eq_zero_iff hn hs]

/-- **Case-1 refutation of strict $a_{3,n}(s) < 0$ for all $s > 0$**:
at the Gaussian point $s = 1$, $a_{3,n}(1) = 0$, refuting strict negativity across all $s > 0$. -/
theorem not_forall_genGaussianShapeA3_lt_zero {n : ℕ} (hn : 0 < n) :
    ¬ ∀ s > 0, genGaussianShapeA3 n s < 0 := by
  intro h
  have h1 := h 1 one_pos
  rw [genGaussianShapeA3_one hn] at h1
  exact lt_irrefl 0 h1

end GenGaussianCrossAndShapeFIM

/-! ### 5. Unknown-`s` Univariate i.i.d. CRB, Joint `2 × 2` FIM, and Fig. 1 Dashed Curve -/

section Fig1DashedCurve

/-- **Strict positivity of the unknown-`s` effective Fisher information** (`n = 1`):
for all $s > 0$, $0 < s / 2 + a_{3,1}(s)$. -/
theorem genGaussianIIDFIUnknownS_pos {s : ℝ} (hs : 0 < s) :
    0 < s / 2 + genGaussianShapeA3 1 s := by
  let p := radialPDF 1 (genGaussianGenerator 1 s)
  let f2 : ℝ → ℝ := fun q ↦ (2 : ℝ)⁻¹ * (q * ellipticalPhi (genGaussianGenerator 1 s) q - 1)
  let f3 : ℝ → ℝ := genGaussianShapeScore 1 s
  have hI33 : 0 < genGaussianShapeFIM 1 s := genGaussianShapeFIM_pos one_pos hs
  let t : ℝ := genGaussianCrossW 1 s / genGaussianShapeFIM 1 s
  have hint_sq :
      IntegrableOn (fun q ↦ q ^ 2 * (ellipticalPhi (genGaussianGenerator 1 s) q) ^ 2 * p q)
        (Set.Ioi (0 : ℝ)) := by
    simpa only [genGaussianRegularGenerator_g, p] using
      (genGaussianRegularGenerator one_pos hs).integrable_sq_score
  have hint_sc : IntegrableOn (fun q ↦ q * ellipticalPhi (genGaussianGenerator 1 s) q * p q)
      (Set.Ioi (0 : ℝ)) := by
    simpa only [genGaussianRegularGenerator_g, p] using
      (genGaussianRegularGenerator one_pos hs).integrable_score
  have hint_p : IntegrableOn p (Set.Ioi (0 : ℝ)) := by
    simpa only [genGaussianRegularGenerator_g, p] using
      (genGaussianRegularGenerator one_pos hs).integrable_radialPDF
  have hint_f2_sq : IntegrableOn (fun q ↦ (f2 q) ^ 2 * p q) (Set.Ioi (0 : ℝ)) := by
    have hcomb : IntegrableOn _ (Set.Ioi (0 : ℝ)) :=
      ((hint_sq.sub' (hint_sc.const_mul 2)).add hint_p).const_mul (4⁻¹ : ℝ)
    refine hcomb.congr_fun (fun q _ ↦ ?_) measurableSet_Ioi
    dsimp [f2, p]
    ring
  have hint_f2f3 : IntegrableOn (fun q ↦ f2 q * f3 q * p q) (Set.Ioi (0 : ℝ)) := by
    have h1 := integrableOn_mul_phi_genGaussianShapeScore one_pos hs
    have h2 := integrableOn_genGaussianShapeScore one_pos hs
    have h12 : IntegrableOn _ (Set.Ioi (0 : ℝ)) := (h1.sub h2).const_mul (2⁻¹ : ℝ)
    refine h12.congr_fun (fun q _ ↦ ?_) measurableSet_Ioi
    dsimp [f2, f3, p]
    ring
  have hint_f3_sq : IntegrableOn (fun q ↦ (f3 q) ^ 2 * p q) (Set.Ioi (0 : ℝ)) :=
    integrableOn_genGaussianShapeScore_sq one_pos hs
  have hint_comb : IntegrableOn (fun q ↦ (f2 q - t * f3 q) ^ 2 * p q) (Set.Ioi (0 : ℝ)) := by
    have h : IntegrableOn _ (Set.Ioi (0 : ℝ)) :=
      (hint_f2_sq.sub (hint_f2f3.const_mul (2 * t))).add (hint_f3_sq.const_mul (t ^ 2))
    refine h.congr_fun (fun q _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hval_f2_sq : ∫ q in Set.Ioi (0 : ℝ), (f2 q) ^ 2 * p q = s / 2 := by
    have hcongr : ∫ q in Set.Ioi (0 : ℝ), (f2 q) ^ 2 * p q =
        (4⁻¹ : ℝ) * ∫ q in Set.Ioi (0 : ℝ),
          (q ^ 2 * (ellipticalPhi (genGaussianGenerator 1 s) q) ^ 2 * p q -
            2 * (q * ellipticalPhi (genGaussianGenerator 1 s) q * p q)) + p q := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
      dsimp [f2, p]
      ring
    rw [hcongr, integral_add (hint_sq.sub' (hint_sc.const_mul 2)) hint_p,
      integral_sub hint_sq (hint_sc.const_mul 2), integral_const_mul]
    dsimp only [p]
    rw [integral_sq_score_genGaussianGenerator one_pos hs,
      integral_score_genGaussianGenerator one_pos hs,
      integral_radialPDF_genGaussianGenerator one_pos hs]
    norm_num
    ring
  have hval_f2f3 : ∫ q in Set.Ioi (0 : ℝ), f2 q * f3 q * p q = genGaussianCrossW 1 s := by
    rw [genGaussianCrossW_def]
    simp only [Nat.cast_one, mul_one]
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by dsimp [f2, f3, p]; ring
  have hval_comb : ∫ q in Set.Ioi (0 : ℝ), (f2 q - t * f3 q) ^ 2 * p q =
      s / 2 + genGaussianShapeA3 1 s := by
    have hsplit : ∫ q in Set.Ioi (0 : ℝ), (f2 q - t * f3 q) ^ 2 * p q =
        (∫ q in Set.Ioi (0 : ℝ), (f2 q) ^ 2 * p q) -
          (2 * t) * (∫ q in Set.Ioi (0 : ℝ), f2 q * f3 q * p q) +
          t ^ 2 * (∫ q in Set.Ioi (0 : ℝ), (f3 q) ^ 2 * p q) := by
      have hint_sub : IntegrableOn (fun q ↦ (f2 q) ^ 2 * p q - 2 * t * (f2 q * f3 q * p q))
          (Set.Ioi (0 : ℝ)) :=
        (hint_f2_sq.sub (hint_f2f3.const_mul (2 * t))).congr
          (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply])
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub hint_f2_sq (hint_f2f3.const_mul (2 * t)),
        ← integral_add hint_sub (hint_f3_sq.const_mul (t ^ 2))]
      exact setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by ring
    rw [hsplit, hval_f2_sq, hval_f2f3, (genGaussianShapeFIM_def 1 s).symm, genGaussianShapeA3_def]
    dsimp only [t]
    field_simp [hI33.ne']
    ring
  have hnn : 0 ≤ ∫ q in Set.Ioi (0 : ℝ), (f2 q - t * f3 q) ^ 2 * p q :=
    setIntegral_nonneg measurableSet_Ioi fun q (hq : 0 < q) ↦
      mul_nonneg (sq_nonneg _) (radialPDF_pos one_pos hq (genGaussianGenerator_pos one_pos hs q)).le
  rcases eq_or_lt_of_le hnn with heq | hlt
  · exfalso
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (fun q ↦ (f2 q - t * f3 q) ^ 2 * p q) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : 0 < q)
      exact mul_nonneg (sq_nonneg _)
        (radialPDF_pos one_pos hq (genGaussianGenerator_pos one_pos hs q)).le
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hnn_ae hint_comb).mp heq.symm
    have hdiff_ae : (fun q ↦ f2 q - t * f3 q) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with q hq hq0
      have hrad := radialPDF_pos one_pos hq (genGaussianGenerator_pos one_pos hs q)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hq0).resolve_right hrad.ne')
    have hcont_f2 : ContinuousOn f2 (Set.Ioi (0 : ℝ)) := by
      have heq_f2 : Set.EqOn f2 (fun q ↦ s * genGaussianC 1 s * q ^ s - 2⁻¹) (Set.Ioi (0 : ℝ)) := by
        intro q hq
        dsimp [f2]
        rw [mul_ellipticalPhi_genGaussianGenerator one_pos hs hq]
        ring
      refine ContinuousOn.congr ?_ heq_f2
      exact (continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ (hq : 0 < _) ↦ Or.inl (ne_of_gt hq))).sub
        continuousOn_const
    have hcont_f3 : ContinuousOn f3 (Set.Ioi (0 : ℝ)) := by
      have heq_f3 : Set.EqOn f3
          (fun q ↦ genGaussianDLogB 1 s -
            genGaussianC 1 s * q ^ s * (genGaussianDLogC 1 s + Real.log q))
          (Set.Ioi (0 : ℝ)) := fun q _ ↦ genGaussianShapeScore_def 1 s q
      refine ContinuousOn.congr ?_ heq_f3
      exact continuousOn_const.sub ((continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ (hq : 0 < _) ↦ Or.inl (ne_of_gt hq))).mul
          (continuousOn_const.add (continuousOn_log.mono fun _ (hq : 0 < _) ↦ ne_of_gt hq)))
    have hall : ∀ q > 0, f2 q - t * f3 q = 0 :=
      fun q hq ↦ eq_zero_of_continuousOn_Ioi_of_ae_zero
        (hcont_f2.sub (continuousOn_const.mul hcont_f3)) hdiff_ae hq
    let a : ℝ := (1 : ℝ) / (2 * s)
    let M : ℝ := ((1 : ℝ) + 2) / 2 *
      (Real.digamma ((1 : ℝ) / (2 * s)) - Real.digamma (((1 : ℝ) + 2) / (2 * s)))
    have hu_eq : ∀ u > 0,
        (-(1 / 2 : ℝ) - t * s⁻¹ * (1 + a * M)) +
          (s - t * s⁻¹ * (Real.digamma a - M)) * u +
          (t * s⁻¹) * (u * Real.log u) = 0 := by
      intro u hu
      have hc := genGaussianC_pos one_pos hs
      have hq_pos : 0 < (u / genGaussianC 1 s) ^ s⁻¹ := Real.rpow_pos_of_pos (div_pos hu hc) _
      have h0 := hall _ hq_pos
      have hf2u : f2 ((u / genGaussianC 1 s) ^ s⁻¹) = s * u - 1 / 2 := by
        have h1 := mul_ellipticalPhi_sub_in_u one_pos hs hu
        dsimp only [f2]
        rw [show ((u / genGaussianC 1 s) ^ s⁻¹ *
            ellipticalPhi (genGaussianGenerator 1 s) ((u / genGaussianC 1 s) ^ s⁻¹) - 1) =
          2 * s * (u - a) by simpa [a] using h1]
        dsimp only [a]
        field_simp [hs.ne']
      have hf3u := genGaussianShapeScore_in_u 1 hs hu one_pos
      dsimp only [f3] at h0
      rw [hf2u, hf3u] at h0
      dsimp only [a, M] at h0 ⊢
      simp only [Nat.cast_one] at h0 ⊢
      linear_combination h0
    by_cases ht : t = 0
    · have h1 := hu_eq 1 zero_lt_one
      have h2 := hu_eq 2 zero_lt_two
      rw [ht] at h1 h2
      linarith
    · exact linear_indep_one_u_u_log_u (mul_ne_zero ht (inv_ne_zero hs.ne')) hu_eq
  · rwa [hval_comb] at hlt

/-- Cramér–Rao bound $\mathrm{CRB}_{\text{unknown } s}(\sigma^2) =
\frac{1}{n}\frac{\sigma^4}{s/2 + a_{3,1}(s)}$ for $n$ i.i.d. univariate generalized Gaussian
observations with unknown shape parameter $s$ (`paper4.tex:555–566`, Fig. 1 dashed curve). -/
def genGaussianIIDCRBUnknownS (n : ℕ) (σSq s : ℝ) : ℝ :=
  (1 / (n : ℝ)) * (σSq ^ 2 / (s / 2 + genGaussianShapeA3 1 s))

/-- Definitional expansion of `genGaussianIIDCRBUnknownS`. -/
theorem genGaussianIIDCRBUnknownS_def (n : ℕ) (σSq s : ℝ) :
    genGaussianIIDCRBUnknownS n σSq s =
      (1 / (n : ℝ)) * (σSq ^ 2 / (s / 2 + genGaussianShapeA3 1 s)) := by
  rfl

/-- Joint score vector $(s_x(\sigma^2), s_x(s))$ on `EuclideanSpace ℝ (Fin 1)` for a univariate
generalized Gaussian observation with parameters $(\sigma^2, s)$. -/
def genGaussianUnivJointScore (σSq s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![ellipticalCovScore (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.of fun _ _ ↦ σSq) (genGaussianGenerator 1 s) y 0,
    genGaussianShapeScore 1 s (‖y‖ ^ 2)]

/-- Genuine $2 \times 2$ joint Fisher information matrix $\mathbf{I}(\sigma^2, s)$ of a single
univariate generalized Gaussian observation under `stdRadialMeasure (Fin 1)
  (genGaussianGenerator 1 s)`. -/
def genGaussianUnivJointFIM (σSq s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    ∫ y : EuclideanSpace ℝ (Fin 1),
      genGaussianUnivJointScore σSq s y i * genGaussianUnivJointScore σSq s y j
        ∂(stdRadialMeasure (Fin 1) (genGaussianGenerator 1 s))

private lemma measurable_genGaussianGenerator (n : ℕ) (s : ℝ) :
    Measurable (genGaussianGenerator n s) := by
  have heq : genGaussianGenerator n s =
      fun t ↦ genGaussianB n s * Real.exp (-genGaussianC n s * t ^ s) :=
    funext (genGaussianGenerator_def n s)
  rw [heq]
  fun_prop

private lemma isProbabilityMeasure_stdRadialMeasure_genGaussian {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hs : 0 < s) (ι : Type*) [Fintype ι] [Nonempty ι] (hcard : Fintype.card ι = n) :
    IsProbabilityMeasure (stdRadialMeasure ι (genGaussianGenerator n s)) := by
  let g := genGaussianGenerator n s
  have hint : IntegrableOn (radialPDF n g) (Set.Ioi (0 : ℝ)) := by
    simpa only [genGaussianRegularGenerator_g] using
      (genGaussianRegularGenerator hn hs).integrable_radialPDF
  have hnorm : ∫ q in Set.Ioi (0 : ℝ), radialPDF n g q = 1 := by
    simpa only [genGaussianRegularGenerator_g] using
      (genGaussianRegularGenerator hn hs).integral_radialPDF
  rw [← hcard] at hint hnorm
  exact isProbabilityMeasure_stdRadialMeasure (measurable_genGaussianGenerator n s)
    (fun q _ ↦ (genGaussianGenerator_pos hn hs q).le) hint hnorm

/-- Entrywise evaluation of the genuine $2 \times 2$ joint FIM `genGaussianUnivJointFIM σSq s`. -/
theorem genGaussianUnivJointFIM_eq {σSq s : ℝ} (hσ : 0 < σSq) (hs : 0 < s) :
    genGaussianUnivJointFIM σSq s =
      ![![s / (2 * σSq ^ 2), σSq⁻¹ * genGaussianCrossW 1 s],
        ![σSq⁻¹ * genGaussianCrossW 1 s, genGaussianShapeFIM 1 s]] := by
  have _ : IsProbabilityMeasure (stdRadialMeasure (Fin 1) (genGaussianGenerator 1 s)) :=
    isProbabilityMeasure_stdRadialMeasure_genGaussian one_pos hs (Fin 1) (Fintype.card_fin 1)
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σSq
  let dS : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let dvecS : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let s3 : ℝ → Fin 1 → ℝ := fun q _ ↦ genGaussianShapeScore 1 s q
  have hS : S.PosDef := by
    have hdiag : S = Matrix.diagonal (fun _ : Fin 1 ↦ σSq) := by
      ext i j; fin_cases i; fin_cases j; simp [S]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ ↦ hσ
  have hdvec : ∀ ij k, dvecS ij k = (dS k).vec ij := fun ij k ↦ by
    rcases ij with ⟨i, j⟩
    fin_cases i; fin_cases j; fin_cases k
    simp [dvecS, dS, Matrix.vec]
  have hSinv : S⁻¹ = Matrix.of fun _ _ ↦ σSq⁻¹ := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i; fin_cases j; simp [S, Matrix.mul_apply, mul_inv_cancel₀ hσ.ne'])
  have h00 : genGaussianUnivJointFIM σSq s 0 0 = s / (2 * σSq ^ 2) := by
    have hfim := ellipticalFIM22_eq_integral_score dS dvecS hdvec hS
      (fun _ ↦ Matrix.isSymm_one) (measurable_genGaussianGenerator 1 s)
      (fun q _ ↦ (genGaussianGenerator_pos one_pos hs q).le)
      (by simpa only [Fintype.card_fin, genGaussianRegularGenerator_g] using
        (genGaussianRegularGenerator one_pos hs).integrable_radialPDF)
      (by simpa only [Fintype.card_fin, genGaussianRegularGenerator_g] using
        (genGaussianRegularGenerator one_pos hs).integral_radialPDF)
      (by simpa only [Fintype.card_fin, genGaussianRegularGenerator_g] using
        (genGaussianRegularGenerator one_pos hs).integrable_score)
      (by simpa only [Fintype.card_fin, genGaussianRegularGenerator_g] using
        (genGaussianRegularGenerator one_pos hs).integral_score)
      (by simpa only [Fintype.card_fin, genGaussianRegularGenerator_g] using
        (genGaussianRegularGenerator one_pos hs).integrable_sq_score)
    have h00' := congrFun (congrFun hfim 0) 0
    have hval := ellipticalFIM22_iid_univariate_genGaussian 1 hσ.ne' hs
    simp only [one_smul, genGaussianIIDFI_def, Nat.cast_one, one_mul] at hval
    change genGaussianUnivJointFIM σSq s 0 0 = s / (2 * σSq ^ 2)
    simpa [genGaussianUnivJointFIM, genGaussianUnivJointScore, S, dS, Fintype.card_fin] using
      h00'.trans hval
  have hs3_meas : ∀ r : Fin 1, Measurable (fun q ↦ s3 q r) := fun _ ↦ by
    dsimp only [s3]
    simp_rw [genGaussianShapeScore_def]
    fun_prop
  have h01 : genGaussianUnivJointFIM σSq s 0 1 = σSq⁻¹ * genGaussianCrossW 1 s := by
    have hcross := ellipticalCrossFIM23_eq_vecMulVec dS dvecS hS hdvec
      (measurable_genGaussianGenerator 1 s) (fun q _ ↦ (genGaussianGenerator_pos one_pos hs q).le)
      hs3_meas (fun _ ↦ by simpa [Fintype.card_fin] using
        integrableOn_mul_phi_genGaussianShapeScore one_pos hs)
      (fun _ ↦ by simpa [Fintype.card_fin] using integrableOn_genGaussianShapeScore one_pos hs)
    have h01' := congrFun (congrFun hcross 0) 0
    have hv : (dvecSᵀ *ᵥ S⁻¹.vec) 0 = σSq⁻¹ := by
      simp [Matrix.mulVec, dotProduct, dvecS, hSinv, Matrix.vec]
    rw [ellipticalCrossFIM23_def, Matrix.of_apply, Matrix.vecMulVec_apply, hv, Fintype.card_fin,
      ← genGaussianCrossW_eq_ellipticalCrossW] at h01'
    simpa [genGaussianUnivJointFIM, genGaussianUnivJointScore, S, dS, s3] using h01'
  have h10 : genGaussianUnivJointFIM σSq s 1 0 = σSq⁻¹ * genGaussianCrossW 1 s := by
    have hcomm : genGaussianUnivJointFIM σSq s 1 0 = genGaussianUnivJointFIM σSq s 0 1 := by
      simp only [genGaussianUnivJointFIM, Matrix.of_apply, mul_comm]
    exact hcomm.trans h01
  have h11 : genGaussianUnivJointFIM σSq s 1 1 = genGaussianShapeFIM 1 s := by
    obtain ⟨e⟩ := nonempty_unitSphere' (ι := Fin 1)
    have hfac := integral_mul_sphereDirection_norm_sq e (measurable_genGaussianGenerator 1 s)
      (fun q _ ↦ (genGaussianGenerator_pos one_pos hs q).le)
      (f := fun q ↦ (genGaussianShapeScore 1 s q) ^ 2) ((hs3_meas 0).pow_const 2)
      (h := fun _ ↦ (1 : ℝ)) continuous_const
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul, Fintype.card_fin] at hfac
    change genGaussianUnivJointFIM σSq s 1 1 = genGaussianShapeFIM 1 s
    simpa [genGaussianUnivJointFIM, genGaussianUnivJointScore, sq, genGaussianShapeFIM_def] using
      hfac
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- **Exact Schur-complement CRB on the genuine $2 \times 2$ FIM of $(\sigma^2, s)$**:
$[(n\,\mathbf{I}(\sigma^2, s))^{-1}]_{0,0} = \mathrm{CRB}_{\text{unknown } s}(\sigma^2)$. -/
theorem genGaussianIIDCRBUnknownS_eq_schur {n : ℕ} (hn : 0 < n) {σSq s : ℝ} (hσ : 0 < σSq)
    (hs : 0 < s) :
    ((n • genGaussianUnivJointFIM σSq s)⁻¹ 0 0) = genGaussianIIDCRBUnknownS n σSq s := by
  let I₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ s / (2 * σSq ^ 2)
  let I₂₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σSq⁻¹ * genGaussianCrossW 1 s
  let I₃₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ genGaussianShapeFIM 1 s
  have hI33_pos : 0 < genGaussianShapeFIM 1 s := genGaussianShapeFIM_pos one_pos hs
  have hI33 : ((n : ℝ) • I₃₃).PosDef := by
    have hdiag : (n : ℝ) • I₃₃ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (n : ℝ) * genGaussianShapeFIM 1 s) := by
      ext i j; fin_cases i; fin_cases j; simp [I₃₃]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ ↦ mul_pos (Nat.cast_pos.mpr hn) hI33_pos
  have hI33_inv : ((n : ℝ) • I₃₃)⁻¹ = Matrix.of fun _ _ ↦ ((n : ℝ) * genGaussianShapeFIM 1 s)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i; fin_cases j
      simp only [I₃₃, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq,
        mul_inv_cancel₀ (mul_pos (Nat.cast_pos.mpr hn) hI33_pos).ne'])
  have hschur_eq : (n : ℝ) • I₂₂ - ((n : ℝ) • I₂₃) * ((n : ℝ) • I₃₃)⁻¹ * ((n : ℝ) • I₂₃)ᵀ =
      Matrix.of fun _ _ ↦ (n : ℝ) * ((s / 2 + genGaussianShapeA3 1 s) / σSq ^ 2) := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, I₂₂, I₂₃, hI33_inv, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
      genGaussianShapeA3_def]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hnR, hσ.ne', hI33_pos.ne']
    ring
  have hpos_schur : 0 < (n : ℝ) * ((s / 2 + genGaussianShapeA3 1 s) / σSq ^ 2) := by
    have h1 := genGaussianIIDFIUnknownS_pos hs
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hschur : ((n : ℝ) • I₂₂ -
    ((n : ℝ) • I₂₃) * ((n : ℝ) • I₃₃)⁻¹ * ((n : ℝ) • I₂₃)ᵀ).PosDef := by
    rw [hschur_eq]
    have hdiag : (Matrix.of fun (_ _ : Fin 1) ↦
        (n : ℝ) * ((s / 2 + genGaussianShapeA3 1 s) / σSq ^ 2)) =
        Matrix.diagonal (fun _ : Fin 1 ↦
          (n : ℝ) * ((s / 2 + genGaussianShapeA3 1 s) / σSq ^ 2)) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ ↦ hpos_schur
  have hblock := toBlocks₁₁_inv_fromBlocks_schur hI33 hschur
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
    { toFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
      invFun := fun s ↦ match s with | Sum.inl _ => 0 | Sum.inr _ => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl }
  have hsubmat : n • genGaussianUnivJointFIM σSq s =
      (Matrix.fromBlocks ((n : ℝ) • I₂₂) ((n : ℝ) • I₂₃) ((n : ℝ) • I₂₃)ᵀ
        ((n : ℝ) • I₃₃)).submatrix e e := by
    ext i j
    rw [Matrix.smul_apply, nsmul_eq_mul, genGaussianUnivJointFIM_eq hσ hs,
      Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j
    · simp [e, I₂₂, Matrix.fromBlocks]
    · simp [e, I₂₃, Matrix.fromBlocks]
    · simp [e, I₂₃, Matrix.fromBlocks]; dsimp only [Function.swap]; simp
    · simp [e, I₃₃, Matrix.fromBlocks]
  have hinv_submat : (n • genGaussianUnivJointFIM σSq s)⁻¹ 0 0 =
      ((Matrix.fromBlocks ((n : ℝ) • I₂₂) ((n : ℝ) • I₂₃) ((n : ℝ) • I₂₃)ᵀ
        ((n : ℝ) • I₃₃))⁻¹).toBlocks₁₁ 0 0 := by
    rw [hsubmat, Matrix.inv_submatrix_equiv]
    rfl
  rw [hinv_submat, hblock, hschur_eq]
  have hschur_inv :
      (Matrix.of fun (_ _ : Fin 1) ↦
        (n : ℝ) * ((s / 2 + genGaussianShapeA3 1 s) / σSq ^ 2))⁻¹ =
      Matrix.of fun _ _ ↦ ((n : ℝ) * ((s / 2 + genGaussianShapeA3 1 s) / σSq ^ 2))⁻¹ :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
        Matrix.one_apply_eq, mul_inv_cancel₀ hpos_schur.ne'])
  rw [hschur_inv, Matrix.of_apply, genGaussianIIDCRBUnknownS_def]
  field_simp [Nat.cast_ne_zero.mpr hn.ne', hσ.ne', (genGaussianIIDFIUnknownS_pos hs).ne']

end Fig1DashedCurve

end Papers.arxiv_2604_06974
