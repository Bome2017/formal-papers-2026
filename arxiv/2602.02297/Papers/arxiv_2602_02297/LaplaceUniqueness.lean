module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicos Makris, "Spectral Analysis of
   Brownian Motion with its Rheological Analogues", arXiv:2602.02297 (v1),
   https://arxiv.org/abs/2602.02297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Lerch Uniqueness for the One-Sided Real Laplace Transform

Self-contained proof of Lerch's uniqueness theorem for `LaplaceTransform.realLaplaceTransform` on
`[0, ∞)`, supporting the time-domain inversion step from Eq. (9) to Eq. (10) in
`Papers.arxiv_2602_02297.SpectralKinematics`.

## Main declarations

* `Papers.arxiv_2602_02297.integrableOn_exp_neg_mul_of_le`: exponential-tail monotonicity on
  `(0, ∞)`.
* `Papers.arxiv_2602_02297.realLaplaceTransform_injective_of_continuousOn`: Lerch uniqueness for
  continuous functions on `[0, ∞)` with exponentially integrable tails.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace Papers.arxiv_2602_02297

/-- Monotonicity of exponential-tail integrability on `(0, ∞)`: if `exp(-w₀ t) f(t)` is integrable
on `(0, ∞)` and `w₀ ≤ w`, then `exp(-w t) f(t)` is also integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_of_le {f : ℝ → ℝ} {w₀ w : ℝ} (hw : w₀ ≤ w)
    (hf : IntegrableOn (fun x ↦ Real.exp (-w₀ * x) * f x) (Ioi 0)) :
    IntegrableOn (fun x ↦ Real.exp (-w * x) * f x) (Ioi 0) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp ((w₀ - w) * x)) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-w * x) * f x)
      (volume.restrict (Ioi 0)) := by
    have hpt : (fun x : ℝ ↦ Real.exp (-w * x) * f x) =
        fun x ↦ Real.exp ((w₀ - w) * x) * (Real.exp (-w₀ * x) * f x) := by
      ext x; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hpt]
    exact (hcont.aestronglyMeasurable).mul hf.aestronglyMeasurable
  refine hf.norm.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hx])) (abs_nonneg _)

private lemma eq_zero_of_continuousOn_Ioo_forall_integral_mul_eq_zero {H : ℝ → ℝ}
    (hH_int : IntegrableOn H (Icc 0 1)) (hcont_H : ContinuousOn H (Ioo 0 1))
    (horth : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) → ∫ u in Icc (0 : ℝ) 1, φ u * H u = 0) :
    ∀ u ∈ Ioo (0 : ℝ) 1, H u = 0 := by
  have hpos_lemma : ∀ {G : ℝ → ℝ}, IntegrableOn G (Icc 0 1) → ContinuousOn G (Ioo 0 1) →
      (∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) → ∫ u in Icc (0 : ℝ) 1, φ u * G u = 0) →
      ∀ u₀ ∈ Ioo (0 : ℝ) 1, ¬ (0 < G u₀) := by
    intro G hG_int hcont_G horth_G u₀ hu₀ hpos
    have hcont_at : ContinuousAt G u₀ := hcont_G.continuousAt (isOpen_Ioo.mem_nhds hu₀)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_at (G u₀ / 2) (half_pos hpos)
    set r := min (δ / 2) (min (u₀ / 2) ((1 - u₀) / 2))
    have hr_pos : 0 < r :=
      lt_min (half_pos hδ_pos) (lt_min (half_pos hu₀.1) (half_pos (sub_pos.mpr hu₀.2)))
    have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hsub_Icc : Icc (u₀ - r) (u₀ + r) ⊆ Icc 0 1 := fun u hu ↦ by
      have hr1 : r ≤ u₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hr2 : r ≤ (1 - u₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    let φ : ℝ → ℝ := fun u ↦ max 0 (r - |u - u₀|)
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_nonneg : ∀ u, 0 ≤ φ u := fun u ↦ le_max_left _ _
    have hφ_supp : ∀ u, u ∉ Icc (u₀ - r) (u₀ + r) → φ u = 0 := fun u hu ↦ by
      have hge : r ≤ |u - u₀| := by
        by_contra hlt
        push Not at hlt
        exact hu ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      exact max_eq_left (sub_nonpos.mpr hge)
    have hG_lower : ∀ u ∈ Icc (u₀ - r) (u₀ + r), G u₀ / 2 ≤ G u := fun u hu ↦ by
      have hle : |u - u₀| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hb := hδ_ball (show dist u u₀ < δ by rw [Real.dist_eq]; exact lt_of_le_of_lt hle hr_lt_δ)
      rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
    have hφG_nonneg : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ φ u * G u := fun u _ ↦ by
      by_cases hmem : u ∈ Icc (u₀ - r) (u₀ + r)
      · exact mul_nonneg (hφ_nonneg u) (by linarith [hG_lower u hmem])
      · rw [hφ_supp u hmem, zero_mul]
    have hsub_half : Icc (u₀ - r / 2) (u₀ + r / 2) ⊆ Icc 0 1 := fun u hu ↦
      hsub_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hφG_int : IntegrableOn (fun u ↦ φ u * G u) (Icc 0 1) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) 1) hφ_cont.continuousOn
      exact Integrable.bdd_mul hG_int (hφ_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc hM)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (r / 2) * (G u₀ / 2))
        (Icc (u₀ - r / 2) (u₀ + r / 2)) := integrableOn_const isCompact_Icc.measure_ne_top
    have hlower_int : ∫ u in Icc (u₀ - r / 2) (u₀ + r / 2), (r / 2) * (G u₀ / 2) ≤
        ∫ u in Icc (0 : ℝ) 1, φ u * G u := by
      have hmono_set : ∫ u in Icc (u₀ - r / 2) (u₀ + r / 2), φ u * G u ≤
          ∫ u in Icc (0 : ℝ) 1, φ u * G u :=
        setIntegral_mono_set hφG_int
          (ae_restrict_of_forall_mem measurableSet_Icc hφG_nonneg)
          (Eventually.of_forall hsub_half)
      refine le_trans ?_ hmono_set
      refine setIntegral_mono_on hconst_int
        (hφG_int.mono_set hsub_half) measurableSet_Icc fun u hu ↦ ?_
      have hmem_r : u ∈ Icc (u₀ - r) (u₀ + r) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hφ_ge : r / 2 ≤ φ u := by
        have habs : |u - u₀| ≤ r / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact le_trans (by linarith) (le_max_right 0 (r - |u - u₀|))
      exact mul_le_mul hφ_ge (hG_lower u hmem_r) (half_pos hpos).le (hφ_nonneg u)
    rw [horth_G φ hφ_cont.continuousOn, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hlower_int
    have hstrict : 0 < ((u₀ + r / 2) - (u₀ - r / 2)) * ((r / 2) * (G u₀ / 2)) := by
      rw [show (u₀ + r / 2) - (u₀ - r / 2) = r by ring]; positivity
    linarith
  intro u hu; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hpos_lemma (G := -H) hH_int.neg hcont_H.neg (fun φ hφ ↦ ?_) u hu (neg_pos.mpr hlt)
    simp only [Pi.neg_apply, mul_neg, integral_neg, horth φ hφ, neg_zero]
  · exact hpos_lemma hH_int hcont_H horth u hu hgt

private lemma eqOn_zero_of_realLaplaceTransform_eq_zero {f : ℝ → ℝ} {w₀ : ℝ}
    (hcont : ContinuousOn f (Ici 0))
    (hint : IntegrableOn (fun x ↦ Real.exp (-w₀ * x) * f x) (Ioi 0))
    (hzero : ∀ n : ℕ, LaplaceTransform.realLaplaceTransform f (w₀ + 1 + n) = 0) :
    EqOn f 0 (Ici 0) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(w₀ + 1) * x) * f x
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_exp_neg_mul_of_le (by linarith) hint
  let H : ℝ → ℝ := Set.indicator (Ioo (0 : ℝ) 1) (fun u ↦ g (-Real.log u) / u)
  have hmom : ∀ n : ℕ, ∫ u in Icc (0 : ℝ) 1, u ^ n * H u = 0 := fun n ↦ by
    let k : ℝ → ℝ := Set.indicator (Ioo (0 : ℝ) 1) (fun v ↦ v ^ n * (g (-Real.log v) / v))
    have h_eq_Ioo : ∫ u in Icc (0 : ℝ) 1, u ^ n * H u =
        ∫ u in Ioo (0 : ℝ) 1, u ^ n * (g (-Real.log u) / u) := by
      rw [integral_Icc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by simp [H, indicator_of_mem hu]
    rw [h_eq_Ioo]
    have hexp : ∫ x in Ioi (0 : ℝ), Real.exp (-x) *
        ((Real.exp (-x)) ^ n * (g (-Real.log (Real.exp (-x))) / Real.exp (-x))) =
        ∫ u in Ioo (0 : ℝ) 1, u ^ n * (g (-Real.log u) / u) := by
      have h1 := integral_comp_exp k
      simp only [smul_eq_mul] at h1
      rw [← integral_neg_eq_self (fun y : ℝ ↦ Real.exp y * k (Real.exp y)) volume] at h1
      have hlhs : ∫ x : ℝ, Real.exp (-x) * k (Real.exp (-x)) =
          ∫ x in Ioi (0 : ℝ), Real.exp (-x) *
            ((Real.exp (-x)) ^ n * (g (-Real.log (Real.exp (-x))) / Real.exp (-x))) := by
        have hsupp : (fun x : ℝ ↦ Real.exp (-x) * k (Real.exp (-x))) =
            Set.indicator (Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x) *
              ((Real.exp (-x)) ^ n * (g (-Real.log (Real.exp (-x))) / Real.exp (-x)))) := by
          ext x; dsimp only [k]
          by_cases hx : 0 < x
          · have hexp_mem : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
              ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
            rw [indicator_of_mem hexp_mem, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
          · have hexp_not : Real.exp (-x) ∉ Ioo (0 : ℝ) 1 := fun hm ↦
              hx (neg_lt_zero.mp (Real.exp_lt_one_iff.mp hm.2))
            rw [indicator_of_notMem hexp_not, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
              mul_zero]
        rw [hsupp, integral_indicator measurableSet_Ioi]
      have hrhs : ∫ u in Ioi (0 : ℝ), k u =
          ∫ u in Ioo (0 : ℝ) 1, u ^ n * (g (-Real.log u) / u) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
        congr 1 with u; dsimp only [k]
        by_cases hu : u ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hu.1, indicator_of_mem hu]
        · rw [indicator_of_notMem hu]
          by_cases hu0 : u ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem hu0, indicator_of_notMem hu]
          · rw [indicator_of_notMem hu0]
      exact hlhs.symm.trans (h1.trans hrhs)
    rw [← hexp]
    have heq_lap : EqOn (fun x : ℝ ↦ Real.exp (-x) *
        ((Real.exp (-x)) ^ n * (g (-Real.log (Real.exp (-x))) / Real.exp (-x))))
        (fun x : ℝ ↦ Real.exp (-(w₀ + 1 + n) * x) * f x) (Ioi 0) := fun x _ ↦ by
      dsimp only [g]; rw [Real.log_exp, neg_neg]
      have hpos_e : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
      have hpow_e : (Real.exp (-x)) ^ n = Real.exp (-(n * x)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc Real.exp (-x) * ((Real.exp (-x)) ^ n *
            (Real.exp (-(w₀ + 1) * x) * f x / Real.exp (-x)))
          = (Real.exp (-x)) ^ n * Real.exp (-(w₀ + 1) * x) * f x := by field_simp [hpos_e]
        _ = Real.exp (-(w₀ + 1 + n) * x) * f x := by rw [hpow_e, ← Real.exp_add]; congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq_lap]
    simpa [LaplaceTransform.realLaplaceTransform_def] using hzero n
  have hcont_H : ContinuousOn H (Ioo 0 1) := by
    have hg_cont : ContinuousOn g (Ici 0) :=
      (Continuous.continuousOn (by fun_prop)).mul hcont
    have hsub_compl : Ioo (0 : ℝ) 1 ⊆ {0}ᶜ := fun u hu h0 ↦ hu.1.ne' h0
    have hlog_cont : ContinuousOn (fun v : ℝ ↦ -Real.log v) (Ioo 0 1) :=
      (Real.continuousOn_log.mono hsub_compl).neg
    have hmaps : Set.MapsTo (fun v : ℝ ↦ -Real.log v) (Ioo 0 1) (Ici 0) :=
      fun v hv ↦ neg_nonneg.mpr (Real.log_nonpos hv.1.le hv.2.le)
    exact ((hg_cont.comp hlog_cont hmaps).div continuousOn_id fun u hu ↦ hu.1.ne').congr
      fun u hu ↦ indicator_of_mem hu _
  have hH_int : IntegrableOn H (Icc (0 : ℝ) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    let kabs : ℝ → ℝ := Set.indicator (Ioo (0 : ℝ) 1) (fun v ↦ |g (-Real.log v) / v|)
    have hcomp : Integrable (fun x : ℝ ↦ Real.exp (-x) * kabs (Real.exp (-x))) := by
      have hsupp : (fun x : ℝ ↦ Real.exp (-x) * kabs (Real.exp (-x))) =
          Set.indicator (Ioi (0 : ℝ)) (fun x ↦ |g x|) := by
        ext x; dsimp only [kabs]
        by_cases hx : 0 < x
        · have hexp_mem : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
            ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
          rw [indicator_of_mem hexp_mem, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
            Real.log_exp, neg_neg, abs_div, abs_of_pos (Real.exp_pos _),
            mul_div_cancel₀ _ (Real.exp_pos _).ne']
        · have hexp_not : Real.exp (-x) ∉ Ioo (0 : ℝ) 1 := fun hm ↦
            hx (neg_lt_zero.mp (Real.exp_lt_one_iff.mp hm.2))
          rw [indicator_of_notMem hexp_not, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
            mul_zero]
      rw [hsupp, integrable_indicator_iff measurableSet_Ioi]; exact hg_int.norm
    have hneg : Integrable (fun y : ℝ ↦ Real.exp y * kabs (Real.exp y)) := by
      simpa using Integrable.comp_neg (f := fun x ↦ Real.exp (-x) * kabs (Real.exp (-x))) hcomp
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := fun u hu ↦ hu.1
    have hnorm_int : IntegrableOn (fun u ↦ ‖H u‖) (Ioo 0 1) :=
      (((integrable_comp_exp kabs).mp hneg).mono_set hsub).congr_fun
        (fun u hu ↦ by dsimp only [H, kabs]; rw [indicator_of_mem hu, indicator_of_mem hu,
          Real.norm_eq_abs]) measurableSet_Ioo
    exact (integrable_norm_iff (hcont_H.aestronglyMeasurable measurableSet_Ioo)).mp hnorm_int
  have hpoly : ∀ p : Polynomial ℝ, ∫ u in Icc (0 : ℝ) 1, p.eval u * H u = 0 := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) 1) p.continuous.continuousOn
      obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) 1) q.continuous.continuousOn
      have hp_int : IntegrableOn (fun u ↦ p.eval u * H u) (Icc 0 1) :=
        Integrable.bdd_mul hH_int
          (p.continuous.continuousOn.aestronglyMeasurable measurableSet_Icc)
          (ae_restrict_of_forall_mem measurableSet_Icc hMp)
      have hq_int : IntegrableOn (fun u ↦ q.eval u * H u) (Icc 0 1) :=
        Integrable.bdd_mul hH_int
          (q.continuous.continuousOn.aestronglyMeasurable measurableSet_Icc)
          (ae_restrict_of_forall_mem measurableSet_Icc hMq)
      simp only [Polynomial.eval_add, add_mul]; rw [integral_add hp_int hq_int, hp, hq, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      rw [show (fun u : ℝ ↦ a * u ^ n * H u) = fun u ↦ a * (u ^ n * H u) by ext u; ring,
        integral_const_mul, hmom n, mul_zero]
  have hcont_orth : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) →
      ∫ u in Icc (0 : ℝ) 1, φ u * H u = 0 := fun φ hφ ↦ by
    apply eq_of_abs_sub_le_all; intro ε hε
    set C := ∫ u in Icc (0 : ℝ) 1, |H u|
    have hC_nonneg : 0 ≤ C := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
    set δ := ε / (C + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ δ hδ
    obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hφ
    obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) p.continuous.continuousOn
    have hφ_int : IntegrableOn (fun u ↦ φ u * H u) (Icc 0 1) :=
      Integrable.bdd_mul hH_int (hφ.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc hMφ)
    have hp_int : IntegrableOn (fun u ↦ p.eval u * H u) (Icc 0 1) :=
      Integrable.bdd_mul hH_int (p.continuous.continuousOn.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc hMp)
    have hint_diff : (∫ u in Icc (0 : ℝ) 1, φ u * H u) - 0 =
        ∫ u in Icc (0 : ℝ) 1, (φ u - p.eval u) * H u := by
      calc (∫ u in Icc (0 : ℝ) 1, φ u * H u) - 0
          = (∫ u in Icc (0 : ℝ) 1, φ u * H u) - ∫ u in Icc (0 : ℝ) 1, p.eval u * H u := by
            rw [hpoly p]
        _ = ∫ u in Icc (0 : ℝ) 1, (φ u * H u - p.eval u * H u) :=
            (integral_sub hφ_int hp_int).symm
        _ = ∫ u in Icc (0 : ℝ) 1, (φ u - p.eval u) * H u := by congr 1 with u; ring
    rw [hint_diff]
    have hnorm_le := norm_integral_le_integral_norm (μ := volume.restrict (Icc 0 1))
      (fun u ↦ (φ u - p.eval u) * H u)
    simp only [Real.norm_eq_abs, abs_mul] at hnorm_le
    refine hnorm_le.trans ?_
    have hle_int : ∫ u in Icc (0 : ℝ) 1, |φ u - p.eval u| * |H u| ≤
        ∫ u in Icc (0 : ℝ) 1, δ * |H u| := by
      refine setIntegral_mono_on ?_ (hH_int.abs.const_mul δ) measurableSet_Icc fun u hu ↦ ?_
      · exact IntegrableOn.congr_fun (hφ_int.sub hp_int).abs
          (fun v _ ↦ by dsimp only [Pi.sub_apply]; rw [← sub_mul, abs_mul]) measurableSet_Icc
      · rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right (hp u hu).le (abs_nonneg _)
    calc ∫ u in Icc (0 : ℝ) 1, |φ u - p.eval u| * |H u|
        ≤ ∫ u in Icc (0 : ℝ) 1, δ * |H u| := hle_int
      _ = δ * C := integral_const_mul δ _
      _ ≤ δ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hH_zero := eq_zero_of_continuousOn_Ioo_forall_integral_mul_eq_zero hH_int hcont_H hcont_orth
  have hf_pos : ∀ x > 0, f x = 0 := fun x hx ↦ by
    have hu_mem : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
    have hHz := hH_zero (Real.exp (-x)) hu_mem
    simp only [H, indicator_of_mem hu_mem, Real.log_exp, neg_neg, g] at hHz
    have hdiv := (div_eq_zero_iff.mp hHz).resolve_right (Real.exp_pos _).ne'
    exact (mul_eq_zero.mp hdiv).resolve_left (Real.exp_pos _).ne'
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hpos
  · have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hcont 0 (le_refl 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hf_pos y hy).symm
    exact tendsto_nhds_unique hlim hlim0
  · exact hf_pos x hpos

/-- Lerch uniqueness for `LaplaceTransform.realLaplaceTransform`: two continuous functions on
`[0, ∞)` with exponentially integrable tails at `s₀` and equal real Laplace transforms on
`(s₀, ∞)` agree identically on `[0, ∞)`. -/
theorem realLaplaceTransform_injective_of_continuousOn {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * g t) (Ioi 0))
    (heq : ∀ s > s₀,
      LaplaceTransform.realLaplaceTransform f s = LaplaceTransform.realLaplaceTransform g s) :
    ∀ t ≥ (0 : ℝ), f t = g t := by
  let d : ℝ → ℝ := fun t ↦ f t - g t
  have hd_cont : ContinuousOn d (Ici 0) := hf_cont.sub hg_cont
  have hd_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * d t) (Ioi 0) := by
    have hpt : (fun t ↦ Real.exp (-s₀ * t) * d t) =
        fun t ↦ Real.exp (-s₀ * t) * f t - Real.exp (-s₀ * t) * g t := by
      ext t; dsimp [d]; ring
    rw [hpt]; exact hf_int.sub hg_int
  have hzero : ∀ n : ℕ, LaplaceTransform.realLaplaceTransform d (s₀ + 1 + n) = 0 := fun n ↦ by
    have hle : s₀ ≤ s₀ + 1 + n := by linarith
    have hlt : s₀ < s₀ + 1 + n := by linarith
    have hf_n := integrableOn_exp_neg_mul_of_le hle hf_int
    have hg_n := integrableOn_exp_neg_mul_of_le hle hg_int
    rw [LaplaceTransform.realLaplaceTransform_def]
    have hpt : (fun t ↦ Real.exp (-(s₀ + 1 + n) * t) * d t) =
        fun t ↦ Real.exp (-(s₀ + 1 + n) * t) * f t - Real.exp (-(s₀ + 1 + n) * t) * g t := by
      ext t; dsimp [d]; ring
    rw [hpt, integral_sub hf_n hg_n, ← LaplaceTransform.realLaplaceTransform_def,
      ← LaplaceTransform.realLaplaceTransform_def, heq _ hlt, sub_self]
  intro t ht
  exact sub_eq_zero.mp (eqOn_zero_of_realLaplaceTransform_eq_zero hd_cont hd_int hzero ht)

end Papers.arxiv_2602_02297
