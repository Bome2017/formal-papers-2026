module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "RDT based upper bounds on
the largest average submatrix values", arXiv:2609.18312 (v1), https://arxiv.org/abs/2609.18312.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_18312.LiftedCalculus

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Lifted Random Duality: Interior Minimizers, Counterexamples, and Small-$\beta$ Asymptotics

This module completes the lifted Random Duality Theory (RDT) analysis of `arXiv:2609.18312v1`
(Section 4.1), proving strict-lifting interior minimizer existence (both eventually as
$\beta \to 0^+$ and concretely at $\beta = 1 / 100$), the counterexamples at the plain quantile
$\nu_0$ and at $\beta = 1 / 2$, and the small-$\beta$ asymptotic equivalence of Corollary 4.

## Main declarations

- `exists_isMinOn_liftedSquareObjective_of_lt_plain`,
  `eventually_exists_liftedSquareObjective_lt_plain_atZero`,
  `exists_liftedSquareObjective_lt_plain_one_div_100`: existence of an interior
  global minimizer $(c_3, \nu)$ with $c_3 > 0$ under strict lifting, verified for all small
  $\beta > 0$ and explicitly at $\beta = 1 / 100$.
- `plainQuantile_liftedSquareOptC₃_eq_zero`,
  `liftedRdtSquareBound_one_div_100_lt_plain_root`,
  `liftedOptNu_one_half`, `liftedSquareObjective_one_half_gt`,
  `liftedRdtSquareBound_one_half`,
  `not_exists_pos_liftedSquareOptC₃_one_half`: counterexamples demonstrating why
  $\hat{c}_3 > 0$ is necessary in Corollary 3.
- `tendsto_liftedRdtSquareBound_div_atZero`,
  `liftedSublinearScaling_eq`,
  `tendsto_liftedSublinearScaling_div_of_tendsto_log_div`,
  `tendsto_liftedSublinearScaling_div_const`: the sharp small-$\beta$ asymptotic
  equivalence $2\sqrt{(1 / \beta)\log(1 / \beta)}$ and sublinear scaling identities of Corollary 4.

## Source correspondence

`submatub.tex` (`arXiv:2609.18312v1`, lines 1818–2142):
- `\label{cor:cor2}`, `\label{eq:cor2eq0}`–`\label{eq:prcor2eq9}`:
  `exists_isMinOn_liftedSquareObjective_of_lt_plain`,
  `eventually_exists_liftedSquareObjective_lt_plain_atZero`,
  `exists_liftedSquareObjective_lt_plain_one_div_100`, `plainQuantile_liftedSquareOptC₃_eq_zero`,
  `liftedRdtSquareBound_one_div_100_lt_plain_root`, `liftedOptNu_one_half`,
  `liftedSquareObjective_one_half_gt`, `liftedRdtSquareBound_one_half`,
  `not_exists_pos_liftedSquareOptC₃_one_half`.
- `\label{cor:cor3}`, `\label{eq:mcteq2}`:
  `tendsto_liftedRdtSquareBound_div_atZero`, `liftedSublinearScaling_eq`,
  `tendsto_liftedSublinearScaling_div_of_tendsto_log_div`,
  `tendsto_liftedSublinearScaling_div_const`.

## Formalization Notes

In `\label{cor:cor2}` (`arXiv:2609.18312v1`, lines 1818–1852), the stationary system requires the
positivity condition $\hat{c}_3 > 0$ (strict lifting):
1. For every $\beta \in (0, 1)$, $\nu_0 = \sqrt{2}\,\mathrm{erfinv}(1 - 2\beta)$ satisfies the
   stationary system with $\hat{c}_3 = 0$, evaluating to the plain RDT bound rather than the
   strictly smaller lifted bound (verified at $\beta = 1 / 100$).
2. At $\beta = 1 / 2$, `liftedRdtSquareBound (1 / 2) = 4 / √π` is approached only as $c_3 \to 0^+$,
   strictly below the objective at every $c_3 > 0$, and no $\nu \in \mathbb{R}$ solves the system
   with $\hat{c}_3 > 0$.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology NNReal

namespace Papers.arxiv_2609_18312

open ProbabilityTheory

private lemma plain_eq_two_mul_pdf_div {β : ℝ} (hβ₀ : 0 < β) :
    let x₀ := √2 * Real.erfInv (1 - 2 * β)
    √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) =
      2 * gaussianPDFReal 0 1 x₀ / (β * √β) := by
  intro x₀
  rw [← plain_dual_div_beta_eq hβ₀, TauCeti.Probability.gaussianPDFReal_zero_one,
    show x₀ ^ 2 / 2 = (Real.erfInv (1 - 2 * β)) ^ 2 by
      dsimp only [x₀]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring,
    Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul zero_le_two]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsπ : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ₀).ne'
  field_simp [hβ₀.ne', hs2, hsπ, hsβ]
  rw [Real.sq_sqrt zero_le_two]

private lemma tendsto_millsRatio_atBot : Tendsto millsRatio atBot atTop := by
  refine tendsto_atTop_mono (fun x ↦ (birnbaum_lt_millsRatio x).le) ?_
  exact tendsto_atTop_mono (fun x ↦ by linarith [Real.sqrt_nonneg (x ^ 2 + 4)])
    (tendsto_neg_atBot_atTop.atTop_div_const two_pos)

private lemma liftedOptNu_continuous {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    Continuous (fun c ↦ liftedOptNu c β) := by
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ₀
  have hsurj : Function.Surjective (fun c ↦ liftedOptNu c β) := by
    intro ν
    let r : ℝ := millsRatio (-ν) * (β / (1 - β))
    have hr : 0 < r := mul_pos (millsRatio_pos (-ν)) (div_pos hβ₀ (sub_pos.mpr hβ₁))
    obtain ⟨u₁, hu₁_lt, _⟩ :=
      ((tendsto_millsRatio_atTop.eventually (gt_mem_nhds hr)).and
        (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨u₂, hu₂_gt, _⟩ :=
      ((tendsto_millsRatio_atBot.eventually (eventually_gt_atTop r)).and
        (eventually_le_atBot u₁)).exists
    obtain ⟨u, -, hu_eq⟩ := intermediate_value_Icc' (by linarith : u₂ ≤ u₁)
      continuous_millsRatio.continuousOn ⟨hu₁_lt.le, hu₂_gt.le⟩
    refine ⟨√β * (ν - u), ?_⟩
    exact ((isLiftedStationaryPt_iff_eq_liftedOptNu hβ₀ hβ₁ (√β * (ν - u)) ν).mp (by
      rw [isLiftedStationaryPt_iff_millsRatio hβ₀ hβ₁,
        show ν - √β * (ν - u) / √β = u by field_simp [hsβ.ne']; ring, hu_eq]
      dsimp only [r]
      rw [mul_div_cancel_left₀ _ (millsRatio_ne_zero (-ν))])).symm
  rw [continuous_iff_continuousAt]
  intro c
  have hmono_on : StrictMonoOn (fun x ↦ liftedOptNu x β) Set.univ :=
    (strictMono_liftedOptNu_left hβ₀ hβ₁).strictMonoOn Set.univ
  refine hmono_on.continuousAt_of_image_mem_nhds Filter.univ_mem ?_
  rw [Set.image_univ, hsurj.range_eq]
  exact Filter.univ_mem

private lemma continuous_liftedSquareObjective_opt {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ContinuousOn (fun c ↦ liftedSquareObjective c (liftedOptNu c β) β) (Set.Ioi 0) := by
  intro c hc
  have hnu := (liftedOptNu_continuous hβ₀ hβ₁).continuousAt (x := c)
  have hI : ContinuousAt (fun t ↦ liftedDualIntegral t (liftedOptNu t β) β) c := by
    have hq1 : ContinuousAt (fun t ↦ gaussianQ (-liftedOptNu t β)) c :=
      continuous_gaussianQ.continuousAt.comp hnu.neg
    have harg : ContinuousAt (fun t ↦ liftedOptNu t β - t / √β) c :=
      hnu.sub (continuousAt_id.div_const √β)
    have hexp : ContinuousAt (fun t ↦ Real.exp (-t * (2 * liftedOptNu t β - t / √β) / (2 * √β)))
        c :=
      (Real.continuous_exp.continuousAt.comp ((continuousAt_id.neg.mul ((hnu.const_mul 2).sub
        (continuousAt_id.div_const √β))).div_const (2 * √β)))
    have hq2 : ContinuousAt (fun t ↦ gaussianQ (liftedOptNu t β - t / √β)) c :=
      continuous_gaussianQ.continuousAt.comp harg
    have hsum := hq1.add (hexp.mul hq2)
    have heq : (fun t ↦ gaussianQ (-liftedOptNu t β) +
        Real.exp (-t * (2 * liftedOptNu t β - t / √β) / (2 * √β)) *
          gaussianQ (liftedOptNu t β - t / √β)) =
        fun t ↦ liftedDualIntegral t (liftedOptNu t β) β :=
      funext fun t ↦ (liftedDualIntegral_eq_gaussianQ t _ β).symm
    exact heq ▸ hsum
  have hobj : ContinuousAt (fun t ↦ liftedSquareObjective t (liftedOptNu t β) β) c := by
    have h1 : ContinuousAt (fun t : ℝ ↦ -t / 2) c := continuousAt_id.neg.div_const 2
    have h2 : ContinuousAt (fun t ↦ (2 / t) * Real.log (liftedDualIntegral t (liftedOptNu t β) β))
        c :=
      (continuousAt_const.div continuousAt_id (Set.mem_Ioi.mp hc).ne').mul
        (hI.log (liftedDualIntegral_ne_zero c (liftedOptNu c β) β))
    have h3 : ContinuousAt (fun t ↦ 2 * liftedOptNu t β * √β) c := (hnu.const_mul 2).mul_const √β
    have htot := (h1.add h2).add h3
    have heq : (fun t ↦ -t / 2 + 2 / t * Real.log (liftedDualIntegral t (liftedOptNu t β) β) +
        2 * liftedOptNu t β * √β) =
        fun t ↦ liftedSquareObjective t (liftedOptNu t β) β :=
      funext fun t ↦ (liftedSquareObjective_def t _ β).symm
    exact heq ▸ htot
  exact hobj.continuousWithinAt

/-- **Strict Lifting & Interior Global Minimizer Existence (Part (c))**: for $\beta \in (0, 1)$,
whenever there exist $c_0 > 0$ and $\nu_0 \in \mathbb{R}$ strictly below the plain RDT bound,
`liftedSquareObjective · · β` attains its global minimum on $(0, \infty) \times \mathbb{R}$ at an
interior point $(c_3, \nu)$ with $c_3 > 0$, satisfying `IsLiftedStationaryPt β ν c₃`,
`c₃ = liftedSquareOptC₃ β ν`, and
`liftedRdtSquareBound β = (1 / β) * (c₃ + liftedSquareCoeffB β ν + 2 * ν * √β) < plain`. -/
theorem exists_isMinOn_liftedSquareObjective_of_lt_plain {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hex : ∃ c₀ > 0, ∃ ν₀ : ℝ,
      (1 / β) * liftedSquareObjective c₀ ν₀ β <
        √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2)) :
    ∃ c₃ > 0, ∃ ν : ℝ,
      IsMinOn (fun p : ℝ × ℝ ↦ liftedSquareObjective p.1 p.2 β)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (c₃, ν) ∧
      IsLiftedStationaryPt β ν c₃ ∧
      c₃ = liftedSquareOptC₃ β ν ∧
      liftedRdtSquareBound β = (1 / β) * (c₃ + liftedSquareCoeffB β ν + 2 * ν * √β) ∧
      liftedRdtSquareBound β <
        √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) := by
  obtain ⟨c₀, hc₀, ν₀, hlt_plain⟩ := hex
  set plainVal := √(2 / (Real.pi * β)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2)
  have hf₀_lt : liftedSquareObjective c₀ ν₀ β < plainVal := by
    have h := mul_lt_mul_of_pos_left hlt_plain hβ₀
    rw [← plain_dual_div_beta_eq hβ₀, ← mul_assoc, mul_one_div_cancel hβ₀.ne', one_mul,
      ← mul_assoc, mul_one_div_cancel hβ₀.ne', one_mul] at h
    exact h
  let g : ℝ → ℝ := fun c ↦ liftedSquareObjective c (liftedOptNu c β) β
  have hg_c₀ : g c₀ < plainVal :=
    (isMinOn_liftedSquareObjective_liftedOptNu hc₀ hβ₀ hβ₁ (Set.mem_univ ν₀)).trans_lt hf₀_lt
  set δ : ℝ := plainVal - g c₀
  set a : ℝ := min c₀ δ
  set b : ℝ := max c₀ (2 * plainVal)
  have ha : 0 < a := lt_min hc₀ (sub_pos.mpr hg_c₀)
  have hc₀_mem : c₀ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨c₃, hc₃_mem, hc₃_min⟩ := isCompact_Icc.exists_isMinOn ⟨c₀, hc₀_mem⟩
    ((continuous_liftedSquareObjective_opt hβ₀ hβ₁).mono fun c hc ↦
      Set.mem_Ioi.mpr (ha.trans_le hc.1))
  have hc₃ : 0 < c₃ := ha.trans_le hc₃_mem.1
  have hmin_all : ∀ c > 0, g c₃ ≤ g c := by
    intro c hc
    by_cases hca : c < a
    · have h1 := plain_dual_sub_half_c₃_le_liftedSquareObjective hβ₀ hβ₁ hc (liftedOptNu c β)
      have h2 : c / 2 < δ := (half_lt_self hc).trans (hca.trans_le (min_le_right _ _))
      have hg_c : g c₃ ≤ g c₀ := hc₃_min hc₀_mem
      change plainVal - c / 2 ≤ g c at h1
      change c / 2 < plainVal - g c₀ at h2
      linarith
    · by_cases hcb : b < c
      · have h1 := half_c₃_le_liftedSquareObjective hβ₀ hβ₁.le hc (liftedOptNu c β)
        have h2 : plainVal < c / 2 := by linarith [(le_max_right c₀ (2 * plainVal)).trans_lt hcb]
        have hg_c : g c₃ ≤ g c₀ := hc₃_min hc₀_mem
        change c / 2 ≤ g c at h1
        linarith
      · exact hc₃_min ⟨not_lt.mp hca, not_lt.mp hcb⟩
  have hmin_pair : IsMinOn (fun p : ℝ × ℝ ↦ liftedSquareObjective p.1 p.2 β)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (c₃, liftedOptNu c₃ β) := by
    rintro ⟨c, ν⟩ ⟨hc, -⟩
    exact (hmin_all c hc).trans
      (isMinOn_liftedSquareObjective_liftedOptNu hc hβ₀ hβ₁ (Set.mem_univ ν))
  obtain ⟨hstat, hc₃_eq, hbound⟩ :=
    stationary_and_liftedRdtSquareBound_eq_of_isMinOn hβ₀ hβ₁ hc₃ hmin_pair
  refine ⟨c₃, hc₃, liftedOptNu c₃ β, hmin_pair, hstat, hc₃_eq, hbound, ?_⟩
  rw [← plain_dual_div_beta_eq hβ₀, hbound]
  have hbound_le : c₃ + liftedSquareCoeffB β (liftedOptNu c₃ β) + 2 * liftedOptNu c₃ β * √β ≤
      g c₀ := by
    calc c₃ + liftedSquareCoeffB β (liftedOptNu c₃ β) + 2 * liftedOptNu c₃ β * √β
        = g c₃ := (liftedSquareObjective_eq_of_stationary hβ₀ hβ₁ hc₃ hstat hc₃_eq).1.symm
      _ ≤ g c₀ := hc₃_min hc₀_mem
  exact mul_lt_mul_of_pos_left (hbound_le.trans_lt hg_c₀) (by positivity)

private lemma liftedSquareObjective_small_beta_test_ub {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    let L := Real.log (1 / β)
    let c₀ := 2 * √(β * L)
    let ν₀ := (3 / 2) * √L
    liftedSquareObjective c₀ ν₀ β ≤ 2 * √(β * L) + β / √(β * L) := by
  intro L c₀ ν₀
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hβ₀).mpr hβ₁)
  have hsβL : 0 < √(β * L) := Real.sqrt_pos.mpr (mul_pos hβ₀ hL_pos)
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ₀
  have hexp_arg : -c₀ * (2 * ν₀ - c₀ / √β) / (2 * √β) = -L := by
    dsimp only [c₀, ν₀]
    rw [Real.sqrt_mul hβ₀.le,
      show 2 * (√β * √L) / √β = 2 * √L by field_simp [hsβ.ne'],
      show -(2 * (√β * √L)) * (2 * ((3 / 2) * √L) - 2 * √L) / (2 * √β) =
        -(√β / √β) * (√L * √L) by ring, div_self hsβ.ne', Real.mul_self_sqrt hL_pos.le]
    ring
  have hI_le : liftedDualIntegral c₀ ν₀ β ≤ 1 + β := by
    rw [liftedDualIntegral_eq_gaussianQ, hexp_arg, Real.exp_neg, Real.exp_log (one_div_pos.mpr hβ₀),
      one_div, inv_inv]
    nlinarith [(gaussianQ_lt_one (-ν₀)).le, (gaussianQ_lt_one (ν₀ - c₀ / √β)).le, hβ₀.le]
  have hlog_le : Real.log (liftedDualIntegral c₀ ν₀ β) ≤ β :=
    (Real.log_le_log (liftedDualIntegral_pos c₀ ν₀ β) hI_le).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hmul : (2 / c₀) * Real.log (liftedDualIntegral c₀ ν₀ β) ≤ β / √(β * L) := by
    rw [show 2 / c₀ = 1 / √(β * L) by dsimp only [c₀]; field_simp [hsβL.ne'], one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hlog_le hsβL.le
  have hnu_term : -c₀ / 2 + 2 * ν₀ * √β = 2 * √(β * L) := by
    dsimp only [c₀, ν₀]; rw [Real.sqrt_mul hβ₀.le]; ring
  rw [liftedSquareObjective_def]; linarith

private lemma birnbaum_log_tail_bound {r y : ℝ} (hr : 0 < r)
    (hbirn : 2 * gaussianPDFReal 0 1 y / (Real.sqrt (y ^ 2 + 4) + y) < r) {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ) * (y ^ 2 / 2) >
      Real.log (1 / r) + Real.log (δ / 2 * Real.exp (-3 * δ / 2) * √(2 / Real.pi)) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one] at hbirn
  have hrad_le : Real.sqrt (y ^ 2 + 4) + y ≤ y ^ 2 + 3 := by
    have h1 : Real.sqrt (y ^ 2 + 4) ≤ y ^ 2 - y + 3 :=
      (Real.sqrt_le_left (by nlinarith [sq_nonneg (y - 1 / 2)])).mpr
        (by nlinarith [sq_nonneg (y ^ 2 - y), sq_nonneg (y - 1 / 2)])
    linarith
  have hrad_pos : 0 < Real.sqrt (y ^ 2 + 4) + y := by
    rcases le_or_gt 0 y with hy | hy
    · positivity
    · linarith [(Real.lt_sqrt (by linarith : 0 ≤ -y)).mpr (by linarith : (-y) ^ 2 < y ^ 2 + 4)]
  have hexp_rad : y ^ 2 + 3 ≤ (2 / δ) * Real.exp (3 * δ / 2) * Real.exp (δ * (y ^ 2 / 2)) := by
    have hadd := Real.add_one_le_exp (δ / 2 * (y ^ 2 + 3))
    have hlin : δ / 2 * (y ^ 2 + 3) ≤ Real.exp (δ * (y ^ 2 / 2) + 3 * δ / 2) := by
      rw [show δ * (y ^ 2 / 2) + 3 * δ / 2 = δ / 2 * (y ^ 2 + 3) by ring]; linarith
    rw [Real.exp_add] at hlin
    exact le_trans (le_of_eq (by field_simp [hδ.ne']))
      ((mul_le_mul_of_nonneg_left hlin (div_nonneg zero_le_two hδ.le)).trans_eq (by ring))
  have hphi_lt : 2 * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2))) <
      r * ((2 / δ) * Real.exp (3 * δ / 2) * Real.exp (δ * (y ^ 2 / 2))) := by
    have h1 := (div_lt_iff₀ hrad_pos).mp hbirn
    linarith [mul_le_mul_of_nonneg_left (hrad_le.trans hexp_rad) hr.le]
  have hcoef : 2 * (√(2 * Real.pi))⁻¹ = √(2 / Real.pi) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    exact (Real.sq_sqrt zero_le_two).symm
  have hexp_gt : (1 / r) * (δ / 2 * Real.exp (-3 * δ / 2) * √(2 / Real.pi)) <
      Real.exp ((1 + δ) * (y ^ 2 / 2)) := by
    have hmul := mul_lt_mul_of_pos_right hphi_lt (Real.exp_pos (y ^ 2 / 2))
    rw [show 2 * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2))) * Real.exp (y ^ 2 / 2) =
        2 * (√(2 * Real.pi))⁻¹ * (Real.exp (-(y ^ 2 / 2)) * Real.exp (y ^ 2 / 2)) by ring,
      hcoef, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
      show r * ((2 / δ) * Real.exp (3 * δ / 2) * Real.exp (δ * (y ^ 2 / 2))) *
          Real.exp (y ^ 2 / 2) =
        r * (2 / δ) * Real.exp (3 * δ / 2) *
          (Real.exp (δ * (y ^ 2 / 2)) * Real.exp (y ^ 2 / 2)) by ring,
      ← Real.exp_add, show δ * (y ^ 2 / 2) + y ^ 2 / 2 = (1 + δ) * (y ^ 2 / 2) by ring] at hmul
    have hmul2 := mul_lt_mul_of_pos_left hmul
      (by positivity : 0 < (1 / r) * (δ / 2 * Real.exp (-3 * δ / 2)))
    have he0 : Real.exp (-3 * δ / 2) * Real.exp (3 * δ / 2) = 1 := by
      rw [← Real.exp_add, show -3 * δ / 2 + 3 * δ / 2 = 0 by ring, Real.exp_zero]
    calc (1 / r) * (δ / 2 * Real.exp (-3 * δ / 2) * √(2 / Real.pi))
        = (1 / r) * (δ / 2 * Real.exp (-3 * δ / 2)) * √(2 / Real.pi) := by ring
      _ < (1 / r) * (δ / 2 * Real.exp (-3 * δ / 2)) *
          (r * (2 / δ) * Real.exp (3 * δ / 2) * Real.exp ((1 + δ) * (y ^ 2 / 2))) := hmul2
      _ = (r / r) * (δ / δ) * (Real.exp (-3 * δ / 2) * Real.exp (3 * δ / 2)) *
          Real.exp ((1 + δ) * (y ^ 2 / 2)) := by ring
      _ = Real.exp ((1 + δ) * (y ^ 2 / 2)) := by rw [div_self hr.ne', div_self hδ.ne', he0]; ring
  have hlog_lt := Real.log_lt_log (by positivity) hexp_gt
  rwa [Real.log_mul (one_div_pos.mpr hr).ne' (by positivity), Real.log_exp] at hlog_lt

private lemma tendsto_log_one_div_atZero :
    Tendsto (fun β : ℝ ↦ Real.log (1 / β)) (𝓝[>] 0) atTop :=
  (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun x ↦ by
    simp only [Function.comp_def, one_div]

/-- Strict lifting holds for all sufficiently small $\beta > 0$: the test point
$(c_0, \nu_0) = (2\sqrt{\beta \log(1/\beta)}, \frac{3}{2}\sqrt{\log(1/\beta)})$ strictly beats
the plain RDT bound, guaranteeing an interior global minimizer with $c_3 > 0$. -/
theorem eventually_exists_liftedSquareObjective_lt_plain_atZero :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), ∃ c₀ > 0, ∃ ν₀ : ℝ,
      (1 / β) * liftedSquareObjective c₀ ν₀ β <
        √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) := by
  set C : ℝ := Real.log (1 / 2 / 2 * Real.exp (-3 * (1 / 2) / 2) * √(2 / Real.pi))
  have h1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ∈ Set.Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have h2 := tendsto_log_one_div_atZero.eventually_gt_atTop (max 10 (-10 * C))
  filter_upwards [h1, h2] with β hβ hL_big
  have hL : 10 < Real.log (1 / β) := (le_max_left 10 (-10 * C)).trans_lt hL_big
  have hLC : -10 * C < Real.log (1 / β) := (le_max_right 10 (-10 * C)).trans_lt hL_big
  set L : ℝ := Real.log (1 / β)
  set c₀ : ℝ := 2 * √(β * L)
  set ν₀ : ℝ := (3 / 2) * √L
  have hL_pos : 0 < L := by linarith
  refine ⟨c₀, mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hβ.1 hL_pos)), ν₀, ?_⟩
  have hub := liftedSquareObjective_small_beta_test_ub hβ.1 (by linarith [hβ.2])
  set x₀ : ℝ := √2 * Real.erfInv (1 - 2 * β)
  have hx₀_pos : 0 < x₀ := mul_pos (Real.sqrt_pos.mpr two_pos)
    (Real.erfInv_pos_iff.mpr ⟨by linarith [hβ.2], by linarith [hβ.1]⟩)
  have hq := (erfc_sqrt_two_mul_erfInv hβ.1 (by linarith [hβ.2])).2.2
  have hbirn_raw := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x₀
  rw [hq] at hbirn_raw
  have hbirn := birnbaum_log_tail_bound hβ.1 hbirn_raw (by norm_num : (0 : ℝ) < 1 / 2)
  have hx₀_lb : √((6 / 5) * L) < x₀ := by
    rw [← Real.sqrt_sq hx₀_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by dsimp only [C] at hLC hbirn; linarith)
  have hplain_lb : (2 / β) * √(β * L) * √(6 / 5) ≤
      √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) := by
    have hmit := gaussianQ_le_mitrinovic hx₀_pos.le
    rw [hq] at hmit
    have hxs : x₀ < Real.sqrt (x₀ ^ 2 + 8 / Real.pi) :=
      (Real.lt_sqrt hx₀_pos.le).mpr (by linarith [div_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos])
    have hm := (le_div_iff₀ (by positivity : 0 < x₀ + Real.sqrt (x₀ ^ 2 + 8 / Real.pi))).mp hmit
    have hφ_lb2 : β * x₀ < gaussianPDFReal 0 1 x₀ := by nlinarith [hβ.1]
    rw [plain_eq_two_mul_pdf_div hβ.1]
    have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ.1
    rw [Real.sqrt_mul (by positivity)] at hx₀_lb
    have hfin : (2 / β) * √(β * L) * √(6 / 5) < 2 * (β * x₀) / (β * √β) := by
      rw [Real.sqrt_mul hβ.1.le,
        show (2 / β) * (√β * √L) * √(6 / 5) = 2 * (β * (√(6 / 5) * √L)) / (β * √β) by
          field_simp [hβ.1.ne', hsβ.ne']; rw [Real.sq_sqrt hβ.1.le]]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hx₀_lb hβ.1) two_pos) (mul_pos hβ.1 hsβ)
    exact hfin.le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_lb2.le two_pos.le)
      (mul_nonneg hβ.1.le hsβ.le))
  have hub_beta : (1 / β) * liftedSquareObjective c₀ ν₀ β ≤
      (2 / β) * √(β * L) * (1 + 1 / (2 * L)) := by
    have hsβL : 0 < √(β * L) := Real.sqrt_pos.mpr (mul_pos hβ.1 hL_pos)
    refine (mul_le_mul_of_nonneg_left hub (one_div_nonneg.mpr hβ.1.le)).trans_eq ?_
    rw [show (1 / β) * (2 * √(β * L) + β / √(β * L)) =
      2 / β * √(β * L) + 1 / √(β * L) by field_simp [hβ.1.ne', hsβL.ne']]
    rw [show 2 / β * √(β * L) * (1 + 1 / (2 * L)) =
      2 / β * √(β * L) + √(β * L) / (β * L) by field_simp [hβ.1.ne', hL_pos.ne']]
    congr 1; rw [div_eq_div_iff hsβL.ne' (mul_pos hβ.1 hL_pos).ne', one_mul,
      Real.mul_self_sqrt (mul_pos hβ.1 hL_pos).le]
  have hcomp : 1 + 1 / (2 * L) < √(6 / 5) :=
    (show 1 + 1 / (2 * L) < 21 / 20 by
      linarith [div_lt_div_of_pos_left one_pos (by norm_num : (0 : ℝ) < 20)
        (by linarith : (20 : ℝ) < 2 * L)]).trans (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  exact hub_beta.trans_lt ((mul_lt_mul_of_pos_left hcomp
    (mul_pos (div_pos two_pos hβ.1) (Real.sqrt_pos.mpr (mul_pos hβ.1 hL_pos)))).trans_le hplain_lb)

private lemma log_100_bounds : 4 < Real.log 100 ∧ Real.log 100 < 19 / 4 := by
  constructor
  · rw [← Real.log_exp 4]
    refine Real.log_lt_log (Real.exp_pos 4) ?_
    have h_neg : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
      have h := Real.add_one_le_exp (-1 / 4 : ℝ)
      norm_num at h ⊢; exact h
    have h_pos_ub : Real.exp (1 / 4) ≤ 4 / 3 := by
      have hneg' : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        simpa only [neg_div] using h_neg
      rw [show (1 / 4 : ℝ) = -(-(1 / 4 : ℝ)) by ring, Real.exp_neg]
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hneg'
      norm_num at h
      exact h
    have hpow16 : (Real.exp (1 / 4)) ^ 16 ≤ (4 / 3 : ℝ) ^ 16 := by gcongr
    rw [← Real.exp_nat_mul] at hpow16
    have hexp4 : Real.exp ((16 : ℕ) * (1 / 4 : ℝ)) = Real.exp 4 := by norm_num
    rw [hexp4] at hpow16
    exact hpow16.trans_lt (by norm_num)
  · rw [← Real.log_exp (19 / 4)]
    refine Real.log_lt_log (by norm_num) ?_
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 32) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hsum
    have h8 : (1 + (19 / 32 : ℝ) + (19 / 32) ^ 2 / 2 + (19 / 32) ^ 3 / 6) ^ 8 ≤
        (Real.exp (19 / 32)) ^ 8 := by gcongr; norm_num at hsum; linarith
    rw [← Real.exp_nat_mul] at h8; norm_num at h8 ⊢; linarith

/-- Concrete strict lifting witness at $\beta = 1 / 100$ with $c_0 = 2\sqrt{\beta \log(1/\beta)}$
and $\nu_0 = \frac{3}{2}\sqrt{\log(1/\beta)}$, establishing an interior global minimizer strictly
below the plain RDT bound at $\beta = 1 / 100$. -/
theorem exists_liftedSquareObjective_lt_plain_one_div_100 :
    let β : ℝ := 1 / 100
    ∃ c₀ > 0, ∃ ν₀ : ℝ,
      (1 / β) * liftedSquareObjective c₀ ν₀ β <
        √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) := by
  intro β
  set L : ℝ := Real.log (1 / β)
  obtain ⟨hL_lb, hL_ub⟩ := log_100_bounds
  rw [← show L = Real.log 100 by dsimp only [L, β]; norm_num] at hL_lb hL_ub
  have hβ₀ : 0 < β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  set c₀ : ℝ := 2 * √(β * L)
  set ν₀ : ℝ := (3 / 2) * √L
  refine ⟨c₀, mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hβ₀ (by linarith))), ν₀, ?_⟩
  have hub := liftedSquareObjective_small_beta_test_ub hβ₀ hβ₁
  have hsL_lb : 2 < √L := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsL_ub : √L < 11 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hsβ : √β = 1 / 10 := by
    dsimp only [β]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hub_49 : (1 / β) * liftedSquareObjective c₀ ν₀ β < 49 := by
    have hmul : (1 / β) * liftedSquareObjective c₀ ν₀ β ≤
        (1 / β) * (2 * √(β * L) + β / √(β * L)) :=
      mul_le_mul_of_nonneg_left hub (one_div_nonneg.mpr hβ₀.le)
    have hsimp : (1 / β) * (2 * √(β * L) + β / √(β * L)) = 20 * √L + 10 / √L := by
      rw [Real.sqrt_mul hβ₀.le, hsβ]; dsimp only [β]; field_simp [hsL_lb.ne']; ring
    rw [hsimp] at hmul
    have hinv : 10 / √L < 5 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hQ_gt : (1 : ℝ) / 100 < gaussianQ (11 / 5) := by
    have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (11 / 5)
    have hs2p : √(2 * Real.pi) < 51 / 20 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
    have hrad : √((11 / 5 : ℝ) ^ 2 + 4) < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hexp_lb : (679 / 800 : ℝ) ^ 16 ≤ Real.exp (-(11 / 5 : ℝ) ^ 2 / 2) := by
      have h1 : (679 / 800 : ℝ) ≤ Real.exp (-121 / 800) := by
        have h := Real.add_one_le_exp (-121 / 800 : ℝ)
        norm_num at h ⊢
        exact h
      have hpow : (Real.exp (-121 / 800)) ^ 16 = Real.exp (-(11 / 5 : ℝ) ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [← hpow]; gcongr
    have hpdf_lb : (679 / 800 : ℝ) ^ 16 * (20 / 51) < gaussianPDFReal 0 1 (11 / 5) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        show -((11 / 5 : ℝ) ^ 2 / 2) = -(11 / 5 : ℝ) ^ 2 / 2 by ring]
      have hsp := Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
      have hinv : (20 / 51 : ℝ) < (√(2 * Real.pi))⁻¹ :=
        (lt_inv_comm₀ (by norm_num) hsp).mpr (by linarith)
      nlinarith [Real.exp_pos (-(11 / 5 : ℝ) ^ 2 / 2)]
    have hden1 : 0 < Real.sqrt ((11 / 5 : ℝ) ^ 2 + 4) + 11 / 5 := by positivity
    have hlt_birn : 2 * ((679 / 800 : ℝ) ^ 16 * (20 / 51)) / (3 + 11 / 5) <
        2 * gaussianPDFReal 0 1 (11 / 5) / (Real.sqrt ((11 / 5 : ℝ) ^ 2 + 4) + 11 / 5) :=
      div_lt_div₀ (by linarith) (by linarith) (by positivity) hden1
    exact (by norm_num : (1 : ℝ) / 100 < 2 * ((679 / 800 : ℝ) ^ 16 * (20 / 51)) /
      (3 + 11 / 5)).trans (hlt_birn.trans hbirn)
  set x₀ : ℝ := √2 * Real.erfInv (1 - 2 * β)
  have hqx₀ : gaussianQ x₀ = β := (erfc_sqrt_two_mul_erfInv hβ₀ hβ₁).2.2
  have hx₀_gt : (11 / 5 : ℝ) < x₀ := by
    by_contra hle
    have hq_le := antitone_gaussianQ (not_lt.mp hle)
    rw [hqx₀] at hq_le; norm_num [β] at hq_le hQ_gt; linarith
  have hmit := gaussianQ_le_mitrinovic (by linarith : 0 ≤ x₀)
  rw [hqx₀] at hmit
  have hrad_lb : (27 / 10 : ℝ) < Real.sqrt (x₀ ^ 2 + 8 / Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    have h8pi : (5 / 2 : ℝ) < 8 / Real.pi :=
      (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])
    nlinarith
  have hm := (le_div_iff₀ (by positivity : 0 < x₀ + Real.sqrt (x₀ ^ 2 + 8 / Real.pi))).mp hmit
  have hprod_gt : (49 : ℝ) * (β * √β) < 2 * gaussianPDFReal 0 1 x₀ := by
    dsimp only [β] at hm ⊢; rw [hsβ]; nlinarith
  rw [plain_eq_two_mul_pdf_div hβ₀]
  have hdiv_gt := (lt_div_iff₀ (mul_pos hβ₀ (Real.sqrt_pos.mpr hβ₀))).mpr hprod_gt
  exact hub_49.trans hdiv_gt

/-- **Boundary Stationary Root at the Plain Quantile**: for every $\beta \in (0, 1)$, the plain
quantile $\nu_0 = \sqrt{2}\,\mathrm{erfinv}(1 - 2\beta)$ satisfies the lifted stationary system
with $\hat{c}_3 = 0$, evaluating to the plain RDT bound rather than the lifted bound. -/
theorem plainQuantile_liftedSquareOptC₃_eq_zero {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    let ν₀ := √2 * Real.erfInv (1 - 2 * β)
    liftedSquareOptC₃ β ν₀ = 0 ∧
      IsLiftedStationaryPt β ν₀ (liftedSquareOptC₃ β ν₀) ∧
      (1 / β) * (liftedSquareOptC₃ β ν₀ + liftedSquareCoeffB β ν₀ + 2 * ν₀ * √β) =
        √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) := by
  intro ν₀
  obtain ⟨h1, h2, hq⟩ := erfc_sqrt_two_mul_erfInv hβ₀ hβ₁
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  have hlog : Real.log (TauCeti.Real.erfc (-√2 * ν₀ / 2) / (2 * (1 - β))) = 0 := by
    rw [h2, show 2 * (1 - β) / (2 * (1 - β)) = 1 by field_simp [h1β], Real.log_one]
  have hb_eq : liftedSquareCoeffB β ν₀ =
      √(2 / (Real.pi * β)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) - 2 * ν₀ * √β := by
    have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have harg_eq : -ν₀ / √2 = -√2 * ν₀ / 2 := by
      field_simp [hs2]; linear_combination -ν₀ * (Real.sq_sqrt zero_le_two).symm
    have hnu_sq : ν₀ ^ 2 / 2 = (Real.erfInv (1 - 2 * β)) ^ 2 := by
      dsimp only [ν₀]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
    rw [liftedSquareCoeffB_def, harg_eq, h2, show -(ν₀ ^ 2) / 2 = -(ν₀ ^ 2 / 2) by ring, hnu_sq]
    have hsπ : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ₀).ne'
    have hfront : 4 * (1 - β) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) /
        (√(2 * β * Real.pi) * (2 * (1 - β))) =
        √(2 / (Real.pi * β)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) := by
      rw [Real.sqrt_div zero_le_two, show 2 * β * Real.pi = β * (2 * Real.pi) by ring,
        Real.sqrt_mul hβ₀.le, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul zero_le_two]
      field_simp [h1β, hsβ, hs2, hsπ]
      rw [Real.sq_sqrt zero_le_two]
      ring
    rw [hfront]
    ring
  have hb_nonneg : 0 ≤ liftedSquareCoeffB β ν₀ := by
    have hp := plain_dual_formula hβ₀ hβ₁
    dsimp only at hp
    rw [hq, TauCeti.Probability.gaussianPDFReal_zero_one,
      show ν₀ ^ 2 / 2 = (Real.erfInv (1 - 2 * β)) ^ 2 by
        dsimp only [ν₀]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring] at hp
    have hb2 : liftedSquareCoeffB β ν₀ =
        (2 / √β) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) - ν₀ * β) := by
      rw [hb_eq]; linarith [hp]
    rw [hb2]
    refine mul_nonneg (by positivity) ?_
    have hmg := mul_gaussianQ_lt_gaussianPDFReal ν₀
    rw [hq, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(ν₀ ^ 2 / 2) = -(Real.erfInv (1 - 2 * β)) ^ 2 by
        dsimp only [ν₀]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring] at hmg
    linarith
  have hc₃0 : liftedSquareOptC₃ β ν₀ = 0 := by
    rw [liftedSquareOptC₃_def, hlog, mul_zero, add_zero, Real.sqrt_sq hb_nonneg]; ring
  refine ⟨hc₃0, ?_, ?_⟩
  · rw [hc₃0, isLiftedStationaryPt_def]
    simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, one_mul, sub_zero]
    rw [h1, h2]; field_simp [h1β]
  · rw [hc₃0, zero_add, hb_eq, sub_add_cancel, plain_dual_div_beta_eq hβ₀]

/-- Strict inequality at $\beta = 1 / 100$ showing that the plain quantile trivial root $\nu_0$
does not achieve the lifted bound `liftedRdtSquareBound (1 / 100)`. -/
theorem liftedRdtSquareBound_one_div_100_lt_plain_root :
    let β : ℝ := 1 / 100
    let ν₀ : ℝ := √2 * Real.erfInv (1 - 2 * β)
    liftedRdtSquareBound β <
      (1 / β) * (liftedSquareOptC₃ β ν₀ + liftedSquareCoeffB β ν₀ + 2 * ν₀ * √β) := by
  intro β ν₀
  have hβ₀ : 0 < β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  obtain ⟨-, -, hplain⟩ := plainQuantile_liftedSquareOptC₃_eq_zero hβ₀ hβ₁
  rw [hplain]
  exact (exists_isMinOn_liftedSquareObjective_of_lt_plain hβ₀ hβ₁
    exists_liftedSquareObjective_lt_plain_one_div_100).choose_spec.2.choose_spec.2.2.2.2

private lemma gamma_pos_of_pos {t : ℝ} (ht : 0 < t) :
    0 < t * (1 + TauCeti.Real.erf t) + Real.exp (-t ^ 2) / √Real.pi -
      (1 + TauCeti.Real.erf t) / √Real.pi := by
  let γ : ℝ → ℝ := fun u ↦
    u * (1 + TauCeti.Real.erf u) + Real.exp (-u ^ 2) / √Real.pi -
      (1 + TauCeti.Real.erf u) / √Real.pi
  have hdγ : ∀ u : ℝ, HasDerivAt γ
      (1 + TauCeti.Real.erf u - (2 / Real.pi) * Real.exp (-u ^ 2)) u := fun u ↦ by
    have h1erf := (TauCeti.Real.hasDerivAt_erf u).const_add 1
    have hterm2 : HasDerivAt (fun x ↦ Real.exp (-x ^ 2) / √Real.pi)
        ((-2 * u * Real.exp (-u ^ 2)) / √Real.pi) u :=
      ((((hasDerivAt_pow 2 u).fun_neg).exp).div_const √Real.pi).congr_deriv (by ring)
    refine (((hasDerivAt_id' u).fun_mul h1erf).fun_add hterm2 |>.fun_sub
      (h1erf.div_const √Real.pi)).congr_deriv ?_
    rw [show (2 / √Real.pi * Real.exp (-u ^ 2)) / √Real.pi =
      (2 / (√Real.pi * √Real.pi)) * Real.exp (-u ^ 2) by ring, Real.mul_self_sqrt Real.pi_pos.le]
    ring
  have hmono : StrictMonoOn γ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Differentiable.continuous fun u ↦ (hdγ u).differentiableAt).continuousOn fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hdγ u).deriv]
    have h2pi : (2 : ℝ) / Real.pi < 1 :=
      (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have herf_nn : 0 ≤ TauCeti.Real.erf u := TauCeti.Real.erf_nonneg hu.le
    have hexp_le : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    nlinarith [Real.exp_pos (-u ^ 2)]
  rw [← show γ 0 = 0 by simp [γ, TauCeti.Real.erf_zero]]
  exact hmono le_rfl ht.le ht

private lemma delta_pos_of_pos {t : ℝ} (ht : 0 < t) :
    0 < t ^ 2 + Real.log (1 + TauCeti.Real.erf t) - (2 / √Real.pi) * t := by
  let Δ : ℝ → ℝ := fun u ↦ u ^ 2 + Real.log (1 + TauCeti.Real.erf u) - (2 / √Real.pi) * u
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 < 1 + TauCeti.Real.erf u := fun u hu ↦ by
    linarith [TauCeti.Real.erf_nonneg hu]
  have hdΔ : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Δ
      (2 * (u * (1 + TauCeti.Real.erf u) + Real.exp (-u ^ 2) / √Real.pi -
        (1 + TauCeti.Real.erf u) / √Real.pi) / (1 + TauCeti.Real.erf u)) u := fun u hu ↦ by
    have h1e : 1 + TauCeti.Real.erf u ≠ 0 := (hpos u (Set.mem_Ioi.mp hu).le).ne'
    refine (((hasDerivAt_pow 2 u).fun_add (((TauCeti.Real.hasDerivAt_erf u).const_add 1).log
      h1e)).fun_sub ((hasDerivAt_id' u).const_mul (2 / √Real.pi))).congr_deriv ?_
    field_simp [h1e]; ring
  have hcont : ContinuousOn Δ (Set.Ici 0) := fun u hu ↦
    (((continuousAt_id.pow 2).add ((TauCeti.Real.continuous_erf.continuousAt.const_add 1).log
      (hpos u (Set.mem_Ici.mp hu)).ne')).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hmono : StrictMonoOn Δ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun u hu ↦ ?_
    rw [interior_Ici] at hu; rw [(hdΔ u hu).deriv]
    exact div_pos (mul_pos two_pos (gamma_pos_of_pos (Set.mem_Ioi.mp hu)))
      (hpos u (Set.mem_Ioi.mp hu).le)
  rw [← show Δ 0 = 0 by simp [Δ, TauCeti.Real.erf_zero, Real.log_one]]
  exact hmono le_rfl ht.le ht

private lemma H_pos_of_pos {t : ℝ} (ht : 0 < t) :
    0 < t ^ 2 + 2 * t * Real.exp (-t ^ 2) / (√Real.pi * TauCeti.Real.erfc (-t)) -
      Real.log (TauCeti.Real.erfc (-t)) := by
  let H : ℝ → ℝ := fun u ↦
    u ^ 2 + 2 * u * Real.exp (-u ^ 2) / (√Real.pi * TauCeti.Real.erfc (-u)) -
      Real.log (TauCeti.Real.erfc (-u))
  have hd_erfc_neg : ∀ u : ℝ,
      HasDerivAt (fun x ↦ TauCeti.Real.erfc (-x)) (2 / √Real.pi * Real.exp (-u ^ 2)) u :=
    fun u ↦ by
      refine ((TauCeti.Real.hasDerivAt_erfc (-u)).comp u
        (hasDerivAt_id' u).fun_neg).congr_deriv ?_
      simp only [neg_sq]; ring
  have hd_log : ∀ u : ℝ, HasDerivAt (fun x ↦ Real.log (TauCeti.Real.erfc (-x)))
      (2 * Real.exp (-u ^ 2) / (√Real.pi * TauCeti.Real.erfc (-u))) u := fun u ↦
    ((hd_erfc_neg u).log (TauCeti.Real.erfc_pos (-u)).ne').congr_deriv (by ring)
  have hd_g : ∀ u : ℝ, HasDerivAt
      (fun x ↦ 2 * Real.exp (-x ^ 2) / (√Real.pi * TauCeti.Real.erfc (-x)))
      (deriv^[2] (fun x ↦ Real.log (TauCeti.Real.erfc x)) (-u)) u := fun u ↦ by
    have hd1 : HasDerivAt (deriv (fun x ↦ Real.log (TauCeti.Real.erfc x)))
        (deriv^[2] (fun x ↦ Real.log (TauCeti.Real.erfc x)) (-u)) (-u) := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      have hdiff : Differentiable ℝ (deriv (fun x ↦ Real.log (TauCeti.Real.erfc x))) :=
        TauCeti.Real.contDiff_log_erfc.differentiable_deriv_two
      exact (hdiff (-u)).hasDerivAt
    have hcomp := (hd1.comp u (hasDerivAt_id' u).fun_neg).neg
    have hfun : (fun x ↦ -(deriv (fun y ↦ Real.log (TauCeti.Real.erfc y)) (-x))) =
        fun x ↦ 2 * Real.exp (-x ^ 2) / (√Real.pi * TauCeti.Real.erfc (-x)) := by
      ext x; rw [TauCeti.Real.deriv_log_erfc, neg_sq]; ring
    rw [← hfun]
    exact hcomp.congr_deriv (by ring)
  have hdH : ∀ u : ℝ, HasDerivAt H
      (u * (2 + deriv^[2] (fun x ↦ Real.log (TauCeti.Real.erfc x)) (-u))) u := fun u ↦ by
    have hd_prod : HasDerivAt
        (fun x ↦ 2 * x * Real.exp (-x ^ 2) / (√Real.pi * TauCeti.Real.erfc (-x)))
        (1 * (2 * Real.exp (-u ^ 2) / (√Real.pi * TauCeti.Real.erfc (-u))) +
          u * deriv^[2] (fun x ↦ Real.log (TauCeti.Real.erfc x)) (-u)) u := by
      have heq : (fun x : ℝ ↦ x * (2 * Real.exp (-x ^ 2) / (√Real.pi * TauCeti.Real.erfc (-x)))) =
          fun x ↦ 2 * x * Real.exp (-x ^ 2) / (√Real.pi * TauCeti.Real.erfc (-x)) := by ext x; ring
      rw [← heq]; exact (hasDerivAt_id' u).fun_mul (hd_g u)
    exact (((hasDerivAt_pow 2 u).fun_add hd_prod).fun_sub (hd_log u)).congr_deriv (by ring)
  have hmono : StrictMonoOn H (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Differentiable.continuous fun u ↦ (hdH u).differentiableAt).continuousOn fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hdH u).deriv]
    exact mul_pos hu (by linarith [TauCeti.Real.neg_two_lt_deriv2_log_erfc (-u)])
  have hH0 : H 0 = 0 := by
    dsimp only [H]
    rw [zero_pow two_ne_zero, mul_zero, zero_mul, zero_div, add_zero, zero_sub, neg_zero,
      TauCeti.Real.erfc_zero, Real.log_one]
    norm_num
  rw [← hH0]
  have hmem0 : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  have hmemt : t ∈ Set.Ici 0 := ht.le
  exact hmono hmem0 hmemt ht

/-- At $\beta = 1 / 2$, the unique $\nu$-minimizer is `liftedOptNu c₃ (1 / 2) = c₃ / √2` for
every $c_3 \in \mathbb{R}$. -/
theorem liftedOptNu_one_half (c₃ : ℝ) : liftedOptNu c₃ (1 / 2) = c₃ / √2 := by
  have hs : √(1 / 2 : ℝ) = (√2)⁻¹ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  symm
  rw [← isLiftedStationaryPt_iff_eq_liftedOptNu (by norm_num) (by norm_num),
    isLiftedStationaryPt_iff_millsRatio (by norm_num) (by norm_num), hs, div_inv_eq_mul,
    show c₃ / √2 - c₃ * √2 = -(c₃ / √2) by
      field_simp [hs2]; linear_combination c₃ * (Real.sq_sqrt zero_le_two).symm,
    div_self (millsRatio_ne_zero _)]
  norm_num

/-- **Strict Interior Objective Gap at $\beta = 1 / 2$**: for every $c_3 > 0$ and
$\nu \in \mathbb{R}$, the rescaled lifted objective $(1 / (1 / 2)) f^{(2)}(c_3, \nu; 1 / 2)$
strictly exceeds $4 / \sqrt{\pi}$. -/
theorem liftedSquareObjective_one_half_gt {c₃ : ℝ} (hc₃ : 0 < c₃) (ν : ℝ) :
    4 / √Real.pi < (1 / (1 / 2 : ℝ)) * liftedSquareObjective c₃ ν (1 / 2) := by
  have hopt : liftedSquareObjective c₃ (c₃ / √2) (1 / 2) ≤ liftedSquareObjective c₃ ν (1 / 2) := by
    rw [← liftedOptNu_one_half c₃]
    exact isMinOn_liftedSquareObjective_liftedOptNu hc₃ (by norm_num) (by norm_num) (Set.mem_univ ν)
  set t : ℝ := c₃ / 2
  have ht : 0 < t := half_pos hc₃
  have hs : √(1 / 2 : ℝ) = (√2)⁻¹ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hI_eq : liftedDualIntegral c₃ (c₃ / √2) (1 / 2) = 1 + TauCeti.Real.erf t := by
    rw [← liftedOptNu_one_half c₃, liftedDualIntegral_liftedOptNu (by norm_num) (by norm_num),
      liftedOptNu_one_half, show -√2 * (c₃ / √2) / 2 = -t by dsimp only [t]; field_simp [hs2],
      show 2 * (1 - (1 / 2 : ℝ)) = 1 by norm_num, div_one, TauCeti.Real.erfc_neg,
      TauCeti.Real.erfc_def]
    ring
  have hobj_eq : (1 / (1 / 2 : ℝ)) * liftedSquareObjective c₃ (c₃ / √2) (1 / 2) =
      2 * (t ^ 2 + Real.log (1 + TauCeti.Real.erf t)) / t := by
    have hterm : 2 * (c₃ / √2) * (√2)⁻¹ = c₃ := by
      field_simp [hs2]; exact (Real.sq_sqrt zero_le_two).symm
    rw [liftedSquareObjective_def, hI_eq, hs, hterm, show c₃ = 2 * t by dsimp only [t]; ring]
    field_simp [ht.ne']; ring
  have hlt : 4 / √Real.pi < 2 * (t ^ 2 + Real.log (1 + TauCeti.Real.erf t)) / t := by
    rw [lt_div_iff₀ ht]
    have hdelta := delta_pos_of_pos ht
    have h4 : (4 : ℝ) / √Real.pi * t = 2 * ((2 / √Real.pi) * t) := by ring
    linarith
  rw [← hobj_eq] at hlt
  have hle : (1 / (1 / 2 : ℝ)) * liftedSquareObjective c₃ (c₃ / √2) (1 / 2) ≤
      (1 / (1 / 2 : ℝ)) * liftedSquareObjective c₃ ν (1 / 2) :=
    mul_le_mul_of_nonneg_left hopt (by norm_num)
  exact hlt.trans_le hle

/-- At $\beta = 1 / 2$, `liftedRdtSquareBound (1 / 2) = 4 / √π`. -/
theorem liftedRdtSquareBound_one_half : liftedRdtSquareBound (1 / 2) = 4 / √Real.pi := by
  have hub := liftedRdtSquareBound_le_plain (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hub_eq : √(2 / (Real.pi * (1 / 2 : ℝ) ^ 3)) *
      Real.exp (-(Real.erfInv (1 - 2 * (1 / 2 : ℝ))) ^ 2) = 4 / √Real.pi := by
    rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, Real.erfInv_zero,
      show -(0 : ℝ) ^ 2 = 0 by ring, Real.exp_zero, mul_one,
      show (2 : ℝ) / (Real.pi * (1 / 2 : ℝ) ^ 3) = 16 / Real.pi by ring,
      Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hub_eq] at hub
  refine le_antisymm hub ?_
  rw [liftedRdtSquareBound_def]
  have hle : 2 / √Real.pi ≤ sInf ((fun p : ℝ × ℝ ↦ liftedSquareObjective p.1 p.2 (1 / 2)) ''
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
    refine le_csInf ⟨_, ⟨(1, 0), ⟨one_pos, trivial⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨c₃, ν⟩, ⟨hc₃, -⟩, rfl⟩
    have hgt := liftedSquareObjective_one_half_gt hc₃ ν
    rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num] at hgt
    have h2 : 2 / √Real.pi < liftedSquareObjective c₃ ν (1 / 2) := by
      have h4 : (4 : ℝ) / √Real.pi = 2 * (2 / √Real.pi) := by ring
      linarith
    exact h2.le
  have hmul : (1 / (1 / 2 : ℝ)) * (2 / √Real.pi) ≤
      (1 / (1 / 2 : ℝ)) * sInf ((fun p : ℝ × ℝ ↦ liftedSquareObjective p.1 p.2 (1 / 2)) ''
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :=
    mul_le_mul_of_nonneg_left hle (by norm_num)
  have h1 : (1 / (1 / 2 : ℝ)) * (2 / √Real.pi) = 4 / √Real.pi := by ring
  linarith [hmul, h1]

/-- **Non-existence of a Strictly Positive Stationary Solution at $\beta = 1 / 2$**: no
$\nu \in \mathbb{R}$ satisfies $0 < \hat{c}_3(1 / 2, \nu)$ together with
`IsLiftedStationaryPt (1 / 2) ν (liftedSquareOptC₃ (1 / 2) ν)`. -/
theorem not_exists_pos_liftedSquareOptC₃_one_half :
    ¬ ∃ ν : ℝ, 0 < liftedSquareOptC₃ (1 / 2) ν ∧
      IsLiftedStationaryPt (1 / 2) ν (liftedSquareOptC₃ (1 / 2) ν) := by
  rintro ⟨ν, hc₃_pos, hstat⟩
  set c₃ := liftedSquareOptC₃ (1 / 2) ν
  have hnu_eq : ν = c₃ / √2 := by
    rw [isLiftedStationaryPt_iff_eq_liftedOptNu (by norm_num) (by norm_num)] at hstat
    exact hstat.trans (liftedOptNu_one_half c₃)
  set t : ℝ := c₃ / 2
  have ht : 0 < t := half_pos hc₃_pos
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have harg : -√2 * ν / 2 = -t := by rw [hnu_eq]; dsimp only [t]; field_simp [hs2]
  have harg2 : -ν / √2 = -t := by
    rw [hnu_eq, neg_div, div_div, Real.mul_self_sqrt zero_le_two]
  have hL_eq : Real.log (TauCeti.Real.erfc (-√2 * ν / 2) / (2 * (1 - (1 / 2 : ℝ)))) =
      Real.log (TauCeti.Real.erfc (-t)) := by
    rw [harg, show 2 * (1 - (1 / 2 : ℝ)) = 1 by norm_num, div_one]
  have hb_eq : liftedSquareCoeffB (1 / 2) ν =
      2 * Real.exp (-t ^ 2) / (√Real.pi * TauCeti.Real.erfc (-t)) - 2 * t := by
    rw [liftedSquareCoeffB_def, harg2]
    have h1 : 4 * (1 - (1 / 2 : ℝ)) = 2 := by norm_num
    have h2 : √(2 * (1 / 2 : ℝ) * Real.pi) = √Real.pi := by ring_nf
    have h3 : ν ^ 2 / 2 = t ^ 2 := by
      rw [hnu_eq, div_pow, Real.sq_sqrt zero_le_two]; dsimp only [t]; ring
    have h4 : 2 * √(1 / 2 : ℝ) * ν = 2 * t := by
      rw [hnu_eq, Real.sqrt_div zero_le_one, Real.sqrt_one]
      dsimp only [t]; field_simp [hs2]; exact (Real.sq_sqrt zero_le_two).symm
    rw [h1, h2, h4, show -(ν ^ 2) / 2 = -(ν ^ 2 / 2) by ring, h3]
  set L := Real.log (TauCeti.Real.erfc (-t))
  set b := liftedSquareCoeffB (1 / 2) ν
  have hL_nn : 0 ≤ L := Real.log_nonneg (by
    have h1 : 1 ≤ TauCeti.Real.erfc (-t) := by
      rw [TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def]
      linarith [TauCeti.Real.erf_nonneg ht.le]
    exact h1)
  have hrad : √(b ^ 2 + 12 * L) = 3 * c₃ + b := by
    change √(b ^ 2 + 12 * Real.log (TauCeti.Real.erfc (-t))) =
      3 * liftedSquareOptC₃ (1 / 2) ν + b
    rw [liftedSquareOptC₃_def, hL_eq]; dsimp only [b, L]; ring
  have hsq : (3 * c₃ + b) ^ 2 = b ^ 2 + 12 * L := by rw [← hrad, Real.sq_sqrt (by positivity)]
  have hquad : 3 * (2 * t) ^ 2 + 2 * (2 * Real.exp (-t ^ 2) / (√Real.pi * TauCeti.Real.erfc (-t)) -
      2 * t) * (2 * t) - 4 * Real.log (TauCeti.Real.erfc (-t)) = 0 := by
    have h1 : 3 * c₃ ^ 2 + 2 * b * c₃ - 4 * L = 0 := by linarith
    have h2 : c₃ = 2 * t := by dsimp only [t]; ring
    rw [h2, show b = 2 * Real.exp (-t ^ 2) / (√Real.pi * TauCeti.Real.erfc (-t)) - 2 * t from
      hb_eq] at h1
    exact h1
  have hH := H_pos_of_pos ht
  have h4 : 4 * (t ^ 2 + 2 * t * Real.exp (-t ^ 2) / (√Real.pi * TauCeti.Real.erfc (-t)) -
      Real.log (TauCeti.Real.erfc (-t))) =
      3 * (2 * t) ^ 2 + 2 * (2 * Real.exp (-t ^ 2) / (√Real.pi * TauCeti.Real.erfc (-t)) -
      2 * t) * (2 * t) - 4 * Real.log (TauCeti.Real.erfc (-t)) := by ring
  linarith

/-! ### Part 4: Small-$\beta$ Asymptotics & Sublinear Scaling -/

private lemma lower_bound_case_one {β c₃ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 3) (hc₃ : 0 < c₃)
    (hle : liftedOptNu c₃ β - c₃ / √β ≤ 0) :
    2 * √((1 / β) * Real.log ((1 - β) / (2 * β))) ≤
      (1 / β) * liftedSquareObjective c₃ (liftedOptNu c₃ β) β := by
  set y : ℝ := liftedOptNu c₃ β; set x : ℝ := c₃ / √β
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ₀
  have hx : 0 < x := div_pos hc₃ hsβ
  have hstat := isLiftedStationaryPt_liftedOptNu hβ₀ (by linarith) c₃
  rw [isLiftedStationaryPt_def] at hstat
  have hq_stat : Real.exp (-c₃ * (2 * y - c₃ / √β) / (2 * √β)) * gaussianQ (y - x) =
      β * gaussianQ (-y) / (1 - β) := by
    rw [← erfc_sqrt_two_mul_div_two (y - x), ← erfc_neg_sqrt_two_mul_div_two y]
    dsimp only [x, y]
    have hmul : Real.exp (-c₃ * (2 * liftedOptNu c₃ β - c₃ / √β) / (2 * √β)) *
        TauCeti.Real.erfc (√2 * (liftedOptNu c₃ β - c₃ / √β) / 2) =
        β * TauCeti.Real.erfc (-√2 * liftedOptNu c₃ β / 2) / (1 - β) := hstat
    have hdiv := congrArg (· / 2) hmul
    rw [mul_div_assoc] at hdiv
    rw [hdiv]
    ring
  have hq_ge : 1 / 2 ≤ gaussianQ (y - x) := by rw [← gaussianQ_zero]; exact antitone_gaussianQ hle
  have hexp_le : Real.exp (-c₃ * (2 * y - c₃ / √β) / (2 * √β)) ≤ 2 * β / (1 - β) := by
    have h1β : 0 < 1 - β := by linarith
    have hmul : (1 / 2 : ℝ) * Real.exp (-c₃ * (2 * y - c₃ / √β) / (2 * √β)) ≤
        Real.exp (-c₃ * (2 * y - c₃ / √β) / (2 * √β)) * gaussianQ (y - x) :=
      by nlinarith [(Real.exp_pos (-c₃ * (2 * y - c₃ / √β) / (2 * √β))).le]
    have hrhs_le : β * gaussianQ (-y) / (1 - β) ≤ β / (1 - β) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (gaussianQ_lt_one (-y)).le hβ₀.le)
        h1β.le).trans_eq (by ring)
    have hcomb : (1 / 2 : ℝ) * Real.exp (-c₃ * (2 * y - c₃ / √β) / (2 * √β)) ≤ β / (1 - β) :=
      hmul.trans (hq_stat.le.trans hrhs_le)
    rw [le_div_iff₀ h1β]
    have hcomb2 := mul_le_mul_of_nonneg_right hcomb h1β.le
    rw [div_mul_cancel₀ _ h1β.ne'] at hcomb2
    linarith
  set M : ℝ := Real.log ((1 - β) / (2 * β))
  have hM_pos : 0 < M := Real.log_pos (by rw [one_lt_div (by positivity)]; linarith)
  have hlog_exp : -(x * y - x ^ 2 / 2) ≤ -M := by
    have heq : -c₃ * (2 * y - c₃ / √β) / (2 * √β) = -(x * y - x ^ 2 / 2) := by
      dsimp only [x]; field_simp [hsβ.ne']
    rw [heq] at hexp_le
    rw [← Real.log_exp (-(x * y - x ^ 2 / 2)), ← Real.log_inv ((1 - β) / (2 * β)), inv_div]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hy_ge : 2 * M / x + x ≤ 2 * y := by
    have h1 : M / x + x / 2 ≤ y := by
      have hmul : (M / x + x / 2) * x = M + x ^ 2 / 2 := by
        rw [add_mul, div_mul_cancel₀ _ hx.ne', sq, mul_div_assoc]; ring
      have h2 : M + x ^ 2 / 2 ≤ y * x := by linarith
      exact (mul_le_mul_iff_left₀ hx).mp (hmul.symm ▸ h2)
    have hmul2 : 2 * M / x + x = 2 * (M / x + x / 2) := by ring
    linarith
  have hamgm : 2 * √M ≤ -x / 2 + 2 * y := by
    have hsq : 0 ≤ (√(2 * M / x) - √(x / 2)) ^ 2 := sq_nonneg _
    have hmul : 2 * √M = 2 * (√(2 * M / x) * √(x / 2)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hx.ne']
    have hs1 := Real.sq_sqrt (by positivity : 0 ≤ 2 * M / x)
    have hs2 := Real.sq_sqrt (by positivity : 0 ≤ x / 2)
    nlinarith
  have hobj_ge : (-x / 2 + 2 * y) / √β ≤ (1 / β) * liftedSquareObjective c₃ y β := by
    rw [liftedSquareObjective_def]
    have hlogI := Real.log_nonneg (one_le_liftedDualIntegral hc₃.le hβ₀ y)
    have hlog_term : 0 ≤ (2 / c₃) * Real.log (liftedDualIntegral c₃ y β) :=
      mul_nonneg (div_nonneg zero_le_two hc₃.le) hlogI
    have halg : (1 / β) * (-c₃ / 2 + 2 * y * √β) = (-x / 2 + 2 * y) / √β := by
      rw [show c₃ = x * √β by dsimp only [x]; field_simp [hsβ.ne']]
      have h1 : (1 / β) * (-(x * √β) / 2 + 2 * y * √β) = (-x / 2 + 2 * y) * (√β / β) := by ring
      rw [h1, Real.sqrt_div_self']; ring
    nlinarith [one_div_pos.mpr hβ₀]
  rw [show 2 * √((1 / β) * M) = (2 * √M) / √β by
    rw [Real.sqrt_mul (one_div_nonneg.mpr hβ₀.le), Real.sqrt_div zero_le_one, Real.sqrt_one]; ring]
  exact (div_le_div_of_nonneg_right hamgm hsβ.le).trans hobj_ge

private lemma lower_bound_case_two_nu_bound {β c₃ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2)
    (hc₃ : 0 < c₃) (hgt : 0 < liftedOptNu c₃ β - c₃ / √β) :
    let y := liftedOptNu c₃ β
    0 < y ∧
      (1 + 1 / 10 : ℝ) * (y ^ 2 / 2) >
        Real.log ((1 - β) / β) +
          Real.log ((1 / 10 : ℝ) / 2 * Real.exp (-3 * (1 / 10) / 2) * √(2 / Real.pi)) := by
  intro y
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ₀
  have hxc : c₃ / √β < y := sub_pos.mp hgt
  have hy_pos : 0 < y := lt_trans (div_pos hc₃ hsβ) hxc
  refine ⟨hy_pos, ?_⟩
  have hstat := isLiftedStationaryPt_liftedOptNu hβ₀ (by linarith) c₃
  rw [isLiftedStationaryPt_def] at hstat
  have hq_stat : Real.exp (-c₃ * (2 * y - c₃ / √β) / (2 * √β)) * gaussianQ (y - c₃ / √β) =
      β * gaussianQ (-y) / (1 - β) := by
    rw [← erfc_sqrt_two_mul_div_two (y - c₃ / √β), ← erfc_neg_sqrt_two_mul_div_two y]
    dsimp only [y]
    have hmul : Real.exp (-c₃ * (2 * liftedOptNu c₃ β - c₃ / √β) / (2 * √β)) *
        TauCeti.Real.erfc (√2 * (liftedOptNu c₃ β - c₃ / √β) / 2) =
        β * TauCeti.Real.erfc (-√2 * liftedOptNu c₃ β / 2) / (1 - β) := hstat
    have hdiv := congrArg (· / 2) hmul
    rw [mul_div_assoc] at hdiv
    rw [hdiv]
    ring
  have hmul := mul_lt_mul_of_pos_left
    (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (y - c₃ / √β))
    (Real.exp_pos (-c₃ * (2 * y - c₃ / √β) / (2 * √β)))
  rw [mul_div_assoc', ← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc,
    exp_lifted_mul_pdf_eq hβ₀] at hmul
  have hden_le : Real.sqrt ((y - c₃ / √β) ^ 2 + 4) + (y - c₃ / √β) ≤ Real.sqrt (y ^ 2 + 4) + y := by
    have hsq : (y - c₃ / √β) ^ 2 ≤ y ^ 2 := by
      have h1 : 0 < y - c₃ / √β := hgt
      nlinarith [div_pos hc₃ hsβ, hy_pos]
    exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (by linarith [div_pos hc₃ hsβ])
  have hq_le : Real.exp (-c₃ * (2 * y - c₃ / √β) / (2 * √β)) * gaussianQ (y - c₃ / √β) ≤
      β / (1 - β) := by
    rw [hq_stat]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (gaussianQ_lt_one (-y)).le hβ₀.le)
      (by linarith)).trans_eq (by ring)
  have hbirn_y : 2 * gaussianPDFReal 0 1 y / (Real.sqrt (y ^ 2 + 4) + y) < β / (1 - β) :=
    (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 y))
      (by positivity) hden_le).trans_lt (hmul.trans_le hq_le)
  have htail := birnbaum_log_tail_bound (div_pos hβ₀ (by linarith)) hbirn_y
    (by norm_num : (0 : ℝ) < 1 / 10)
  rwa [one_div_div] at htail

private lemma lower_bound_case_two {β c₃ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) (hc₃ : 0 < c₃)
    (hgt : 0 < liftedOptNu c₃ β - c₃ / √β)
    (hL_large :
      -Real.log ((1 / 10 : ℝ) / 2 * Real.exp (-3 * (1 / 10) / 2) * √(2 / Real.pi)) -
          Real.log (1 - β) ≤
        (1 / 90 : ℝ) * Real.log (1 / β)) :
    2 * √((1 / β) * Real.log (1 / β)) ≤
      (1 / β) * liftedSquareObjective c₃ (liftedOptNu c₃ β) β := by
  set y : ℝ := liftedOptNu c₃ β; set x : ℝ := c₃ / √β
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ₀
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨hy_pos, hlog⟩ := lower_bound_case_two_nu_bound hβ₀ hβ₁ hc₃ hgt
  rw [show (1 - β) / β = (1 - β) * (1 / β) by ring,
    Real.log_mul h1β.ne' (one_div_pos.mpr hβ₀).ne'] at hlog
  have hy_lb : √((178 / 99 : ℝ) * Real.log (1 / β)) < y := by
    have hsq : (178 / 99 : ℝ) * Real.log (1 / β) < y ^ 2 := by
      set C0 : ℝ := Real.log ((1 / 10 : ℝ) / 2 * Real.exp (-3 * (1 / 10) / 2) * √(2 / Real.pi))
      have hL_large' : -C0 - Real.log (1 - β) ≤ (1 / 90 : ℝ) * Real.log (1 / β) := hL_large
      have hlog' : Real.log (1 - β) + Real.log (1 / β) + C0 < (1 + 1 / 10 : ℝ) * (y ^ 2 / 2) :=
        hlog
      have h_comb : (89 / 90 : ℝ) * Real.log (1 / β) < (11 / 10 : ℝ) * (y ^ 2 / 2) := by
        linarith
      linarith
    exact (Real.sqrt_lt' hy_pos).mpr hsq
  have hobj_ge : (3 / 2) * y / √β ≤ (1 / β) * liftedSquareObjective c₃ y β := by
    rw [liftedSquareObjective_def]
    have hlogI := Real.log_nonneg (one_le_liftedDualIntegral hc₃.le hβ₀ y)
    have hlog_term : 0 ≤ (2 / c₃) * Real.log (liftedDualIntegral c₃ y β) :=
      mul_nonneg (div_nonneg zero_le_two hc₃.le) hlogI
    have halg : (1 / β) * (-c₃ / 2 + 2 * y * √β) = (-x / 2 + 2 * y) / √β := by
      rw [show c₃ = x * √β by dsimp only [x]; field_simp [hsβ.ne']]
      have h1 : (1 / β) * (-(x * √β) / 2 + 2 * y * √β) = (-x / 2 + 2 * y) * (√β / β) := by ring
      rw [h1, Real.sqrt_div_self']; ring
    have h32 : (3 / 2) * y / √β ≤ (-x / 2 + 2 * y) / √β :=
      div_le_div_of_nonneg_right (by linarith [sub_pos.mp hgt]) hsβ.le
    nlinarith [one_div_pos.mpr hβ₀]
  have hcoef : (2 : ℝ) ≤ (3 / 2) * √(178 / 99) := by
    have h2eq : (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3eq : (3 / 2 : ℝ) * √(178 / 99) = √((9 / 4) * (178 / 99)) := by
      rw [Real.sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    calc (2 : ℝ) = √4 := h2eq
      _ ≤ √((9 / 4) * (178 / 99)) := Real.sqrt_le_sqrt (by norm_num)
      _ = (3 / 2 : ℝ) * √(178 / 99) := h3eq.symm
  have hsqrt_eq : √((178 / 99 : ℝ) * Real.log (1 / β)) / √β =
      √(178 / 99) * √((1 / β) * Real.log (1 / β)) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (one_div_nonneg.mpr hβ₀.le),
      Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  calc 2 * √((1 / β) * Real.log (1 / β))
      ≤ (3 / 2) * √(178 / 99) * √((1 / β) * Real.log (1 / β)) :=
          mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
    _ = (3 / 2) * (√((178 / 99 : ℝ) * Real.log (1 / β)) / √β) := by rw [hsqrt_eq]; ring
    _ ≤ (3 / 2) * y / √β := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hsβ.le
    _ ≤ (1 / β) * liftedSquareObjective c₃ y β := hobj_ge

/-- **Small-$\beta$ Asymptotic Limit of the Lifted Square Bound**:
$\mathrm{liftedRdtSquareBound}(\beta) / \bigl(2 \sqrt{(1 / \beta) \log(1 / \beta)}\bigr) \to 1$
as $\beta \to 0^+$. -/
theorem tendsto_liftedRdtSquareBound_div_atZero :
    Filter.Tendsto
      (fun β : ℝ ↦ liftedRdtSquareBound β / (2 * √((1 / β) * Real.log (1 / β))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  set C₂ : ℝ := -Real.log ((1 / 10 : ℝ) / 2 * Real.exp (-3 * (1 / 10) / 2) * √(2 / Real.pi))
  have hL_top := tendsto_log_one_div_atZero
  have h_up : Tendsto (fun β : ℝ ↦ 1 + 1 / (2 * Real.log (1 / β))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos hL_top))
  have h_low : Tendsto
      (fun β : ℝ ↦ √(Real.log ((1 - β) / (2 * β)) / Real.log (1 / β))) (𝓝[>] 0) (𝓝 1) := by
    have hlog_div : Tendsto (fun β : ℝ ↦ Real.log ((1 - β) / (2 * β)) / Real.log (1 / β))
        (𝓝[>] 0) (𝓝 1) := by
      have hnum : Tendsto (fun β : ℝ ↦ Real.log ((1 - β) / 2)) (𝓝[>] 0) (𝓝 (Real.log (1 / 2))) := by
        have hcont : ContinuousAt (fun β : ℝ ↦ Real.log ((1 - β) / 2)) 0 :=
          ((continuousAt_const.sub continuousAt_id).div_const 2).log (by norm_num)
        have htend : Tendsto (fun β : ℝ ↦ Real.log ((1 - β) / 2)) (𝓝[>] 0)
            (𝓝 (Real.log ((1 - 0) / 2))) :=
          hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [sub_zero] at htend
      have hsum : Tendsto (fun β : ℝ ↦ Real.log ((1 - β) / 2) / Real.log (1 / β) + 1)
          (𝓝[>] 0) (𝓝 (0 + 1)) :=
        (hnum.div_atTop hL_top).add (tendsto_const_nhds (x := (1 : ℝ)))
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with β hβ
      have h1β2 : (1 - β) / 2 ≠ 0 := by linarith [hβ.2]
      have hlog_ne : Real.log (1 / β) ≠ 0 :=
        (Real.log_pos ((one_lt_div hβ.1).mpr (by linarith [hβ.2]))).ne'
      rw [show (1 - β) / (2 * β) = ((1 - β) / 2) * (1 / β) by ring,
        Real.log_mul h1β2 (one_div_pos.mpr hβ.1).ne', add_div, div_self hlog_ne]
    have hsqrt_eq : Tendsto (fun β : ℝ ↦ √(Real.log ((1 - β) / (2 * β)) / Real.log (1 / β)))
        (𝓝[>] 0) (𝓝 1) := by
      have h1 := (Real.continuous_sqrt.tendsto 1).comp hlog_div
      rw [Real.sqrt_one] at h1
      exact h1.congr fun _ ↦ rfl
    exact hsqrt_eq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_up ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3),
      hL_top.eventually_gt_atTop (max 1 (90 * (C₂ + 1)))] with β hβ hL_big
    have hβ0 : (0 : ℝ) < β := hβ.1
    have hβ13 : β < 1 / 3 := hβ.2
    have h1β_lt1 : 1 < 1 / β := (one_lt_div hβ0).mpr (by linarith)
    have hL_pos := Real.log_pos h1β_lt1
    have hL_90 : 90 * (C₂ + 1) < Real.log (1 / β) :=
      (le_max_right 1 (90 * (C₂ + 1))).trans_lt hL_big
    have h1β_ge : -1 ≤ Real.log (1 - β) := by
      have hexp_lt : Real.exp (-1) < 1 - β := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
        rw [← Real.exp_neg] at hi
        linarith
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-1)) hexp_lt.le
    have hL_large : C₂ - Real.log (1 - β) ≤ (1 / 90 : ℝ) * Real.log (1 / β) := by
      dsimp only [C₂] at hL_90 ⊢; linarith
    rw [le_div_iff₀ (by positivity : 0 < 2 * √((1 / β) * Real.log (1 / β))),
      liftedRdtSquareBound_def]
    have hle_sInf : min (2 * √((1 / β) * Real.log ((1 - β) / (2 * β))))
        (2 * √((1 / β) * Real.log (1 / β))) ≤
        (1 / β) * sInf ((fun p : ℝ × ℝ ↦ liftedSquareObjective p.1 p.2 β) ''
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
      rw [← mul_le_mul_iff_right₀ hβ0, ← mul_assoc, mul_one_div_cancel hβ0.ne', one_mul]
      refine le_csInf ⟨_, ⟨(1, 0), ⟨one_pos, trivial⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨c₃, ν⟩, ⟨hc₃, -⟩, rfl⟩
      have hopt := isMinOn_liftedSquareObjective_liftedOptNu hc₃ hβ0 (by linarith)
        (Set.mem_univ ν)
      have hmin_le : β * min (2 * √((1 / β) * Real.log ((1 - β) / (2 * β))))
          (2 * √((1 / β) * Real.log (1 / β))) ≤
          liftedSquareObjective c₃ (liftedOptNu c₃ β) β := by
        rw [← mul_le_mul_iff_right₀ (one_div_pos.mpr hβ0), ← mul_assoc,
          one_div_mul_cancel hβ0.ne', one_mul]
        rcases le_or_gt (liftedOptNu c₃ β - c₃ / √β) 0 with hle | hgt
        · exact (min_le_left _ _).trans (lower_bound_case_one hβ0 hβ13 hc₃ hle)
        · exact (min_le_right _ _).trans
            (lower_bound_case_two hβ0 (by linarith) hc₃ hgt hL_large)
      exact hmin_le.trans hopt
    have hM_nn : 0 ≤ Real.log ((1 - β) / (2 * β)) := by
      have hge1 : 1 ≤ (1 - β) / (2 * β) := by rw [one_le_div (by positivity)]; linarith
      exact Real.log_nonneg hge1
    have hM_le : Real.log ((1 - β) / (2 * β)) ≤ Real.log (1 / β) := by
      have hden : (0 : ℝ) < (1 - β) / (2 * β) := div_pos (by linarith) (mul_pos two_pos hβ0)
      have hdiv : (1 - β) / (2 * β) ≤ 1 / β :=
        (div_le_div_iff₀ (mul_pos two_pos hβ0) hβ0).mpr (by nlinarith)
      exact Real.log_le_log hden hdiv
    have h2 : √(Real.log ((1 - β) / (2 * β)) / Real.log (1 / β)) *
        (2 * √((1 / β) * Real.log (1 / β))) =
        2 * √((1 / β) * Real.log ((1 - β) / (2 * β))) := by
      rw [mul_left_comm, ← Real.sqrt_mul (div_nonneg hM_nn hL_pos.le)]
      congr 2; field_simp [hL_pos.ne']
    have hmin_eq : √(Real.log ((1 - β) / (2 * β)) / Real.log (1 / β)) *
        (2 * √((1 / β) * Real.log (1 / β))) ≤
        min (2 * √((1 / β) * Real.log ((1 - β) / (2 * β))))
          (2 * √((1 / β) * Real.log (1 / β))) := by
      rw [h2]; exact le_min le_rfl (by
        rw [← h2]
        have hpos_prod : 0 ≤ 2 * √((1 / β) * Real.log (1 / β)) := by positivity
        exact mul_le_of_le_one_left hpos_prod
          (Real.sqrt_le_one.mpr ((div_le_one hL_pos).mpr hM_le)))
    exact hmin_eq.trans hle_sInf
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with β hβ
    have hβ0 : (0 : ℝ) < β := hβ.1
    have hβ12 : β < 1 / 2 := hβ.2
    have h1β_lt1 : 1 < 1 / β := (one_lt_div hβ0).mpr (by linarith)
    have hL_pos := Real.log_pos h1β_lt1
    rw [div_le_iff₀ (by positivity : 0 < 2 * √((1 / β) * Real.log (1 / β))),
      liftedRdtSquareBound_def]
    set L : ℝ := Real.log (1 / β)
    have hmem : (2 * √(β * L), (3 / 2) * √L) ∈ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      ⟨mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hβ0 hL_pos)), trivial⟩
    have hsInf_le := (csInf_le (bddBelow_image_liftedSquareObjective hβ0 (by linarith))
      ⟨(2 * √(β * L), (3 / 2) * √L), hmem, rfl⟩).trans
      (liftedSquareObjective_small_beta_test_ub hβ0 (by linarith))
    refine (mul_le_mul_of_nonneg_left hsInf_le (by positivity)).trans_eq ?_
    have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ0
    have hsL : 0 < √L := Real.sqrt_pos.mpr hL_pos
    rw [Real.sqrt_mul (one_div_nonneg.mpr hβ0.le), Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul hβ0.le]
    dsimp only [L] at *
    field_simp [hβ0.ne', hsβ.ne', hsL.ne', hL_pos.ne']
    rw [Real.sq_sqrt hβ0.le, Real.sq_sqrt hL_pos.le]
    ring

/-- Sublinear scaling factorization
$2 \sqrt{\frac{n}{k} \log \frac{n}{k}} = 2 \sqrt{n} \sqrt{\frac{1}{k} (\log n - \log k)}$
for $n > 0$ and $k > 0$. -/
theorem liftedSublinearScaling_eq {n k : ℝ} (hn : 0 < n) (hk : 0 < k) :
    2 * √((n / k) * Real.log (n / k)) =
      2 * √n * √((1 / k) * (Real.log n - Real.log k)) := by
  rw [Real.log_div hn.ne' hk.ne', show (n / k) * (Real.log n - Real.log k) =
    n * ((1 / k) * (Real.log n - Real.log k)) by ring, Real.sqrt_mul hn.le]; ring

/-- Sublinear scaling asymptotic equivalence: when $k(n) > 0$ eventually and
$\log(k(n)) / \log(n) \to 0$ as $n \to \infty$,
$\frac{2\sqrt{n}\sqrt{\frac{1}{k(n)}(\log n - \log k(n))}}{2\sqrt{n}\sqrt{\frac{\log n}{k(n)}}}
\to 1$. -/
theorem tendsto_liftedSublinearScaling_div_of_tendsto_log_div {k : ℕ → ℝ}
    (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hk_log : Tendsto (fun n : ℕ ↦ Real.log (k n) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (2 * √(n : ℝ) * √((1 / k n) * (Real.log (n : ℝ) - Real.log (k n)))) /
        (2 * √(n : ℝ) * √(Real.log (n : ℝ) / k n))) atTop (𝓝 1) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hk_log
  rw [sub_zero] at hsub
  have hsqrt : Tendsto (fun n : ℕ ↦ √(1 - Real.log (k n) / Real.log (n : ℝ))) atTop (𝓝 1) := by
    have h1 := (Real.continuous_sqrt.tendsto 1).comp hsub
    rw [Real.sqrt_one] at h1
    exact h1.congr fun _ ↦ rfl
  refine hsqrt.congr' ?_
  filter_upwards [hk_pos, eventually_ge_atTop 2] with n hkn hn2
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hsq.ne'),
    ← Real.sqrt_div' _ (div_nonneg hlogn.le hkn.le)]
  congr 1; field_simp [hkn.ne', hlogn.ne']

/-- Constant-$k$ specialization of the sublinear scaling asymptotic equivalence for $k > 0$. -/
theorem tendsto_liftedSublinearScaling_div_const {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦
      (2 * √(n : ℝ) * √((1 / k) * (Real.log (n : ℝ) - Real.log k))) /
        (2 * √(n : ℝ) * √(Real.log (n : ℝ) / k))) atTop (𝓝 1) :=
  tendsto_liftedSublinearScaling_div_of_tendsto_log_div (Eventually.of_forall fun _ ↦ hk)
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

end Papers.arxiv_2609_18312

end
