module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2610_34447.Auxiliary
public import Papers.arxiv_2610_34447.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Basic Existence Theory (`arXiv:2610.34447`, §2.2)

This module formalizes Section 2.2 of Marius Müller, *An Alt-Caffarelli problem for elastic graphs*
(`arXiv:2610.34447`):

* `Papers.arxiv_2610_34447.infEnergy_le_min_theta_c0Sq`: for `θ, h > 0`,
  `inf_{𝒜_sym(h)} ℰ_θ ≤ min θ (c₀ ^ 2)`.
* `Papers.arxiv_2610_34447.infEnergy_le_smallHeight`: for `θ > 0`
  and `0 < h < 1`, `inf_{𝒜_sym(h)} ℰ_θ ≤ (θ + 16 / √5) * h ^ (1 / 3 : ℝ)`.
* `Papers.arxiv_2610_34447.integral_auxG_derivFun_eq_sub`,
  `Papers.arxiv_2610_34447.sq_auxG_derivFun_sub_le`, and
  `four_mul_auxG_abs_derivFun_sq_le_bendingEnergy`: Sobolev chain-rule FTC and Cauchy-Schwarz
  slope bounds for
  `G ∘ u'`.
* `Papers.arxiv_2610_34447.posMeasure_le_liminf_of_tendsto` and
  `Papers.arxiv_2610_34447.bendingEnergy_le_liminf_of_weak_and_c1_tendsto`: lower
  semicontinuity of the positivity measure and elastic bending energy along weakly convergent
  sequences in `W^{2,2}(0, 1)`.
* `Papers.arxiv_2610_34447.exists_minimizer_of_infEnergy_lt_c0Sq`:
  if `θ, h > 0` and `inf_{𝒜_sym(h)} ℰ_θ < c₀ ^ 2`, then `ℰ_θ` attains its infimum in `𝒜_sym(h)`.
* `Papers.arxiv_2610_34447.exists_minimizer_of_lt_c0Sq`: if
  `0 < θ < c₀ ^ 2` and `h > 0`, then a minimizer exists.
* `Papers.arxiv_2610_34447.eq_constW22_of_gt_auxGInv` &
  `Papers.arxiv_2610_34447.exists_minimizer_of_small_height`: large-height constancy for
  `θ < c₀ ^ 2` and small-height existence for arbitrary `θ > 0`.

## Main declarations

* `Papers.arxiv_2610_34447.infEnergy_le_min_theta_c0Sq`
* `Papers.arxiv_2610_34447.infEnergy_le_smallHeight`
* `Papers.arxiv_2610_34447.integral_auxG_derivFun_eq_sub`
* `Papers.arxiv_2610_34447.sq_auxG_derivFun_sub_le`
* `Papers.arxiv_2610_34447.four_mul_auxG_abs_derivFun_sq_le_bendingEnergy`
* `Papers.arxiv_2610_34447.bendingEnergy_le_liminf_of_weak_and_c1_tendsto`
* `Papers.arxiv_2610_34447.exists_minimizer_of_infEnergy_lt_c0Sq`
* `Papers.arxiv_2610_34447.exists_minimizer_of_lt_c0Sq`
* `Papers.arxiv_2610_34447.eq_constW22_of_gt_auxGInv`
* `Papers.arxiv_2610_34447.exists_minimizer_of_small_height`

## Source correspondence

* `AltCaffarelliElastica.tex`, §2.2:
  *  (lines 341–372): `Papers.arxiv_2610_34447.infEnergy_le_min_theta_c0Sq`.
  *  (lines 376–399):
    `Papers.arxiv_2610_34447.infEnergy_le_smallHeight`.
  *  &  (lines 401–475):
    `Papers.arxiv_2610_34447.four_mul_auxG_abs_derivFun_sq_le_bendingEnergy`,
    `Papers.arxiv_2610_34447.bendingEnergy_le_liminf_of_weak_and_c1_tendsto`,
    `Papers.arxiv_2610_34447.exists_minimizer_of_infEnergy_lt_c0Sq`.
  *  (lines 477–486):
    `Papers.arxiv_2610_34447.exists_minimizer_of_lt_c0Sq`.
  * Remarks (lines 487–492): `Papers.arxiv_2610_34447.eq_constW22_of_gt_auxGInv`,
    `Papers.arxiv_2610_34447.exists_minimizer_of_small_height`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2610_34447

/-! ### Helper integrals and `c₀ ≤ 10 / 3` -/

private lemma one_add_sq_pos' (s : ℝ) : 0 < 1 + s ^ 2 := by positivity

private lemma integrable_elasticaIntegrand_Ioi :
    IntegrableOn (fun s : ℝ ↦ (1 + s ^ 2) ^ (-(5 / 4 : ℝ))) (Ioi (0 : ℝ)) volume := by
  have h1 : Integrable (fun s : ℝ ↦ (1 + ‖s‖ ^ 2) ^ (-(5 / 2 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 5 / 2)
      (by simp; norm_num)
  refine h1.integrableOn.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  simp only [Real.norm_eq_abs, sq_abs]
  norm_num

private lemma c0_le_ten_thirds : c0 ≤ 10 / 3 := by
  rw [c0_eq_two_mul_integral_Ioi]
  have hint : IntegrableOn (fun s : ℝ ↦ (1 + s ^ 2) ^ (-(5 / 4 : ℝ))) (Ioi (0 : ℝ)) volume :=
    integrable_elasticaIntegrand_Ioi
  have hsplit : (∫ s in Ioi (0 : ℝ), (1 + s ^ 2) ^ (-(5 / 4 : ℝ))) =
      (∫ s in Ioc (0 : ℝ) 1, (1 + s ^ 2) ^ (-(5 / 4 : ℝ))) +
        ∫ s in Ioi (1 : ℝ), (1 + s ^ 2) ^ (-(5 / 4 : ℝ)) := by
    have hu : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
      Set.disjoint_left.2 fun s hs1 hs2 ↦ hs2.not_ge hs1.2
    rw [← hu]
    exact setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
  have hpart1 : ∫ s in Ioc (0 : ℝ) 1, (1 + s ^ 2) ^ (-(5 / 4 : ℝ)) ≤ 1 := by
    have hle : ∫ s in Ioc (0 : ℝ) 1, (1 + s ^ 2) ^ (-(5 / 4 : ℝ)) ≤
        ∫ _s in Ioc (0 : ℝ) 1, (1 : ℝ) :=
      setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (C := (1 : ℝ)) (hs := by simp)) measurableSet_Ioc fun s _ ↦
          Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg s]) (by norm_num)
    simpa [measureReal_def] using hle
  have hpow_int : IntegrableOn (fun s : ℝ ↦ s ^ (-(5 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hpart2_int : ∫ s in Ioi (1 : ℝ), (s : ℝ) ^ (-(5 / 2 : ℝ)) = 2 / 3 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  have hpart2 : ∫ s in Ioi (1 : ℝ), (1 + s ^ 2) ^ (-(5 / 4 : ℝ)) ≤ 2 / 3 := by
    rw [← hpart2_int]
    refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi zero_le_one)) hpow_int
      measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_
    have hspos : 0 < s := zero_lt_one.trans hs
    have hpow_eq : s ^ (-(5 / 2 : ℝ)) = (s ^ 2) ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hspos.le]
      norm_num
    rw [hpow_eq]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hspos) (by linarith) (by norm_num)
  linarith

private lemma integral_rpow_neg_five_halves_le (a b : ℝ) :
    ∫ z in a..b, (1 + z ^ 2) ^ (-(5 / 2 : ℝ)) ≤ 4 / 3 := by
  let S : ℝ → ℝ := fun z ↦ z / Real.sqrt (1 + z ^ 2)
  let F : ℝ → ℝ := fun z ↦ S z - S z ^ 3 / 3
  have hS_deriv : ∀ z : ℝ, HasDerivAt S ((1 + z ^ 2) ^ (-(3 / 2 : ℝ))) z := by
    intro z
    have hpos : 0 < 1 + z ^ 2 := one_add_sq_pos' z
    have hsq_pos : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.2 hpos
    have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add 1
    have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
        (z / Real.sqrt (1 + z ^ 2)) z := by
      convert hd_inner.sqrt hpos.ne' using 1
      field_simp [hsq_pos.ne']
    refine ((hasDerivAt_id z).div hd_sqrt hsq_pos.ne').congr_deriv ?_
    dsimp only [id]
    have hsq : Real.sqrt (1 + z ^ 2) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt hpos.le
    have hnum : 1 * Real.sqrt (1 + z ^ 2) - z * (z / Real.sqrt (1 + z ^ 2)) =
        1 / Real.sqrt (1 + z ^ 2) := by
      field_simp [hsq_pos.ne']; linarith [hsq]
    rw [hnum, div_div, ← pow_succ', show (2 : ℕ) + 1 = 3 from rfl]
    have hrpow : Real.sqrt (1 + z ^ 2) ^ 3 = (1 + z ^ 2) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]; norm_num
    rw [hrpow, one_div, Real.rpow_neg hpos.le]
  have hF_deriv : ∀ z : ℝ, HasDerivAt F ((1 + z ^ 2) ^ (-(5 / 2 : ℝ))) z := by
    intro z
    have hpos : 0 < 1 + z ^ 2 := one_add_sq_pos' z
    have hsq : Real.sqrt (1 + z ^ 2) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt hpos.le
    refine ((hS_deriv z).sub (((hS_deriv z).pow 3).div_const 3)).congr_deriv ?_
    have hsub : 1 - S z ^ 2 = (1 + z ^ 2) ^ (-1 : ℝ) := by
      dsimp only [S]
      rw [div_pow, hsq, Real.rpow_neg_one]
      field_simp [hpos.ne']; ring
    calc
      (1 + z ^ 2) ^ (-(3 / 2 : ℝ)) - 3 * S z ^ 2 * (1 + z ^ 2) ^ (-(3 / 2 : ℝ)) / 3
          = (1 - S z ^ 2) * (1 + z ^ 2) ^ (-(3 / 2 : ℝ)) := by ring
      _ = (1 + z ^ 2) ^ (-1 : ℝ) * (1 + z ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [hsub]
      _ = (1 + z ^ 2) ^ (-(5 / 2 : ℝ)) := by rw [← Real.rpow_add hpos]; norm_num
  have hint_cont : Continuous (fun z : ℝ ↦ (1 + z ^ 2) ^ (-(5 / 2 : ℝ))) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const fun z ↦ Or.inl (one_add_sq_pos' z).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hF_deriv z)
    (hint_cont.intervalIntegrable a b)
  have hF_bound : ∀ z : ℝ, |F z| ≤ 2 / 3 := by
    intro z
    have hpos : 0 < 1 + z ^ 2 := one_add_sq_pos' z
    have hsq_pos : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.2 hpos
    have h1 : |S z| ≤ 1 := by
      rw [abs_div, abs_of_pos hsq_pos, div_le_one hsq_pos,
        Real.le_sqrt (abs_nonneg z) hpos.le, sq_abs]
      linarith
    rcases abs_le.1 h1 with ⟨hl, hr⟩
    refine abs_le.2 ⟨?_, ?_⟩
    · dsimp only [F]
      nlinarith [sq_nonneg (S z + 1), mul_nonneg (by linarith : 0 ≤ 2 - S z) (sq_nonneg (S z + 1))]
    · dsimp only [F]
      nlinarith [sq_nonneg (S z - 1), mul_nonneg (by linarith : 0 ≤ 2 + S z) (sq_nonneg (S z - 1))]
  rw [hftc]
  linarith [(abs_le.1 (hF_bound a)).1, (abs_le.1 (hF_bound b)).2]

/-! ### Piecewise-`C¹` gluing helper on `[0, 1]` -/

private lemma hasDerivAt_three_piece {δ : ℝ} (hδ12 : δ < 1 / 2)
    {f f' fL fM fR : ℝ → ℝ}
    (hf_L : ∀ x ≤ δ, f x = fL x)
    (hf_M : ∀ x, δ ≤ x → x ≤ 1 - δ → f x = fM x)
    (hf_R : ∀ x, 1 - δ ≤ x → f x = fR x)
    (hdL : ∀ x ∈ Ioo (0 : ℝ) 1, x ≤ δ → HasDerivAt fL (f' x) x)
    (hdM : ∀ x ∈ Ioo (0 : ℝ) 1, δ ≤ x → x ≤ 1 - δ → HasDerivAt fM (f' x) x)
    (hdR : ∀ x ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ x → HasDerivAt fR (f' x) x)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (f' x) x := by
  have hδ_lt : δ < 1 - δ := by linarith
  rcases lt_trichotomy x δ with hlt1 | rfl | hgt1
  · refine (hdL x hx hlt1.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt1] with t ht
    exact hf_L t ht.le
  · have hleft : HasDerivWithinAt f (f' x) (Iic x) x :=
      (hdL x hx le_rfl).hasDerivWithinAt.congr (fun t ht ↦ hf_L t ht) (hf_L x le_rfl)
    have hright : HasDerivWithinAt f (f' x) (Ici x) x := by
      refine ((hdM x hx le_rfl hδ_lt.le).hasDerivWithinAt).congr_of_eventuallyEq ?_
        (hf_M x le_rfl hδ_lt.le)
      filter_upwards [Ico_mem_nhdsGE hδ_lt] with t ht
      exact hf_M t ht.1 ht.2.le
    have hu := hleft.union hright
    rw [Iic_union_Ici] at hu
    exact hu.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy x (1 - δ) with hlt2 | hEq2 | hgt2
    · refine (hdM x hx hgt1.le hlt2.le).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with t ht
      exact hf_M t ht.1.le ht.2.le
    · subst hEq2
      have hleft : HasDerivWithinAt f (f' (1 - δ)) (Iic (1 - δ)) (1 - δ) := by
        refine ((hdM (1 - δ) hx hδ_lt.le le_rfl).hasDerivWithinAt).congr_of_eventuallyEq ?_
          (hf_M (1 - δ) hδ_lt.le le_rfl)
        filter_upwards [Ioc_mem_nhdsLE hδ_lt] with t ht
        exact hf_M t ht.1.le ht.2
      have hright : HasDerivWithinAt f (f' (1 - δ)) (Ici (1 - δ)) (1 - δ) :=
        (hdR (1 - δ) hx le_rfl).hasDerivWithinAt.congr (fun t ht ↦ hf_R t ht)
          (hf_R (1 - δ) le_rfl)
      have hu := hleft.union hright
      rw [Iic_union_Ici] at hu
      exact hu.hasDerivAt Filter.univ_mem
    · refine (hdR x hx hgt2.le).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with t ht
      exact hf_R t ht.le

/-! ### Proposition 2.1 -/

private lemma infEnergy_le_theta {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) :
    infEnergy θ h ≤ θ :=
  (infEnergy_le_of_mem hθ.le (constW22_mem_admissibleSym h)).trans_eq
    (altCaffarelliEnergy_constW22_of_pos θ hh)

private noncomputable def competitorV (h c δ x : ℝ) : ℝ :=
  if x ≤ δ then h - auxGInv (c / 2) * x
  else if x < 1 - δ then h - auxGInv (c / 2) * δ - (1 - 2 * δ) * auxUc c ((x - δ) / (1 - 2 * δ))
  else h - auxGInv (c / 2) * (1 - x)

private noncomputable def competitorV' (c δ x : ℝ) : ℝ :=
  if x ≤ δ then -auxGInv (c / 2)
  else if x < 1 - δ then -auxGInv (c / 2 - c * ((x - δ) / (1 - 2 * δ)))
  else auxGInv (c / 2)

private noncomputable def competitorV'' (c δ x : ℝ) : ℝ :=
  if x ≤ δ then 0
  else if x < 1 - δ then
    (c / (1 - 2 * δ)) * (1 + auxGInv (c / 2 - c * ((x - δ) / (1 - 2 * δ))) ^ 2) ^ (5 / 4 : ℝ)
  else 0

private lemma exists_competitorV_w22 {h c δ : ℝ} (hc0 : 0 < c) (hcc0 : c < c0)
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) :
    ∃ v : W22Unit,
      v ∈ admissibleSym h ∧
      (∀ x ∈ Icc (0 : ℝ) 1, valFun v x = competitorV h c δ x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, derivFun v x = competitorV' c δ x) ∧
      (deriv2Lp v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] competitorV'' c δ := by
  have hden_pos : 0 < 1 - 2 * δ := by linarith
  have hδ_lt_opp : δ < 1 - δ := by linarith
  let scale : ℝ → ℝ := fun x ↦ (x - δ) / (1 - 2 * δ)
  have hscale_mem : ∀ x ∈ Icc δ (1 - δ), scale x ∈ Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨div_nonneg (by linarith [hx.1]) hden_pos.le, (div_le_one hden_pos).2 (by linarith [hx.2])⟩
  have harg_mem : ∀ x ∈ Icc δ (1 - δ), c / 2 - c * scale x ∈ Ioo (-c0 / 2) (c0 / 2) := fun x hx ↦
    half_sub_mul_mem_Ioo hc0 hcc0 (hscale_mem x hx)
  have hscale0 : scale δ = 0 := by simp [scale]
  have hscale1 : scale (1 - δ) = 1 := by
    dsimp only [scale]; rw [div_eq_iff hden_pos.ne']; ring
  have huc_cont : ContinuousOn (auxUc c) (Icc 0 1) :=
    (contDiffOn_auxUc (n := 0) hc0 hcc0).continuousOn
  have huc'_cont : ContinuousOn (fun t ↦ auxGInv (c / 2 - c * t)) (Icc 0 1) :=
    continuousOn_auxGInv.comp
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      fun t ht ↦ half_sub_mul_mem_Ioo hc0 hcc0 ht
  have hscale_cont : Continuous scale := (continuous_id.sub continuous_const).div_const _
  let fL : ℝ → ℝ := fun x ↦ h - auxGInv (c / 2) * x
  let fM : ℝ → ℝ := fun x ↦ h - auxGInv (c / 2) * δ - (1 - 2 * δ) * auxUc c (scale x)
  let fR : ℝ → ℝ := fun x ↦ h - auxGInv (c / 2) * (1 - x)
  have hfL_eq : fL δ = fM δ := by simp [fL, fM, hscale0]
  have hfM_eq : fM (1 - δ) = fR (1 - δ) := by
    dsimp only [fM, fR]
    rw [hscale1, auxUc_one, mul_zero, sub_zero]
    ring
  let f'L : ℝ → ℝ := fun _ ↦ -auxGInv (c / 2)
  let f'M : ℝ → ℝ := fun x ↦ -auxGInv (c / 2 - c * scale x)
  let f'R : ℝ → ℝ := fun _ ↦ auxGInv (c / 2)
  have hf'L_eq : f'L δ = f'M δ := by simp [f'L, f'M, hscale0]
  have hf'M_eq : f'M (1 - δ) = f'R (1 - δ) := by
    dsimp only [f'M, f'R]
    rw [hscale1, show c / 2 - c * 1 = -(c / 2) by ring, auxGInv_neg, neg_neg]
  have hcont_fL : ContinuousOn fL (Icc 0 δ) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hcont_fM : ContinuousOn fM (Icc δ (1 - δ)) :=
    continuousOn_const.sub
      (continuousOn_const.mul (huc_cont.comp hscale_cont.continuousOn hscale_mem))
  have hcont_fR : ContinuousOn fR (Icc (1 - δ) 1) :=
    (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hcont_f'M : ContinuousOn f'M (Icc δ (1 - δ)) :=
    (huc'_cont.comp hscale_cont.continuousOn hscale_mem).neg
  have hcont_three : ∀ {g gL gM gR : ℝ → ℝ},
      ContinuousOn gL (Icc 0 δ) → ContinuousOn gM (Icc δ (1 - δ)) →
      ContinuousOn gR (Icc (1 - δ) 1) →
      (∀ x ≤ δ, g x = gL x) → (∀ x, δ ≤ x → x ≤ 1 - δ → g x = gM x) →
      (∀ x, 1 - δ ≤ x → g x = gR x) → ContinuousOn g (Icc 0 1) := by
    intro g gL gM gR hcL hcM hcR hgL hgM hgR
    have h1 : ContinuousOn g (Icc 0 δ) := hcL.congr fun x hx ↦ hgL x hx.2
    have h2 : ContinuousOn g (Icc δ (1 - δ)) := hcM.congr fun x hx ↦ hgM x hx.1 hx.2
    have h3 : ContinuousOn g (Icc (1 - δ) 1) := hcR.congr fun x hx ↦ hgR x hx.1
    have h12 : ContinuousOn g (Icc 0 (1 - δ)) := by
      rw [← Icc_union_Icc_eq_Icc hδ0.le hδ_lt_opp.le]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rw [← Icc_union_Icc_eq_Icc (by linarith : (0 : ℝ) ≤ 1 - δ) (by linarith)]
    exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc
  have hV_L : ∀ x ≤ δ, competitorV h c δ x = fL x := fun x hx ↦ by simp [competitorV, hx, fL]
  have hV_M : ∀ x, δ ≤ x → x ≤ 1 - δ → competitorV h c δ x = fM x := fun x h1 h2 ↦ by
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · rw [hV_L δ le_rfl, hfL_eq]
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · rw [competitorV, ite_eq_right hδ_lt_opp.not_ge, ite_eq_right (lt_irrefl _)]
        exact hfM_eq.symm
      · simp [competitorV, hgt.not_ge, hlt, fM, scale]
  have hV_R : ∀ x, 1 - δ ≤ x → competitorV h c δ x = fR x := fun x hx ↦ by
    simp [competitorV, (by linarith : ¬ (x ≤ δ)), not_lt.2 hx, fR]
  have hV'_L : ∀ x ≤ δ, competitorV' c δ x = f'L x := fun x hx ↦ by simp [competitorV', hx, f'L]
  have hV'_M : ∀ x, δ ≤ x → x ≤ 1 - δ → competitorV' c δ x = f'M x := fun x h1 h2 ↦ by
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · rw [hV'_L δ le_rfl, hf'L_eq]
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · rw [competitorV', ite_eq_right hδ_lt_opp.not_ge, ite_eq_right (lt_irrefl _)]
        exact hf'M_eq.symm
      · simp [competitorV', hgt.not_ge, hlt, f'M, scale]
  have hV'_R : ∀ x, 1 - δ ≤ x → competitorV' c δ x = f'R x := fun x hx ↦ by
    simp [competitorV', (by linarith : ¬ (x ≤ δ)), not_lt.2 hx, f'R]
  have hcont_f : ContinuousOn (competitorV h c δ) (Icc 0 1) :=
    hcont_three hcont_fL hcont_fM hcont_fR hV_L hV_M hV_R
  have hcont_f' : ContinuousOn (competitorV' c δ) (Icc 0 1) :=
    hcont_three continuousOn_const hcont_f'M continuousOn_const hV'_L hV'_M hV'_R
  have hd1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (competitorV h c δ) (competitorV' c δ x) x := by
    intro x hx
    refine hasDerivAt_three_piece hδ12 hV_L hV_M hV_R ?_ ?_ ?_ hx
    · intro t _ ht
      refine (((hasDerivAt_id t).const_mul (auxGInv (c / 2))).const_sub h).congr_deriv ?_
      simp [competitorV', ht]
    · intro t _ h1 h2
      have hs_deriv : HasDerivAt scale (1 / (1 - 2 * δ)) t := by
        simpa [scale] using ((hasDerivAt_id t).sub_const δ).div_const (1 - 2 * δ)
      have huc_d := (hasDerivAt_auxUc hc0.ne' (harg_mem t ⟨h1, h2⟩)).comp t hs_deriv
      refine ((huc_d.const_mul (1 - 2 * δ)).const_sub (h - auxGInv (c / 2) * δ)).congr_deriv ?_
      rw [hV'_M t h1 h2]; dsimp only [f'M]; field_simp [hden_pos.ne']
    · intro t _ ht
      have hd := (((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (auxGInv (c / 2))).const_sub h
      refine hd.congr_deriv ?_
      rw [hV'_R t ht]; dsimp only [f'R]; ring
  let gM : ℝ → ℝ := fun x ↦
    (c / (1 - 2 * δ)) * (1 + auxGInv (c / 2 - c * scale x) ^ 2) ^ (5 / 4 : ℝ)
  have hgM_Icc : ContinuousOn gM (Icc δ (1 - δ)) :=
    continuousOn_const.mul ((continuousOn_const.add
      ((huc'_cont.comp hscale_cont.continuousOn hscale_mem).pow 2)).rpow_const
      fun _ _ ↦ Or.inr (by norm_num))
  have hmeas_V'' : AEStronglyMeasurable (competitorV'' c δ) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hgM_meas : AEStronglyMeasurable gM (volume.restrict (Ioo δ (1 - δ))) :=
      (hgM_Icc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hsplit : (fun x ↦ if x ≤ δ then (0 : ℝ) else if x < 1 - δ then gM x else 0) =
        (Ioo δ (1 - δ)).indicator gM := by
      ext x
      by_cases hx1 : x ≤ δ
      · simp [hx1]
      · by_cases hx2 : x < 1 - δ
        · simp [hx1, hx2, (⟨lt_of_not_ge hx1, hx2⟩ : x ∈ Ioo δ (1 - δ))]
        · simp [hx1, hx2]
    change AEStronglyMeasurable
      (fun x ↦ if x ≤ δ then (0 : ℝ) else if x < 1 - δ then gM x else 0)
      (volume.restrict (Ioo (0 : ℝ) 1))
    rw [hsplit]
    have hsubIoo : Ioo δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hδ0.le (by linarith)
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 ?_
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsubIoo]
    exact hgM_meas
  have hbnd_V'' : ∃ C : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, ‖competitorV'' c δ x‖ ≤ C := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgM_Icc
    refine ⟨max M 0, fun x _ ↦ ?_⟩
    dsimp only [competitorV'']
    split_ifs with hx1 hx2
    · simp
    · exact (hM x ⟨(lt_of_not_ge hx1).le, hx2.le⟩).trans (le_max_left _ _)
    · simp
  have hd2_on_M : ∀ x ∈ Ioo δ (1 - δ), HasDerivAt f'M (gM x) x := by
    intro x hx
    have hs_deriv : HasDerivAt scale (1 / (1 - 2 * δ)) x := by
      simpa [scale] using ((hasDerivAt_id x).sub_const δ).div_const (1 - 2 * δ)
    have harg_deriv : HasDerivAt (fun t ↦ c / 2 - c * scale t) (-c / (1 - 2 * δ)) x :=
      ((hs_deriv.const_mul c).const_sub (c / 2)).congr_deriv (by ring)
    refine (((hasDerivAt_auxGInv (harg_mem x (Ioo_subset_Icc_self hx))).comp x
      harg_deriv).neg).congr_deriv ?_
    dsimp only [gM]; ring
  have hV''_ii : IntervalIntegrable (competitorV'' c δ) volume 0 1 := by
    obtain ⟨C, hC⟩ := hbnd_V''
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ?_
    exact (integrableOn_const (C := max C 0) (hs := by simp)).mono' hmeas_V''
      ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun r hr ↦ (hC r hr).trans (le_max_left _ _)))
  have hftc2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      competitorV' c δ t - competitorV' c δ s = ∫ r in s..t, competitorV'' c δ r := by
    have h0_to_x : ∀ x ∈ Icc (0 : ℝ) 1,
        competitorV' c δ x - competitorV' c δ 0 = ∫ r in (0 : ℝ)..x, competitorV'' c δ r := by
      intro x hx
      have hint_0x_zero : ∀ a b : ℝ, a ≤ b → b ≤ δ →
          ∫ r in a..b, competitorV'' c δ r = 0 := fun a b hab hb ↦ by
        refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_le hab] at hr
        simp [competitorV'', hr.2.trans hb]
      have hint_R_zero : ∀ a b : ℝ, a ≤ b → 1 - δ ≤ a →
          ∫ r in a..b, competitorV'' c δ r = 0 := fun a b hab ha ↦ by
        refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ 0) ?_).trans
          intervalIntegral.integral_zero
        filter_upwards [volume.ae_ne (1 - δ)] with r hr_ne hr_mem
        rw [uIoc_of_le hab] at hr_mem
        have hgt : 1 - δ < r := lt_of_le_of_ne (ha.trans hr_mem.1.le) hr_ne.symm
        simp [competitorV'', (by linarith : ¬ (r ≤ δ)), not_lt.2 hgt.le]
      have hint_M : ∀ b ∈ Icc δ (1 - δ),
          ∫ r in δ..b, competitorV'' c δ r = f'M b - f'M δ := by
        intro b hb
        rcases eq_or_lt_of_le hb.1 with rfl | hδb
        · simp
        · have hcongr : ∫ r in δ..b, competitorV'' c δ r = ∫ r in δ..b, gM r := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [volume.ae_ne (1 - δ)] with r hr2 hr_mem
            rw [uIoc_of_le hδb.le] at hr_mem
            have hlt : r < 1 - δ := lt_of_le_of_ne (hr_mem.2.trans hb.2) hr2
            simp [competitorV'', hr_mem.1.not_ge, hlt, gM, scale]
          rw [hcongr]
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1
            (hcont_f'M.mono (Icc_subset_Icc_right hb.2))
            (fun r hr ↦ hd2_on_M r ⟨hr.1, hr.2.trans_le hb.2⟩)
            ((hgM_Icc.mono (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc hb.1)
      have hsub : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
          uIcc a b ⊆ uIcc (0 : ℝ) 1 := fun ha hb ↦ by
        rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb
      have hδ_mem : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ0.le, by linarith⟩
      have h1δ_mem : 1 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      rcases le_or_gt x δ with hx1 | hx1
      · rw [hint_0x_zero 0 x hx.1 hx1, hV'_L x hx1, hV'_L 0 hδ0.le, sub_self]
      · rcases le_or_gt x (1 - δ) with hx2 | hx2
        · have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hV''_ii.mono_set (hsub h0_mem hδ_mem)) (hV''_ii.mono_set (hsub hδ_mem hx))
          rw [← hsplit, hint_0x_zero 0 δ hδ0.le le_rfl, zero_add, hint_M x ⟨hx1.le, hx2⟩,
            hV'_M x hx1.le hx2, hV'_L 0 hδ0.le, ← hf'L_eq]
        · have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
            (hV''_ii.mono_set (hsub h0_mem hδ_mem)) (hV''_ii.mono_set (hsub hδ_mem h1δ_mem))
          have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
            (hV''_ii.mono_set (hsub h0_mem h1δ_mem)) (hV''_ii.mono_set (hsub h1δ_mem hx))
          rw [← hsplit2, ← hsplit1, hint_0x_zero 0 δ hδ0.le le_rfl, zero_add,
            hint_M (1 - δ) ⟨hδ_lt_opp.le, le_rfl⟩, hint_R_zero (1 - δ) x hx2.le le_rfl,
            add_zero, hf'M_eq, ← hf'L_eq, hV'_R x hx2.le, hV'_L 0 hδ0.le]
    intro s hs t ht
    have hsub_s : uIcc 0 s ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs.2
    have hsub_st : uIcc s t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hs ht
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hV''_ii.mono_set hsub_s) (hV''_ii.mono_set hsub_st)
    linarith [h0_to_x s hs, h0_to_x t ht]
  obtain ⟨v, hv_val, hv_deriv, hv_d2⟩ :=
    exists_w22_of_ftc hcont_f hcont_f' hd1 hmeas_V'' hbnd_V'' hftc2
  have hv_sym : IsSymmetricGraph v := by
    intro x hx
    rw [hv_val (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, hv_val x hx]
    dsimp only [competitorV]
    by_cases hx1 : x ≤ δ
    · simp [hx1, (by linarith : ¬ (1 - x ≤ δ)), (by linarith : ¬ (1 - x < 1 - δ))]
    · by_cases hx2 : x < 1 - δ
      · simp only [hx1, hx2, (by linarith : ¬ (1 - x ≤ δ)), (by linarith : 1 - x < 1 - δ),
          ↓reduceIte]
        have hs_eq : (1 - x - δ) / (1 - 2 * δ) = 1 - (x - δ) / (1 - 2 * δ) := by
          rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hden_pos.ne']; ring
        rw [hs_eq, auxUc_symm]
      · simp [hx1, hx2, (by linarith : 1 - x ≤ δ)]
  have hv0 : valFun v 0 = h := by
    rw [hv_val 0 (left_mem_Icc.2 zero_le_one)]; simp [competitorV, hδ0.le]
  have hv1 : valFun v 1 = h := by
    have h0 := hv_sym 0 (left_mem_Icc.2 zero_le_one)
    rw [sub_zero] at h0; linarith
  exact ⟨v, ⟨hv_sym, hv0, hv1⟩, hv_val, hv_deriv, hv_d2⟩

/-- **Proposition 2.1 (, `AltCaffarelliElastica.tex`, lines 341–372).**
For every `θ > 0` and `h > 0`, `inf_{𝒜_sym(h)} ℰ_θ ≤ min θ (c₀ ^ 2)`. -/
theorem infEnergy_le_min_theta_c0Sq {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) :
    infEnergy θ h ≤ min θ (c0 ^ 2) := by
  refine le_min (infEnergy_le_theta hθ hh) ?_
  refine le_of_tendsto_of_tendsto (b := 𝓝[<] c0) (f := fun _ : ℝ ↦ infEnergy θ h)
    (g := fun c : ℝ ↦ c ^ 2 / (1 - 4 * h / auxGInv (c / 2)) + 4 * θ * h / auxGInv (c / 2))
    tendsto_const_nhds ?_ ?_
  · have ht_inv := tendsto_auxGInv_half_at_c0
    have ht_zero : Tendsto (fun c : ℝ ↦ 4 * h / auxGInv (c / 2)) (𝓝[<] c0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht_inv
    have ht_den : Tendsto (fun c : ℝ ↦ 1 - 4 * h / auxGInv (c / 2)) (𝓝[<] c0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ht_zero
    have ht_c2 : Tendsto (fun c : ℝ ↦ c ^ 2) (𝓝[<] c0) (𝓝 (c0 ^ 2)) :=
      ((continuous_id.pow 2).tendsto c0).mono_left nhdsWithin_le_nhds
    simpa using (ht_c2.div ht_den one_ne_zero).add (tendsto_const_nhds.div_atTop ht_inv)
  · have h_gt_4h : ∀ᶠ c in 𝓝[<] c0, 4 * h < auxGInv (c / 2) :=
      ((tendsto_atTop.1 tendsto_auxGInv_half_at_c0) (4 * h + 1)).mono fun _ hc ↦ by linarith
    filter_upwards [h_gt_4h, Ioo_mem_nhdsLT c0_pos] with c h4h ⟨hc0, hcc0⟩
    have hG_pos : 0 < auxGInv (c / 2) := by linarith
    let δ : ℝ := 2 * h / auxGInv (c / 2)
    have hδ0 : 0 < δ := by positivity
    have hδ12 : δ < 1 / 2 := by dsimp only [δ]; rw [div_lt_iff₀ hG_pos]; linarith
    have hden_pos : 0 < 1 - 2 * δ := by linarith
    obtain ⟨v, hv_adm, hv_val, hv_deriv, hv_d2⟩ :=
      exists_competitorV_w22 (h := h) hc0 hcc0 hδ0 hδ12
    have hneg_mid : ∀ x ∈ Ioo δ (1 - δ), valFun v x < 0 := by
      intro x hx
      rw [hv_val x (Ioo_subset_Icc_self.trans (Icc_subset_Icc hδ0.le (by linarith)) hx)]
      simp only [competitorV, hx.1.not_ge, ↓reduceIte, hx.2]
      have huc_nn : 0 ≤ auxUc c ((x - δ) / (1 - 2 * δ)) :=
        auxUc_nonneg hc0 hcc0 ⟨div_nonneg (by linarith [hx.1]) hden_pos.le,
          (div_le_one hden_pos).2 (by linarith [hx.2])⟩
      have hGδ : auxGInv (c / 2) * δ = 2 * h := by dsimp only [δ]; field_simp [hG_pos.ne']
      nlinarith
    have hpos_sub : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun v x} ⊆ Ioc 0 δ ∪ Ico (1 - δ) 1 := by
      intro x hx
      rcases le_or_gt x δ with hx1 | hx1
      · exact Or.inl ⟨hx.1.1, hx1⟩
      · by_cases hx2 : x < 1 - δ
        · exact absurd hx.2 (hneg_mid x ⟨hx1, hx2⟩).not_gt
        · exact Or.inr ⟨not_lt.1 hx2, hx.1.2⟩
    have hpos_meas : posMeasure v ≤ 2 * δ := by
      rw [posMeasure_def]
      have hfin : volume (Ioc (0 : ℝ) δ ∪ Ico (1 - δ) 1) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (measure_union_le _ _)
      have hle := measureReal_mono hpos_sub hfin
      have hunion := measureReal_union_le (μ := volume) (Ioc (0 : ℝ) δ) (Ico (1 - δ) 1)
      have hm1 : volume.real (Ioc (0 : ℝ) δ) = δ := by
        simp [measureReal_def, Real.volume_Ioc, hδ0.le]
      have hm2 : volume.real (Ico (1 - δ) 1) = δ := by
        simp [measureReal_def, Real.volume_Ico]
        linarith [hδ0.le]
      linarith
    have hB_eq : bendingEnergy v = c ^ 2 / (1 - 2 * δ) := by
      rw [bendingEnergy_def]
      have hae : (fun x ↦ deriv2Lp v x ^ 2 / (1 + derivFun v x ^ 2) ^ (5 / 2 : ℝ)) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ if x ∈ Ioo δ (1 - δ) then c ^ 2 / (1 - 2 * δ) ^ 2 else 0 := by
        filter_upwards [hv_d2, ae_restrict_mem measurableSet_Ioo] with x hx hxI
        rw [hx, hv_deriv x (Ioo_subset_Icc_self hxI)]
        dsimp only [competitorV'', competitorV']
        by_cases hx1 : x ≤ δ
        · simp [hx1]
        · by_cases hx2 : x < 1 - δ
          · have hin : x ∈ Ioo δ (1 - δ) := ⟨lt_of_not_ge hx1, hx2⟩
            simp only [hx1, hx2, hin, ↓reduceIte, neg_sq]
            set z := auxGInv (c / 2 - c * ((x - δ) / (1 - 2 * δ)))
            have h1pos : 0 < 1 + z ^ 2 := one_add_sq_pos' z
            have hsq_pow : ((1 + z ^ 2) ^ (5 / 4 : ℝ)) ^ 2 = (1 + z ^ 2) ^ (5 / 2 : ℝ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1pos.le]; norm_num
            rw [mul_pow, hsq_pow, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos h1pos _).ne',
              div_pow]
          · simp [hx1, hx2]
      rw [integral_congr_ae hae]
      have hind : (fun x : ℝ ↦ if x ∈ Ioo δ (1 - δ) then c ^ 2 / (1 - 2 * δ) ^ 2 else 0) =
          (Ioo δ (1 - δ)).indicator (fun _ ↦ c ^ 2 / (1 - 2 * δ) ^ 2) := by
        ext x; simp [Set.indicator_apply]
      rw [hind, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.2 (Ioo_subset_Ioo hδ0.le (by linarith)), setIntegral_const, smul_eq_mul,
        measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
        show 1 - δ - δ = 1 - 2 * δ by ring]
      field_simp [hden_pos.ne']
    have hE_le : altCaffarelliEnergy θ v ≤
        c ^ 2 / (1 - 4 * h / auxGInv (c / 2)) + 4 * θ * h / auxGInv (c / 2) := by
      rw [altCaffarelliEnergy_def, hB_eq]
      have h2δ : 2 * δ = 4 * h / auxGInv (c / 2) := by dsimp only [δ]; ring
      have hθδ : θ * posMeasure v ≤ 4 * θ * h / auxGInv (c / 2) := by
        have := mul_le_mul_of_nonneg_left hpos_meas hθ.le
        linarith [show θ * (2 * δ) = 4 * θ * h / auxGInv (c / 2) by rw [h2δ]; ring]
      have hB_rw : c ^ 2 / (1 - 2 * δ) = c ^ 2 / (1 - 4 * h / auxGInv (c / 2)) := by rw [h2δ]
      linarith
    exact (infEnergy_le_of_mem hθ.le hv_adm).trans hE_le

/-! ### Proposition 2.2 -/

/-- **Proposition 2.2 (, `AltCaffarelliElastica.tex`, lines 376–399).**
For every `θ > 0` and `0 < h < 1`,
`inf_{𝒜_sym(h)} ℰ_θ ≤ (θ + 16 / √5) * h ^ (1 / 3 : ℝ)`. -/
theorem infEnergy_le_smallHeight {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) (hh1 : h < 1) :
    infEnergy θ h ≤ (θ + 16 / Real.sqrt 5) * h ^ (1 / 3 : ℝ) := by
  have h13_pos : 0 < h ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hh _
  have h23_pos : 0 < h ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hh _
  have h13_cube : (h ^ (1 / 3 : ℝ)) ^ 3 = h := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hh.le]; norm_num
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rcases le_or_gt h (3 / 10 : ℝ) with hle | hgt
  · let a : ℝ := 2 * h ^ (1 / 3 : ℝ)
    have ha_pos : 0 < a := by positivity
    have h23_eq : (h ^ (1 / 3 : ℝ)) ^ 2 = h ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh.le]; norm_num
    have ha2_eq : a ^ 2 / 4 = h ^ (2 / 3 : ℝ) := by dsimp only [a]; rw [mul_pow, h23_eq]; ring
    have hh_lt_h23 : h < h ^ (2 / 3 : ℝ) := by
      have h13_lt1 : h ^ (1 / 3 : ℝ) < 1 := Real.rpow_lt_one hh.le hh1 (by norm_num)
      nlinarith [sq_pos_of_pos h13_pos]
    let f : ℝ → ℝ := fun x ↦ h - a ^ 2 / 4 + a ^ 2 * (x - 1 / 2) ^ 2
    let f' : ℝ → ℝ := fun x ↦ 2 * a ^ 2 * (x - 1 / 2)
    let f'' : ℝ → ℝ := fun _ ↦ 2 * a ^ 2
    have hcont_f : ContinuousOn f (Icc 0 1) :=
      (continuous_const.add
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
    have hcont_f' : ContinuousOn f' (Icc 0 1) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hd1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x := fun x _ ↦ by
      have hd1' : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x := by
        have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x :=
          (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
        have hcomp : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2)
            ((2 : ℕ) * (x - 1 / 2) ^ (2 - 1) * 1) x :=
          hsub.pow 2
        exact hcomp.congr_deriv (by ring)
      exact ((hd1'.const_mul (a ^ 2)).const_add (h - a ^ 2 / 4)).congr_deriv
        (by dsimp only [f']; ring)
    have hftc2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f' t - f' s = ∫ r in s..t, f'' r := by
      intro s _ t _
      rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [f', f'']; ring
    obtain ⟨u, hu_val, hu_deriv, hu_d2⟩ :=
      exists_w22_of_ftc hcont_f hcont_f' hd1 aestronglyMeasurable_const
        ⟨2 * a ^ 2, fun _ _ ↦ by
          change ‖2 * a ^ 2‖ ≤ 2 * a ^ 2
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]⟩ hftc2
    have hu_sym : IsSymmetricGraph u := fun x hx ↦ by
      rw [hu_val (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, hu_val x hx]
      dsimp only [f]; ring
    have hu0 : valFun u 0 = h := by
      rw [hu_val 0 (left_mem_Icc.2 zero_le_one)]; dsimp only [f]; ring
    have hu1 : valFun u 1 = h := by
      have h0 := hu_sym 0 (left_mem_Icc.2 zero_le_one)
      rw [sub_zero] at h0; linarith
    have hu_adm : u ∈ admissibleSym h := ⟨hu_sym, hu0, hu1⟩
    have hdisc_pos : 0 < 1 / 4 - h / a ^ 2 := by
      rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos ha_pos)]; linarith [ha2_eq, hh_lt_h23]
    let r : ℝ := Real.sqrt (1 / 4 - h / a ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.2 hdisc_pos
    have hr_sq : r ^ 2 = 1 / 4 - h / a ^ 2 := Real.sq_sqrt hdisc_pos.le
    have hr_lt : r < 1 / 2 := by
      have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [← hsq]
      exact Real.sqrt_lt_sqrt hdisc_pos.le (by linarith [div_pos hh (sq_pos_of_pos ha_pos)])
    have hpos_sub : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} ⊆
        Ioo 0 (1 / 2 - r) ∪ Ioo (1 / 2 + r) 1 := by
      intro x hx
      have hx_pos : 0 < f x := by
        have h2 : 0 < valFun u x := hx.2
        rwa [hu_val x (Ioo_subset_Icc_self hx.1)] at h2
      dsimp only [f] at hx_pos
      have hsq_gt : r ^ 2 < (x - 1 / 2) ^ 2 := by
        rw [hr_sq]
        have hfac : a ^ 2 * ((x - 1 / 2) ^ 2 - (1 / 4 - h / a ^ 2)) =
            h - a ^ 2 / 4 + a ^ 2 * (x - 1 / 2) ^ 2 := by
          field_simp [(sq_pos_of_pos ha_pos).ne']; ring
        have := div_pos (by linarith : 0 < a ^ 2 * ((x - 1 / 2) ^ 2 - (1 / 4 - h / a ^ 2)))
          (sq_pos_of_pos ha_pos)
        nlinarith
      have habs : r < |x - 1 / 2| := by
        rw [← Real.sqrt_sq hr_pos.le, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg r) hsq_gt
      rcases lt_abs.1 habs with hgt_x | hlt_x
      · exact Or.inr ⟨by linarith, hx.1.2⟩
      · exact Or.inl ⟨hx.1.1, by linarith⟩
    have hpos_meas : posMeasure u ≤ h ^ (1 / 3 : ℝ) := by
      rw [posMeasure_def]
      have hfin : volume (Ioo (0 : ℝ) (1 / 2 - r) ∪ Ioo (1 / 2 + r) 1) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (measure_union_le _ _)
      have hle1 := measureReal_mono hpos_sub hfin
      have hunion := measureReal_union_le (μ := volume)
        (Ioo (0 : ℝ) (1 / 2 - r)) (Ioo (1 / 2 + r) 1)
      have hm1 : volume.real (Ioo (0 : ℝ) (1 / 2 - r)) = 1 / 2 - r := by
        simp only [measureReal_def, Real.volume_Ioo, sub_zero]
        exact ENNReal.toReal_ofReal (by linarith)
      have hm2 : volume.real (Ioo (1 / 2 + r) 1) = 1 / 2 - r := by
        simp only [measureReal_def, Real.volume_Ioo]
        rw [ENNReal.toReal_ofReal (by linarith)]
        ring
      have hrad : 2 * (1 / 2 - r) ≤ 4 * h / a ^ 2 := by
        have hdiff : (1 / 2 - r) * (1 / 2 + r) = h / a ^ 2 := by nlinarith [hr_sq]
        have hstep : 1 / 2 - r ≤ 2 * (h / a ^ 2) := by nlinarith [hr_pos]
        linarith [show 2 * (2 * (h / a ^ 2)) = 4 * h / a ^ 2 by ring]
      have h4ha : 4 * h / a ^ 2 = h ^ (1 / 3 : ℝ) := by
        dsimp only [a]
        calc
          4 * h / (2 * h ^ (1 / 3 : ℝ)) ^ 2 = h / (h ^ (1 / 3 : ℝ)) ^ 2 := by ring
          _ = (h ^ (1 / 3 : ℝ)) ^ 3 / (h ^ (1 / 3 : ℝ)) ^ 2 := by rw [h13_cube]
          _ = h ^ (1 / 3 : ℝ) := by field_simp [h13_pos.ne']
      linarith
    have hB_le : bendingEnergy u ≤ (32 / 3 : ℝ) * h ^ (2 / 3 : ℝ) := by
      rw [bendingEnergy_eq_intervalIntegral]
      have hcongr : ∫ x in (0 : ℝ)..1, deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) =
          ∫ x in (0 : ℝ)..1,
            (2 * a ^ 2) ^ 2 / (1 + (2 * a ^ 2 * (x - 1 / 2)) ^ 2) ^ (5 / 2 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hd2 := (ae_restrict_iff' measurableSet_Ioo).1 hu_d2
        filter_upwards [hd2, volume.ae_ne 1] with x hx h1 hx_mem
        rw [uIoc_of_le zero_le_one] at hx_mem
        have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 h1⟩
        rw [hx hxIoo, hu_deriv x (Ioo_subset_Icc_self hxIoo)]; rfl
      rw [hcongr]
      have hc : (0 : ℝ) < 2 * a ^ 2 := by positivity
      have hcov : ∫ x in (0 : ℝ)..1,
            (2 * a ^ 2) ^ 2 / (1 + (2 * a ^ 2 * (x - 1 / 2)) ^ 2) ^ (5 / 2 : ℝ) =
          (2 * a ^ 2) * ∫ z in (-(a ^ 2))..(a ^ 2), (1 + z ^ 2) ^ (-(5 / 2 : ℝ)) := by
        have hcomp := intervalIntegral.mul_integral_comp_mul_sub
          (f := fun z : ℝ ↦ (1 + z ^ 2) ^ (-(5 / 2 : ℝ))) (c := 2 * a ^ 2) (d := a ^ 2)
          (a := 0) (b := 1)
        have heq1 : (2 * a ^ 2) * 0 - a ^ 2 = -(a ^ 2) := by ring
        have heq2 : (2 * a ^ 2) * 1 - a ^ 2 = a ^ 2 := by ring
        rw [heq1, heq2] at hcomp
        have hrewrite : ∫ x in (0 : ℝ)..1,
              (2 * a ^ 2) ^ 2 / (1 + (2 * a ^ 2 * (x - 1 / 2)) ^ 2) ^ (5 / 2 : ℝ) =
            (2 * a ^ 2) * ((2 * a ^ 2) * ∫ x in (0 : ℝ)..1,
              (1 + (2 * a ^ 2 * x - a ^ 2) ^ 2) ^ (-(5 / 2 : ℝ))) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          have hpos1 : 0 < 1 + (2 * a ^ 2 * (x - 1 / 2)) ^ 2 := by positivity
          rw [show 2 * a ^ 2 * x - a ^ 2 = 2 * a ^ 2 * (x - 1 / 2) by ring,
            Real.rpow_neg hpos1.le, div_eq_mul_inv]
          ring
        rw [hrewrite, hcomp]
      rw [hcov]
      have hint_le := integral_rpow_neg_five_halves_le (-(a ^ 2)) (a ^ 2)
      have hmul : 2 * a ^ 2 * (4 / 3) = (32 / 3 : ℝ) * h ^ (2 / 3 : ℝ) := by
        calc
          2 * a ^ 2 * (4 / 3) = 8 / 3 * (4 * (a ^ 2 / 4)) := by ring
          _ = 8 / 3 * (4 * h ^ (2 / 3 : ℝ)) := by rw [ha2_eq]
          _ = (32 / 3 : ℝ) * h ^ (2 / 3 : ℝ) := by ring
      exact (mul_le_mul_of_nonneg_left hint_le hc.le).trans_eq hmul
    have h32 : (32 / 3 : ℝ) * h ^ (2 / 3 : ℝ) ≤ (16 / Real.sqrt 5) * h ^ (1 / 3 : ℝ) := by
      have h13_le : h ^ (1 / 3 : ℝ) ≤ 3 / (2 * Real.sqrt 5) := by
        have hrhs : (3 / (2 * Real.sqrt 5)) ^ 3 = 27 / (40 * Real.sqrt 5) := by
          have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
          calc
            (3 / (2 * Real.sqrt 5)) ^ 3 = 27 / (8 * (Real.sqrt 5 ^ 2 * Real.sqrt 5)) := by ring
            _ = 27 / (40 * Real.sqrt 5) := by rw [h5]; ring
        have h03_le : (3 / 10 : ℝ) ≤ 27 / (40 * Real.sqrt 5) := by
          rw [le_div_iff₀ (by positivity)]; linarith [hsqrt5_lt]
        have hcube_le : (h ^ (1 / 3 : ℝ)) ^ 3 ≤ (3 / (2 * Real.sqrt 5)) ^ 3 := by
          rw [h13_cube, hrhs]; exact hle.trans h03_le
        by_contra! hgt_r
        have := pow_lt_pow_left₀ hgt_r (by positivity : (0 : ℝ) ≤ 3 / (2 * Real.sqrt 5))
          (by norm_num : 3 ≠ 0)
        linarith
      have hfac : (32 / 3 : ℝ) * h ^ (1 / 3 : ℝ) ≤ 16 / Real.sqrt 5 :=
        (mul_le_mul_of_nonneg_left h13_le (by norm_num)).trans_eq
          (by field_simp [hsqrt5_pos.ne']; ring)
      have hprod : (32 / 3 : ℝ) * h ^ (2 / 3 : ℝ) =
          ((32 / 3 : ℝ) * h ^ (1 / 3 : ℝ)) * h ^ (1 / 3 : ℝ) := by rw [← h23_eq]; ring
      rw [hprod]
      exact mul_le_mul_of_nonneg_right hfac h13_pos.le
    calc
      infEnergy θ h ≤ altCaffarelliEnergy θ u := infEnergy_le_of_mem hθ.le hu_adm
      _ = bendingEnergy u + θ * posMeasure u := altCaffarelliEnergy_def θ u
      _ ≤ (32 / 3 : ℝ) * h ^ (2 / 3 : ℝ) + θ * h ^ (1 / 3 : ℝ) :=
            add_le_add hB_le (mul_le_mul_of_nonneg_left hpos_meas hθ.le)
      _ ≤ (16 / Real.sqrt 5) * h ^ (1 / 3 : ℝ) + θ * h ^ (1 / 3 : ℝ) := by linarith
      _ = (θ + 16 / Real.sqrt 5) * h ^ (1 / 3 : ℝ) := by ring
  · have h66_le : (66 / 100 : ℝ) ≤ h ^ (1 / 3 : ℝ) := by
      by_contra! hlt
      have := pow_lt_pow_left₀ hlt h13_pos.le (by norm_num : 3 ≠ 0)
      rw [h13_cube] at this
      linarith [show (66 / 100 : ℝ) ^ 3 < 3 / 10 by norm_num]
    have hc0_sq_le : c0 ^ 2 ≤ 100 / 9 := by
      have h := pow_le_pow_left₀ c0_pos.le c0_le_ten_thirds 2
      linarith [show (10 / 3 : ℝ) ^ 2 = 100 / 9 by norm_num]
    have h16_gt : 64 / 9 < 16 / Real.sqrt 5 := by
      rw [lt_div_iff₀ hsqrt5_pos]; nlinarith [hsqrt5_lt]
    have h16_term : 4224 / 900 ≤ (16 / Real.sqrt 5) * h ^ (1 / 3 : ℝ) := by
      have := mul_le_mul h16_gt.le h66_le (by norm_num) (by positivity); linarith
    have hinf_le := infEnergy_le_min_theta_c0Sq hθ hh
    have h13_le1 : h ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hh.le hh1.le (by norm_num)
    have hdist : (θ + 16 / Real.sqrt 5) * h ^ (1 / 3 : ℝ) =
        θ * h ^ (1 / 3 : ℝ) + (16 / Real.sqrt 5) * h ^ (1 / 3 : ℝ) := by ring
    rcases le_or_gt θ (100 / 9 : ℝ) with hθ_le | hθ_gt
    · have hθ_gap : θ * (1 - h ^ (1 / 3 : ℝ)) ≤ (100 / 9 : ℝ) * (34 / 100 : ℝ) :=
        mul_le_mul hθ_le (by linarith) (by linarith) (by norm_num)
      linarith [min_le_left θ (c0 ^ 2)]
    · have hθ_term : (100 / 9 : ℝ) * (66 / 100 : ℝ) ≤ θ * h ^ (1 / 3 : ℝ) :=
        mul_le_mul hθ_gt.le h66_le (by norm_num) hθ.le
      linarith [min_le_right θ (c0 ^ 2)]

/-! ### Proposition 2.3 -/

private lemma abs_one_add_sq_neg_five_fourths_sub_le (x y : ℝ) :
    |(1 + x ^ 2) ^ (-(5 / 4 : ℝ)) - (1 + y ^ 2) ^ (-(5 / 4 : ℝ))| ≤ (5 / 4 : ℝ) * |x - y| := by
  let f : ℝ → ℝ := fun z ↦ (1 + z ^ 2) ^ (-(5 / 4 : ℝ))
  have hf_deriv : ∀ z : ℝ, HasDerivAt f (-(5 / 2 : ℝ) * z * (1 + z ^ 2) ^ (-(9 / 4 : ℝ))) z := by
    intro z
    have hpos : 0 < 1 + z ^ 2 := one_add_sq_pos' z
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add 1
    refine (hd1.rpow_const (p := -(5 / 4 : ℝ)) (Or.inl hpos.ne')).congr_deriv ?_
    rw [show -(5 / 4 : ℝ) - 1 = -(9 / 4 : ℝ) by norm_num]; ring
  have hf_bound : ∀ z : ℝ, ‖-(5 / 2 : ℝ) * z * (1 + z ^ 2) ^ (-(9 / 4 : ℝ))‖ ≤ 5 / 4 := by
    intro z
    have hpos : 0 < 1 + z ^ 2 := one_add_sq_pos' z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    have hz_le : |z| ≤ (1 + z ^ 2) / 2 := by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
    have hpow_le : (1 + z ^ 2) * (1 + z ^ 2) ^ (-(9 / 4 : ℝ)) ≤ 1 := by
      have h1 : (1 + z ^ 2) * (1 + z ^ 2) ^ (-(9 / 4 : ℝ)) =
          (1 + z ^ 2) ^ ((1 : ℝ) + -(9 / 4 : ℝ)) := by
        rw [Real.rpow_add hpos, Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg z]) (by norm_num)
    calc
      (5 / 2 : ℝ) * |z| * (1 + z ^ 2) ^ (-(9 / 4 : ℝ))
          ≤ (5 / 2 : ℝ) * ((1 + z ^ 2) / 2) * (1 + z ^ 2) ^ (-(9 / 4 : ℝ)) := by gcongr
      _ = (5 / 4 : ℝ) * ((1 + z ^ 2) * (1 + z ^ 2) ^ (-(9 / 4 : ℝ))) := by ring
      _ ≤ 5 / 4 := mul_le_of_le_one_right (by norm_num) hpow_le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hf_deriv z).hasDerivWithinAt) (fun z _ ↦ hf_bound z)
    convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, f] using hmv

/-- **Sobolev chain-rule FTC for `auxG ∘ derivFun u` on `[0, 1]`.**
Since `u' ∈ W^{1,2}(0, 1)` and `G ∈ C¹(ℝ)` has bounded derivative `|G'| ≤ 1` with `G(0) = 0`,
`G ∘ u' ∈ W^{1,2}(0, 1)` satisfies `G(u'(t)) - G(u'(s)) = ∫_s^t u''(r) / (1 + u'(r)^2)^(5/4) dr`.
-/
theorem integral_auxG_derivFun_eq_sub (u : W22Unit) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ r in s..t, deriv2Lp u r / (1 + derivFun u r ^ 2) ^ (5 / 4 : ℝ) =
      auxG (derivFun u t) - auxG (derivFun u s) := by
  have hM : ∀ z : ℝ, ‖deriv auxG z‖₊ ≤ (1 : NNReal) := by
    intro z
    rw [deriv_auxG, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos' z) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg z]) (by norm_num)
  let du : TauCeti.W1p volume omega01 2 := TauCeti.Wkp.derivW1pL 0 1 2 u
  let w : TauCeti.W1p volume omega01 2 :=
    TauCeti.W1p.contDiffComp (p := 2) (by norm_num) (contDiff_auxG (n := 1)) hM auxG_zero du
  have hdu_val : (TauCeti.W1p.value du : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      derivFun u := by
    dsimp only [du]
    rw [TauCeti.Wkp.value_derivW1pL, ← TauCeti.Wkp.firstOrder_one]
    exact gradient_ae_eq_derivFun u
  have hdu_grad : (TauCeti.W1p.gradient du : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      deriv2Lp u :=
    gradient_derivW1pL_ae_eq_deriv2Lp u
  have hw_val : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ auxG (derivFun u x) := by
    filter_upwards [TauCeti.W1p.value_contDiffComp_ae (p := 2) (by norm_num)
      (contDiff_auxG (n := 1)) hM auxG_zero du, hdu_val] with x hx1 hx2
    rw [hx1, hx2]
  have hw_grad : (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ deriv2Lp u x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) := by
    filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae (p := 2) (by norm_num)
      (contDiff_auxG (n := 1)) hM auxG_zero du, hdu_val, hdu_grad] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, deriv_auxG, smul_eq_mul, Real.rpow_neg (one_add_sq_pos' _).le,
      mul_comm, ← div_eq_mul_inv]
  let rep : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Icc (0 : ℝ) 1 ↦ auxG (derivFun u x.1),
      (continuous_auxG.comp (continuous_derivFun u)).comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one w = rep := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one]
    filter_upwards [hw_val, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]
    simp [rep, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI),
      derivFun_of_mem_Icc u (Ioo_subset_Icc_self hxI)]
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w
    ⟨s, hs⟩ ⟨t, ht⟩
  rw [hrep] at hftc
  have hcongr : ∫ r in s..t, (TauCeti.W1p.gradient w : ℝ → ℝ) r =
      ∫ r in s..t, deriv2Lp u r / (1 + derivFun u r ^ 2) ^ (5 / 4 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo := (ae_restrict_iff' measurableSet_Ioo).1 hw_grad
    filter_upwards [hIoo, volume.ae_ne 0, volume.ae_ne 1] with r hr h0 h1 hr_mem
    have hrIcc : r ∈ Icc (0 : ℝ) 1 := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hr_mem
    exact hr ⟨lt_of_le_of_ne hrIcc.1 h0.symm, lt_of_le_of_ne hrIcc.2 h1⟩
  rw [← hcongr, hftc]
  rfl

/-- **Cauchy-Schwarz inequality for `G ∘ u'` on `[a, b] ⊆ [0, 1]`.**
For `u ∈ W^{2,2}(0, 1)` and `0 ≤ a ≤ b ≤ 1`,
`(G(u'(b)) - G(u'(a)))^2 ≤ (b - a) * ∫_a^b u''(r)^2 / (1 + u'(r)^2)^(5/2) dr`. -/
theorem sq_auxG_derivFun_sub_le (u : W22Unit) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    (auxG (derivFun u b) - auxG (derivFun u a)) ^ 2 ≤
      (b - a) * ∫ r in a..b, deriv2Lp u r ^ 2 / (1 + derivFun u r ^ 2) ^ (5 / 2 : ℝ) := by
  let g : ℝ → ℝ := fun r ↦ deriv2Lp u r / (1 + derivFun u r ^ 2) ^ (5 / 4 : ℝ)
  have hg2_eq : ∀ r, g r ^ 2 = deriv2Lp u r ^ 2 / (1 + derivFun u r ^ 2) ^ (5 / 2 : ℝ) := by
    intro r
    dsimp only [g]
    rw [div_pow]
    congr 1
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (one_add_sq_pos' _).le]
    norm_num
  have hg_int01 : IntegrableOn g (Ioo (0 : ℝ) 1) volume := by
    refine (integrable_deriv2Lp u).norm.mono' ?_ (Eventually.of_forall fun r ↦ ?_)
    · have hcont : Continuous (fun r ↦ ((1 + derivFun u r ^ 2) ^ (5 / 4 : ℝ))⁻¹) :=
        ((continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const
          fun _ ↦ Or.inr (by norm_num)).inv₀ fun r ↦
            (Real.rpow_pos_of_pos (one_add_sq_pos' _) _).ne'
      exact ((memLp_deriv2Lp u).aestronglyMeasurable.mul hcont.aestronglyMeasurable).congr
        (Eventually.of_forall fun r ↦ (div_eq_mul_inv _ _).symm)
    · have hden : 1 ≤ (1 + derivFun u r ^ 2) ^ (5 / 4 : ℝ) :=
        Real.one_le_rpow (by nlinarith [sq_nonneg (derivFun u r)]) (by norm_num)
      change ‖g r‖ ≤ ‖deriv2Lp u r‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos' _) _)]
      exact div_le_self (abs_nonneg _) hden
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.1 hb.2
  have hg_ii : IntervalIntegrable g volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hg_int01).mono_set hsub
  have hg2_ii : IntervalIntegrable (fun r ↦ g r ^ 2) volume a b := by
    have h1 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (integrableOn_bendingEnergy_integrand u)).mono_set hsub
    exact h1.congr (fun r _ ↦ (hg2_eq r).symm)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let L : ℝ := b - a
    have hL : 0 < L := sub_pos.2 hlt
    let I : ℝ := ∫ r in a..b, g r
    let J : ℝ := ∫ r in a..b, g r ^ 2
    have hnonneg : 0 ≤ ∫ r in a..b, (L * g r - I) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun r _ ↦ sq_nonneg _
    have hexp : ∫ r in a..b, (L * g r - I) ^ 2 = L ^ 2 * J - 2 * L * I * I + I ^ 2 * L := by
      have hcongr : ∫ r in a..b, (L * g r - I) ^ 2 =
          ∫ r in a..b, (L ^ 2 * g r ^ 2 - (2 * L * I) * g r + I ^ 2) :=
        intervalIntegral.integral_congr fun r _ ↦ by ring
      rw [hcongr,
        intervalIntegral.integral_add ((hg2_ii.const_mul _).sub (hg_ii.const_mul _))
          intervalIntegrable_const,
        intervalIntegral.integral_sub (hg2_ii.const_mul _) (hg_ii.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [L, I, J]; ring
    rw [hexp] at hnonneg
    have hI_eq : I = auxG (derivFun u b) - auxG (derivFun u a) :=
      integral_auxG_derivFun_eq_sub u ha hb
    have hJ_eq : J = ∫ r in a..b, deriv2Lp u r ^ 2 / (1 + derivFun u r ^ 2) ^ (5 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun r _ ↦ hg2_eq r
    rw [← hI_eq, ← hJ_eq]
    nlinarith

/-- **Slope bound (, `AltCaffarelliElastica.tex`, lines 416–418).**
For every symmetric `u ∈ W^{2,2}(0, 1)` and `x₀ ∈ [0, 1]`,
`4 * G(|u'(x₀)|)^2 ≤ ℬ(u)`. -/
theorem four_mul_auxG_abs_derivFun_sq_le_bendingEnergy {u : W22Unit}
    (hsym : IsSymmetricGraph u) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    4 * auxG |derivFun u x₀| ^ 2 ≤ bendingEnergy u := by
  have hle_half : ∀ y ∈ Icc (0 : ℝ) (1 / 2), 4 * auxG |derivFun u y| ^ 2 ≤ bendingEnergy u := by
    intro y hy
    have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
    have h1y01 : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hcs := sq_auxG_derivFun_sub_le u hy01 h1y01 (by linarith [hy.2])
    have hdiff : auxG (derivFun u (1 - y)) - auxG (derivFun u y) = -2 * auxG (derivFun u y) := by
      rw [hsym.derivFun_one_sub hy01, auxG_neg]; ring
    have hlhs : (auxG (derivFun u (1 - y)) - auxG (derivFun u y)) ^ 2 =
        4 * auxG |derivFun u y| ^ 2 := by
      rw [hdiff, ← abs_auxG]; nlinarith [sq_abs (auxG (derivFun u y))]
    have hint_le : ∫ r in y..(1 - y), deriv2Lp u r ^ 2 / (1 + derivFun u r ^ 2) ^ (5 / 2 : ℝ) ≤
        bendingEnergy u := by
      rw [bendingEnergy_def, intervalIntegral.integral_of_le (by linarith [hy.2])]
      refine setIntegral_mono_set (integrableOn_bendingEnergy_integrand u)
        (Eventually.of_forall fun _ ↦
          div_nonneg (sq_nonneg _) (Real.rpow_nonneg (one_add_sq_pos' _).le _)) ?_
      filter_upwards [volume.ae_ne 1] with r hr1 hr
      exact ⟨lt_of_le_of_lt hy.1 hr.1, lt_of_le_of_ne (by linarith [hr.2, hy.1]) hr1⟩
    have hint_nn : 0 ≤ ∫ r in y..(1 - y),
        deriv2Lp u r ^ 2 / (1 + derivFun u r ^ 2) ^ (5 / 2 : ℝ) :=
      intervalIntegral.integral_nonneg (by linarith [hy.2]) fun _ _ ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (one_add_sq_pos' _).le _)
    have hlen : (1 - y) - y ≤ 1 := by linarith [hy.1]
    nlinarith
  rcases le_or_gt x₀ (1 / 2 : ℝ) with hle | hgt
  · exact hle_half x₀ ⟨hx₀.1, hle⟩
  · have h := hle_half (1 - x₀) ⟨by linarith [hx₀.2], by linarith⟩
    rwa [hsym.derivFun_one_sub hx₀, abs_neg] at h

/-- **Lower semicontinuity of `posMeasure` under uniform convergence on `[0, 1]`**
(`AltCaffarelliElastica.tex`, lines 450–457). -/
theorem posMeasure_le_liminf_of_tendsto {u : ℕ → W22Unit} {uStar : W22Unit}
    (htend : Tendsto (fun n ↦ valRep (u n)) atTop (𝓝 (valRep uStar))) :
    posMeasure uStar ≤ liminf (fun n ↦ posMeasure (u n)) atTop := by
  have htend_pt : ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ valFun (u n) x) atTop (𝓝 (valFun uStar x)) := by
    intro x hx
    have hcont : Continuous (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨x, Ioo_subset_Icc_self hx⟩) :=
      (ContinuousMap.evalCLM ℝ (⟨x, Ioo_subset_Icc_self hx⟩ : Icc (0 : ℝ) 1)).continuous
    have h := (hcont.tendsto (valRep uStar)).comp htend
    simpa only [Function.comp_def, ← valFun_of_mem_Icc _ (Ioo_subset_Icc_self hx)] using h
  let S_star : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun uStar x}
  let S : ℕ → Set ℝ := fun n ↦ {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun (u n) x}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    measurableSet_Ioo.inter (isOpen_lt continuous_const (continuous_valFun (u n))).measurableSet
  have hSstar_meas : MeasurableSet S_star :=
    measurableSet_Ioo.inter (isOpen_lt continuous_const (continuous_valFun uStar)).measurableSet
  have hpt_ind : ∀ x, S_star.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≤
      liminf (fun n ↦ (S n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) atTop := by
    intro x
    by_cases hx : x ∈ S_star
    · rw [Set.indicator_of_mem hx]
      have hev : ∀ᶠ n in atTop, x ∈ S n :=
        ((htend_pt x hx.1).eventually (Ioi_mem_nhds hx.2)).mono fun n hn ↦ ⟨hx.1, hn⟩
      have hlim : Tendsto (fun n ↦ (S n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn 1).symm)
      rw [hlim.liminf_eq]
    · simp [hx]
  have hfatou : volume S_star ≤ liminf (fun n ↦ volume (S n)) atTop := by
    have h1 : ∫⁻ x, S_star.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≤
        liminf (fun n ↦ ∫⁻ x, (S n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) atTop :=
      (lintegral_mono hpt_ind).trans
        (lintegral_liminf_le fun n ↦ Measurable.indicator measurable_const (hS_meas n))
    simpa [hSstar_meas, hS_meas] using h1
  have hstar_ne : volume S_star ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
      (measure_mono (sep_subset (Ioo (0 : ℝ) 1) _))
  have hS_ne : ∀ n, volume (S n) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
      (measure_mono (sep_subset (Ioo (0 : ℝ) 1) _))
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun n ↦ posMeasure_le_one (u n)) ?_
  rcases lt_or_ge b 0 with hb0 | hb0
  · exact Eventually.of_forall fun n ↦ hb0.le.trans (posMeasure_nonneg (u n))
  · have hlt_enn : ENNReal.ofReal b < liminf (fun n ↦ volume (S n)) atTop := by
      have hlt_s : ENNReal.ofReal b < volume S_star := by
        rw [ENNReal.ofReal_lt_iff_lt_toReal hb0 hstar_ne]
        simpa only [posMeasure_def, measureReal_def] using hb
      exact hlt_s.trans_le hfatou
    refine (eventually_lt_of_lt_liminf hlt_enn).mono fun n hn ↦ ?_
    rw [ENNReal.ofReal_lt_iff_lt_toReal hb0 (hS_ne n)] at hn
    simpa only [posMeasure_def, measureReal_def] using hn.le

private lemma integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (Ioo (0 : ℝ) 1) volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) (Ioo (0 : ℝ) 1) volume) :
    ∫ x in Ioo (0 : ℝ) 1, f x * g x ≤
      Real.sqrt (∫ x in Ioo (0 : ℝ) 1, f x ^ 2) *
        Real.sqrt (∫ x in Ioo (0 : ℝ) 1, g x ^ 2) := by
  have hfg : IntegrableOn (fun x ↦ f x * g x) (Ioo (0 : ℝ) 1) volume := by
    refine ((hf2.add hg2).div_const 2).mono' (hf.mul hg) (Eventually.of_forall fun x ↦ ?_)
    change ‖f x * g x‖ ≤ (f x ^ 2 + g x ^ 2) / 2
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  set A := ∫ x in Ioo (0 : ℝ) 1, f x ^ 2
  set B := ∫ x in Ioo (0 : ℝ) 1, g x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hfae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hf2).1 hA0.symm
    have hint0 : ∫ x in Ioo (0 : ℝ) 1, f x * g x = 0 := integral_eq_zero_of_ae <|
      hfae.mono fun x hx ↦ by simp [sq_eq_zero_iff.1 hx]
    rw [hint0, ← hA0, Real.sqrt_zero, zero_mul]
  · rcases eq_or_lt_of_le hB with hB0 | hBpos
    · have hgae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hg2).1 hB0.symm
      have hint0 : ∫ x in Ioo (0 : ℝ) 1, f x * g x = 0 := integral_eq_zero_of_ae <|
        hgae.mono fun x hx ↦ by simp [sq_eq_zero_iff.1 hx]
      rw [hint0, ← hB0, Real.sqrt_zero, mul_zero]
    · set a := Real.sqrt A
      set b := Real.sqrt B
      have hsq : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, (b * f x - a * g x) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ x in Ioo (0 : ℝ) 1, (b * f x - a * g x) ^ 2 =
          b ^ 2 * A - 2 * a * b * (∫ x in Ioo (0 : ℝ) 1, f x * g x) + a ^ 2 * B := by
        have h1 : (fun x ↦ (b * f x - a * g x) ^ 2) =
            fun x ↦ (b ^ 2 * f x ^ 2 - (2 * a * b) * (f x * g x)) + a ^ 2 * g x ^ 2 :=
          funext fun _ ↦ by ring
        rw [h1,
          integral_add (f := fun x ↦ b ^ 2 * f x ^ 2 - (2 * a * b) * (f x * g x))
            ((hf2.const_mul (b ^ 2)).sub (hfg.const_mul (2 * a * b))) (hg2.const_mul (a ^ 2)),
          integral_sub (hf2.const_mul (b ^ 2)) (hfg.const_mul (2 * a * b)),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
      rw [hexp, Real.sq_sqrt hA, Real.sq_sqrt hB] at hsq
      have hab_pos : 0 < a * b := mul_pos (Real.sqrt_pos.2 hApos) (Real.sqrt_pos.2 hBpos)
      have hab_sq : A * B = (a * b) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
      nlinarith

/-- **Lower semicontinuity of the elastic bending energy `ℬ`**
(`AltCaffarelliElastica.tex`, Claim 3 of Proposition 2.3, lines 458–471). -/
theorem bendingEnergy_le_liminf_of_weak_and_c1_tendsto {u : ℕ → W22Unit} {uStar : W22Unit}
    (hbnd : IsBounded (range u))
    (hderiv : Tendsto (fun n ↦ derivRep (u n)) atTop (𝓝 (derivRep uStar)))
    (hweak : ∀ w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n ↦ ∫ x in Ioo (0 : ℝ) 1, w x * deriv2Lp (u n) x)
        atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, w x * deriv2Lp uStar x))) :
    bendingEnergy uStar ≤ liminf (fun n ↦ bendingEnergy (u n)) atTop := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbnd
  let M : ℝ := max (‖deriv2L‖ * max R 0) 0
  have hd2_norm_le : ∀ n, ‖deriv2Lp (u n)‖ ≤ M := fun n ↦
    ((deriv2L.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left
      ((hR (u n) (mem_range_self n)).trans (le_max_left _ _)) (norm_nonneg deriv2L))).trans
      (le_max_left _ _)
  have hB_le_M2 : ∀ n, bendingEnergy (u n) ≤ M ^ 2 := fun n ↦ by
    have h1 : bendingEnergy (u n) ≤ ∫ x in Ioo (0 : ℝ) 1, deriv2Lp (u n) x ^ 2 := by
      rw [bendingEnergy_def]
      refine setIntegral_mono_on (integrableOn_bendingEnergy_integrand (u n))
        (integrable_deriv2Lp_sq (u n)) measurableSet_Ioo fun x _ ↦ div_le_self (sq_nonneg _)
          (Real.one_le_rpow (by nlinarith [sq_nonneg (derivFun (u n) x)]) (by norm_num))
    have hsq : ∫ x in Ioo (0 : ℝ) 1, deriv2Lp (u n) x ^ 2 = ‖deriv2Lp (u n)‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (deriv2Lp (u n))
    exact (h1.trans_eq hsq).trans (pow_le_pow_left₀ (norm_nonneg _) (hd2_norm_le n) 2)
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ bendingEnergy (u n)) :=
    isCoboundedUnder_ge_of_le atTop hB_le_M2
  rcases eq_or_lt_of_le (bendingEnergy_nonneg uStar) with hB0 | hBpos
  · rw [← hB0]
    exact le_liminf_of_le hcobdd (Eventually.of_forall fun n ↦ bendingEnergy_nonneg (u n))
  · let φ : W22Unit → ℝ → ℝ := fun v x ↦ (1 + derivFun v x ^ 2) ^ (-(5 / 4 : ℝ))
    have hφ_cont : ∀ v, Continuous (φ v) := fun v ↦
      (continuous_const.add ((continuous_derivFun v).pow 2)).rpow_const
        fun _ ↦ Or.inl (one_add_sq_pos' _).ne'
    have hφ_pos : ∀ v x, 0 < φ v x := fun v x ↦ Real.rpow_pos_of_pos (one_add_sq_pos' _) _
    have hφ_le1 : ∀ v x, φ v x ≤ 1 := fun v x ↦
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (derivFun v x)]) (by norm_num)
    have hφ_sq : ∀ v x, φ v x ^ 2 = ((1 + derivFun v x ^ 2) ^ (5 / 2 : ℝ))⁻¹ := fun v x ↦ by
      dsimp only [φ]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (one_add_sq_pos' _).le,
        show -(5 / 4 : ℝ) * (2 : ℕ) = -(5 / 2 : ℝ) by norm_num,
        Real.rpow_neg (one_add_sq_pos' _).le]
    let wfun : ℝ → ℝ := fun x ↦ deriv2Lp uStar x * φ uStar x ^ 2
    have hw_memLp : MemLp wfun 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine (memLp_deriv2Lp uStar).norm.mono'
        ((memLp_deriv2Lp uStar).aestronglyMeasurable.mul
          ((hφ_cont uStar).pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      have hsq1 : φ uStar x ^ 2 ≤ 1 := by nlinarith [hφ_pos uStar x, hφ_le1 uStar x]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (φ uStar x))]
      exact mul_le_of_le_one_right (abs_nonneg _) hsq1
    let w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hw_memLp.toLp wfun
    have hw_coe : (w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] wfun := hw_memLp.coeFn_toLp
    have htend_tot := hweak w
    have hlim_eq : ∫ x in Ioo (0 : ℝ) 1, w x * deriv2Lp uStar x = bendingEnergy uStar := by
      rw [bendingEnergy_def]
      refine integral_congr_ae <| hw_coe.mono fun x hx ↦ ?_
      dsimp only; rw [hx]; dsimp only [wfun]; rw [hφ_sq, div_eq_mul_inv]; ring
    rw [hlim_eq] at htend_tot
    have hprod_int : ∀ n, IntegrableOn (fun x ↦ |deriv2Lp uStar x| * |deriv2Lp (u n) x|)
        (Ioo (0 : ℝ) 1) volume := fun n ↦ by
      refine (((integrable_deriv2Lp_sq uStar).add (integrable_deriv2Lp_sq (u n))).div_const 2).mono'
        ((continuous_abs.comp_aestronglyMeasurable (memLp_deriv2Lp uStar).aestronglyMeasurable).mul
          (continuous_abs.comp_aestronglyMeasurable (memLp_deriv2Lp (u n)).aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ ?_)
      change ‖|deriv2Lp uStar x| * |deriv2Lp (u n) x|‖ ≤
        (deriv2Lp uStar x ^ 2 + deriv2Lp (u n) x ^ 2) / 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      nlinarith [sq_nonneg (|deriv2Lp uStar x| - |deriv2Lp (u n) x|),
        sq_abs (deriv2Lp uStar x), sq_abs (deriv2Lp (u n) x)]
    let A : ℕ → ℝ := fun n ↦
      ∫ x in Ioo (0 : ℝ) 1, (deriv2Lp uStar x * φ uStar x) * (deriv2Lp (u n) x * φ (u n) x)
    let B : ℕ → ℝ := fun n ↦
      ∫ x in Ioo (0 : ℝ) 1,
        (deriv2Lp uStar x * φ uStar x) * deriv2Lp (u n) x * (φ uStar x - φ (u n) x)
    have hB_int : ∀ n, IntegrableOn
        (fun x ↦ (deriv2Lp uStar x * φ uStar x) * deriv2Lp (u n) x * (φ uStar x - φ (u n) x))
        (Ioo (0 : ℝ) 1) volume := fun n ↦ by
      refine ((hprod_int n).const_mul 2).mono'
        ((((memLp_deriv2Lp uStar).aestronglyMeasurable.mul
            (hφ_cont uStar).aestronglyMeasurable).mul
          (memLp_deriv2Lp (u n)).aestronglyMeasurable).mul
          ((hφ_cont uStar).sub (hφ_cont (u n))).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (hφ_pos uStar x)]
      have hdiff : |φ uStar x - φ (u n) x| ≤ 2 := abs_le.2
        ⟨by linarith [hφ_pos uStar x, hφ_le1 (u n) x], by linarith [hφ_pos (u n) x, hφ_le1 uStar x]⟩
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg (deriv2Lp uStar x)) (hφ_le1 uStar x))
        (abs_nonneg (deriv2Lp (u n) x))
      linarith [mul_le_mul h1 hdiff (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hsplit : ∀ n, ∫ x in Ioo (0 : ℝ) 1, w x * deriv2Lp (u n) x = A n + B n := fun n ↦ by
      have hcongr : ∫ x in Ioo (0 : ℝ) 1, w x * deriv2Lp (u n) x = ∫ x in Ioo (0 : ℝ) 1,
          ((deriv2Lp uStar x * φ uStar x) * (deriv2Lp (u n) x * φ (u n) x) +
            (deriv2Lp uStar x * φ uStar x) * deriv2Lp (u n) x * (φ uStar x - φ (u n) x)) :=
        integral_congr_ae <| hw_coe.mono fun x hx ↦ by dsimp only; rw [hx]; dsimp only [wfun]; ring
      have hA_int : IntegrableOn
          (fun x ↦ (deriv2Lp uStar x * φ uStar x) * (deriv2Lp (u n) x * φ (u n) x))
          (Ioo (0 : ℝ) 1) volume := by
        refine (hprod_int n).mono'
          (((memLp_deriv2Lp uStar).aestronglyMeasurable.mul
              (hφ_cont uStar).aestronglyMeasurable).mul
            ((memLp_deriv2Lp (u n)).aestronglyMeasurable.mul (hφ_cont (u n)).aestronglyMeasurable))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (hφ_pos uStar x), abs_of_pos (hφ_pos (u n) x)]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hφ_le1 uStar x))
          (mul_le_of_le_one_right (abs_nonneg _) (hφ_le1 (u n) x))
          (mul_nonneg (abs_nonneg _) (hφ_pos _ _).le) (abs_nonneg _)
      rw [hcongr, integral_add hA_int (hB_int n)]
    have hB_tendsto : Tendsto B atTop (𝓝 0) := by
      let C : ℝ := (5 / 4 : ℝ) * (‖deriv2Lp uStar‖ * M)
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hderiv).const_mul C :
          Tendsto (fun n ↦ C * ‖derivRep (u n) - derivRep uStar‖) atTop (𝓝 0))
      rw [Real.norm_eq_abs]
      have hB_abs : |B n| ≤ ((5 / 4 : ℝ) * ‖derivRep (u n) - derivRep uStar‖) *
            ∫ x in Ioo (0 : ℝ) 1, |deriv2Lp uStar x| * |deriv2Lp (u n) x| := by
        refine abs_integral_le_integral_abs.trans ?_
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_mono_on (hB_int n).abs ((hprod_int n).const_mul _)
          measurableSet_Ioo fun x hx ↦ ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hφ_pos uStar x)]
        have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
        have hlip : |φ uStar x - φ (u n) x| ≤
            (5 / 4 : ℝ) * ‖derivRep (u n) - derivRep uStar‖ := by
          refine (abs_one_add_sq_neg_five_fourths_sub_le _ _).trans
            (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          rw [derivFun_of_mem_Icc uStar hxI, derivFun_of_mem_Icc (u n) hxI, abs_sub_comm]
          exact ContinuousMap.norm_coe_le_norm (derivRep (u n) - derivRep uStar) ⟨x, hxI⟩
        have hp1 := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg (deriv2Lp uStar x)) (hφ_le1 uStar x))
          (abs_nonneg (deriv2Lp (u n) x))
        exact (mul_le_mul hp1 hlip (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
      have hcs_prod : ∫ x in Ioo (0 : ℝ) 1, |deriv2Lp uStar x| * |deriv2Lp (u n) x| ≤
          ‖deriv2Lp uStar‖ * M := by
        have hcs := integral_mul_le_sqrt_mul_sqrt
          (continuous_abs.comp_aestronglyMeasurable (memLp_deriv2Lp uStar).aestronglyMeasurable)
          (continuous_abs.comp_aestronglyMeasurable (memLp_deriv2Lp (u n)).aestronglyMeasurable)
          ((integrable_deriv2Lp_sq uStar).congr (Eventually.of_forall fun _ ↦ (sq_abs _).symm))
          ((integrable_deriv2Lp_sq (u n)).congr (Eventually.of_forall fun _ ↦ (sq_abs _).symm))
        have hsq : ∀ v : W22Unit, ∫ x in Ioo (0 : ℝ) 1, |deriv2Lp v x| ^ 2 = ‖deriv2Lp v‖ ^ 2 :=
          fun v ↦ by simpa only [Real.norm_eq_abs] using Lp.integral_norm_sq_eq_norm_sq (deriv2Lp v)
        rw [hsq uStar, hsq (u n), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left (hd2_norm_le n) (norm_nonneg _))
      exact (hB_abs.trans (mul_le_mul_of_nonneg_left hcs_prod (by positivity))).trans_eq
        (by dsimp only [C]; ring)
    have hA_tendsto : Tendsto A atTop (𝓝 (bendingEnergy uStar)) := by
      simpa using ((htend_tot.congr hsplit).sub hB_tendsto)
    have hA_cs : ∀ n, A n ≤ Real.sqrt (bendingEnergy uStar) * Real.sqrt (bendingEnergy (u n)) := by
      intro n
      have hsq_eq : ∀ v : W22Unit, ∀ x : ℝ, (deriv2Lp v x * φ v x) ^ 2 =
          deriv2Lp v x ^ 2 / (1 + derivFun v x ^ 2) ^ (5 / 2 : ℝ) := fun v x ↦ by
        rw [mul_pow, hφ_sq, ← div_eq_mul_inv]
      have hcs := integral_mul_le_sqrt_mul_sqrt
        (f := fun x ↦ deriv2Lp uStar x * φ uStar x)
        (g := fun x ↦ deriv2Lp (u n) x * φ (u n) x)
        ((memLp_deriv2Lp uStar).aestronglyMeasurable.mul (hφ_cont uStar).aestronglyMeasurable)
        ((memLp_deriv2Lp (u n)).aestronglyMeasurable.mul (hφ_cont (u n)).aestronglyMeasurable)
        ((integrableOn_bendingEnergy_integrand uStar).congr
          (Eventually.of_forall fun x ↦ (hsq_eq uStar x).symm))
        ((integrableOn_bendingEnergy_integrand (u n)).congr
          (Eventually.of_forall fun x ↦ (hsq_eq (u n) x).symm))
      simpa only [A, hsq_eq, ← bendingEnergy_def] using hcs
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_liminf_of_le hcobdd ?_
    rcases lt_or_ge b 0 with hb0 | hb0
    · exact Eventually.of_forall fun n ↦ hb0.le.trans (bendingEnergy_nonneg (u n))
    · have hdiv_tend : Tendsto (fun n ↦ A n / Real.sqrt (bendingEnergy uStar)) atTop
          (𝓝 (Real.sqrt (bendingEnergy uStar))) := by
        have h := hA_tendsto.div_const (Real.sqrt (bendingEnergy uStar))
        have heq : bendingEnergy uStar / Real.sqrt (bendingEnergy uStar) =
            Real.sqrt (bendingEnergy uStar) := by
          rw [div_eq_iff (Real.sqrt_pos.2 hBpos).ne', Real.mul_self_sqrt hBpos.le]
        rwa [heq] at h
      refine (hdiv_tend.eventually (Ioi_mem_nhds (Real.sqrt_lt_sqrt hb0 hb))).mono fun n hn ↦ ?_
      have hle_sqrt : Real.sqrt b ≤ Real.sqrt (bendingEnergy (u n)) :=
        hn.le.trans ((div_le_iff₀ (Real.sqrt_pos.2 hBpos)).2 (by linarith [hA_cs n]))
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg b) hle_sqrt 2
      rwa [Real.sq_sqrt hb0, Real.sq_sqrt (bendingEnergy_nonneg (u n))] at hsq

private lemma abs_derivFun_le_auxGInv_of_bendingEnergy_le {u : W22Unit} {K : ℝ}
    (hsym : IsSymmetricGraph u) (hK0 : 0 ≤ K) (hKlt : K < c0 ^ 2)
    (hB : bendingEnergy u ≤ K) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |derivFun u x| ≤ auxGInv (Real.sqrt K / 2) := by
  have hrad_lt : Real.sqrt K / 2 < c0 / 2 := by
    have : Real.sqrt K < c0 := by
      rw [← Real.sqrt_sq c0_pos.le]; exact Real.sqrt_lt_sqrt hK0 hKlt
    linarith
  have h4G : 4 * auxG |derivFun u x| ^ 2 ≤ K :=
    (four_mul_auxG_abs_derivFun_sq_le_bendingEnergy hsym hx).trans hB
  have hG_le : auxG |derivFun u x| ≤ Real.sqrt K / 2 := by
    have hG_nn : 0 ≤ auxG |derivFun u x| := auxG_nonneg_iff.2 (abs_nonneg _)
    have hsq : (2 * auxG |derivFun u x|) ^ 2 ≤ Real.sqrt K ^ 2 := by
      rw [Real.sq_sqrt hK0]; linarith
    nlinarith [Real.sqrt_nonneg K]
  have hmem2 : Real.sqrt K / 2 ∈ Ioo (-c0 / 2) (c0 / 2) :=
    ⟨by linarith [Real.sqrt_nonneg K, c0_pos], hrad_lt⟩
  simpa only [auxGInv_auxG] using monotoneOn_auxGInv (auxG_mem_Ioo _) hmem2 hG_le

/-- **Proposition 2.3 (, `AltCaffarelliElastica.tex`, lines 401–475).**
If `θ, h > 0` and `inf_{𝒜_sym(h)} ℰ_θ < c₀ ^ 2`, then `ℰ_θ` attains its infimum in `𝒜_sym(h)`. -/
theorem exists_minimizer_of_infEnergy_lt_c0Sq {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    (hlt : infEnergy θ h < c0 ^ 2) :
    ∃ u : W22Unit, IsMinimizer θ h u := by
  have hinf_nn : 0 ≤ infEnergy θ h :=
    (le_infEnergy_iff hθ.le).2 fun u _ ↦ altCaffarelliEnergy_nonneg hθ.le u
  set δ : ℝ := (c0 ^ 2 - infEnergy θ h) / 2 with hδ_def
  have hδ_pos : 0 < δ := by linarith
  have hmin_seq : ∀ n : ℕ, ∃ v ∈ admissibleSym h,
      altCaffarelliEnergy θ v < infEnergy θ h + min δ (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hpos : 0 < min δ (1 / ((n : ℝ) + 1)) := lt_min hδ_pos (by positivity)
    have hlt_inf : infEnergy θ h < infEnergy θ h + min δ (1 / ((n : ℝ) + 1)) := by linarith
    rw [infEnergy_def] at hlt_inf
    obtain ⟨_, ⟨v, hv, rfl⟩, hy⟩ := exists_lt_of_csInf_lt
      ((admissibleSym_nonempty h).image (altCaffarelliEnergy θ)) hlt_inf
    exact ⟨v, hv, hy⟩
  choose u hu_adm hu_lt using hmin_seq
  have hu_B_le : ∀ n, bendingEnergy (u n) ≤ c0 ^ 2 - δ := fun n ↦ by
    have := (hu_lt n).le.trans (add_le_add_right (min_le_left _ _) _)
    linarith [altCaffarelliEnergy_def θ (u n), mul_nonneg hθ.le (posMeasure_nonneg (u n))]
  have hu_tend : Tendsto (fun n ↦ altCaffarelliEnergy θ (u n)) atTop (𝓝 (infEnergy θ h)) := by
    have htop : Tendsto (fun n : ℕ ↦ infEnergy θ h + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (infEnergy θ h)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := infEnergy θ h)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun n ↦ infEnergy_le_of_mem hθ.le (hu_adm n))
      (fun n ↦ (hu_lt n).le.trans (add_le_add_right (min_le_right _ _) _))
  -- Claim 1: uniform `C⁰` bound on `u_n'`
  have hc0δ_pos : 0 < c0 ^ 2 - δ := by linarith
  let M₁ : ℝ := auxGInv (Real.sqrt (c0 ^ 2 - δ) / 2)
  have hM₁_nn : 0 ≤ M₁ := auxGInv_nonneg (by positivity) (by
    have : Real.sqrt (c0 ^ 2 - δ) < c0 :=
      (Real.sqrt_lt_sqrt hc0δ_pos.le (by linarith)).trans_eq (Real.sqrt_sq c0_pos.le)
    linarith)
  have hC1_bnd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |derivFun (u n) x| ≤ M₁ := fun n x hx ↦
    abs_derivFun_le_auxGInv_of_bendingEnergy_le (hu_adm n).1 hc0δ_pos.le (by linarith)
      (hu_B_le n) hx
  -- Claim 2: boundedness in `W^{2,2}(0, 1)`
  have hC0_bnd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |valFun (u n) x| ≤ h + M₁ := fun n x hx ↦ by
    have hftc := integral_derivFun_eq_sub (u n) (left_mem_Icc.2 zero_le_one) hx
    rw [(hu_adm n).2.1] at hftc
    have hint_le : |∫ r in (0 : ℝ)..x, derivFun (u n) r| ≤ M₁ := by
      have h2 : ∫ r in (0 : ℝ)..x, |derivFun (u n) r| ≤ ∫ _r in (0 : ℝ)..x, M₁ :=
        intervalIntegral.integral_mono_on hx.1
          ((continuous_derivFun (u n)).abs.intervalIntegrable 0 x)
          intervalIntegrable_const fun r hr ↦ hC1_bnd n r ⟨hr.1, hr.2.trans hx.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
      exact ((intervalIntegral.abs_integral_le_integral_abs hx.1).trans h2).trans
        (mul_le_of_le_one_left hM₁_nn hx.2)
    have hval : valFun (u n) x = h + ∫ r in (0 : ℝ)..x, derivFun (u n) r := by linarith
    rw [hval]; linarith [abs_add_le h (∫ r in (0 : ℝ)..x, derivFun (u n) r), abs_of_pos hh]
  have hD2_bnd : ∀ n, ∫ x in Ioo (0 : ℝ) 1, deriv2Lp (u n) x ^ 2 ≤
      (1 + M₁ ^ 2) ^ (5 / 2 : ℝ) * (c0 ^ 2 - δ) := fun n ↦ by
    have h1 : ∫ x in Ioo (0 : ℝ) 1, deriv2Lp (u n) x ^ 2 ≤
        ∫ x in Ioo (0 : ℝ) 1, (1 + M₁ ^ 2) ^ (5 / 2 : ℝ) *
          (deriv2Lp (u n) x ^ 2 / (1 + derivFun (u n) x ^ 2) ^ (5 / 2 : ℝ)) := by
      refine setIntegral_mono_on (integrable_deriv2Lp_sq (u n))
        ((integrableOn_bendingEnergy_integrand (u n)).const_mul _) measurableSet_Ioo fun x hx ↦ ?_
      have hsq_le : derivFun (u n) x ^ 2 ≤ M₁ ^ 2 := by
        rw [← sq_abs (derivFun (u n) x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC1_bnd n x (Ioo_subset_Icc_self hx)) 2
      have hpow_le : (1 + derivFun (u n) x ^ 2) ^ (5 / 2 : ℝ) ≤ (1 + M₁ ^ 2) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (one_add_sq_pos' _).le (by linarith) (by norm_num)
      rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos (one_add_sq_pos' _) _)]
      exact (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)).trans_eq (mul_comm _ _)
    rw [MeasureTheory.integral_const_mul, ← bendingEnergy_def] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hu_B_le n) (Real.rpow_nonneg (by positivity) _))
  have hbnd : IsBounded (range u) := isBounded_of_c0_c1_deriv2_bounds hC0_bnd hC1_bnd hD2_bnd
  obtain ⟨uStar, φ, hφ, hval, hderiv, hweak⟩ := exists_subseq_weak_and_c1_convergent hbnd
  have hval_pt : ∀ x ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ valFun (u (φ n)) x) atTop (𝓝 (valFun uStar x)) := fun x hx ↦ by
    have hcont : Continuous (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨x, hx⟩) :=
      (ContinuousMap.evalCLM ℝ (⟨x, hx⟩ : Icc (0 : ℝ) 1)).continuous
    simpa only [Function.comp_def, ← valFun_of_mem_Icc _ hx] using (hcont.tendsto _).comp hval
  have huStar_adm : uStar ∈ admissibleSym h := by
    refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
    · have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have heq : (fun n ↦ valFun (u (φ n)) (1 - x)) = fun n ↦ valFun (u (φ n)) x :=
        funext fun n ↦ (hu_adm (φ n)).1 x hx
      exact tendsto_nhds_unique (heq ▸ hval_pt (1 - x) h1x) (hval_pt x hx)
    · have h0 : (fun n ↦ valFun (u (φ n)) 0) = fun _ ↦ h := funext fun n ↦ (hu_adm (φ n)).2.1
      exact tendsto_nhds_unique (hval_pt 0 (left_mem_Icc.2 zero_le_one))
        (h0.symm ▸ tendsto_const_nhds)
    · have h1 : (fun n ↦ valFun (u (φ n)) 1) = fun _ ↦ h := funext fun n ↦ (hu_adm (φ n)).2.2
      exact tendsto_nhds_unique (hval_pt 1 (right_mem_Icc.2 zero_le_one))
        (h1.symm ▸ tendsto_const_nhds)
  -- Claim 3: lower semicontinuity yields `IsMinimizer θ h uStar`
  have hpos_lsc : posMeasure uStar ≤ liminf (fun n ↦ posMeasure (u (φ n))) atTop :=
    posMeasure_le_liminf_of_tendsto hval
  have hB_lsc : bendingEnergy uStar ≤ liminf (fun n ↦ bendingEnergy (u (φ n))) atTop :=
    bendingEnergy_le_liminf_of_weak_and_c1_tendsto
      (hbnd.subset (range_comp_subset_range φ u)) hderiv hweak
  have hE_sub : Tendsto (fun n ↦ altCaffarelliEnergy θ (u (φ n))) atTop (𝓝 (infEnergy θ h)) :=
    hu_tend.comp hφ.tendsto_atTop
  have hE_le : altCaffarelliEnergy θ uStar ≤ infEnergy θ h := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev1 : ∀ᶠ n in atTop, posMeasure uStar - ε / (3 * θ) < posMeasure (u (φ n)) :=
      eventually_lt_of_lt_liminf (by linarith [div_pos hε (by positivity : 0 < 3 * θ)])
        ⟨0, eventually_map.2 (Eventually.of_forall fun n ↦ posMeasure_nonneg _)⟩
    have hev2 : ∀ᶠ n in atTop, bendingEnergy uStar - ε / 3 < bendingEnergy (u (φ n)) :=
      eventually_lt_of_lt_liminf (by linarith)
        ⟨0, eventually_map.2 (Eventually.of_forall fun n ↦ bendingEnergy_nonneg _)⟩
    have hev3 : ∀ᶠ n in atTop, altCaffarelliEnergy θ (u (φ n)) < infEnergy θ h + ε / 3 :=
      hE_sub.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨n, hn1, hn2, hn3⟩ := (hev1.and (hev2.and hev3)).exists
    have hθmul : θ * posMeasure uStar - ε / 3 < θ * posMeasure (u (φ n)) := by
      have hmul := mul_lt_mul_of_pos_left hn1 hθ
      have heq : θ * (posMeasure uStar - ε / (3 * θ)) = θ * posMeasure uStar - ε / 3 := by
        field_simp [hθ.ne']
      linarith
    rw [altCaffarelliEnergy_def θ (u (φ n))] at hn3
    rw [altCaffarelliEnergy_def θ uStar]
    linarith
  exact ⟨uStar, (isMinimizer_iff_eq_infEnergy hθ.le).2
    ⟨huStar_adm, le_antisymm hE_le (infEnergy_le_of_mem hθ.le huStar_adm)⟩⟩

/-- **Corollary 2.4 (, `AltCaffarelliElastica.tex`, lines 477–486).**
For every `0 < θ < c₀ ^ 2` and `h > 0`, `ℰ_θ` admits a minimizer in `𝒜_sym(h)`. -/
theorem exists_minimizer_of_lt_c0Sq {θ h : ℝ} (hθ : 0 < θ) (hθlt : θ < c0 ^ 2) (hh : 0 < h) :
    ∃ u : W22Unit, IsMinimizer θ h u :=
  exists_minimizer_of_infEnergy_lt_c0Sq hθ hh
    (((infEnergy_le_min_theta_c0Sq hθ hh).trans (min_le_left _ _)).trans_lt hθlt)

/-- **Large-height constancy remark (`AltCaffarelliElastica.tex`, lines 487–489).**
If `0 < θ < c₀ ^ 2` and `G⁻¹(√θ / 2) < h`, then every minimizer of `ℰ_θ` in `𝒜_sym(h)` is the
constant function `u ≡ h`. -/
theorem eq_constW22_of_gt_auxGInv {θ h : ℝ} (hθ : 0 < θ) (hθlt : θ < c0 ^ 2)
    (hh : auxGInv (Real.sqrt θ / 2) < h) {u : W22Unit} (hmin : IsMinimizer θ h u) :
    u = constW22 h := by
  have hGinv_pos : 0 < auxGInv (Real.sqrt θ / 2) := auxGInv_pos (by positivity) (by
    have : Real.sqrt θ < c0 := by
      rw [← Real.sqrt_sq c0_pos.le]; exact Real.sqrt_lt_sqrt hθ.le hθlt
    linarith)
  have hE_le : altCaffarelliEnergy θ u ≤ θ := by
    rw [((isMinimizer_iff_eq_infEnergy hθ.le).1 hmin).2]
    exact (infEnergy_le_min_theta_c0Sq hθ (hGinv_pos.trans hh)).trans (min_le_left _ _)
  have hB : bendingEnergy u ≤ θ := by
    linarith [hE_le, altCaffarelliEnergy_def θ u, mul_nonneg hθ.le (posMeasure_nonneg u)]
  have hderiv_le : ∀ x ∈ Icc (0 : ℝ) 1, |derivFun u x| ≤ auxGInv (Real.sqrt θ / 2) := fun x hx ↦
    abs_derivFun_le_auxGInv_of_bendingEnergy_le hmin.1.1 hθ.le hθlt hB hx
  have hpos_all : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < valFun u x := fun x hx ↦ by
    by_contra! hle
    have hftc := integral_derivFun_eq_sub u (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hx)
    rw [hmin.1.2.1] at hftc
    have h2 : ∫ r in (0 : ℝ)..x, |derivFun u r| ≤ ∫ _r in (0 : ℝ)..x, auxGInv (Real.sqrt θ / 2) :=
      intervalIntegral.integral_mono_on hx.1.le ((continuous_derivFun u).abs.intervalIntegrable 0 x)
        intervalIntegrable_const fun r hr ↦ hderiv_le r ⟨hr.1, hr.2.trans hx.2.le⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    have hint_le : |∫ r in (0 : ℝ)..x, derivFun u r| ≤ auxGInv (Real.sqrt θ / 2) :=
      ((intervalIntegral.abs_integral_le_integral_abs hx.1.le).trans h2).trans
        (mul_le_of_le_one_left hGinv_pos.le hx.2.le)
    linarith [neg_le_abs (∫ r in (0 : ℝ)..x, derivFun u r)]
  have hpos_eq : posMeasure u = 1 := by
    rw [posMeasure_def]
    have hset : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} = Ioo (0 : ℝ) 1 := by
      ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hpos_all x hx⟩⟩
    rw [hset, measureReal_def, Real.volume_Ioo]; norm_num
  have hB0 : bendingEnergy u = 0 := by
    rw [altCaffarelliEnergy_def, hpos_eq, mul_one] at hE_le
    exact le_antisymm (by linarith) (bendingEnergy_nonneg u)
  exact eq_constW22_of_bendingEnergy_eq_zero hmin.1 hB0

/-- **Small-height existence remark (`AltCaffarelliElastica.tex`, lines 490–492).**
For arbitrary `θ > 0` and `0 < h < min 1 (c₀ ^ 6 / (θ + 16 / √5) ^ 3)`, `ℰ_θ` admits a minimizer
in `𝒜_sym(h)`. -/
theorem exists_minimizer_of_small_height {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    (hh_small : h < min 1 (c0 ^ 6 / (θ + 16 / Real.sqrt 5) ^ 3)) :
    ∃ u : W22Unit, IsMinimizer θ h u := by
  have hh1 : h < 1 := hh_small.trans_le (min_le_left _ _)
  have hh_c0 : h < c0 ^ 6 / (θ + 16 / Real.sqrt 5) ^ 3 := hh_small.trans_le (min_le_right _ _)
  let A : ℝ := θ + 16 / Real.sqrt 5
  have hA_pos : 0 < A := by positivity
  have hcube : (A * h ^ (1 / 3 : ℝ)) ^ 3 < (c0 ^ 2) ^ 3 := by
    have h13 : (h ^ (1 / 3 : ℝ)) ^ 3 = h := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hh.le]; norm_num
    rw [mul_pow, h13, show (c0 ^ 2) ^ 3 = c0 ^ 6 by ring]
    rwa [lt_div_iff₀ (pow_pos hA_pos 3), mul_comm] at hh_c0
  have hlt_c0 : A * h ^ (1 / 3 : ℝ) < c0 ^ 2 := by
    by_contra! hge
    linarith [pow_le_pow_left₀ (sq_nonneg c0) hge 3]
  exact exists_minimizer_of_infEnergy_lt_c0Sq hθ hh
    ((infEnergy_le_smallHeight hθ hh hh1).trans_lt hlt_c0)

end Papers.arxiv_2610_34447
