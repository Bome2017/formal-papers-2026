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
public import Papers.arxiv_2610_34447.Existence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Basic Nonexistence Theory (`arXiv:2610.34447`, §2.3 & Theorem 1)

This module formalizes Section 2.3 and the existence/nonexistence dichotomy Theorem 1 of
Marius Müller, *An Alt-Caffarelli problem for elastic graphs* (`arXiv:2610.34447`):

* `Papers.arxiv_2610_34447.lt_eight_div_c0Sq_of_isMinimizer`: whenever `c₀ ^ 2 < θ` and `h > 0`,
  any minimizer of `ℰ_θ` in `𝒜_sym(h)` satisfies the strict height bound `h < 8 / c₀ ^ 2`.
* `Papers.arxiv_2610_34447.not_exists_minimizer_of_ge_eight_div_c0Sq` and
  `not_exists_minimizer_of_gt_eight_div_c0Sq`: nonexistence of minimizers for `θ > c₀ ^ 2` and
  `h ≥ 8 / c₀ ^ 2` (in particular `h > 8 / c₀ ^ 2`).
* `Papers.arxiv_2610_34447.theorem_existence_and_nonexistence_part_i`,
  `Papers.arxiv_2610_34447.theorem_existence_and_nonexistence_part_ii`, and
  `Papers.arxiv_2610_34447.theorem_existence_and_nonexistence`: complete
  existence and nonexistence dichotomy above and below the threshold `θ = c₀ ^ 2`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_34447.lt_eight_div_c0Sq_of_isMinimizer`
* `Papers.arxiv_2610_34447.not_exists_minimizer_of_ge_eight_div_c0Sq`
* `Papers.arxiv_2610_34447.not_exists_minimizer_of_gt_eight_div_c0Sq`
* `Papers.arxiv_2610_34447.theorem_existence_and_nonexistence_part_i`
* `Papers.arxiv_2610_34447.theorem_existence_and_nonexistence_part_ii`
* `Papers.arxiv_2610_34447.theorem_existence_and_nonexistence`

## Source correspondence

* `AltCaffarelliElastica.tex`:
  *  (lines 496–512):
    `Papers.arxiv_2610_34447.lt_eight_div_c0Sq_of_isMinimizer`,
    `Papers.arxiv_2610_34447.not_exists_minimizer_of_ge_eight_div_c0Sq`,
    `Papers.arxiv_2610_34447.not_exists_minimizer_of_gt_eight_div_c0Sq`.
  *  (lines 228–233, proof lines 515–517):
    `Papers.arxiv_2610_34447.theorem_existence_and_nonexistence_part_i`,
    `Papers.arxiv_2610_34447.theorem_existence_and_nonexistence_part_ii`,
    `Papers.arxiv_2610_34447.theorem_existence_and_nonexistence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Papers.arxiv_2610_34447

/-! ### Explicit antiderivative for the Cauchy–Schwarz slope envelope -/

private def nonexistPhi (s : ℝ) : ℝ :=
  s * (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) - auxG s * (1 + s ^ 2) ^ (-(1 / 4 : ℝ))

private lemma nonexistPhi_zero : nonexistPhi 0 = 0 := by
  simp [nonexistPhi]

private lemma continuous_nonexistPhi : Continuous nonexistPhi := by
  have hbase : Continuous (fun s : ℝ ↦ 1 + s ^ 2) := continuous_const.add (continuous_pow 2)
  have hne : ∀ s : ℝ, 1 + s ^ 2 ≠ 0 := fun s ↦ (by positivity : 0 < 1 + s ^ 2).ne'
  exact (continuous_id.mul (hbase.rpow_const fun s ↦ Or.inl (hne s))).sub
    (continuous_auxG.mul (hbase.rpow_const fun s ↦ Or.inl (hne s)))

private lemma hasDerivAt_nonexistPhi (s : ℝ) :
    HasDerivAt nonexistPhi ((1 / 2 : ℝ) * s * auxG s * (1 + s ^ 2) ^ (-(5 / 4 : ℝ))) s := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hbase : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).const_add 1)
  have hr1 := hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
  have hr2 := hbase.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hpos.ne')
  have ht1 := (hasDerivAt_id s).mul hr1
  have ht2 := (hasDerivAt_auxG s).mul hr2
  refine (ht1.sub ht2).congr_deriv ?_
  have hexp1 : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  have hexp2 : -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) := by norm_num
  have hpow1 : (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 + s ^ 2) * (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) := by
    calc (1 + s ^ 2) ^ (-(1 / 2 : ℝ))
        = (1 + s ^ 2) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by norm_num
      _ = (1 + s ^ 2) ^ (1 : ℝ) * (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_add hpos _ _
      _ = (1 + s ^ 2) * (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
  have hpow2 : (1 + s ^ 2) ^ (-(5 / 4 : ℝ)) * (1 + s ^ 2) ^ (-(1 / 4 : ℝ)) =
      (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hpos]
    norm_num
  rw [hexp1, hexp2, hpow1, hpow2, id_eq]
  ring

private lemma nonexistPhi_lt_one {s : ℝ} (hs : 0 ≤ s) : nonexistPhi s < 1 := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hG : 0 ≤ auxG s := auxG_nonneg_iff.2 hs
  have hterm2 : 0 ≤ auxG s * (1 + s ^ 2) ^ (-(1 / 4 : ℝ)) :=
    mul_nonneg hG (Real.rpow_nonneg hpos.le _)
  have hsqrt : s < Real.sqrt (1 + s ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hpow : (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + s ^ 2))⁻¹ := by
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  have hterm1 : s * (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [hpow, ← div_eq_mul_inv, div_lt_one (Real.sqrt_pos.2 hpos)]
    exact hsqrt
  change s * (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) - auxG s * (1 + s ^ 2) ^ (-(1 / 4 : ℝ)) < 1
  linarith

private def upperSlope (c t : ℝ) : ℝ :=
  auxGInv (c / 2 * Real.sqrt (1 - 2 * t))

private lemma mul_sqrt_mem_Ioo {c t : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ c0)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (hlt : c < c0 ∨ 0 < t) :
    c / 2 * Real.sqrt (1 - 2 * t) ∈ Ioo (-c0 / 2) (c0 / 2) := by
  have hnonneg : 0 ≤ c / 2 * Real.sqrt (1 - 2 * t) := by positivity
  refine ⟨by linarith [c0_pos], ?_⟩
  rcases hlt with hcc0 | ht0
  · have hsq_le : Real.sqrt (1 - 2 * t) ≤ 1 := by
      calc Real.sqrt (1 - 2 * t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [ht.1])
        _ = 1 := Real.sqrt_one
    nlinarith [c0_pos, Real.sqrt_nonneg (1 - 2 * t)]
  · have hsq_lt : Real.sqrt (1 - 2 * t) < 1 :=
      (Real.sqrt_lt' (by norm_num)).2 (by linarith)
    nlinarith [c0_pos, Real.sqrt_nonneg (1 - 2 * t)]

private lemma continuousOn_upperSlope_c0 {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (upperSlope c0) (Icc ε (1 / 2)) := by
  have harg : Continuous (fun t : ℝ ↦ c0 / 2 * Real.sqrt (1 - 2 * t)) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul
      continuous_id)))
  refine continuousOn_auxGInv.comp harg.continuousOn fun t ht ↦ ?_
  have ht0 : 0 < t := hε.trans_le ht.1
  exact mul_sqrt_mem_Ioo c0_pos.le le_rfl ⟨ht0.le, ht.2⟩ (Or.inr ht0)

private lemma integral_upperSlope_c0_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∫ t in ε..(1 / 2 : ℝ), upperSlope c0 t ≤ 8 / c0 ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ -(8 / c0 ^ 2) * nonexistPhi (upperSlope c0 t)
  have hS_cont : ContinuousOn (upperSlope c0) (Icc ε (1 / 2)) :=
    continuousOn_upperSlope_c0 hε
  have hF_cont : ContinuousOn F (Icc ε (1 / 2)) :=
    continuousOn_const.mul (continuous_nonexistPhi.comp_continuousOn hS_cont)
  have hF_deriv : ∀ t ∈ Ioo ε (1 / 2), HasDerivAt F (upperSlope c0 t) t := by
    intro t ht
    have ht0 : 0 < t := hε.trans ht.1
    have h12t : 0 < 1 - 2 * t := by linarith [ht.2]
    have hsq_pos : 0 < Real.sqrt (1 - 2 * t) := Real.sqrt_pos.2 h12t
    have hmem : c0 / 2 * Real.sqrt (1 - 2 * t) ∈ Ioo (-c0 / 2) (c0 / 2) :=
      mul_sqrt_mem_Ioo c0_pos.le le_rfl ⟨ht0.le, ht.2.le⟩ (Or.inr ht0)
    have hd_lin : HasDerivAt (fun r : ℝ ↦ 1 - 2 * r) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
    have hd_sqrt : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 - 2 * r))
        (-2 / (2 * Real.sqrt (1 - 2 * t))) t := hd_lin.sqrt h12t.ne'
    have hd_arg : HasDerivAt (fun r : ℝ ↦ c0 / 2 * Real.sqrt (1 - 2 * r))
        (c0 / 2 * (-2 / (2 * Real.sqrt (1 - 2 * t)))) t := hd_sqrt.const_mul (c0 / 2)
    have hd_S : HasDerivAt (upperSlope c0)
        ((1 + upperSlope c0 t ^ 2) ^ (5 / 4 : ℝ) *
          (c0 / 2 * (-2 / (2 * Real.sqrt (1 - 2 * t))))) t :=
      (hasDerivAt_auxGInv hmem).comp t hd_arg
    have hd_F : HasDerivAt F
        (-(8 / c0 ^ 2) *
          ((1 / 2 : ℝ) * upperSlope c0 t * auxG (upperSlope c0 t) *
            (1 + upperSlope c0 t ^ 2) ^ (-(5 / 4 : ℝ)) *
            ((1 + upperSlope c0 t ^ 2) ^ (5 / 4 : ℝ) *
              (c0 / 2 * (-2 / (2 * Real.sqrt (1 - 2 * t))))))) t :=
      ((hasDerivAt_nonexistPhi (upperSlope c0 t)).comp t hd_S).const_mul (-(8 / c0 ^ 2))
    refine hd_F.congr_deriv ?_
    have hG_S : auxG (upperSlope c0 t) = c0 / 2 * Real.sqrt (1 - 2 * t) :=
      auxG_auxGInv hmem
    have hpow_mul : (1 + upperSlope c0 t ^ 2) ^ (-(5 / 4 : ℝ)) *
        (1 + upperSlope c0 t ^ 2) ^ (5 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < 1 + upperSlope c0 t ^ 2)]
      norm_num
    have hc0_ne : c0 ≠ 0 := c0_pos.ne'
    have hsq_ne : Real.sqrt (1 - 2 * t) ≠ 0 := hsq_pos.ne'
    calc -(8 / c0 ^ 2) *
          ((1 / 2 : ℝ) * upperSlope c0 t * auxG (upperSlope c0 t) *
            (1 + upperSlope c0 t ^ 2) ^ (-(5 / 4 : ℝ)) *
            ((1 + upperSlope c0 t ^ 2) ^ (5 / 4 : ℝ) *
              (c0 / 2 * (-2 / (2 * Real.sqrt (1 - 2 * t))))))
        = -(8 / c0 ^ 2) * (1 / 2 : ℝ) * upperSlope c0 t * auxG (upperSlope c0 t) *
            ((1 + upperSlope c0 t ^ 2) ^ (-(5 / 4 : ℝ)) *
              (1 + upperSlope c0 t ^ 2) ^ (5 / 4 : ℝ)) *
            (c0 / 2 * (-2 / (2 * Real.sqrt (1 - 2 * t)))) := by ring
      _ = -(8 / c0 ^ 2) * (1 / 2 : ℝ) * upperSlope c0 t * (c0 / 2 * Real.sqrt (1 - 2 * t)) *
            1 * (c0 / 2 * (-2 / (2 * Real.sqrt (1 - 2 * t)))) := by rw [hpow_mul, hG_S]
      _ = upperSlope c0 t := by field_simp; ring
  have hint : IntervalIntegrable (upperSlope c0) volume ε (1 / 2) :=
    hS_cont.intervalIntegrable_of_Icc hε2.le
  have hftc : ∫ t in ε..(1 / 2 : ℝ), upperSlope c0 t = F (1 / 2) - F ε :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε2.le hF_cont hF_deriv hint
  have hS_half : upperSlope c0 (1 / 2) = 0 := by
    change auxGInv (c0 / 2 * Real.sqrt (1 - 2 * (1 / 2))) = 0
    norm_num
  have hF_half : F (1 / 2) = 0 := by
    dsimp only [F]
    rw [hS_half, nonexistPhi_zero, mul_zero]
  have hS_eps_nonneg : 0 ≤ upperSlope c0 ε := by
    have hmem_eps : c0 / 2 * Real.sqrt (1 - 2 * ε) ∈ Ioo (-c0 / 2) (c0 / 2) :=
      mul_sqrt_mem_Ioo c0_pos.le le_rfl ⟨hε.le, hε2.le⟩ (Or.inr hε)
    exact auxGInv_nonneg (mul_nonneg (by linarith [c0_pos]) (Real.sqrt_nonneg _)) hmem_eps.2
  have hPhi_lt : nonexistPhi (upperSlope c0 ε) < 1 := nonexistPhi_lt_one hS_eps_nonneg
  rw [hftc, hF_half]
  dsimp only [F]
  have h8 : 0 < 8 / c0 ^ 2 := div_pos (by norm_num) (sq_pos_of_pos c0_pos)
  nlinarith

/-! ### Minimizer energy and slope bounds for `θ > c₀ ^ 2` -/

private lemma exists_zero_le_half_of_isMinimizer {θ h : ℝ} {u : W22Unit}
    (hθ : c0 ^ 2 < θ) (hh : 0 < h) (hmin : IsMinimizer θ h u) :
    ∃ x₀ ∈ Icc (0 : ℝ) (1 / 2), valFun u x₀ = 0 := by
  have hθ0 : 0 < θ := (sq_pos_of_pos c0_pos).trans hθ
  have ⟨hu_adm, hE_eq⟩ := (isMinimizer_iff_eq_infEnergy hθ0.le).1 hmin
  have ⟨hsym, hu0, _⟩ := mem_admissibleSym_iff.1 hu_adm
  have hE_le : altCaffarelliEnergy θ u ≤ c0 ^ 2 := by
    rw [hE_eq]
    exact (infEnergy_le_min_theta_c0Sq hθ0 hh).trans (min_le_right _ _)
  have hnonpos : ∃ x ∈ Ioo (0 : ℝ) 1, valFun u x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hset : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} = Ioo (0 : ℝ) 1 := by
      ext x
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hpos x hx⟩⟩
    have hmeas : posMeasure u = 1 := by
      rw [posMeasure_def, hset, measureReal_def, Real.volume_Ioo]
      norm_num
    have hE_ge : θ ≤ altCaffarelliEnergy θ u := by
      rw [altCaffarelliEnergy_def, hmeas, mul_one]
      linarith [bendingEnergy_nonneg u]
    linarith
  obtain ⟨x, hxIoo, hux⟩ := hnonpos
  let y : ℝ := if x ≤ 1 / 2 then x else 1 - x
  have hy_mem : y ∈ Ioc (0 : ℝ) (1 / 2) := by
    dsimp only [y]
    split_ifs with hx12
    · exact ⟨hxIoo.1, hx12⟩
    · exact ⟨by linarith [hxIoo.2], by linarith⟩
  have huy : valFun u y ≤ 0 := by
    dsimp only [y]
    split_ifs with hx12
    · exact hux
    · rw [(isSymmetricGraph_def u).1 hsym x (Ioo_subset_Icc_self hxIoo)]
      exact hux
  have h0_mem : (0 : ℝ) ∈ Icc (valFun u y) (valFun u 0) := ⟨huy, by linarith⟩
  obtain ⟨x₀, hx₀, hval⟩ :=
    intermediate_value_Icc' hy_mem.1.le (continuous_valFun u).continuousOn h0_mem
  exact ⟨x₀, ⟨hx₀.1, hx₀.2.trans hy_mem.2⟩, hval⟩

private lemma bendingEnergy_lt_c0Sq_of_isMinimizer {θ h : ℝ} {u : W22Unit}
    (hθ : c0 ^ 2 < θ) (hh : 0 < h) (hmin : IsMinimizer θ h u) :
    bendingEnergy u < c0 ^ 2 := by
  have hθ0 : 0 < θ := (sq_pos_of_pos c0_pos).trans hθ
  have ⟨hu_adm, hE_eq⟩ := (isMinimizer_iff_eq_infEnergy hθ0.le).1 hmin
  have ⟨_, hu0, _⟩ := mem_admissibleSym_iff.1 hu_adm
  have hE_le : altCaffarelliEnergy θ u ≤ c0 ^ 2 := by
    rw [hE_eq]
    exact (infEnergy_le_min_theta_c0Sq hθ0 hh).trans (min_le_right _ _)
  have hopen : IsOpen {x : ℝ | 0 < valFun u x} :=
    isOpen_lt continuous_const (continuous_valFun u)
  have hmem0 : (0 : ℝ) ∈ {x : ℝ | 0 < valFun u x} := by
    change 0 < valFun u 0
    linarith
  obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.1 hopen 0 hmem0
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ0 zero_lt_one
  have hδ'_le : δ' ≤ 1 := min_le_right _ _
  have hsub : Ioo (0 : ℝ) δ' ⊆ {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} := by
    intro x hx
    refine ⟨⟨hx.1, hx.2.trans_le hδ'_le⟩, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2.trans_le (min_le_left _ _)
  have hfin : volume {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} ≠ ⊤ :=
    (measure_mono (sep_subset _ _)).trans_lt (by simp) |>.ne
  have hmeas_ge : δ' ≤ posMeasure u := by
    rw [posMeasure_def]
    have hmono := measureReal_mono hsub hfin
    have hvol : volume.real (Ioo (0 : ℝ) δ') = δ' := by
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith
  have hmeas_pos : 0 < posMeasure u := hδ'_pos.trans_le hmeas_ge
  rw [altCaffarelliEnergy_def] at hE_le
  nlinarith

private lemma abs_derivFun_le_upperSlope {u : W22Unit} (hsym : IsSymmetricGraph u)
    (hB : bendingEnergy u < c0 ^ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    |derivFun u t| ≤ upperSlope (Real.sqrt (bendingEnergy u)) t := by
  let c : ℝ := Real.sqrt (bendingEnergy u)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc_lt : c < c0 := by
    rw [← Real.sqrt_sq c0_pos.le]
    exact Real.sqrt_lt_sqrt (bendingEnergy_nonneg u) hB
  have hsq_le := sq_auxG_derivFun_sub_le u ⟨ht.1, ht.2.trans (by norm_num)⟩
    ⟨by norm_num, by norm_num⟩ ht.2
  rw [hsym.derivFun_half, auxG_zero, zero_sub, neg_sq] at hsq_le
  let F : ℝ → ℝ := fun r ↦ deriv2Lp u r ^ 2 / (1 + derivFun u r ^ 2) ^ (5 / 2 : ℝ)
  have hF_ii : IntervalIntegrable F volume 0 (1 / 2) := by
    have h01 : IntervalIntegrable F volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        (integrableOn_bendingEnergy_integrand u)
    refine h01.mono_set ?_
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right (by norm_num)
  have hsubL : uIcc 0 t ⊆ uIcc (0 : ℝ) (1 / 2) := by
    rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_right ht.2
  have hsubR : uIcc t (1 / 2) ⊆ uIcc (0 : ℝ) (1 / 2) := by
    rw [uIcc_of_le ht.2, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left ht.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF_ii.mono_set hsubL) (hF_ii.mono_set hsubR)
  have hleft_nonneg : 0 ≤ ∫ r in (0 : ℝ)..t, F r :=
    intervalIntegral.integral_nonneg ht.1 fun r _ ↦
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hint_le : ∫ r in t..(1 / 2 : ℝ), F r ≤ c ^ 2 / 2 := by
    have hhalf := hsym.bendingEnergy_eq_two_mul_half
    have hcsq : c ^ 2 = bendingEnergy u := Real.sq_sqrt (bendingEnergy_nonneg u)
    change ∫ r in t..(1 / 2 : ℝ), F r ≤ c ^ 2 / 2
    linarith
  have hG_sq : auxG |derivFun u t| ^ 2 ≤ (c / 2 * Real.sqrt (1 - 2 * t)) ^ 2 := by
    have h12t : 0 ≤ 1 - 2 * t := by linarith [ht.2]
    have hsq_eq : (c / 2 * Real.sqrt (1 - 2 * t)) ^ 2 = (1 / 2 - t) * (c ^ 2 / 2) := by
      rw [mul_pow, Real.sq_sqrt h12t]
      ring
    rw [← abs_auxG, sq_abs, hsq_eq]
    exact hsq_le.trans (mul_le_mul_of_nonneg_left hint_le (by linarith [ht.2]))
  have hG_le : auxG |derivFun u t| ≤ c / 2 * Real.sqrt (1 - 2 * t) := by
    have hnonneg_r : 0 ≤ c / 2 * Real.sqrt (1 - 2 * t) := by positivity
    nlinarith [sq_nonneg (auxG |derivFun u t| - c / 2 * Real.sqrt (1 - 2 * t)),
      auxG_nonneg_iff.2 (abs_nonneg (derivFun u t))]
  have hmem_r : c / 2 * Real.sqrt (1 - 2 * t) ∈ Ioo (-c0 / 2) (c0 / 2) :=
    mul_sqrt_mem_Ioo hc0 hc_lt.le ht (Or.inl hc_lt)
  have hmono := monotoneOn_auxGInv (auxG_mem_Ioo |derivFun u t|) hmem_r hG_le
  dsimp only [upperSlope]
  simpa only [auxGInv_auxG] using hmono

/-! ### Nonexistence and the existence/nonexistence dichotomy -/

/-- Strict height upper bound `h < 8 / c₀ ^ 2` for any minimizer of `ℰ_θ` in `𝒜_sym(h)` when
`θ > c₀ ^ 2` and `h > 0`. -/
theorem lt_eight_div_c0Sq_of_isMinimizer {θ h : ℝ} {u : W22Unit}
    (hθ : c0 ^ 2 < θ) (hh : 0 < h) (hmin : IsMinimizer θ h u) :
    h < 8 / c0 ^ 2 := by
  have hθ0 : 0 < θ := (sq_pos_of_pos c0_pos).trans hθ
  have ⟨hu_adm, _⟩ := (isMinimizer_iff_eq_infEnergy hθ0.le).1 hmin
  have ⟨hsym, hu0, _⟩ := mem_admissibleSym_iff.1 hu_adm
  obtain ⟨x₀, hx₀, hval_x₀⟩ := exists_zero_le_half_of_isMinimizer hθ hh hmin
  have hB : bendingEnergy u < c0 ^ 2 := bendingEnergy_lt_c0Sq_of_isMinimizer hθ hh hmin
  let c : ℝ := Real.sqrt (bendingEnergy u)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc_lt : c < c0 := by
    rw [← Real.sqrt_sq c0_pos.le]
    exact Real.sqrt_lt_sqrt (bendingEnergy_nonneg u) hB
  have hpt : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), |derivFun u t| ≤ upperSlope c0 t := by
    intro t ht
    have h1 := abs_derivFun_le_upperSlope hsym hB ⟨ht.1.le, ht.2⟩
    have hmem_c := mul_sqrt_mem_Ioo hc0 hc_lt.le ⟨ht.1.le, ht.2⟩ (Or.inl hc_lt)
    have hmem_0 := mul_sqrt_mem_Ioo c0_pos.le le_rfl ⟨ht.1.le, ht.2⟩ (Or.inr ht.1)
    have hle : c / 2 * Real.sqrt (1 - 2 * t) ≤ c0 / 2 * Real.sqrt (1 - 2 * t) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    exact h1.trans (monotoneOn_auxGInv hmem_c hmem_0 hle)
  have hstrict_q : |derivFun u (1 / 4)| < upperSlope c0 (1 / 4) := by
    have hq : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have h1 := abs_derivFun_le_upperSlope hsym hB hq
    have hmem_c := mul_sqrt_mem_Ioo hc0 hc_lt.le hq (Or.inl hc_lt)
    have hmem_0 := mul_sqrt_mem_Ioo c0_pos.le le_rfl hq (Or.inr (by norm_num))
    have hsq_pos : 0 < Real.sqrt (1 - 2 * (1 / 4 : ℝ)) := Real.sqrt_pos.2 (by norm_num)
    have hlt : c / 2 * Real.sqrt (1 - 2 * (1 / 4 : ℝ)) <
        c0 / 2 * Real.sqrt (1 - 2 * (1 / 4 : ℝ)) :=
      mul_lt_mul_of_pos_right (by linarith) hsq_pos
    exact h1.trans_lt (strictMonoOn_auxGInv hmem_c hmem_0 hlt)
  let η : ℝ := ∫ t in (1 / 8 : ℝ)..(1 / 2 : ℝ), (upperSlope c0 t - |derivFun u t|)
  have hcont_abs : Continuous (fun t : ℝ ↦ |derivFun u t|) :=
    (continuous_derivFun u).abs
  have hη_pos : 0 < η := by
    refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_
    · exact (continuousOn_upperSlope_c0 (by norm_num)).sub hcont_abs.continuousOn
    · intro t ht
      exact sub_nonneg.2 (hpt t ⟨(by norm_num : (0 : ℝ) < 1 / 8).trans ht.1, ht.2⟩)
    · exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, sub_pos.2 hstrict_q⟩
  have hbound_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 8),
      ∫ t in ε..(1 / 2 : ℝ), |derivFun u t| ≤ 8 / c0 ^ 2 - η := by
    intro ε hε
    have hε12 : ε < 1 / 2 := hε.2.trans (by norm_num)
    have hS_cont := continuousOn_upperSlope_c0 hε.1
    have hS_ii1 : IntervalIntegrable (upperSlope c0) volume ε (1 / 8) :=
      (hS_cont.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc hε.2.le
    have hS_ii2 : IntervalIntegrable (upperSlope c0) volume (1 / 8) (1 / 2) :=
      (hS_cont.mono (Icc_subset_Icc_left hε.2.le)).intervalIntegrable_of_Icc (by norm_num)
    have ha_ii1 : IntervalIntegrable (fun t ↦ |derivFun u t|) volume ε (1 / 8) :=
      hcont_abs.intervalIntegrable _ _
    have ha_ii2 : IntervalIntegrable (fun t ↦ |derivFun u t|) volume (1 / 8) (1 / 2) :=
      hcont_abs.intervalIntegrable _ _
    have hsplit_a := intervalIntegral.integral_add_adjacent_intervals ha_ii1 ha_ii2
    have hsplit_S := intervalIntegral.integral_add_adjacent_intervals hS_ii1 hS_ii2
    have hle1 : ∫ t in ε..(1 / 8 : ℝ), |derivFun u t| ≤
        ∫ t in ε..(1 / 8 : ℝ), upperSlope c0 t :=
      intervalIntegral.integral_mono_on hε.2.le ha_ii1 hS_ii1 fun t ht ↦
        hpt t ⟨hε.1.trans_le ht.1, ht.2.trans (by norm_num)⟩
    have hη_eq : η = (∫ t in (1 / 8 : ℝ)..(1 / 2 : ℝ), upperSlope c0 t) -
        ∫ t in (1 / 8 : ℝ)..(1 / 2 : ℝ), |derivFun u t| :=
      intervalIntegral.integral_sub hS_ii2 ha_ii2
    have hS_le := integral_upperSlope_c0_le hε.1 hε12
    linarith
  have htend : Tendsto (fun ε : ℝ ↦ ∫ t in ε..(1 / 2 : ℝ), |derivFun u t|)
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..(1 / 2 : ℝ), |derivFun u t|)) := by
    have hcont_int : Continuous (fun ε : ℝ ↦ ∫ t in ε..(1 / 2 : ℝ), |derivFun u t|) := by
      have hprim := intervalIntegral.continuous_primitive (μ := volume)
        (fun a b ↦ hcont_abs.intervalIntegrable a b) (1 / 2)
      refine hprim.neg.congr fun ε ↦ ?_
      change -(∫ t in (1 / 2 : ℝ)..ε, |derivFun u t|) = ∫ t in ε..(1 / 2 : ℝ), |derivFun u t|
      rw [intervalIntegral.integral_symm ε (1 / 2), neg_neg]
    exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hint_le : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |derivFun u t| ≤ 8 / c0 ^ 2 - η := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
    exact hbound_eps ε hε
  have hh_le : h ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |derivFun u t| := by
    have hftc := integral_derivFun_eq_sub u (left_mem_Icc.2 zero_le_one)
      ⟨hx₀.1, hx₀.2.trans (by norm_num)⟩
    have hh_eq : h = ∫ t in (0 : ℝ)..x₀, (-derivFun u t) := by
      rw [intervalIntegral.integral_neg, hftc, hval_x₀, hu0]
      ring
    have hle_x0 : ∫ t in (0 : ℝ)..x₀, (-derivFun u t) ≤ ∫ t in (0 : ℝ)..x₀, |derivFun u t| :=
      intervalIntegral.integral_mono_on hx₀.1
        ((continuous_derivFun u).neg.intervalIntegrable 0 x₀)
        (hcont_abs.intervalIntegrable _ _) fun t _ ↦ neg_le_abs _
    have hsplit_x0 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable (μ := volume) 0 x₀)
      (hcont_abs.intervalIntegrable (μ := volume) x₀ (1 / 2))
    have htail_nonneg : 0 ≤ ∫ t in x₀..(1 / 2 : ℝ), |derivFun u t| :=
      intervalIntegral.integral_nonneg hx₀.2 fun _ _ ↦ abs_nonneg _
    linarith
  linarith

/-- Nonexistence of minimizers of `ℰ_θ` in `𝒜_sym(h)` for `θ > c₀ ^ 2` and `h ≥ 8 / c₀ ^ 2`. -/
theorem not_exists_minimizer_of_ge_eight_div_c0Sq {θ h : ℝ}
    (hθ : c0 ^ 2 < θ) (hh : 8 / c0 ^ 2 ≤ h) :
    ¬ ∃ u : W22Unit, IsMinimizer θ h u := by
  rintro ⟨u, hmin⟩
  have hh0 : 0 < h := (div_pos (by norm_num) (sq_pos_of_pos c0_pos)).trans_le hh
  have hlt := lt_eight_div_c0Sq_of_isMinimizer hθ hh0 hmin
  linarith

/-- Nonexistence of minimizers of `ℰ_θ` in `𝒜_sym(h)` for `θ > c₀ ^ 2` and `h > 8 / c₀ ^ 2`. -/
theorem not_exists_minimizer_of_gt_eight_div_c0Sq {θ h : ℝ}
    (hθ : c0 ^ 2 < θ) (hh : 8 / c0 ^ 2 < h) :
    ¬ ∃ u : W22Unit, IsMinimizer θ h u :=
  not_exists_minimizer_of_ge_eight_div_c0Sq hθ hh.le

/-- Existence half of the existence/nonexistence dichotomy: for `0 < θ < c₀ ^ 2` and `h > 0`,
`ℰ_θ` attains its infimum in `𝒜_sym(h)`. -/
theorem theorem_existence_and_nonexistence_part_i {θ h : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < c0 ^ 2) (hh : 0 < h) :
    ∃ u : W22Unit, IsMinimizer θ h u :=
  exists_minimizer_of_lt_c0Sq hθ0 hθ hh

/-- Nonexistence half of the existence/nonexistence dichotomy: for `θ > c₀ ^ 2`, there exists
`h_* > 0` such that `ℰ_θ` has no minimizer in `𝒜_sym(h)` for all `h ≥ h_*`. -/
theorem theorem_existence_and_nonexistence_part_ii {θ : ℝ} (hθ : c0 ^ 2 < θ) :
    ∃ hStar : ℝ, 0 < hStar ∧ ∀ h : ℝ, hStar ≤ h → ¬ ∃ u : W22Unit, IsMinimizer θ h u :=
  ⟨8 / c0 ^ 2, div_pos (by norm_num) (sq_pos_of_pos c0_pos),
    fun _ hh ↦ not_exists_minimizer_of_ge_eight_div_c0Sq hθ hh⟩

/-- Existence and nonexistence dichotomy for the elastic Alt–Caffarelli problem across the
threshold `θ = c₀ ^ 2`. -/
theorem theorem_existence_and_nonexistence {θ : ℝ} (hθ0 : 0 < θ) :
    (θ < c0 ^ 2 → ∀ h : ℝ, 0 < h → ∃ u : W22Unit, IsMinimizer θ h u) ∧
    (c0 ^ 2 < θ → ∃ hStar : ℝ, 0 < hStar ∧
      ∀ h : ℝ, hStar ≤ h → ¬ ∃ u : W22Unit, IsMinimizer θ h u) :=
  ⟨fun hθ _ hh ↦ theorem_existence_and_nonexistence_part_i hθ0 hθ hh,
    fun hθ ↦ theorem_existence_and_nonexistence_part_ii hθ⟩

end Papers.arxiv_2610_34447

end
