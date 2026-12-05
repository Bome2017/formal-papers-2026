module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.GraphSobolev

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Hölder `C^{1,α}` Regularity, `C^{1,1}`/`W^{2,∞}` Failure, and Finite Curvature Energy

Formalization of the second half of Section 3.1.1 and Section 3.1.2 (`\label{sec:regularity}`,
lines 395–420) of Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a
Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **2D `C^{1,α}` Morrey regularity (`\eqref{eq:C1a}`)**:
  `exists_holderOnWith_fderiv_nooCartesianHeight`, `exists_holderOnWith_fderiv_nooGraphImmersion`.
- **Failure of `C^{1,1}`, `C²`, and `W^{2,∞}` (line 401)**:
  `not_lipschitzOnWith_fderiv_nooCartesianHeight`, `not_lipschitzOnWith_fderiv_nooGraphImmersion`,
  `not_contDiffAt_two_nooGraphImmersion`, `not_memLp_top_hessian_nooCartesianHeight`.
- **2D finite total curvature (`\eqref{eq:Atotal}`) and local Helfrich energy
  (`\eqref{eq:energylocal}`--`\eqref{eq:energyasymptotic}`)**:
  `integrableOn_and_integral_nooGraphImmersion_secondFundNormSq`,
  `integrableOn_and_helfrichEnergy_nooGraphImmersion`,
  `tendsto_helfrichEnergy_nooGraphImmersion_zero`.

## Source correspondence

- Section 3.1.1 (`lines 395–401`): `\eqref{eq:C1a}` and failure of `C^{1,1}`, `C²`, `W^{2,∞}`.
- Section 3.1.2 (`lines 403–419`): `\eqref{eq:Atotal}`--`\eqref{eq:energyasymptotic}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### `C^{1,α}` Hölder regularity (`\eqref{eq:C1a}`) and `C^{1,1}`/`C²`/`W^{2,∞}` failure -/

/-- Two-dimensional Sobolev embedding (`\eqref{eq:C1a}`, line 399): for every `α ∈ (0, 1)` and
compact `K ⊆ Metric.ball 0 R`, `fderiv ℝ (nooCartesianHeight c₀ ρB z₀)` is `C^{0,α}` on `K`. -/
theorem exists_holderOnWith_fderiv_nooCartesianHeight {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {K : Set Plane2} (hK : IsCompact K) (hKR : K ⊆ Metric.ball (0 : Plane2) R) :
    ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ (nooCartesianHeight c₀ ρB z₀)) K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, by simp [HolderOnWith]⟩
  obtain ⟨x_max, hx_max, hmax⟩ := hK.exists_isMaxOn hK_ne continuous_norm.continuousOn
  have hxR : ‖x_max‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hKR hx_max
  let r₀ : ℝ := (‖x_max‖ + R) / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith [norm_nonneg x_max]
  have hr₀R : r₀ < R := by dsimp [r₀]; linarith
  have hK_ball : K ⊆ Metric.ball (0 : Plane2) r₀ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖x‖ ≤ ‖x_max‖ := hmax hx
    dsimp [r₀]
    linarith
  let Ω : Opens Plane2 := ⟨Metric.ball (0 : Plane2) r₀, Metric.isOpen_ball⟩
  let p : ℝ≥0 := 2 / (1 - α)
  have h1α_pos : 0 < 1 - α := tsub_pos_of_lt hα1
  have hp_gt2 : 2 < p := by
    dsimp [p]
    rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_sub hα1.le]
    push_cast
    have ha0 : (0 : ℝ) < α := hα0
    have ha1 : (α : ℝ) < 1 := hα1
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp_gt2.le
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp1⟩
  obtain ⟨U, hU_val, _⟩ := exists_wkp_nooCartesianHeight (z₀ := z₀) hρB hr₀ hr₀R hq
    (Subset.rfl : (Ω : Set Plane2) ⊆ Metric.ball 0 r₀) hp1
  let u := nooCartesianHeight c₀ ρB z₀
  have hu_cd1 : ContDiffOn ℝ 1 u (Ω : Set Plane2) :=
    (contDiffOn_one_nooCartesianHeight hρB hq).mono (Metric.ball_subset_ball hr₀R.le)
  have hu_weak : TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (gradient u x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu_cd1
  have hcomp_holder : ∀ j : Fin 2, ∃ Cj : ℝ≥0,
      HolderOnWith Cj α (fun x : Plane2 ↦ fderiv ℝ u x (planeBasisVec j)) K := by
    intro j
    obtain ⟨dj, hdj_weak, _⟩ :=
      TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (planeBasisVec j)
    have hdj_ae : (TauCeti.W1p.value dj : Plane2 → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ fderiv ℝ u x (planeBasisVec j) := by
      have hw1 : TauCeti.HasWeakLineDerivOn volume Ω u (TauCeti.W1p.value dj) (planeBasisVec j) :=
        hdj_weak.congr_ae hU_val
      have hw2 : TauCeti.HasWeakLineDerivOn volume Ω u (fun x ↦ fderiv ℝ u x (planeBasisVec j))
          (planeBasisVec j) := by
        simpa [innerSL_apply_apply, inner_gradient_left] using
          hu_weak.hasWeakLineDerivOn (planeBasisVec j)
      exact hw1.ae_eq hw2
    have hp_dim : (Module.finrank ℝ Plane2 : ℝ≥0∞) < (p : ℝ≥0∞) := by
      rw [finrank_euclideanSpace_fin]
      exact_mod_cast hp_gt2
    obtain ⟨Cj, hCj⟩ :=
      TauCeti.W1p.exists_holderOnWith_preciseRepresentative_of_isCompact hp_dim dj hK hK_ball
    have hexp : ((1 : ℝ≥0∞) - Module.finrank ℝ Plane2 / (p : ℝ≥0∞)).toNNReal = α := by
      rw [finrank_euclideanSpace_fin, show ((2 : ℕ) : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl]
      have hdiv_coe : ((2 : ℝ≥0) : ℝ≥0∞) / (p : ℝ≥0∞) = ((1 - α : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_div (zero_lt_one.trans_le hp1).ne']
        congr 1
        dsimp [p]
        field_simp [h1α_pos.ne']
      rw [hdiv_coe, ← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.toNNReal_coe]
      rw [← NNReal.coe_inj, NNReal.coe_sub tsub_le_self, NNReal.coe_sub hα1.le]
      push_cast
      ring
    rw [hexp] at hCj
    have hg_cont : ContinuousOn (fun x : Plane2 ↦ fderiv ℝ u x (planeBasisVec j)) Ω := by
      intro x hx
      have hf := (hu_cd1.contDiffAt (Ω.isOpen.mem_nhds hx)).fderiv_right (m := 0) (by norm_num)
      exact (hf.continuousAt.clm_apply continuousAt_const).continuousWithinAt
    have hdj_loc : LocallyIntegrableOn (TauCeti.W1p.value dj : Plane2 → ℝ) Ω volume :=
      MeasureTheory.Lp.locallyIntegrableOn (TauCeti.W1p.value dj) (by exact_mod_cast hp1)
    have heqOn := TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn
      Ω.isOpen hdj_loc hdj_ae hg_cont
    exact ⟨Cj, fun x hx y hy ↦ by
      rw [← heqOn (hK_ball hx), ← heqOn (hK_ball hy)]
      exact hCj x hx y hy⟩
  obtain ⟨C0, hC0⟩ := hcomp_holder 0
  obtain ⟨C1, hC1⟩ := hcomp_holder 1
  refine ⟨C0 + C1, fun x hx y hy ↦ ?_⟩
  have hnorm_diff : dist (fderiv ℝ u x) (fderiv ℝ u y) ≤
      dist (fderiv ℝ u x (planeBasisVec 0)) (fderiv ℝ u y (planeBasisVec 0)) +
        dist (fderiv ℝ u x (planeBasisVec 1)) (fderiv ℝ u y (planeBasisVec 1)) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv_sum : v = v 0 • planeBasisVec 0 + v 1 • planeBasisVec 1 := by
      ext c; fin_cases c <;> simp [planeBasisVec_apply]
    have hL : (fderiv ℝ u x - fderiv ℝ u y) v =
        v 0 * (fderiv ℝ u x (planeBasisVec 0) - fderiv ℝ u y (planeBasisVec 0)) +
          v 1 * (fderiv ℝ u x (planeBasisVec 1) - fderiv ℝ u y (planeBasisVec 1)) := by
      conv_lhs => rw [hv_sum]
      simp [map_add, map_smul, smul_eq_mul]
    have hv0 : |v 0| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have hv1 : |v 1| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
    rw [hL, Real.norm_eq_abs]
    calc |v 0 * (fderiv ℝ u x (planeBasisVec 0) - fderiv ℝ u y (planeBasisVec 0)) +
            v 1 * (fderiv ℝ u x (planeBasisVec 1) - fderiv ℝ u y (planeBasisVec 1))|
        ≤ |v 0| * |fderiv ℝ u x (planeBasisVec 0) - fderiv ℝ u y (planeBasisVec 0)| +
            |v 1| * |fderiv ℝ u x (planeBasisVec 1) - fderiv ℝ u y (planeBasisVec 1)| := by
            calc _ ≤ |v 0 * (fderiv ℝ u x (planeBasisVec 0) - fderiv ℝ u y (planeBasisVec 0))| +
                  |v 1 * (fderiv ℝ u x (planeBasisVec 1) - fderiv ℝ u y (planeBasisVec 1))| :=
                  abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_mul]
      _ ≤ ‖v‖ * ‖fderiv ℝ u x (planeBasisVec 0) - fderiv ℝ u y (planeBasisVec 0)‖ +
            ‖v‖ * ‖fderiv ℝ u x (planeBasisVec 1) - fderiv ℝ u y (planeBasisVec 1)‖ := by
            refine add_le_add (mul_le_mul_of_nonneg_right hv0 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hv1 (abs_nonneg _))
      _ = (‖fderiv ℝ u x (planeBasisVec 0) - fderiv ℝ u y (planeBasisVec 0)‖ +
            ‖fderiv ℝ u x (planeBasisVec 1) - fderiv ℝ u y (planeBasisVec 1)‖) * ‖v‖ := by ring
  calc edist (fderiv ℝ u x) (fderiv ℝ u y)
      = ENNReal.ofReal (dist (fderiv ℝ u x) (fderiv ℝ u y)) := edist_dist _ _
    _ ≤ ENNReal.ofReal (dist (fderiv ℝ u x (planeBasisVec 0)) (fderiv ℝ u y (planeBasisVec 0)) +
          dist (fderiv ℝ u x (planeBasisVec 1)) (fderiv ℝ u y (planeBasisVec 1))) :=
        ENNReal.ofReal_le_ofReal hnorm_diff
    _ = edist (fderiv ℝ u x (planeBasisVec 0)) (fderiv ℝ u y (planeBasisVec 0)) +
          edist (fderiv ℝ u x (planeBasisVec 1)) (fderiv ℝ u y (planeBasisVec 1)) := by
        rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, edist_dist, edist_dist]
    _ ≤ (C0 : ℝ≥0∞) * edist x y ^ (α : ℝ) + (C1 : ℝ≥0∞) * edist x y ^ (α : ℝ) :=
        add_le_add (hC0.edist_le hx hy) (hC1.edist_le hx hy)
    _ = ((C0 + C1 : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
        push_cast; ring

/-- Every `α ∈ (0, 1)` Hölder regularity of the immersion differential
`fderiv ℝ (nooGraphImmersion c₀ ρB z₀)` on any compact `K ⊆ Metric.ball 0 R` (`\eqref{eq:C1a}`). -/
theorem exists_holderOnWith_fderiv_nooGraphImmersion {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {K : Set Plane2} (hK : IsCompact K) (hKR : K ⊆ Metric.ball (0 : Plane2) R) :
    ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ (nooGraphImmersion c₀ ρB z₀)) K := by
  obtain ⟨C, hC⟩ := exists_holderOnWith_fderiv_nooCartesianHeight (z₀ := z₀) hρB hq hα0 hα1 hK hKR
  refine ⟨C, fun x hx y hy ↦ ?_⟩
  have hdiff : dist (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x)
      (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) y) ≤
      dist (fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x)
        (fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y) := by
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hKR hx
    have hyR : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hKR hy
    have hsub :
        (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x -
          fderiv ℝ (nooGraphImmersion c₀ ρB z₀) y) v =
          (fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x v -
            fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y v) • space3Vec 0 0 1 := by
      simp only [sub_apply, fderiv_nooGraphImmersion_apply hρB hq hxR,
        fderiv_nooGraphImmersion_apply hρB hq hyR]
      ext c
      fin_cases c <;> simp
    rw [hsub, norm_smul, Real.norm_eq_abs, show ‖space3Vec 0 0 1‖ = 1 by
      rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Fin.sum_univ_three], mul_one]
    exact ContinuousLinearMap.le_opNorm
      (fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x - fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y) v
  rw [edist_dist]
  refine (ENNReal.ofReal_le_ofReal hdiff).trans ?_
  rw [← edist_dist]
  exact hC.edist_le hx hy

/-- Failure of `C^{1,1}` regularity at the origin when `c₀ ≠ 0` (line 401). -/
theorem not_lipschitzOnWith_fderiv_nooCartesianHeight {c₀ ρB z₀ R r₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hρB : 0 < ρB) (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ¬ ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ (nooCartesianHeight c₀ ρB z₀))
      (Metric.ball (0 : Plane2) r₀) := by
  rintro ⟨C, hC⟩
  have hlog_atTop : Tendsto (fun r : ℝ ↦ |c₀| * |nooLog ρB r|) (𝓝[>] 0) atTop := by
    have hlog_bot : Tendsto (nooLog ρB) (𝓝[>] 0) atBot := by
      rw [show nooLog ρB = fun r ↦ Real.log (r / ρB) from funext (nooLog_def ρB)]
      refine Real.tendsto_log_nhdsGT_zero.comp ?_
      refine tendsto_inf.mpr ⟨?_, ?_⟩
      · simpa using ((continuousAt_id (x := (0 : ℝ))).div_const ρB).tendsto.mono_left
          nhdsWithin_le_nhds
      · exact tendsto_principal.mpr (eventually_nhdsWithin_of_forall fun r hr ↦ div_pos hr hρB)
    exact (tendsto_const_nhds (x := |c₀|)).pos_mul_atTop (abs_pos.mpr hc₀)
      (tendsto_abs_atBot_atTop.comp hlog_bot)
  have h_ev : ∀ᶠ r in 𝓝[>] 0, r ∈ Ioo 0 r₀ ∧ (C : ℝ) < |c₀| * |nooLog ρB r| :=
    Filter.inter_mem (Ioo_mem_nhdsGT hr₀) (hlog_atTop.eventually_gt_atTop C)
  obtain ⟨r, hr_mem, hr_gt⟩ := h_ev.exists
  let x : Plane2 := r • planeBasisVec 0
  have hnorm_e0 : ‖planeBasisVec 0‖ = 1 := by simp [planeBasisVec_def]
  have hnorm_x : ‖x‖ = r := by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg hr_mem.1.le, hnorm_e0, mul_one]
  have hx_mem : x ∈ Metric.ball (0 : Plane2) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, hnorm_x]; exact hr_mem.2
  have h0_mem : (0 : Plane2) ∈ Metric.ball (0 : Plane2) r₀ := Metric.mem_ball_self hr₀
  have hlip := hC.dist_le_mul x hx_mem 0 h0_mem
  rw [dist_zero_right, hnorm_x, dist_eq_norm,
    (hasFDerivAt_nooCartesianHeight_zero c₀ hρB z₀).fderiv, sub_zero] at hlip
  have hle_op : ‖fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x (planeBasisVec 0)‖ ≤
      ‖fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x‖ * ‖planeBasisVec 0‖ :=
    ContinuousLinearMap.le_opNorm _ _
  rw [hnorm_e0, mul_one, fderiv_nooCartesianHeight_apply hρB hq (hnorm_x ▸ hr_mem.2.trans hr₀R),
    hnorm_x] at hle_op
  have hir : inner ℝ x (planeBasisVec 0) = r := by
    dsimp [x]
    rw [inner_smul_left, real_inner_self_eq_norm_sq, hnorm_e0, conj_trivial, one_pow, mul_one]
  rw [hir, Real.norm_eq_abs, abs_mul, abs_of_pos hr_mem.1, nooZPrimeDivR_def, abs_div, abs_mul,
    abs_of_pos (nooCosPsi_pos_of_abs_lt_one (hq r ⟨hr_mem.1, hr_mem.2.trans hr₀R⟩))] at hle_op
  have hcos_le : nooCosPsi c₀ ρB r ≤ 1 := by
    rw [nooCosPsi_def]
    exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (nooQ c₀ ρB r)])
  have hlower : |c₀| * |nooLog ρB r| * r ≤
      |c₀| * |nooLog ρB r| / nooCosPsi c₀ ρB r * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr_mem.1.le
    exact le_div_self (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (nooCosPsi_pos_of_abs_lt_one (hq r ⟨hr_mem.1, hr_mem.2.trans hr₀R⟩)) hcos_le
  have hcomb : |c₀| * |nooLog ρB r| * r ≤ (C : ℝ) * r := hlower.trans (hle_op.trans hlip)
  have hcancel := le_of_mul_le_mul_right hcomb hr_mem.1
  linarith

/-- Failure of `C^{1,1}` regularity of `nooGraphImmersion` at the origin when `c₀ ≠ 0`. -/
theorem not_lipschitzOnWith_fderiv_nooGraphImmersion {c₀ ρB z₀ R r₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hρB : 0 < ρB) (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ¬ ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ (nooGraphImmersion c₀ ρB z₀))
      (Metric.ball (0 : Plane2) r₀) := by
  rintro ⟨C, hC⟩
  apply not_lipschitzOnWith_fderiv_nooCartesianHeight (z₀ := z₀) hc₀ hρB hr₀ hr₀R hq
  refine ⟨C, fun x hx y hy ↦ ?_⟩
  have hxR : ‖x‖ < R := by rw [← dist_zero_right x]; exact (Metric.mem_ball.mp hx).trans hr₀R
  have hyR : ‖y‖ < R := by rw [← dist_zero_right y]; exact (Metric.mem_ball.mp hy).trans hr₀R
  have hnorm_le : dist (fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x)
      (fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y) ≤
      dist (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x)
        (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) y) := by
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h1 : |fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x v -
        fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y v| =
        ‖(fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x -
          fderiv ℝ (nooGraphImmersion c₀ ρB z₀) y) v 2‖ := by
      simp [fderiv_nooGraphImmersion_apply hρB hq hxR, fderiv_nooGraphImmersion_apply hρB hq hyR]
    rw [Real.norm_eq_abs, sub_apply, h1]
    exact (PiLp.norm_apply_le _ 2).trans (ContinuousLinearMap.le_opNorm _ v)
  rw [edist_dist]
  refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
  rw [← edist_dist]
  exact hC hx hy

/-- Failure of `C²` regularity of `nooGraphImmersion` at `0` when `c₀ ≠ 0` (line 401). -/
theorem not_contDiffAt_two_nooGraphImmersion {c₀ ρB z₀ : ℝ} (hc₀ : c₀ ≠ 0) (hρB : 0 < ρB) :
    ¬ ContDiffAt ℝ 2 (nooGraphImmersion c₀ ρB z₀) (0 : Plane2) := by
  intro hX2
  apply noo_not_contDiffAt_two_cartesianHeight (z₀ := z₀) hc₀ hρB
  let proj2 : Space3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  have hcomp : proj2 ∘ nooGraphImmersion c₀ ρB z₀ = nooCartesianHeight c₀ ρB z₀ := by
    ext x; simp [proj2]
  rw [← hcomp]
  exact proj2.contDiff.contDiffAt.comp 0 hX2

/-- Failure of `W^{2,∞}` regularity on any disk `Metric.ball 0 r₀` when `c₀ ≠ 0` (line 401). -/
theorem not_memLp_top_hessian_nooCartesianHeight {c₀ ρB z₀ R r₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hρB : 0 < ρB) (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ¬ ∀ i j : Fin 2, MemLp
      (fun x : Plane2 ↦
        if x = 0 then 0
        else fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y (planeBasisVec j))
          x (planeBasisVec i))
      ⊤ (volume.restrict (Metric.ball (0 : Plane2) r₀)) := by
  intro htop
  let h : Fin 2 → Fin 2 → Plane2 → ℝ := fun i j x ↦
    if x = 0 then 0
    else fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y (planeBasisVec j))
      x (planeBasisVec i)
  have hsum_top : MemLp (fun x ↦ h 0 0 x + h 1 1 x) ⊤
      (volume.restrict (Metric.ball (0 : Plane2) r₀)) := (htop 0 0).add (htop 1 1)
  let M : ℝ := (eLpNormEssSup (fun x ↦ h 0 0 x + h 1 1 x)
    (volume.restrict (Metric.ball (0 : Plane2) r₀))).toReal
  have hae_le : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane2) r₀), |h 0 0 x + h 1 1 x| ≤ M := by
    have hfin : eLpNormEssSup (fun x ↦ h 0 0 x + h 1 1 x)
        (volume.restrict (Metric.ball (0 : Plane2) r₀)) ≠ ⊤ := by
      have := hsum_top.eLpNorm_lt_top
      rw [eLpNorm_exponent_top] at this
      · exact this.ne
      · exact hsum_top.aestronglyMeasurable
    have hae := ae_le_eLpNormEssSup (f := fun x ↦ h 0 0 x + h 1 1 x)
      (μ := volume.restrict (Metric.ball (0 : Plane2) r₀))
    filter_upwards [hae] with x hx
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hfin] at hx
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
  obtain ⟨m₀, hm₀, hm₀_bd⟩ := exists_cosPsi_pos_lowerBound hρB hr₀ hr₀R hq
  have hlog_atTop : Tendsto (fun r : ℝ ↦ 2 * |c₀| * |nooLog ρB r| - |c₀| / m₀ ^ 3)
      (𝓝[>] 0) atTop := by
    have hlog_bot : Tendsto (nooLog ρB) (𝓝[>] 0) atBot := by
      rw [show nooLog ρB = fun r ↦ Real.log (r / ρB) from funext (nooLog_def ρB)]
      refine Real.tendsto_log_nhdsGT_zero.comp ?_
      refine tendsto_inf.mpr ⟨?_, ?_⟩
      · simpa using ((continuousAt_id (x := (0 : ℝ))).div_const ρB).tendsto.mono_left
          nhdsWithin_le_nhds
      · exact tendsto_principal.mpr (eventually_nhdsWithin_of_forall fun r hr ↦ div_pos hr hρB)
    have h1 : Tendsto (fun r : ℝ ↦ 2 * |c₀| * |nooLog ρB r|) (𝓝[>] 0) atTop :=
      (tendsto_const_nhds (x := 2 * |c₀|)).pos_mul_atTop (by positivity)
        (tendsto_abs_atBot_atTop.comp hlog_bot)
    exact h1.atTop_add tendsto_const_nhds
  have hnhds : {r : ℝ | r ∈ Ioo 0 r₀ ∧ M < 2 * |c₀| * |nooLog ρB r| - |c₀| / m₀ ^ 3} ∈
      𝓝[>] (0 : ℝ) :=
    Filter.inter_mem (Ioo_mem_nhdsGT hr₀) (hlog_atTop.eventually_gt_atTop M)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnhds
  have hδ0 : 0 < δ := hδ_pos
  have hlt_ae : ∀ x ∈ Metric.ball (0 : Plane2) δ \ {0}, M < |h 0 0 x + h 1 1 x| := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxδ : ‖x‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hx_prop := hδ_sub ⟨hnx, hxδ⟩
    have hxr₀ : ‖x‖ < r₀ := hx_prop.1.2
    have hxR : ‖x‖ < R := hxr₀.trans hr₀R
    have htr : h 0 0 x + h 1 1 x =
        nooZDoublePrime c₀ ρB ‖x‖ + nooZPrimeDivR c₀ ρB ‖x‖ := by
      dsimp [h]
      simp only [hx0, ↓reduceIte]
      rw [(hasFDerivAt_fderiv_nooCartesianHeight hρB hq hx0 hxR (planeBasisVec 0)).fderiv,
        (hasFDerivAt_fderiv_nooCartesianHeight hρB hq hx0 hxR (planeBasisVec 1)).fderiv]
      simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      have hx0_in : inner ℝ x (planeBasisVec 0) = x 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [planeBasisVec_apply]
      have hx1_in : inner ℝ x (planeBasisVec 1) = x 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [planeBasisVec_apply]
      have he00 : inner ℝ (planeBasisVec 0) (planeBasisVec 0) = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [planeBasisVec_apply]
      have he11 : inner ℝ (planeBasisVec 1) (planeBasisVec 1) = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [planeBasisVec_apply]
      have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp [sq]
      rw [hx0_in, hx1_in, he00, he11]
      field_simp [hnx.ne']
      rw [← hnorm_sq]
      ring
    have hcos_ge : m₀ ≤ nooCosPsi c₀ ρB ‖x‖ := hm₀_bd ‖x‖ ⟨hnx.le, hxr₀.le⟩
    have hcos_le : nooCosPsi c₀ ρB ‖x‖ ≤ 1 := by
      rw [nooCosPsi_def]
      exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (nooQ c₀ ρB ‖x‖)])
    have hcos_pos : 0 < nooCosPsi c₀ ρB ‖x‖ := hm₀.trans_le hcos_ge
    have hcoeff_ge : 2 ≤ (nooCosPsi c₀ ρB ‖x‖)⁻¹ ^ 3 + (nooCosPsi c₀ ρB ‖x‖)⁻¹ := by
      have h1 : 1 ≤ (nooCosPsi c₀ ρB ‖x‖)⁻¹ := (one_le_inv₀ hcos_pos).mpr hcos_le
      have h3 : 1 ≤ (nooCosPsi c₀ ρB ‖x‖)⁻¹ ^ 3 := one_le_pow₀ h1
      linarith
    have hrem_le : |c₀| / nooCosPsi c₀ ρB ‖x‖ ^ 3 ≤ |c₀| / m₀ ^ 3 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hm₀ 3)
        (pow_le_pow_left₀ hm₀.le hcos_ge 3)
    have hid : nooZDoublePrime c₀ ρB ‖x‖ + nooZPrimeDivR c₀ ρB ‖x‖ =
        c₀ * nooLog ρB ‖x‖ * ((nooCosPsi c₀ ρB ‖x‖)⁻¹ ^ 3 + (nooCosPsi c₀ ρB ‖x‖)⁻¹) +
          c₀ / nooCosPsi c₀ ρB ‖x‖ ^ 3 := by
      rw [nooZDoublePrime_def, nooZPrimeDivR_def]
      ring
    have h_abs_ge : 2 * |c₀| * |nooLog ρB ‖x‖| - |c₀| / m₀ ^ 3 ≤
        |h 0 0 x + h 1 1 x| := by
      rw [htr, hid]
      have htri : |c₀ * nooLog ρB ‖x‖ * ((nooCosPsi c₀ ρB ‖x‖)⁻¹ ^ 3 + (nooCosPsi c₀ ρB ‖x‖)⁻¹)| -
            |c₀ / nooCosPsi c₀ ρB ‖x‖ ^ 3| ≤
          |c₀ * nooLog ρB ‖x‖ * ((nooCosPsi c₀ ρB ‖x‖)⁻¹ ^ 3 + (nooCosPsi c₀ ρB ‖x‖)⁻¹) +
            c₀ / nooCosPsi c₀ ρB ‖x‖ ^ 3| := by
        have h1 := abs_add_le
          (c₀ * nooLog ρB ‖x‖ * ((nooCosPsi c₀ ρB ‖x‖)⁻¹ ^ 3 + (nooCosPsi c₀ ρB ‖x‖)⁻¹) +
            c₀ / nooCosPsi c₀ ρB ‖x‖ ^ 3) (-(c₀ / nooCosPsi c₀ ρB ‖x‖ ^ 3))
        simp only [add_neg_cancel_right, abs_neg] at h1
        linarith
      have hmul : 2 * |c₀| * |nooLog ρB ‖x‖| ≤
          |c₀ * nooLog ρB ‖x‖ * ((nooCosPsi c₀ ρB ‖x‖)⁻¹ ^ 3 + (nooCosPsi c₀ ρB ‖x‖)⁻¹)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity :
          0 ≤ (nooCosPsi c₀ ρB ‖x‖)⁻¹ ^ 3 + (nooCosPsi c₀ ρB ‖x‖)⁻¹)]
        calc 2 * |c₀| * |nooLog ρB ‖x‖|
            = |c₀| * |nooLog ρB ‖x‖| * 2 := by ring
          _ ≤ |c₀| * |nooLog ρB ‖x‖| *
                ((nooCosPsi c₀ ρB ‖x‖)⁻¹ ^ 3 + (nooCosPsi c₀ ρB ‖x‖)⁻¹) :=
              mul_le_mul_of_nonneg_left hcoeff_ge (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hdiv : |c₀ / nooCosPsi c₀ ρB ‖x‖ ^ 3| ≤ |c₀| / m₀ ^ 3 := by
        rw [abs_div, abs_pow, abs_of_pos hcos_pos]
        exact hrem_le
      linarith
    exact hx_prop.2.trans_le h_abs_ge
  have hsub_ball : Metric.ball (0 : Plane2) δ \ {0} ⊆ Metric.ball (0 : Plane2) r₀ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hxδ : ‖x‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    exact (hδ_sub ⟨norm_pos_iff.mpr hx.2, hxδ⟩).1.2
  have hpos_meas : 0 < volume.restrict (Metric.ball (0 : Plane2) r₀)
      (Metric.ball (0 : Plane2) δ \ {0}) := by
    rw [Measure.restrict_apply (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet,
      inter_eq_self_of_subset_left hsub_ball]
    have hopen : IsOpen (Metric.ball (0 : Plane2) δ \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hne : (Metric.ball (0 : Plane2) δ \ {0}).Nonempty := by
      refine ⟨(δ / 2) • planeBasisVec 0, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by linarith [hδ0]),
          show ‖planeBasisVec 0‖ = 1 by simp [planeBasisVec_def], mul_one]
        linarith [hδ0]
      · intro h0
        have h0' : (δ / 2) • planeBasisVec 0 = 0 := h0
        have hnorm0 := congrArg norm h0'
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hδ0]),
          show ‖planeBasisVec 0‖ = 1 by simp [planeBasisVec_def], mul_one, norm_zero] at hnorm0
        linarith [hδ0]
    exact hopen.measure_pos volume hne
  have hcontr : (∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane2) r₀),
      x ∉ Metric.ball (0 : Plane2) δ \ {0}) := by
    filter_upwards [hae_le] with x hx_le hx_mem
    linarith [hlt_ae x hx_mem]
  have hmeas0 : volume.restrict (Metric.ball (0 : Plane2) r₀)
      (Metric.ball (0 : Plane2) δ \ {0}) = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hcontr
  exact hpos_meas.ne' hmeas0

/-! ### 2D finite total curvature (`\eqref{eq:Atotal}`) and local Helfrich energy -/

/-- Finite 2D total squared second fundamental form on `Metric.ball 0 ε`
(`\eqref{eq:Atotal}`, line 410):
`∫_{B_ε} |A|² dA = 2π c₀² ∫₀^ε r ((L + 1)² + L²) / cos ψ dr < ∞`. -/
theorem integrableOn_and_integral_nooGraphImmersion_secondFundNormSq {c₀ ρB z₀ R ε : ℝ}
    (hρB : 0 < ρB) (hε : 0 < ε) (hεR : ε < R)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    let X := nooGraphImmersion c₀ ρB z₀
    IntegrableOn (fun x : Plane2 ↦ secondFundNormSq X x * areaDensity X x)
      (Metric.ball (0 : Plane2) ε) ∧
      ∫ x in Metric.ball (0 : Plane2) ε, secondFundNormSq X x * areaDensity X x =
        nooLocalCurvatureIntegral c₀ ρB ε := by
  intro X
  let f : ℝ → ℝ := fun r ↦
    c₀ ^ 2 * ((nooLog ρB r + 1) ^ 2 + nooLog ρB r ^ 2) / nooCosPsi c₀ ρB r
  have hrad_int : IntervalIntegrable (fun r : ℝ ↦ r * f r) volume 0 ε := by
    have hq_ε : ∀ r ∈ Ioc 0 ε, |nooQ c₀ ρB r| < 1 := fun r hr ↦
      hq r ⟨hr.1, hr.2.trans_lt hεR⟩
    have hi := (intervalIntegrable_nooCurvatureIntegrand hρB hε.le hq_ε).const_mul (c₀ ^ 2)
    refine hi.congr (fun r _ ↦ ?_)
    dsimp only [f]
    rw [nooCosPsi_def]
    ring
  have hf_meas : AEStronglyMeasurable (fun x : Plane2 ↦ f ‖x‖)
      (volume.restrict (Metric.ball (0 : Plane2) ε)) := by
    have hm : Measurable (fun x : Plane2 ↦ f ‖x‖) := by
      dsimp only [f]
      simp_rw [nooCosPsi_def, nooQ_def, nooLog_def]
      measurability
    exact hm.aestronglyMeasurable
  obtain ⟨hint_rad, hint_eq⟩ := integrableOn_and_integral_radial_ball hε hf_meas hrad_int
  have hae_set : Metric.ball (0 : Plane2) ε \ {0} =ᵐ[volume] Metric.ball (0 : Plane2) ε := by
    rw [ae_eq_set]
    refine ⟨by simp, measure_mono_null (fun x hx ↦ ?_) (measure_singleton 0)⟩
    simp only [Set.mem_sdiff, not_and, not_not] at hx
    exact hx.2 hx.1
  have hae_eq : (fun x : Plane2 ↦ secondFundNormSq X x * areaDensity X x) =ᵐ[
      volume.restrict (Metric.ball (0 : Plane2) ε)] fun x ↦ f ‖x‖ := by
    rw [← Measure.restrict_congr_set hae_set]
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet]
      with x hx
    have hx_p : 0 < ‖x‖ ∧ ‖x‖ < R :=
      ⟨norm_pos_iff.mpr hx.2,
        by rw [← dist_zero_right x]; exact (Metric.mem_ball.mp hx.1).trans hεR⟩
    rw [nooGraphImmersion_secondFundNormSq_eq hρB hq hx_p,
      nooGraphImmersion_areaDensity_eq hρB hq hx_p]
    dsimp [f]
    ring
  refine ⟨hint_rad.congr_fun_ae hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, hint_eq, nooLocalCurvatureIntegral_def]
  have hconst_int : ∫ r in (0 : ℝ)..ε, r * f r =
      c₀ ^ 2 * ∫ r in (0 : ℝ)..ε,
        r * ((nooLog ρB r + 1) ^ 2 + nooLog ρB r ^ 2) / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [f]
    rw [nooCosPsi_def]
    ring
  rw [hconst_int]
  ring

/-- Finite 2D local Canham--Helfrich energy on `Metric.ball 0 ε` (`\eqref{eq:energylocal}`,
line 412) and zero small-disk limit (`\eqref{eq:energyasymptotic}`, line 419):
`F_CH(B_ε) = 4π κ c₀² ∫₀^ε r L² / cos ψ dr < ∞` and `F_CH(B_ε) → 0` as `ε → 0⁺`. -/
theorem integrableOn_and_helfrichEnergy_nooGraphImmersion {κ c₀ ρB z₀ R ε : ℝ}
    (hρB : 0 < ρB) (hε : 0 < ε) (hεR : ε < R)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    let X := nooGraphImmersion c₀ ρB z₀
    IntegrableOn (fun x : Plane2 ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x)
      (Metric.ball (0 : Plane2) ε) ∧
      helfrichEnergy κ c₀ (Metric.ball (0 : Plane2) ε) X =
        nooLocalHelfrichEnergy κ c₀ ρB ε := by
  intro X
  let f : ℝ → ℝ := fun r ↦ 4 * c₀ ^ 2 * nooLog ρB r ^ 2 / nooCosPsi c₀ ρB r
  have hrad_int : IntervalIntegrable (fun r : ℝ ↦ r * f r) volume 0 ε := by
    have hq_ε : ∀ r ∈ Ioc 0 ε, |nooQ c₀ ρB r| < 1 := fun r hr ↦
      hq r ⟨hr.1, hr.2.trans_lt hεR⟩
    have hi := (intervalIntegrable_nooHelfrichIntegrand hρB hε.le hq_ε).const_mul (4 * c₀ ^ 2)
    refine hi.congr (fun r _ ↦ ?_)
    dsimp only [f]
    rw [nooCosPsi_def]
    ring
  have hf_meas : AEStronglyMeasurable (fun x : Plane2 ↦ f ‖x‖)
      (volume.restrict (Metric.ball (0 : Plane2) ε)) := by
    have hm : Measurable (fun x : Plane2 ↦ f ‖x‖) := by
      dsimp only [f]
      simp_rw [nooCosPsi_def, nooQ_def, nooLog_def]
      measurability
    exact hm.aestronglyMeasurable
  obtain ⟨hint_rad, hint_eq⟩ := integrableOn_and_integral_radial_ball hε hf_meas hrad_int
  have hae_set : Metric.ball (0 : Plane2) ε \ {0} =ᵐ[volume] Metric.ball (0 : Plane2) ε := by
    rw [ae_eq_set]
    refine ⟨by simp, measure_mono_null (fun x hx ↦ ?_) (measure_singleton 0)⟩
    simp only [Set.mem_sdiff, not_and, not_not] at hx
    exact hx.2 hx.1
  have hae_eq : (fun x : Plane2 ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x) =ᵐ[
      volume.restrict (Metric.ball (0 : Plane2) ε)] fun x ↦ f ‖x‖ := by
    rw [← Measure.restrict_congr_set hae_set]
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet]
      with x hx
    have hx_p : 0 < ‖x‖ ∧ ‖x‖ < R :=
      ⟨norm_pos_iff.mpr hx.2,
        by rw [← dist_zero_right x]; exact (Metric.mem_ball.mp hx.1).trans hεR⟩
    rw [nooGraphImmersion_twoMeanCurvature_eq hρB hq hx_p,
      nooGraphImmersion_areaDensity_eq hρB hq hx_p]
    dsimp [f]
    ring
  refine ⟨hint_rad.congr_fun_ae hae_eq.symm, ?_⟩
  rw [helfrichEnergy_def, integral_congr_ae hae_eq, hint_eq, nooLocalHelfrichEnergy_def]
  have hconst_int : ∫ r in (0 : ℝ)..ε, r * f r =
      4 * c₀ ^ 2 * ∫ r in (0 : ℝ)..ε,
        r * nooLog ρB r ^ 2 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [f]
    rw [nooCosPsi_def]
    ring
  rw [hconst_int]
  ring

/-- Local 2D Canham--Helfrich energy tends to `0` as `ε → 0⁺` (`\eqref{eq:energyasymptotic}`). -/
theorem tendsto_helfrichEnergy_nooGraphImmersion_zero (κ c₀ z₀ : ℝ) {ρB R : ℝ}
    (hρB : 0 < ρB) (hR : 0 < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    Tendsto (fun ε : ℝ ↦ helfrichEnergy κ c₀ (Metric.ball (0 : Plane2) ε)
        (nooGraphImmersion c₀ ρB z₀))
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun ε : ℝ ↦ helfrichEnergy κ c₀ (Metric.ball (0 : Plane2) ε)
        (nooGraphImmersion c₀ ρB z₀)) =ᶠ[𝓝[>] 0]
      nooLocalHelfrichEnergy κ c₀ ρB := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    exact (integrableOn_and_helfrichEnergy_nooGraphImmersion hρB hε.1 hε.2 hq).2
  exact (tendsto_nooLocalHelfrichEnergy_zero κ c₀ hρB).congr' hev.symm

end Papers.arxiv_2609_28278
