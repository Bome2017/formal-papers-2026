module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29564.PointProcessLimit

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Vaguely Continuous Truncations of the Giant-Component Functional

This module constructs the compactly supported continuous truncations $f_w^{(\eta)}$,
$\psi_w^{(\eta)}$, and $F_\eta$ of the giant-component functional $F$, proves vague continuity of
$F_\eta$ on `LocallyFiniteMeasure PosENNReal`, and proves $L^1$ and probability convergence
$F_\eta(\Pi) \to F(\Pi)$ as $\eta \to 0^+$ under `pppLaw α lam`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_29564.truncLogReal`, `Papers.arxiv_2610_29564.truncLogTest`
- `Papers.arxiv_2610_29564.psiApprox`, `Papers.arxiv_2610_29564.giantCompApprox`
- `Papers.arxiv_2610_29564.continuous_giantCompApprox`
- `Papers.arxiv_2610_29564.tendsto_l1_giantCompApprox`
- `Papers.arxiv_2610_29564.tendsto_prob_giantCompApprox`

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Definition 3.8 (`\label{def_approx}`, lines 1077–1095): `truncLogTest`, `psiApprox`,
  `giantCompApprox`.
- Lemma 3.9 (`\label{B0}`, lines 1098–1128): `continuous_giantCompApprox`.
- Lemma 3.10 (`\label{B1}`, lines 1130–1168): `tendsto_l1_giantCompApprox`,
  `tendsto_prob_giantCompApprox`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Measure ProbabilityTheory Real Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2610_29564

/-- Real-valued piecewise-linear interpolation underlying `truncLogTest` (`f_w^(η)`). -/
def truncLogReal (w η x : ℝ) : ℝ :=
  if 1 ≤ w ∧ 0 < η ∧ 2 * η < w⁻¹ then
    if x ≤ η / 2 then 0
    else if x ≤ η then (-Real.log (1 - w * η)) * (2 * x / η - 1)
    else if x ≤ w⁻¹ - η then -Real.log (1 - w * x)
    else if x ≤ w⁻¹ - η / 2 then (-Real.log (w * η)) * (2 * (w⁻¹ - η / 2 - x) / η)
    else 0
  else 0

theorem truncLogReal_def (w η x : ℝ) :
    truncLogReal w η x =
      if 1 ≤ w ∧ 0 < η ∧ 2 * η < w⁻¹ then
        if x ≤ η / 2 then 0
        else if x ≤ η then (-Real.log (1 - w * η)) * (2 * x / η - 1)
        else if x ≤ w⁻¹ - η then -Real.log (1 - w * x)
        else if x ≤ w⁻¹ - η / 2 then (-Real.log (w * η)) * (2 * (w⁻¹ - η / 2 - x) / η)
        else 0
      else 0 := rfl

private lemma continuous_truncLogReal (w η : ℝ) : Continuous (truncLogReal w η) := by
  by_cases hcond : 1 ≤ w ∧ 0 < η ∧ 2 * η < w⁻¹
  · obtain ⟨hw, hη, h2η⟩ := hcond
    have hw0 : 0 < w := zero_lt_one.trans_le hw
    have h_ord2 : η ≤ w⁻¹ - η := by linarith
    let f2 : ℝ → ℝ := fun x ↦ (-Real.log (1 - w * η)) * (2 * x / η - 1)
    let f3 : ℝ → ℝ := fun x ↦ -Real.log (1 - w * x)
    let f3_ext : ℝ → ℝ := fun x ↦ -Real.log (1 - w * min x (w⁻¹ - η))
    let f4 : ℝ → ℝ := fun x ↦ (-Real.log (w * η)) * (2 * (w⁻¹ - η / 2 - x) / η)
    have hf3_cont : Continuous f3_ext := by
      refine Continuous.neg (Continuous.log (by fun_prop) fun x ↦ ?_)
      have hwx : w * min x (w⁻¹ - η) ≤ w * (w⁻¹ - η) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hw0.le
      have h1 : w * (w⁻¹ - η) = 1 - w * η := by rw [mul_sub, mul_inv_cancel₀ hw0.ne']
      have hpos : 0 < w * η := mul_pos hw0 hη
      linarith
    let g12 : ℝ → ℝ := fun x ↦ if x ≤ η / 2 then 0 else f2 x
    have hg12_cont : Continuous g12 := by
      refine continuous_if_le continuous_id continuous_const continuousOn_const
        (by fun_prop) fun x hx ↦ ?_
      rw [hx]; dsimp [f2]; field_simp [hη.ne']; ring
    let g123 : ℝ → ℝ := fun x ↦ if x ≤ η then g12 x else f3_ext x
    have hg123_cont : Continuous g123 := by
      refine continuous_if_le continuous_id continuous_const hg12_cont.continuousOn
        hf3_cont.continuousOn fun x hx ↦ ?_
      subst hx
      simp only [g12, show ¬ (x ≤ x / 2) by linarith, ite_false, f2, f3_ext, min_eq_left h_ord2]
      rw [show 2 * x / x - 1 = 1 by field_simp [hη.ne']; ring, mul_one]
    let g1234 : ℝ → ℝ := fun x ↦ if x ≤ w⁻¹ - η then g123 x else f4 x
    have hg1234_cont : Continuous g1234 := by
      refine continuous_if_le continuous_id continuous_const hg123_cont.continuousOn
        (by fun_prop) fun x hx ↦ ?_
      subst hx
      have h_eq : g123 (w⁻¹ - η) = f3 (w⁻¹ - η) := by
        dsimp only [g123]
        split_ifs with h_eq_η
        · have heq : η = w⁻¹ - η := le_antisymm h_ord2 h_eq_η
          rw [← heq]
          simp only [g12, show ¬ (η ≤ η / 2) by linarith, ite_false, f2, f3]
          rw [show 2 * η / η - 1 = 1 by field_simp [hη.ne']; ring, mul_one]
        · simp [f3_ext, f3]
      rw [h_eq]; dsimp only [f3, f4]
      rw [show 1 - w * (w⁻¹ - η) = w * η by rw [mul_sub, mul_inv_cancel₀ hw0.ne']; ring,
        show 2 * (w⁻¹ - η / 2 - (w⁻¹ - η)) / η = 1 by field_simp [hη.ne']; ring, mul_one]
    let g_all : ℝ → ℝ := fun x ↦ if x ≤ w⁻¹ - η / 2 then g1234 x else 0
    have hgall_cont : Continuous g_all := by
      refine continuous_if_le continuous_id continuous_const hg1234_cont.continuousOn
        continuousOn_const fun x hx ↦ ?_
      subst hx; simp [g1234, show ¬ (w⁻¹ - η / 2 ≤ w⁻¹ - η) by linarith, f4]
    have heq : truncLogReal w η = g_all := by
      ext x
      have hc : (1 ≤ w ∧ 0 < η ∧ 2 * η < w⁻¹) := ⟨hw, hη, h2η⟩
      dsimp only [truncLogReal, g_all, g1234, g123, g12, f2, f3_ext, f4]
      rw [ite_eq_left hc]
      by_cases h1 : x ≤ η / 2
      · have h2 : x ≤ η := by linarith
        have h3 : x ≤ w⁻¹ - η := by linarith
        have h4 : x ≤ w⁻¹ - η / 2 := by linarith
        simp only [h1, h2, h3, h4, ite_true]
      · by_cases h2 : x ≤ η
        · have h3 : x ≤ w⁻¹ - η := by linarith
          have h4 : x ≤ w⁻¹ - η / 2 := by linarith
          simp only [h1, h2, h3, h4, ite_true, ite_false]
        · by_cases h3 : x ≤ w⁻¹ - η
          · have h4 : x ≤ w⁻¹ - η / 2 := by linarith
            simp only [h1, h2, h3, h4, min_eq_left h3, ite_true, ite_false]
          · by_cases h4 : x ≤ w⁻¹ - η / 2 <;> simp only [h1, h2, h3, h4, ite_true, ite_false]
    rwa [heq]
  · have heq : truncLogReal w η = fun _ ↦ 0 := by ext x; simp [truncLogReal, hcond]
    rw [heq]; exact continuous_const

private lemma secant_log_le {w η x : ℝ} (hw0 : 0 < w) (hη : 0 < η) (h2η : 2 * η < w⁻¹)
    (hx1 : η / 2 ≤ x) (hx2 : x ≤ η) :
    (-Real.log (1 - w * η)) * (2 * x / η - 1) ≤ -Real.log (1 - w * x) := by
  let c : ℝ := (-Real.log (1 - w * η)) * (2 / η)
  let g : ℝ → ℝ := fun s ↦ -Real.log (1 - w * s) - ((-Real.log (1 - w * η)) * (2 * s / η - 1))
  have hwη_le : w * η ≤ 1 / 2 := by
    have : w * (2 * η) < w * w⁻¹ := mul_lt_mul_of_pos_left h2η hw0
    rw [mul_inv_cancel₀ hw0.ne'] at this; linarith
  have hc_ge : 2 * w ≤ c := by
    have hlog : w * η ≤ -Real.log (1 - w * η) := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - w * η)
      linarith
    calc 2 * w = (w * η) * (2 / η) := by field_simp [hη.ne']
      _ ≤ (-Real.log (1 - w * η)) * (2 / η) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
  have hanti : AntitoneOn g (Set.Icc (η / 2) η) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (η / 2) η) ?_ ?_ ?_
    · refine ContinuousOn.sub (ContinuousOn.neg ?_) (by fun_prop)
      refine ContinuousOn.log (by fun_prop) fun s hs ↦ ?_
      have : w * s ≤ w * η := mul_le_mul_of_nonneg_left hs.2 hw0.le
      linarith
    · intro s hs
      rw [interior_Icc] at hs
      have hpos_s : 0 < 1 - w * s := by
        have : w * s ≤ w * η := mul_le_mul_of_nonneg_left hs.2.le hw0.le; linarith
      exact (((hasDerivAt_id s).const_mul w).const_sub 1 |>.log hpos_s.ne' |>.neg.sub
        (((hasDerivAt_id s).const_mul 2 |>.div_const η |>.sub_const 1).const_mul
          (-Real.log (1 - w * η)))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hws : w * s ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hs.2.le hw0.le).trans hwη_le
      have hpos_s : 0 < 1 - w * s := by linarith
      have hd : HasDerivAt g (w / (1 - w * s) - c) s := by
        have hd1 : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - w * t)) (w / (1 - w * s)) s := by
          have h := (((hasDerivAt_id s).const_mul w).const_sub 1).log hpos_s.ne' |>.neg
          have hval : -(-(w * 1) / (1 - w * id s)) = w / (1 - w * s) := by
            simp only [id_eq]; ring
          rw [hval] at h
          exact h
        have hd2 : HasDerivAt (fun t : ℝ ↦ (-Real.log (1 - w * η)) * (2 * t / η - 1)) c s := by
          have h := (((hasDerivAt_id s).const_mul 2).div_const η |>.sub_const 1).const_mul
            (-Real.log (1 - w * η))
          have hval : (-Real.log (1 - w * η)) * (2 * 1 / η) = c := by dsimp [c]; ring
          rw [hval] at h
          exact h
        exact hd1.sub hd2
      rw [hd.deriv]
      have h1 : w / (1 - w * s) ≤ 2 * w := by rw [div_le_iff₀ hpos_s]; nlinarith
      linarith
  have hge := hanti ⟨hx1, hx2⟩ ⟨by linarith, le_rfl⟩ hx2
  have hgη : g η = 0 := by
    dsimp [g]; rw [show 2 * η / η - 1 = 1 by field_simp [hη.ne']; ring, mul_one, sub_self]
  linarith

private lemma truncLogReal_bounds {w η x : ℝ} :
    0 ≤ truncLogReal w η x ∧
      (0 < w → 0 ≤ x → x < w⁻¹ → truncLogReal w η x ≤ -Real.log (1 - w * x)) := by
  have hnn_log {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : 0 ≤ -Real.log (1 - u) :=
    neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  by_cases hcond : 1 ≤ w ∧ 0 < η ∧ 2 * η < w⁻¹
  · rw [truncLogReal, ite_eq_left hcond]
    obtain ⟨hw, hη, h2η⟩ := hcond
    have hw0 : 0 < w := zero_lt_one.trans_le hw
    have hwη_pos : 0 < w * η := mul_pos hw0 hη
    have hwη_lt1 : w * η < 1 := by
      have : w * (2 * η) < w * w⁻¹ := mul_lt_mul_of_pos_left h2η hw0
      rw [mul_inv_cancel₀ hw0.ne'] at this; linarith
    have hlog_η_nn : 0 ≤ -Real.log (1 - w * η) := hnn_log hwη_pos.le hwη_lt1
    have hlog_wη_nn : 0 ≤ -Real.log (w * η) :=
      neg_nonneg.mpr (Real.log_nonpos hwη_pos.le hwη_lt1.le)
    by_cases h1 : x ≤ η / 2
    · rw [ite_eq_left h1]
      refine ⟨le_rfl, fun _ hx0 hxw ↦ hnn_log (mul_nonneg hw0.le hx0) ?_⟩
      have := mul_lt_mul_of_pos_left hxw hw0; rwa [mul_inv_cancel₀ hw0.ne'] at this
    · rw [ite_eq_right h1]
      have hx_gt : η / 2 < x := not_le.mp h1
      by_cases h2 : x ≤ η
      · rw [ite_eq_left h2]
        have hfac_nn : 0 ≤ 2 * x / η - 1 := by rw [sub_nonneg, le_div_iff₀ hη]; linarith
        exact ⟨mul_nonneg hlog_η_nn hfac_nn, fun _ _ _ ↦ secant_log_le hw0 hη h2η hx_gt.le h2⟩
      · rw [ite_eq_right h2]
        by_cases h3 : x ≤ w⁻¹ - η
        · rw [ite_eq_left h3]
          have hwx : w * x < 1 := by
            have : w * x ≤ w * (w⁻¹ - η) := mul_le_mul_of_nonneg_left h3 hw0.le
            rw [mul_sub, mul_inv_cancel₀ hw0.ne'] at this; linarith
          exact ⟨hnn_log (mul_nonneg hw0.le (by linarith)) hwx, fun _ _ _ ↦ le_rfl⟩
        · rw [ite_eq_right h3]
          have hx_gt3 : w⁻¹ - η < x := not_le.mp h3
          by_cases h4 : x ≤ w⁻¹ - η / 2
          · rw [ite_eq_left h4]
            have hfac_nn : 0 ≤ 2 * (w⁻¹ - η / 2 - x) / η := div_nonneg (by linarith) hη.le
            have hfac_le1 : 2 * (w⁻¹ - η / 2 - x) / η ≤ 1 := by rw [div_le_one hη]; linarith
            refine ⟨mul_nonneg hlog_wη_nn hfac_nn, fun _ _ _ ↦ ?_⟩
            have hmono : -Real.log (w * η) ≤ -Real.log (1 - w * x) := by
              have hwx_lt1 : w * x < 1 := by
                have : w * x ≤ w * (w⁻¹ - η / 2) := mul_le_mul_of_nonneg_left h4 hw0.le
                rw [mul_sub, mul_inv_cancel₀ hw0.ne'] at this; linarith
              refine neg_le_neg (Real.log_le_log (by linarith) ?_)
              have : w * (w⁻¹ - η) < w * x := mul_lt_mul_of_pos_left hx_gt3 hw0
              rw [mul_sub, mul_inv_cancel₀ hw0.ne'] at this; linarith
            exact (mul_le_of_le_one_right hlog_wη_nn hfac_le1).trans hmono
          · rw [ite_eq_right h4]
            refine ⟨le_rfl, fun _ hx0 hxw ↦ hnn_log (mul_nonneg hw0.le hx0) ?_⟩
            have := mul_lt_mul_of_pos_left hxw hw0; rwa [mul_inv_cancel₀ hw0.ne'] at this
  · rw [truncLogReal, ite_eq_right hcond]
    refine ⟨le_rfl, fun hw0 hx0 hxw ↦ hnn_log (mul_nonneg hw0.le hx0) ?_⟩
    have := mul_lt_mul_of_pos_left hxw hw0; rwa [mul_inv_cancel₀ hw0.ne'] at this

private lemma measurable_truncLogReal_w_z (η : ℝ) :
    Measurable (fun p : ℝ × PosENNReal ↦
      if p.2 = ⟨⊤, ENNReal.zero_lt_top⟩ then 0 else truncLogReal p.1 η p.2.1.toReal) := by
  have hm_real : Measurable (fun p : ℝ × ℝ ↦ truncLogReal p.1 η p.2) := by
    unfold truncLogReal
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_le (measurable_const (a := (1 : ℝ))) measurable_fst).inter
        ((measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_const (a := η))).inter
          (measurableSet_lt (measurable_const (a := 2 * η)) measurable_fst.inv))
    · refine Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const ?_
      refine Measurable.ite (measurableSet_le measurable_snd measurable_const) (by fun_prop) ?_
      refine Measurable.ite (measurableSet_le measurable_snd
        (measurable_fst.inv.sub measurable_const)) (by fun_prop) ?_
      exact Measurable.ite (measurableSet_le measurable_snd
        (measurable_fst.inv.sub measurable_const)) (by fun_prop) measurable_const
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const ?_
  exact hm_real.comp (measurable_fst.prodMk
    (ENNReal.measurable_toReal.comp (measurable_subtype_coe.comp measurable_snd)))

/-- Compactly supported continuous test function `f_w^(η) : C_c(PosENNReal, ℝ)` from
Definition 3.8. -/
def truncLogTest (w η : ℝ) : C_c(PosENNReal, ℝ) where
  toFun z := if z = ⟨⊤, ENNReal.zero_lt_top⟩ then 0 else truncLogReal w η z.1.toReal
  continuous_toFun := by
    by_cases hcond : 1 ≤ w ∧ 0 < η ∧ 2 * η < w⁻¹
    · obtain ⟨hw, hη, h2η⟩ := hcond
      have hw0 : 0 < w := zero_lt_one.trans_le hw
      rw [continuous_iff_continuousAt]
      intro z₀
      by_cases hz₀ : z₀ = ⟨⊤, ENNReal.zero_lt_top⟩
      · subst hz₀
        have hb : 0 < w⁻¹ := inv_pos.mpr hw0
        have hU : Set.Ioi (posENNRealOfReal w⁻¹ hb) ∈ 𝓝 ⟨⊤, ENNReal.zero_lt_top⟩ :=
          isOpen_Ioi.mem_nhds (show ENNReal.ofReal w⁻¹ < ⊤ from ENNReal.ofReal_lt_top)
        refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hU] with z hz
        split_ifs with htop
        · rfl
        · have hzt : z.1 ≠ ⊤ := fun ht ↦ htop (Subtype.ext ht)
          have hgt : w⁻¹ < z.1.toReal := by
            have h1 : ENNReal.ofReal w⁻¹ < z.1 := hz
            have h2 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hzt).mpr h1
            rwa [ENNReal.toReal_ofReal hb.le] at h2
          rw [truncLogReal, ite_eq_left ⟨hw, hη, h2η⟩]
          have hn1 : ¬ z.1.toReal ≤ η / 2 := by linarith
          have hn2 : ¬ z.1.toReal ≤ η := by linarith
          have hn3 : ¬ z.1.toReal ≤ w⁻¹ - η := by linarith
          have hn4 : ¬ z.1.toReal ≤ w⁻¹ - η / 2 := by linarith
          simp only [hn1, hn2, hn3, hn4, ite_false]
      · have hzt₀ : z₀.1 ≠ ⊤ := fun ht ↦ hz₀ (Subtype.ext ht)
        have hU : {z : PosENNReal | z ≠ ⟨⊤, ENNReal.zero_lt_top⟩} ∈ 𝓝 z₀ :=
          isOpen_ne.mem_nhds hz₀
        have hc : ContinuousAt (fun z : PosENNReal ↦ truncLogReal w η z.1.toReal) z₀ :=
          (continuous_truncLogReal w η).continuousAt.comp
            (ContinuousAt.comp (g := ENNReal.toReal) (f := Subtype.val)
              (ENNReal.continuousAt_toReal hzt₀) continuous_subtype_val.continuousAt)
        refine hc.congr_of_eventuallyEq ?_
        filter_upwards [hU] with z hz
        show (if z = ⟨⊤, ENNReal.zero_lt_top⟩ then 0 else truncLogReal w η z.1.toReal) = _
        exact ite_eq_right hz
    · have heq : (fun z : PosENNReal ↦
          if z = ⟨⊤, ENNReal.zero_lt_top⟩ then (0 : ℝ) else truncLogReal w η z.1.toReal) =
          fun _ ↦ 0 := by ext z; simp [truncLogReal, hcond]
      rw [heq]; exact continuous_const
  hasCompactSupport' := by
    by_cases hcond : 1 ≤ w ∧ 0 < η ∧ 2 * η < w⁻¹
    · obtain ⟨hw, hη, h2η⟩ := hcond
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Ici_posENNRealOfReal (half_pos hη)) fun z hz ↦ ?_
      rw [Function.mem_support] at hz
      by_cases htop : z = ⟨⊤, ENNReal.zero_lt_top⟩
      · simp [htop] at hz
      · rw [ite_eq_right htop, truncLogReal, ite_eq_left ⟨hw, hη, h2η⟩] at hz
        have hgt : η / 2 < z.1.toReal := by
          by_contra hle
          rw [ite_eq_left (not_lt.mp hle)] at hz
          exact hz rfl
        have hzt : z.1 ≠ ⊤ := fun ht ↦ htop (Subtype.ext ht)
        change ENNReal.ofReal (η / 2) ≤ z.1
        rw [← ENNReal.ofReal_toReal hzt]
        exact ENNReal.ofReal_le_ofReal hgt.le
    · refine HasCompactSupport.of_support_subset_isCompact isCompact_empty fun z hz ↦ ?_
      rw [Function.mem_support] at hz
      by_cases htop : z = ⟨⊤, ENNReal.zero_lt_top⟩
      · simp [htop] at hz
      · rw [ite_eq_right htop, truncLogReal, ite_eq_right hcond] at hz
        exact False.elim (hz rfl)

@[simp]
theorem truncLogTest_apply (w η : ℝ) (z : PosENNReal) :
    truncLogTest w η z =
      if z = ⟨⊤, ENNReal.zero_lt_top⟩ then 0 else truncLogReal w η z.1.toReal := rfl

theorem truncLogTest_bounds (w η : ℝ) (z : PosENNReal) :
    0 ≤ truncLogTest w η z ∧ truncLogTest w η z ≤ logIntegrand w z := by
  rw [truncLogTest_apply]
  split_ifs with htop
  · exact ⟨le_rfl, logIntegrand_nonneg w z⟩
  · refine ⟨truncLogReal_bounds.1, ?_⟩
    have hzt : z.1 ≠ ⊤ := fun ht ↦ htop (Subtype.ext ht)
    by_cases hcond : 1 ≤ w ∧ 0 < η ∧ 2 * η < w⁻¹
    · obtain ⟨hw, hη, h2η⟩ := hcond
      have hw0 : 0 < w := zero_lt_one.trans_le hw
      by_cases hlt : z.1.toReal < w⁻¹
      · have hz_mem : z ∈ Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw0)) := by
          change z.1 < ENNReal.ofReal w⁻¹
          rw [← ENNReal.ofReal_toReal hzt]
          exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hw0)).mpr hlt
        rw [logIntegrand_of_pos hw0, indicator_of_mem hz_mem, mul_comm z.1.toReal w]
        exact truncLogReal_bounds.2 hw0 ENNReal.toReal_nonneg hlt
      · rw [truncLogReal, ite_eq_left ⟨hw, hη, h2η⟩]
        have hn1 : ¬ z.1.toReal ≤ η / 2 := by linarith
        have hn2 : ¬ z.1.toReal ≤ η := by linarith
        have hn3 : ¬ z.1.toReal ≤ w⁻¹ - η := by linarith
        have hn4 : ¬ z.1.toReal ≤ w⁻¹ - η / 2 := by linarith
        simp only [hn1, hn2, hn3, hn4, ite_false]
        exact logIntegrand_nonneg w z
    · rw [truncLogReal, ite_eq_right hcond]
      exact logIntegrand_nonneg w z

theorem truncLogTest_eq_on_mid {w η x : ℝ} (hw : 1 ≤ w) (hη : 0 < η) (h2η : 2 * η < w⁻¹)
    (hx1 : η ≤ x) (hx2 : x ≤ w⁻¹ - η) :
    truncLogTest w η (posENNRealOfReal x (hη.trans_le hx1)) = -Real.log (1 - w * x) := by
  have hx0 : 0 < x := hη.trans_le hx1
  rw [truncLogTest_apply, ite_eq_right (posENNRealOfReal_ne_top x hx0), toReal_posENNRealOfReal,
    truncLogReal, ite_eq_left ⟨hw, hη, h2η⟩, ite_eq_right (by linarith)]
  by_cases h_eq : x ≤ η
  · have hxe : x = η := le_antisymm h_eq hx1
    subst hxe
    rw [ite_eq_left le_rfl, show 2 * x / x - 1 = 1 by field_simp [hx0.ne']; ring, mul_one]
  · rw [ite_eq_right h_eq, ite_eq_left hx2]

/-- Approximated functional `ψ_w^(η)(μ)` from Definition 3.8.
The hard-core indicator `𝟙(μ[w⁻¹, ∞] = 0)` on integer-valued point measures `ℳ_p((0, ∞])` is
canonically represented on all of `LocallyFiniteMeasure PosENNReal` by
`max 0 (1 - μ.real [w⁻¹, ∞])`. -/
def psiApprox (w η : ℝ) (μ : LocallyFiniteMeasure PosENNReal) : ℝ :=
  if hw : 0 < w then
    max 0 (1 - (μ : Measure PosENNReal).real
      (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)))) *
      Real.exp (- ∫ z, truncLogTest w η z ∂(μ : Measure PosENNReal))
  else 1

theorem psiApprox_def (w η : ℝ) (μ : LocallyFiniteMeasure PosENNReal) :
    psiApprox w η μ =
      if hw : 0 < w then
        max 0 (1 - (μ : Measure PosENNReal).real
          (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)))) *
          Real.exp (- ∫ z, truncLogTest w η z ∂(μ : Measure PosENNReal))
      else 1 := rfl

theorem psiApprox_of_isIntegerValued {w η : ℝ} (hw : 0 < w)
    {μ : LocallyFiniteMeasure PosENNReal} (hμ : (μ : Measure PosENNReal).IsIntegerValued) :
    psiApprox w η μ =
      if (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))) = 0 then
        Real.exp (- ∫ z, truncLogTest w η z ∂(μ : Measure PosENNReal))
      else 0 := by
  simp only [psiApprox, dite_eq_left hw]
  let S := Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))
  by_cases h0 : (μ : Measure PosENNReal) S = 0
  · simp [S, h0, Measure.real]
  · have hreal1 : 1 ≤ (μ : Measure PosENNReal).real S := by
      rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono
        (isCompact_Ici_posENNRealOfReal (inv_pos.mpr hw)).measure_lt_top.ne (hμ.one_le_apply h0)
    simp [S, h0, max_eq_left (sub_nonpos.mpr hreal1)]

/-- Approximated giant-component functional `F_η(μ) = E[ψ_W^(η)(μ)]` from Definition 3.8. -/
def giantCompApprox (α η : ℝ) (μ : LocallyFiniteMeasure PosENNReal) : ℝ :=
  ∫ w, psiApprox w η μ
    ∂(if 0 < α then ProbabilityTheory.paretoMeasure 1 α else Measure.dirac 1)

theorem giantCompApprox_def (α η : ℝ) (μ : LocallyFiniteMeasure PosENNReal) :
    giantCompApprox α η μ =
      ∫ w, psiApprox w η μ
        ∂(if 0 < α then ProbabilityTheory.paretoMeasure 1 α else Measure.dirac 1) := rfl

theorem psiApprox_bounds (w η : ℝ) (μ : LocallyFiniteMeasure PosENNReal) :
    0 ≤ psiApprox w η μ ∧ psiApprox w η μ ≤ 1 := by
  by_cases hw : 0 < w
  · simp only [psiApprox, dite_eq_left hw]
    have hexp0 : 0 ≤ Real.exp (- ∫ z, truncLogTest w η z ∂(μ : Measure PosENNReal)) :=
      (Real.exp_pos _).le
    have hexp1 : Real.exp (- ∫ z, truncLogTest w η z ∂(μ : Measure PosENNReal)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (integral_nonneg fun z ↦ (truncLogTest_bounds w η z).1))
    exact ⟨mul_nonneg (le_max_left _ _) hexp0,
      (mul_le_mul (max_le zero_le_one (sub_le_self 1 measureReal_nonneg))
        hexp1 hexp0 zero_le_one).trans_eq (one_mul 1)⟩
  · simp [psiApprox, hw]

@[fun_prop]
theorem measurable_psiApprox_uncurried (η : ℝ) :
    Measurable (fun p : ℝ × LocallyFiniteMeasure PosENNReal ↦ psiApprox p.1 η p.2) := by
  let lintFn : ℝ × LocallyFiniteMeasure PosENNReal → ℝ≥0∞ :=
    fun p ↦ ∫⁻ z, ENNReal.ofReal (truncLogTest p.1 η z) ∂(p.2 : Measure PosENNReal)
  have hlintFn : Measurable lintFn := measurable_lintegral_locallyFiniteMeasure
    (ENNReal.measurable_ofReal.comp (measurable_truncLogReal_w_z η))
  let tailMass := fun p : ℝ × LocallyFiniteMeasure PosENNReal ↦
    if hw : 0 < p.1 then
      (p.2 : Measure PosENNReal) (Set.Ici (posENNRealOfReal p.1⁻¹ (inv_pos.mpr hw)))
    else 0
  have heq : (fun p : ℝ × LocallyFiniteMeasure PosENNReal ↦ psiApprox p.1 η p.2) =
      fun p ↦ if 0 < p.1 then
        max 0 (1 - (tailMass p).toReal) * Real.exp (-(lintFn p).toReal)
      else 1 := by
    ext ⟨w, μ⟩
    by_cases hw : 0 < w
    · have hl : (lintFn (w, μ)).toReal = ∫ z, truncLogTest w η z ∂(μ : Measure PosENNReal) := by
        dsimp only [lintFn]
        rw [← ofReal_integral_eq_lintegral_ofReal (truncLogTest w η).integrable
          (ae_of_all _ fun z ↦ (truncLogTest_bounds w η z).1),
          ENNReal.toReal_ofReal (integral_nonneg fun z ↦ (truncLogTest_bounds w η z).1)]
      simp [psiApprox, tailMass, hw, Measure.real, hl]
    · simp [psiApprox, hw]
  rw [heq]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  exact (measurable_const.max (measurable_const.sub
    measurable_tailMass_uncurried.ennreal_toReal)).mul
    (Real.continuous_exp.measurable.comp hlintFn.ennreal_toReal.neg)

theorem giantCompApprox_bounds (α η : ℝ) (μ : LocallyFiniteMeasure PosENNReal) :
    0 ≤ giantCompApprox α η μ ∧ giantCompApprox α η μ ≤ 1 := by
  let Q := if 0 < α then ProbabilityTheory.paretoMeasure 1 α else Measure.dirac 1
  have hint : Integrable (fun w ↦ psiApprox w η μ) Q :=
    Integrable.of_bound ((measurable_psiApprox_uncurried η).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (psiApprox_bounds w η μ).1]
        exact (psiApprox_bounds w η μ).2)
  exact ⟨integral_nonneg fun w ↦ (psiApprox_bounds w η μ).1,
    (integral_mono hint (integrable_const 1) fun w ↦ (psiApprox_bounds w η μ).2).trans_eq
      (by simp)⟩

theorem frontier_Ici_posENNRealOfReal_subset {a : ℝ} (ha : 0 < a) :
    frontier (Set.Ici (posENNRealOfReal a ha)) ⊆ {posENNRealOfReal a ha} := by
  intro z hz
  rw [frontier, isClosed_Ici.closure_eq] at hz
  have hnlt : ¬ posENNRealOfReal a ha < z := fun hlt ↦
    hz.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset (isOpen_Ioi.mem_nhds hlt)
      Ioi_subset_Ici_self))
  exact mem_singleton_iff.mpr (le_antisymm (not_lt.mp hnlt) hz.1)

theorem continuousAt_psiApprox_of_measure_singleton_eq_zero {w η : ℝ} (hw : 0 < w)
    {μ : LocallyFiniteMeasure PosENNReal}
    (hatom : (μ : Measure PosENNReal) {posENNRealOfReal w⁻¹ (inv_pos.mpr hw)} = 0) :
    ContinuousAt (psiApprox w η) μ := by
  let S := Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))
  have hS_comp : IsCompact (closure S) := by
    rw [isClosed_Ici.closure_eq]; exact isCompact_Ici_posENNRealOfReal (inv_pos.mpr hw)
  have hS_fr : (μ : Measure PosENNReal) (frontier S) = 0 :=
    measure_mono_null (frontier_Ici_posENNRealOfReal_subset (inv_pos.mpr hw)) hatom
  have hmass_tend : ContinuousAt
      (fun ν : LocallyFiniteMeasure PosENNReal ↦ (ν : Measure PosENNReal).real S) μ :=
    LocallyFiniteMeasure.tendsto_measureReal_of_null_frontier
      (l := 𝓝 μ) (μs := id) tendsto_id measurableSet_Ici hS_comp hS_fr
  have hcut : ContinuousAt
      (fun ν : LocallyFiniteMeasure PosENNReal ↦ max (0 : ℝ) (1 - (ν : Measure PosENNReal).real S))
      μ :=
    (continuousAt_const (y := (0 : ℝ))).max ((continuousAt_const (y := (1 : ℝ))).sub hmass_tend)
  have hexp : ContinuousAt
      (fun ν : LocallyFiniteMeasure PosENNReal ↦
        Real.exp (- ∫ z, truncLogTest w η z ∂(ν : Measure PosENNReal))) μ :=
    (LocallyFiniteMeasure.continuous_exp_neg_integral (truncLogTest w η)).continuousAt
  have heq : psiApprox w η = fun ν : LocallyFiniteMeasure PosENNReal ↦
      max (0 : ℝ) (1 - (ν : Measure PosENNReal).real S) *
        Real.exp (- ∫ z, truncLogTest w η z ∂(ν : Measure PosENNReal)) := by
    ext ν; simp [psiApprox, hw, S]
  rw [heq]
  exact hcut.mul hexp

/-- **Vague continuity of `F_η` (`giantCompApprox α η`)** for `0 < α` (Lemma 3.9 `\label{B0}`). -/
@[fun_prop]
theorem continuous_giantCompApprox {α : ℝ} (hα : 0 < α) (η : ℝ) :
    Continuous (giantCompApprox α η) := by
  let Q := ProbabilityTheory.paretoMeasure 1 α
  have : IsProbabilityMeasure Q := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα
  have : NullSingletonClass Q := by dsimp [Q]; rw [ProbabilityTheory.paretoMeasure]; infer_instance
  rw [continuous_iff_seqContinuous]
  intro μs μ hlim
  have hae_pos : ∀ᵐ w ∂Q, 0 < w :=
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun w hw ↦ one_pos.trans_le hw
  have hcount_atoms : {w : ℝ | ∃ hw : 0 < w,
      (μ : Measure PosENNReal) {posENNRealOfReal w⁻¹ (inv_pos.mpr hw)} ≠ 0}.Countable := by
    let A := Measure.positiveSingletons (μ : Measure PosENNReal)
    have hA_count : A.Countable := Measure.countable_positiveSingletons (μ : Measure PosENNReal)
    refine (hA_count.image (fun z : PosENNReal ↦ (z.1.toReal)⁻¹)).mono ?_
    rintro w ⟨hw, hne⟩
    refine ⟨posENNRealOfReal w⁻¹ (inv_pos.mpr hw),
      (Measure.mem_positiveSingletons_iff (μ : Measure PosENNReal) _).mpr hne, ?_⟩
    change ((posENNRealOfReal w⁻¹ (inv_pos.mpr hw)).1.toReal)⁻¹ = w
    rw [toReal_posENNRealOfReal w⁻¹ (inv_pos.mpr hw), inv_inv]
  have hae_no_atom : ∀ᵐ w ∂Q, ¬ ∃ hw : 0 < w,
      (μ : Measure PosENNReal) {posENNRealOfReal w⁻¹ (inv_pos.mpr hw)} ≠ 0 := by
    rw [ae_iff]; simpa only [not_not] using hcount_atoms.measure_zero Q
  have hdom : Tendsto (fun n ↦ ∫ w, psiApprox w η (μs n) ∂Q) atTop
      (𝓝 (∫ w, psiApprox w η μ ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((measurable_psiApprox_uncurried η).comp
        (measurable_id.prodMk (measurable_const (a := μs n)))).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (psiApprox_bounds w η (μs n)).1]
        exact (psiApprox_bounds w η (μs n)).2)
      ?_
    filter_upwards [hae_pos, hae_no_atom] with w hw hna
    push Not at hna
    exact (continuousAt_psiApprox_of_measure_singleton_eq_zero hw (hna hw)).tendsto.comp hlim
  simpa only [Function.comp_def, giantCompApprox, ite_eq_left hα] using hdom

private lemma abs_exp_neg_sub_exp_neg_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    have hpos : 0 ≤ v - u := sub_nonneg.mpr huv
    have hexp_u : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have h1m : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have hnn : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)]
    rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
      rw [mul_sub, mul_one, ← Real.exp_add, show -u + -(v - u) = -v by ring]]
    nlinarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact h1 a b ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]; exact h1 b a hb hba

theorem integrable_logIntegrand_pppIntensity {α lam w : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hw0 : 0 < w) :
    Integrable (logIntegrand w) (pppIntensity α lam) := by
  have hg_meas : Measurable (logIntegrand w) :=
    measurable_logIntegrand_uncurried.comp (measurable_const.prodMk measurable_id)
  rw [integrable_pppIntensity_iff hα0 hlam hg_meas]
  have h2w_pos : 0 < (2 * w)⁻¹ := by positivity
  have hw_inv_pos : 0 < w⁻¹ := inv_pos.mpr hw0
  have hlt : (2 * w)⁻¹ < w⁻¹ := (inv_lt_inv₀ (by positivity) hw0).mpr (by linarith)
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 ((2 * w)⁻¹) ∪
      (Set.Ioo ((2 * w)⁻¹) w⁻¹ ∪ Set.Ici w⁻¹) := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc, mem_Ioo, mem_Ici]
    refine ⟨fun ht ↦ ?_, fun h ↦ ?_⟩
    · rcases le_or_gt t ((2 * w)⁻¹) with h1 | h1
      · exact Or.inl ⟨ht, h1⟩
      · rcases lt_or_ge t w⁻¹ with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
    · rcases h with ⟨ht, -⟩ | ⟨h1, -⟩ | h2
      · exact ht
      · exact h2w_pos.trans h1
      · exact hw_inv_pos.trans_le h2
  rw [hsplit]
  refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
  · refine Integrable.mono' (g := fun t : ℝ ↦ (2 * w * lam * α) * t ^ (-α))
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (2 * w)⁻¹)
        (by linarith)).1).const_mul _)
      ((hg_meas.comp measurable_posENNRealOfRealOrTop).mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, htle⟩
    have htw_nn : 0 ≤ t * w := mul_nonneg ht0.le hw0.le
    have htw : t * w ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right htle hw0.le
      have hr : (2 * w)⁻¹ * w = 1 / 2 := by field_simp [hw0.ne']
      linarith
    have hmem : posENNRealOfReal t ht0 ∈ Set.Iio (posENNRealOfReal w⁻¹ hw_inv_pos) :=
      (posENNRealOfReal_lt_iff ht0 hw_inv_pos).mpr (htle.trans_lt hlt)
    have hlog_le : -Real.log (1 - t * w) ≤ 2 * (t * w) := by
      have hpos : 0 < 1 - t * w := by linarith
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      have h1 : (1 - t * w)⁻¹ - 1 = (t * w) / (1 - t * w) := by field_simp [hpos.ne']; ring
      have h2 : (t * w) / (1 - t * w) ≤ 2 * (t * w) := by
        rw [div_le_iff₀ hpos]
        have : 1 ≤ 2 * (1 - t * w) := by linarith
        calc t * w = (t * w) * 1 := (mul_one _).symm
          _ ≤ (t * w) * (2 * (1 - t * w)) := mul_le_mul_of_nonneg_left this htw_nn
          _ = 2 * (t * w) * (1 - t * w) := by ring
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (logIntegrand_nonneg w _) (by positivity))]
    rw [logIntegrand_of_pos hw0, posENNRealOfRealOrTop_of_pos ht0, indicator_of_mem hmem,
      toReal_posENNRealOfReal]
    calc (-Real.log (1 - t * w)) * (lam * α * t ^ (-(α + 1)))
        ≤ (2 * (t * w)) * (lam * α * t ^ (-(α + 1))) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = (2 * w * lam * α) * (t ^ (1 : ℝ) * t ^ (-(α + 1))) := by rw [rpow_one]; ring
      _ = (2 * w * lam * α) * t ^ (-α) := by rw [← rpow_add ht0]; congr 2; ring
  · let C : ℝ := lam * α * ((2 * w)⁻¹) ^ (-(α + 1))
    let g_dom : ℝ → ℝ := fun t ↦ if t < w⁻¹ then
      C * (2 * w ^ (-(1 / 2 : ℝ)) * (w⁻¹ - t) ^ (-(1 / 2 : ℝ))) else 0
    have hg_dom_int : IntegrableOn g_dom (Set.Ioo ((2 * w)⁻¹) w⁻¹) := by
      have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume
          (w⁻¹ - (2 * w)⁻¹) 0 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hsub : IntervalIntegrable (fun t : ℝ ↦ (w⁻¹ - t) ^ (-(1 / 2 : ℝ))) volume
          ((2 * w)⁻¹) w⁻¹ := by
        have h := hr.comp_sub_left w⁻¹
        rwa [sub_sub_cancel, sub_zero] at h
      have hion : IntegrableOn (fun t : ℝ ↦
          C * (2 * w ^ (-(1 / 2 : ℝ)) * (w⁻¹ - t) ^ (-(1 / 2 : ℝ))))
          (Set.Ioo ((2 * w)⁻¹) w⁻¹) :=
        (((hsub.const_mul (2 * w ^ (-(1 / 2 : ℝ)))).const_mul C).1.mono_set Ioo_subset_Ioc_self)
      exact hion.congr_fun (fun t ht ↦ by simp [g_dom, ht.2]) measurableSet_Ioo
    refine Integrable.mono' hg_dom_int
      ((hg_meas.comp measurable_posENNRealOfRealOrTop).mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht1, ht2⟩
    have ht0 : 0 < t := h2w_pos.trans ht1
    have hmem : posENNRealOfReal t ht0 ∈ Set.Iio (posENNRealOfReal w⁻¹ hw_inv_pos) :=
      (posENNRealOfReal_lt_iff ht0 hw_inv_pos).mpr ht2
    have h1tw : 1 - t * w = w * (w⁻¹ - t) := by
      rw [mul_sub, mul_inv_cancel₀ hw0.ne', mul_comm w t]
    have hu_pos : 0 < 1 - t * w := by rw [h1tw]; exact mul_pos hw0 (sub_pos.mpr ht2)
    have hlog_rpow : -Real.log (1 - t * w) ≤
        2 * w ^ (-(1 / 2 : ℝ)) * (w⁻¹ - t) ^ (-(1 / 2 : ℝ)) := by
      have hsq : Real.log ((1 - t * w) ^ (-(1 / 2 : ℝ))) ≤ (1 - t * w) ^ (-(1 / 2 : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (rpow_pos_of_pos hu_pos _)
      rw [Real.log_rpow hu_pos] at hsq
      have hmul : (1 - t * w) ^ (-(1 / 2 : ℝ)) =
          w ^ (-(1 / 2 : ℝ)) * (w⁻¹ - t) ^ (-(1 / 2 : ℝ)) := by
        rw [h1tw, mul_rpow hw0.le (sub_pos.mpr ht2).le]
      linarith
    have ht_pow : t ^ (-(α + 1)) ≤ ((2 * w)⁻¹) ^ (-(α + 1)) := by
      rw [rpow_neg ht0.le, rpow_neg h2w_pos.le]
      exact inv_anti₀ (rpow_pos_of_pos h2w_pos _) (rpow_le_rpow h2w_pos.le ht1.le (by positivity))
    have hd_le : lam * α * t ^ (-(α + 1)) ≤ C :=
      mul_le_mul_of_nonneg_left ht_pow (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (logIntegrand_nonneg w _) (by positivity))]
    rw [logIntegrand_of_pos hw0, posENNRealOfRealOrTop_of_pos ht0, indicator_of_mem hmem,
      toReal_posENNRealOfReal]
    simp only [g_dom, ht2, ite_true]
    calc (-Real.log (1 - t * w)) * (lam * α * t ^ (-(α + 1)))
        ≤ (2 * w ^ (-(1 / 2 : ℝ)) * (w⁻¹ - t) ^ (-(1 / 2 : ℝ))) * C :=
          mul_le_mul hlog_rpow hd_le (by positivity)
            (mul_nonneg (by positivity) (rpow_nonneg (sub_pos.mpr ht2).le _))
      _ = C * (2 * w ^ (-(1 / 2 : ℝ)) * (w⁻¹ - t) ^ (-(1 / 2 : ℝ))) := mul_comm _ _
  · refine (integrableOn_zero (s := Set.Ici w⁻¹) (μ := volume)).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ici
    have ht_ge : w⁻¹ ≤ t := ht
    have ht0 : 0 < t := hw_inv_pos.trans_le ht_ge
    have hnmem : posENNRealOfReal t ht0 ∉ Set.Iio (posENNRealOfReal w⁻¹ hw_inv_pos) := by
      change ¬ posENNRealOfReal t ht0 < posENNRealOfReal w⁻¹ hw_inv_pos
      rw [posENNRealOfReal_lt_iff ht0 hw_inv_pos]; linarith
    rw [posENNRealOfRealOrTop_of_pos ht0, logIntegrand_of_pos hw0,
      indicator_of_notMem hnmem, zero_mul]

/-- **Lemma 3.10, `L¹` form**: for `0 < α < 1` and `0 < lam`, as `η → 0⁺`,
`E[|F_η(Π) - F(Π)|] → 0`. -/
theorem tendsto_l1_giantCompApprox {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    Tendsto (fun η : ℝ ↦ ∫ μ : PPPSpace,
        |giantCompApprox α η μ - giantCompFunctional α μ| ∂(pppLaw α lam : Measure PPPSpace))
      (𝓝[>] 0) (𝓝 0) := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  let Q : Measure ℝ := ProbabilityTheory.paretoMeasure 1 α
  have : IsProbabilityMeasure Q := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα0
  have h_inner_lim : ∀ w ≥ (1 : ℝ),
      Tendsto (fun η : ℝ ↦ ∫ μ : PPPSpace, |psiApprox w η μ - psiFunctional w μ| ∂P)
        (𝓝[>] 0) (𝓝 0) := by
    intro w hw1
    have hw0 : 0 < w := zero_lt_one.trans_le hw1
    have hg_int := integrable_logIntegrand_pppIntensity hα0 hα1 hlam hw0
    have hg_meas : Measurable (logIntegrand w) :=
      measurable_logIntegrand_uncurried.comp (measurable_const.prodMk measurable_id)
    have hbound_η (η : ℝ) : ∫ μ : PPPSpace, |psiApprox w η μ - psiFunctional w μ| ∂P ≤
        ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam := by
      have hae_le : ∀ᵐ μ : PPPSpace ∂P,
          |psiApprox w η μ - psiFunctional w μ| ≤
            ∫ z, (logIntegrand w z - truncLogTest w η z) ∂(μ : Measure PosENNReal) := by
        filter_upwards [ae_isIntegerValued_pppLaw α lam,
          (isPoissonRandomMeasure_pppLaw α lam).ae_integrable hg_meas hg_int] with μ hμ_int hμ_g
        rw [psiApprox_of_isIntegerValued hw0 hμ_int,
          psiFunctional_of_pos_of_integrable hw0 hμ_g]
        split_ifs with h0
        · have h_ind : (Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw0))).indicator
              (fun z : PosENNReal ↦ -Real.log (1 - z.1.toReal * w)) = logIntegrand w := by
            ext z; rw [logIntegrand_of_pos hw0]
          have hint_trunc := (truncLogTest w η).integrable (μ := (μ : Measure PosENNReal))
          rw [← integral_indicator measurableSet_Iio, h_ind]
          calc |Real.exp (- ∫ z, truncLogTest w η z ∂(μ : Measure PosENNReal)) -
                  Real.exp (- ∫ z, logIntegrand w z ∂(μ : Measure PosENNReal))|
              ≤ |∫ z, truncLogTest w η z ∂(μ : Measure PosENNReal) -
                  ∫ z, logIntegrand w z ∂(μ : Measure PosENNReal)| :=
                abs_exp_neg_sub_exp_neg_le_abs
                  (integral_nonneg fun z ↦ (truncLogTest_bounds w η z).1)
                  (integral_nonneg fun z ↦ logIntegrand_nonneg w z)
            _ = ∫ z, logIntegrand w z ∂(μ : Measure PosENNReal) -
                  ∫ z, truncLogTest w η z ∂(μ : Measure PosENNReal) := by
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (integral_mono hint_trunc hμ_g
                  fun z ↦ (truncLogTest_bounds w η z).2))]
            _ = ∫ z, (logIntegrand w z - truncLogTest w η z) ∂(μ : Measure PosENNReal) :=
                (integral_sub hμ_g hint_trunc).symm
        · rw [sub_self, abs_zero]
          exact integral_nonneg fun z ↦ sub_nonneg.mpr (truncLogTest_bounds w η z).2
      have hdiff_meas : Measurable (fun z ↦ logIntegrand w z - truncLogTest w η z) :=
        hg_meas.sub (truncLogTest w η).continuous.measurable
      have hdiff_int : Integrable (fun z ↦ logIntegrand w z - truncLogTest w η z)
          (pppIntensity α lam) :=
        Integrable.mono' hg_int hdiff_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (truncLogTest_bounds w η z).2)]
          exact sub_le_self _ (truncLogTest_bounds w η z).1)
      have hlhs_int : Integrable (fun μ : PPPSpace ↦ |psiApprox w η μ - psiFunctional w μ|) P :=
        Integrable.of_bound
          (((measurable_psiApprox_uncurried η).comp (measurable_const.prodMk measurable_id)).sub
            (measurable_psiFunctional w)).norm.aestronglyMeasurable 1
          (ae_of_all _ fun μ ↦ by
            have b1 := psiApprox_bounds w η μ; have b2 := psiFunctional_bounds w μ
            rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      calc ∫ μ, |psiApprox w η μ - psiFunctional w μ| ∂P
          ≤ ∫ μ, (∫ z, (logIntegrand w z - truncLogTest w η z) ∂(μ : Measure PosENNReal)) ∂P :=
            integral_mono_ae hlhs_int
              ((isPoissonRandomMeasure_pppLaw α lam).integrable_integral hdiff_meas hdiff_int)
              hae_le
        _ = ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam :=
            (isPoissonRandomMeasure_pppLaw α lam).integral_integral_eq hdiff_meas hdiff_int
    have hrhs_lim : Tendsto (fun η : ℝ ↦
        ∫ z, (logIntegrand w z - truncLogTest w η z) ∂pppIntensity α lam) (𝓝[>] 0) (𝓝 0) := by
      have hae_not_top : ∀ᵐ z ∂pppIntensity α lam, z ≠ ⟨⊤, ENNReal.zero_lt_top⟩ := by
        rw [ae_iff]
        convert pppIntensity_singleton_top α lam using 2
        ext z; simp
      have hae_pt : ∀ᵐ z ∂pppIntensity α lam,
          Tendsto (fun η : ℝ ↦ logIntegrand w z - truncLogTest w η z) (𝓝[>] 0) (𝓝 0) := by
        filter_upwards [hae_not_top] with z htop
        have hzt : z.1 ≠ ⊤ := fun ht ↦ htop (Subtype.ext ht)
        have hz_pos : 0 < z.1.toReal := ENNReal.toReal_pos z.2.ne' hzt
        by_cases hlt : z.1.toReal < w⁻¹
        · let δ : ℝ := min z.1.toReal (min (w⁻¹ - z.1.toReal) (w⁻¹ / 3))
          have hδ : 0 < δ := lt_min hz_pos (lt_min (sub_pos.mpr hlt) (by positivity))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hδ] with η ⟨hη0, hηδ⟩
          have h2η : 2 * η < w⁻¹ := by
            have : η < w⁻¹ / 3 := hηδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
            linarith
          have hx1 : η ≤ z.1.toReal := (hηδ.trans_le (min_le_left _ _)).le
          have hx2 : z.1.toReal ≤ w⁻¹ - η := by
            have : η < w⁻¹ - z.1.toReal :=
              hηδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
            linarith
          have hz_eq : z = posENNRealOfReal z.1.toReal hz_pos :=
            Subtype.ext (ENNReal.ofReal_toReal hzt).symm
          have hmem : z ∈ Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw0)) := by
            rw [hz_eq]
            exact (posENNRealOfReal_lt_iff hz_pos (inv_pos.mpr hw0)).mpr hlt
          rw [hz_eq, truncLogTest_eq_on_mid hw1 hη0 h2η hx1 hx2, logIntegrand_of_pos hw0,
            indicator_of_mem (hz_eq ▸ hmem), toReal_posENNRealOfReal, mul_comm z.1.toReal w,
            sub_self]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < w⁻¹ / 3)] with η ⟨hη0, hηw⟩
          have h2η : 2 * η < w⁻¹ := by linarith
          have hnmem : z ∉ Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw0)) := by
            intro hm; apply hlt
            have h1 : z.1 < ENNReal.ofReal w⁻¹ := hm
            exact ((ENNReal.toReal_lt_toReal hzt ENNReal.ofReal_ne_top).mpr h1).trans_eq
              (ENNReal.toReal_ofReal (inv_nonneg.mpr hw0.le))
          rw [truncLogTest_apply, ite_eq_right htop, truncLogReal, ite_eq_left ⟨hw1, hη0, h2η⟩,
            logIntegrand_of_pos hw0, indicator_of_notMem hnmem]
          have hn1 : ¬ z.1.toReal ≤ η / 2 := by linarith
          have hn2 : ¬ z.1.toReal ≤ η := by linarith
          have hn3 : ¬ z.1.toReal ≤ w⁻¹ - η := by linarith
          have hn4 : ¬ z.1.toReal ≤ w⁻¹ - η / 2 := by linarith
          simp [hn1, hn2, hn3, hn4]
      simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
        (F := fun η z ↦ logIntegrand w z - truncLogTest w η z)
        (logIntegrand w)
        (Eventually.of_forall fun η ↦ (hg_meas.sub
          (truncLogTest w η).continuous.measurable).aestronglyMeasurable)
        (Eventually.of_forall fun η ↦ ae_of_all _ fun z ↦ by
          change ‖logIntegrand w z - truncLogTest w η z‖ ≤ logIntegrand w z
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (truncLogTest_bounds w η z).2)]
          exact sub_le_self _ (truncLogTest_bounds w η z).1)
        hg_int hae_pt
    exact squeeze_zero (fun η ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound_η hrhs_lim
  have hle_fubini (η : ℝ) :
      ∫ μ : PPPSpace, |giantCompApprox α η μ - giantCompFunctional α μ| ∂P ≤
        ∫ w, (∫ μ : PPPSpace, |psiApprox w η μ - psiFunctional w μ| ∂P) ∂Q := by
    have hdiff_meas : Measurable
        (fun p : ℝ × PPPSpace ↦ |psiApprox p.1 η p.2 - psiFunctional p.1 p.2|) :=
      ((measurable_psiApprox_uncurried η).sub measurable_psiFunctional_uncurried).norm
    have hprod_int : Integrable (fun p : ℝ × PPPSpace ↦
        |psiApprox p.1 η p.2 - psiFunctional p.1 p.2|) (Q.prod P) :=
      Integrable.of_bound hdiff_meas.aestronglyMeasurable 1 (ae_of_all _ fun ⟨w, μ⟩ ↦ by
        have b1 := psiApprox_bounds w η μ; have b2 := psiFunctional_bounds w μ
        rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hpt (μ : PPPSpace) : |giantCompApprox α η μ - giantCompFunctional α μ| ≤
        ∫ w, |psiApprox w η μ - psiFunctional w μ| ∂Q := by
      rw [giantCompApprox_def, giantCompFunctional_of_pos hα0, ite_eq_left hα0]
      have hi1 : Integrable (fun w ↦ psiApprox w η μ) Q :=
        Integrable.of_bound ((measurable_psiApprox_uncurried η).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
          (ae_of_all _ fun w ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (psiApprox_bounds w η μ).1]
            exact (psiApprox_bounds w η μ).2)
      have hi2 : Integrable (fun w ↦ psiFunctional w μ) Q :=
        Integrable.of_bound (measurable_psiFunctional_uncurried.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
          (ae_of_all _ fun w ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (psiFunctional_bounds w μ).1]
            exact (psiFunctional_bounds w μ).2)
      rw [← integral_sub hi1 hi2]
      exact abs_integral_le_integral_abs
    have hlhs_int : Integrable (fun μ : PPPSpace ↦
        |giantCompApprox α η μ - giantCompFunctional α μ|) P :=
      Integrable.of_bound
        (((continuous_giantCompApprox hα0 η).measurable.sub
          (measurable_giantCompFunctional α)).norm).aestronglyMeasurable 1
        (ae_of_all _ fun μ ↦ by
          have b1 := giantCompApprox_bounds α η μ; have b2 := giantCompFunctional_bounds α μ
          rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    calc ∫ μ : PPPSpace, |giantCompApprox α η μ - giantCompFunctional α μ| ∂P
        ≤ ∫ μ : PPPSpace, (∫ w, |psiApprox w η μ - psiFunctional w μ| ∂Q) ∂P :=
          integral_mono hlhs_int hprod_int.integral_prod_right hpt
      _ = ∫ w, (∫ μ : PPPSpace, |psiApprox w η μ - psiFunctional w μ| ∂P) ∂Q :=
          (integral_integral_swap hprod_int).symm
  have hrhs_Q : Tendsto (fun η : ℝ ↦
      ∫ w, (∫ μ : PPPSpace, |psiApprox w η μ - psiFunctional w μ| ∂P) ∂Q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun η ↦ (((measurable_psiApprox_uncurried η).sub
        measurable_psiFunctional_uncurried).norm.stronglyMeasurable.integral_prod_right
        (ν := P)).aestronglyMeasurable)
      (Eventually.of_forall fun η ↦ ae_of_all _ fun w ↦ by
        have hi : Integrable (fun μ : PPPSpace ↦ |psiApprox w η μ - psiFunctional w μ|) P :=
          Integrable.of_bound (((measurable_psiApprox_uncurried η).comp
            (measurable_const.prodMk measurable_id)).sub
            (measurable_psiFunctional w)).norm.aestronglyMeasurable 1
            (ae_of_all _ fun μ ↦ by
              have b1 := psiApprox_bounds w η μ; have b2 := psiFunctional_bounds w μ
              rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        exact (integral_mono hi (integrable_const 1) fun μ ↦ by
          have b1 := psiApprox_bounds w η μ; have b2 := psiFunctional_bounds w μ
          exact abs_le.mpr ⟨by linarith, by linarith⟩).trans_eq (by simp))
      (integrable_const 1)
      ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun w hw ↦ h_inner_lim w hw)
  exact squeeze_zero (fun η ↦ integral_nonneg fun _ ↦ abs_nonneg _) hle_fubini hrhs_Q

/-- **Lemma 3.10, convergence in probability form**: for `0 < α < 1`, `0 < lam`,
and every `ε > 0`, `P(|F_η(Π) - F(Π)| > ε) → 0` as `η → 0⁺`. -/
theorem tendsto_prob_giantCompApprox {α lam ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hε : 0 < ε) :
    Tendsto (fun η : ℝ ↦ (pppLaw α lam : Measure PPPSpace).real
        {μ : PPPSpace | ε < |giantCompApprox α η μ - giantCompFunctional α μ|})
      (𝓝[>] 0) (𝓝 0) := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  have hmarkov (η : ℝ) :
      P.real {μ : PPPSpace | ε < |giantCompApprox α η μ - giantCompFunctional α μ|} ≤
        ε⁻¹ * ∫ μ : PPPSpace, |giantCompApprox α η μ - giantCompFunctional α μ| ∂P := by
    let E := {μ : PPPSpace | ε < |giantCompApprox α η μ - giantCompFunctional α μ|}
    have hE_meas : MeasurableSet E := measurableSet_lt measurable_const
      (((continuous_giantCompApprox hα0 η).measurable.sub (measurable_giantCompFunctional α)).norm)
    have hint : Integrable
        (fun μ : PPPSpace ↦ |giantCompApprox α η μ - giantCompFunctional α μ|) P :=
      Integrable.of_bound
        (((continuous_giantCompApprox hα0 η).measurable.sub
          (measurable_giantCompFunctional α)).norm).aestronglyMeasurable 1
        (ae_of_all _ fun μ ↦ by
          have b1 := giantCompApprox_bounds α η μ; have b2 := giantCompFunctional_bounds α μ
          rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have h1 : ε * P.real E ≤
        ∫ μ : PPPSpace, |giantCompApprox α η μ - giantCompFunctional α μ| ∂P := by
      rw [show ε * P.real E = ∫ μ : PPPSpace, E.indicator (fun _ ↦ ε) μ ∂P by
        rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]]
      exact integral_mono ((integrable_const ε).indicator hE_meas) hint fun μ ↦ by
        by_cases hμ : μ ∈ E
        · simp only [hμ, indicator_of_mem]; exact le_of_lt hμ
        · simp only [hμ, not_false_eq_true, indicator_of_notMem]; exact abs_nonneg _
    exact (le_inv_mul_iff₀ hε).mpr h1
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hmarkov
    (by simpa using (tendsto_l1_giantCompApprox hα0 hα1 hlam).const_mul ε⁻¹)




end Papers.arxiv_2610_29564
