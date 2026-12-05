module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.PontryaginNonvacuity
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Active-Control Witness Setup: Endemic Equilibrium, Linearization, and Measurable IBP

Provides the measurable Atangana–Baleanu integration-by-parts identity, concrete positive
rational-square parameters `activeWitnessRates`, exact Jacobian coordinates `activeJacRow`,
operator-norm bound, bilinear control bound, and quadratic remainder estimate at the positive
interior endemic equilibrium $x_0 = (1, 1, 1, 1, 2, 1, 1, 1)$ under active control
$u^* \equiv (9/10, 9/10, 9/10)$ for `PontryaginActiveWitness.lean`.

## Main declarations

- `Papers.«arxiv-2602.13208».integral_inner_abIntegral_eq_ae`:
  integration by parts between `MeasureTheory.abIntegral` and `MeasureTheory.abIntegralRight`
  for `AEStronglyMeasurable` bounded functions.
- `Papers.«arxiv-2602.13208».activeWitnessRates`:
  concrete positive rational-square monkeypox parameters admitting an exact interior positive
  endemic equilibrium at $x_0 = (1, 1, 1, 1, 2, 1, 1, 1)$ under $u^* \equiv (9/10, 9/10, 9/10)$.
- `Papers.«arxiv-2602.13208».activeJacRow`,
  `Papers.«arxiv-2602.13208».activeWitness_M_coords`,
  `Papers.«arxiv-2602.13208».activeWitness_M_norm_le`,
  `Papers.«arxiv-2602.13208».activeWitness_drift_at_x0`,
  `Papers.«arxiv-2602.13208».activeWitness_rem_norm_le`:
  exact Jacobian rows, operator-norm bound $\|M\| \le 30$, equilibrium identity, and quadratic
  Taylor remainder bound near $x_0$.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 6
  (`\label{Theorem8}`, `\label{bbie3}`, lines 1525–1702).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology

private lemma integrableOn_rpow_sub_Ioo_act {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun u : ℝ ↦ (u - a) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a)
      (r := α - 1) (by linarith)).comp_sub_right a))

private lemma integrableOn_sub_rpow_Ioo_act {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun u : ℝ ↦ (x - u) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self, sub_zero] using
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a)
        (r := α - 1) (by linarith)).comp_sub_left x).symm))

private lemma integral_Ioo_indicator_lt_right_act {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c d t : ℝ} (ht : t ∈ Ioo c d) (G : ℝ × ℝ → F) :
    (∫ u in Ioo c d, ({q : ℝ × ℝ | q.2 < q.1}.indicator G) (t, u)) = ∫ u in Ioo c t, G (t, u) := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le),
    ← integral_indicator (s := Ioo c t) measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by by_cases h : u < t <;> simp [h, hu.1]

private lemma integral_Ioo_indicator_lt_left_act {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c d u : ℝ} (hu : u ∈ Ioo c d) (G : ℝ × ℝ → F) :
    (∫ t in Ioo c d, ({q : ℝ × ℝ | q.2 < q.1}.indicator G) (t, u)) = ∫ t in Ioo u d, G (t, u) := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
    ← integral_indicator (s := Ioo u d) measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by by_cases h : u < t <;> simp [h, ht.2]

private lemma integral_Ioo_swap_rpow_meas {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α c d Mg : ℝ} (hα : 0 < α) {H : ℝ × ℝ → F}
    (hH_meas : AEStronglyMeasurable H
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo c d))))
    (hH_bd : ∀ q ∈ Ioo c d ×ˢ Ioo c d, ‖H q‖ ≤ Mg) :
    (∫ t in Ioo c d, ∫ u in Ioo c t, (t - u) ^ (α - 1) • H (t, u)) =
      ∫ u in Ioo c d, ∫ t in Ioo u d, (t - u) ^ (α - 1) • H (t, u) := by
  rcases le_or_gt d c with hdc | hcd
  · simp [Ioo_eq_empty_of_le hdc]
  have hMg_nn : 0 ≤ Mg := (norm_nonneg _).trans
    (hH_bd ((c + d) / 2, (c + d) / 2) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  let S : Set (ℝ × ℝ) := {q | q.2 < q.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let G : ℝ × ℝ → F := fun q ↦ (q.1 - q.2) ^ (α - 1) • H q
  have hG_prod_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo c d))) := by
    have hmeas_r : Measurable fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ (α - 1) :=
      (measurable_fst.sub measurable_snd).pow_const (α - 1)
    exact hmeas_r.aestronglyMeasurable.smul hH_meas
  have hG_meas : AEStronglyMeasurable (S.indicator G)
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo c d))) :=
    hG_prod_meas.indicator hS
  have hslice_meas : ∀ᵐ u ∂volume.restrict (Ioo c d),
      AEStronglyMeasurable (fun t ↦ G (t, u)) (volume.restrict (Ioo u d)) := by
    have hae := hG_prod_meas.prodMk_right
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with u hmu hu
    exact hmu.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hu.1.le) le_rfl)
  have hG_int : IntegrableOn (S.indicator G) (Ioo c d ×ˢ Ioo c d) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff' hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hslice_meas, ae_restrict_mem measurableSet_Ioo] with u hmu hu
      have hsub : ∀ t ∈ Ioo u d, ‖G (t, u)‖ ≤ Mg * (t - u) ^ (α - 1) := fun t ht ↦ by
        have hnn : 0 ≤ (t - u) ^ (α - 1) := Real.rpow_nonneg (sub_pos.mpr ht.1).le _
        dsimp only [G]; rw [norm_smul, Real.norm_of_nonneg hnn, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hH_bd (t, u) ⟨⟨hu.1.trans ht.1, ht.2⟩, hu⟩) hnn
      have hGu_int : IntegrableOn (fun t ↦ G (t, u)) (Ioo u d) := by
        refine ((integrableOn_rpow_sub_Ioo_act hα hu.2.le).const_mul Mg).mono' hmu ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hsub t ht
      refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
        rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
        exact hGu_int)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases h : u < t <;> simp [S, h, ht.2]
    · refine (integrableOn_const (C := Mg * ((d - c) ^ α / α)) measure_Ioo_lt_top.ne).mono'
        hG_meas.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [hslice_meas, ae_restrict_mem measurableSet_Ioo] with u hmu hu
      have hsub : ∀ t ∈ Ioo u d, ‖G (t, u)‖ ≤ Mg * (t - u) ^ (α - 1) := fun t ht ↦ by
        have hnn : 0 ≤ (t - u) ^ (α - 1) := Real.rpow_nonneg (sub_pos.mpr ht.1).le _
        dsimp only [G]; rw [norm_smul, Real.norm_of_nonneg hnn, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hH_bd (t, u) ⟨⟨hu.1.trans ht.1, ht.2⟩, hu⟩) hnn
      have hGu_int : IntegrableOn (fun t ↦ G (t, u)) (Ioo u d) := by
        refine ((integrableOn_rpow_sub_Ioo_act hα hu.2.le).const_mul Mg).mono' hmu ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hsub t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show (∫ t in Ioo c d, ‖(S.indicator G) (t, u)‖) = ∫ t in Ioo u d, ‖G (t, u)‖ by
          simpa only [norm_indicator_eq_indicator_norm] using
            integral_Ioo_indicator_lt_left_act hu (fun q ↦ ‖G q‖)]
      refine (setIntegral_mono_on hGu_int.norm
        ((integrableOn_rpow_sub_Ioo_act hα hu.2.le).const_mul Mg)
        measurableSet_Ioo hsub).trans ?_
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hu.2.le,
        intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ (α - 1)) u, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
      have hdu := Real.rpow_le_rpow (sub_nonneg.mpr hu.2.le) (by linarith [hu.1] : d - u ≤ d - c)
        hα.le
      gcongr
  rw [show (∫ t in Ioo c d, ∫ u in Ioo c t, G (t, u)) =
        ∫ t in Ioo c d, ∫ u in Ioo c d, S.indicator G (t, u) from
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        (integral_Ioo_indicator_lt_right_act ht G).symm,
    ← setIntegral_prod _ hG_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun q : ℝ × ℝ ↦ S.indicator G q.swap) hG_int.swap]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    simpa only [Prod.swap_prod_mk] using integral_Ioo_indicator_lt_left_act hu G

/-- Integration by parts pairing `MeasureTheory.abIntegral` and `MeasureTheory.abIntegralRight`
on `[a, b]` for a continuous test path `p` and an `AEStronglyMeasurable` bounded function `g`. -/
theorem integral_inner_abIntegral_eq_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α B a b Mg : ℝ} {p g : ℝ → H}
    (hα0 : 0 < α) (hab : a ≤ b)
    (hp_cont : ContinuousOn p (Set.Icc a b))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hg_bdd : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ Mg) :
    (∫ t in a..b, inner ℝ (p t) (MeasureTheory.abIntegral α B a g t)) =
      ∫ t in a..b, inner ℝ (MeasureTheory.abIntegralRight α B b p t) (g t) := by
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  have hIoo_Icc : volume.restrict (Set.Ioo a b) = volume.restrict (Set.Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hp_i : AEStronglyMeasurable p (volume.restrict (Set.Ioo a b)) :=
    (hp_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hg_i : AEStronglyMeasurable g (volume.restrict (Set.Ioo a b)) :=
    hIoo_Icc.symm ▸ hg_meas
  have hp_icc : AEStronglyMeasurable p (volume.restrict (Set.Icc a b)) :=
    hp_cont.aestronglyMeasurable measurableSet_Icc
  have hMg_nn : 0 ≤ Mg := (norm_nonneg _).trans (hg_bdd a (left_mem_Icc.mpr hab))
  have hMp_nn : 0 ≤ Mp := (norm_nonneg _).trans (hMp a (left_mem_Icc.mpr hab))
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hinner_icc : AEStronglyMeasurable (fun t ↦ inner ℝ (p t) (g t))
      (volume.restrict (Set.Icc a b)) :=
    continuous_inner.comp_aestronglyMeasurable (hp_icc.prodMk hg_meas)
  have hint1 : IntervalIntegrable (fun t ↦ ((1 - α) / B) * inner ℝ (p t) (g t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (integrableOn_const (C := |(1 - α) / B| * (Mp * Mg)) measure_Icc_lt_top.ne).mono'
      (hinner_icc.const_mul ((1 - α) / B)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (p t) (g t)).trans
      (mul_le_mul (hMp t ht) (hg_bdd t ht) (norm_nonneg _) hMp_nn)) (abs_nonneg _)
  have hrl_p : ContinuousOn (MeasureTheory.riemannLiouvilleIntegralRight α b p) (Set.Icc a b) := by
    rw [show MeasureTheory.riemannLiouvilleIntegralRight α b p =
        fun t ↦ MeasureTheory.riemannLiouvilleIntegral α a (fun s ↦ p (a + b - s)) (a + b - t) from
      funext (MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub α a b p)]
    exact (MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 hab
      (hp_cont.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦
        show a + b - s ∈ Set.Icc a b from ⟨by linarith [hs.2], by linarith [hs.1]⟩)).comp
      (continuousOn_const.sub continuousOn_id) fun s hs ↦
        show a + b - s ∈ Set.Icc a b from ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrl_p_icc : AEStronglyMeasurable (MeasureTheory.riemannLiouvilleIntegralRight α b p)
      (volume.restrict (Set.Icc a b)) :=
    hrl_p.aestronglyMeasurable measurableSet_Icc
  obtain ⟨Mrl_p, hMrl_p⟩ := isCompact_Icc.exists_bound_of_continuousOn hrl_p
  have hMrl_p_nn : 0 ≤ Mrl_p := (norm_nonneg _).trans (hMrl_p a (left_mem_Icc.mpr hab))
  have hint_rhs2 : IntervalIntegrable
      (fun t ↦ (α / B) * inner ℝ (MeasureTheory.riemannLiouvilleIntegralRight α b p t) (g t))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (integrableOn_const (C := |α / B| * (Mrl_p * Mg)) measure_Icc_lt_top.ne).mono'
      ((continuous_inner.comp_aestronglyMeasurable (hrl_p_icc.prodMk hg_meas)).const_mul (α / B))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hMrl_p t ht) (hg_bdd t ht) (norm_nonneg _) hMrl_p_nn)) (abs_nonneg _)
  let F : ℝ × ℝ → ℝ := fun q ↦ (Real.Gamma α)⁻¹ * inner ℝ (p q.1) (g q.2)
  have hF_meas : AEStronglyMeasurable F
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) :=
    (continuous_const.mul (continuous_inner (E := H))).comp_aestronglyMeasurable
      ((hp_i.comp_fst).prodMk (hg_i.comp_snd))
  have hF_bd : ∀ q ∈ Ioo a b ×ˢ Ioo a b, ‖F q‖ ≤ (Real.Gamma α)⁻¹ * (Mp * Mg) := fun q hq ↦ by
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (p q.1) (g q.2)).trans
      (mul_le_mul (hMp q.1 (Ioo_subset_Icc_self hq.1)) (hg_bdd q.2 (Ioo_subset_Icc_self hq.2))
        (norm_nonneg _) hMp_nn)) (inv_nonneg.mpr hΓ_pos.le)
  have hrl_g_int : ∀ t ∈ Ioo a b,
      IntegrableOn (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • g u) (Ioo a t) := fun t ht ↦ by
    have hm : AEStronglyMeasurable (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • g u)
        (volume.restrict (Ioo a t)) := by
      have hr : Measurable fun u : ℝ ↦ (t - u) ^ (α - 1) / Real.Gamma α :=
        ((measurable_const.sub measurable_id).pow_const (α - 1)).div_const _
      exact hr.aestronglyMeasurable.smul (hg_i.mono_measure (Measure.restrict_mono
        (Ioo_subset_Ioo_right ht.2.le) le_rfl))
    refine ((integrableOn_sub_rpow_Ioo_act hα0 ht.1.le).const_mul (Mg / Real.Gamma α)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hnn : 0 ≤ (t - u) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _) hΓ_pos.le
    rw [norm_smul, Real.norm_of_nonneg hnn]
    calc ((t - u) ^ (α - 1) / Real.Gamma α) * ‖g u‖
        ≤ ((t - u) ^ (α - 1) / Real.Gamma α) * Mg := mul_le_mul_of_nonneg_left
            (hg_bdd u ⟨hu.1.le, hu.2.le.trans ht.2.le⟩) hnn
      _ = Mg / Real.Gamma α * (t - u) ^ (α - 1) := by ring
  have hrl_p_int : ∀ u ∈ Ioo a b,
      IntegrableOn (fun t ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • p t) (Ioo u b) := fun u hu ↦
    MeasureTheory.riemannLiouvilleIntegrableRight_iff.mp
      ((MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub α a b p u).mpr
        ((hp_cont.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦
          show a + b - s ∈ Set.Icc a b from
            ⟨by linarith [hs.2, hu.1], by linarith [hs.1]⟩).riemannLiouvilleIntegrable hα0))
  have hrl_g_norm_bd : ∀ t ∈ Icc a b,
      ‖MeasureTheory.riemannLiouvilleIntegral α a g t‖ ≤
        ((b - a) ^ α / (Real.Gamma α * α)) * Mg := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hta
    · simp only [MeasureTheory.riemannLiouvilleIntegral_def, Ioo_self, Measure.restrict_empty,
        integral_zero_measure, norm_zero]
      positivity
    · have hsub : IntegrableOn (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • g u) (Ioo a t) := by
        have hm : AEStronglyMeasurable (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • g u)
            (volume.restrict (Ioo a t)) := by
          have hr : Measurable fun u : ℝ ↦ (t - u) ^ (α - 1) / Real.Gamma α :=
            ((measurable_const.sub measurable_id).pow_const (α - 1)).div_const _
          exact hr.aestronglyMeasurable.smul (hg_meas.mono_measure (Measure.restrict_mono
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl))
        refine ((integrableOn_sub_rpow_Ioo_act hα0 ht.1).const_mul (Mg / Real.Gamma α)).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hnn : 0 ≤ (t - u) ^ (α - 1) / Real.Gamma α :=
          div_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _) hΓ_pos.le
        rw [norm_smul, Real.norm_of_nonneg hnn]
        calc ((t - u) ^ (α - 1) / Real.Gamma α) * ‖g u‖
            ≤ ((t - u) ^ (α - 1) / Real.Gamma α) * Mg := mul_le_mul_of_nonneg_left
                (hg_bdd u ⟨hu.1.le, hu.2.le.trans ht.2⟩) hnn
          _ = Mg / Real.Gamma α * (t - u) ^ (α - 1) := by ring
      rw [MeasureTheory.riemannLiouvilleIntegral_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : (∫ u in Ioo a t, ‖((t - u) ^ (α - 1) / Real.Gamma α) • g u‖) ≤
          ∫ u in Ioo a t, (Mg / Real.Gamma α) * (t - u) ^ (α - 1) := by
        refine setIntegral_mono_on hsub.norm
          ((integrableOn_sub_rpow_Ioo_act hα0 ht.1).const_mul (Mg / Real.Gamma α))
          measurableSet_Ioo fun u hu ↦ ?_
        have hnn : 0 ≤ (t - u) ^ (α - 1) / Real.Gamma α :=
          div_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _) hΓ_pos.le
        rw [norm_smul, Real.norm_of_nonneg hnn]
        calc ((t - u) ^ (α - 1) / Real.Gamma α) * ‖g u‖
            ≤ ((t - u) ^ (α - 1) / Real.Gamma α) * Mg := mul_le_mul_of_nonneg_left
                (hg_bdd u ⟨hu.1.le, hu.2.le.trans ht.2⟩) hnn
          _ = Mg / Real.Gamma α * (t - u) ^ (α - 1) := by ring
      refine hle.trans ?_
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (α - 1)) t, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα0.ne', sub_zero]
      have hpow : (t - a) ^ α ≤ (b - a) ^ α :=
        Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (by linarith [ht.2]) hα0.le
      calc (Mg / Real.Gamma α) * ((t - a) ^ α / α)
          ≤ (Mg / Real.Gamma α) * ((b - a) ^ α / α) := by gcongr
        _ = ((b - a) ^ α / (Real.Gamma α * α)) * Mg := by ring
  have hrl_g_icc : AEStronglyMeasurable (MeasureTheory.riemannLiouvilleIntegral α a g)
      (volume.restrict (Icc a b)) := by
    let S : Set (ℝ × ℝ) := {q | q.2 < q.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → H := fun q ↦ ((q.1 - q.2) ^ (α - 1) / Real.Gamma α) • g q.2
    have hK_meas : AEStronglyMeasurable (S.indicator K)
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
      have hr : Measurable fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ (α - 1) / Real.Gamma α :=
        ((measurable_fst.sub measurable_snd).pow_const (α - 1)).div_const _
      exact (hr.aestronglyMeasurable.smul hg_i.comp_snd).indicator hS
    have hint_oo : AEStronglyMeasurable (fun t ↦ ∫ u in Ioo a b, S.indicator K (t, u))
        (volume.restrict (Ioo a b)) := hK_meas.integral_prod_right'
    have hint_eq : ∀ t ∈ Ioo a b,
        MeasureTheory.riemannLiouvilleIntegral α a g t =
          ∫ u in Ioo a b, S.indicator K (t, u) := fun t ht ↦ by
      rw [MeasureTheory.riemannLiouvilleIntegral_def]
      exact (integral_Ioo_indicator_lt_right_act ht K).symm
    have h_oo : AEStronglyMeasurable (MeasureTheory.riemannLiouvilleIntegral α a g)
        (volume.restrict (Ioo a b)) := by
      refine hint_oo.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hint_eq t ht).symm
    rwa [← hIoo_Icc]
  have hint_lhs2 : IntervalIntegrable
      (fun t ↦ (α / B) * inner ℝ (p t) (MeasureTheory.riemannLiouvilleIntegral α a g t))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    let Mrl_g := ((b - a) ^ α / (Real.Gamma α * α)) * Mg
    have hMrl_g_nn : 0 ≤ Mrl_g := by positivity
    refine (integrableOn_const (C := |α / B| * (Mp * Mrl_g)) measure_Icc_lt_top.ne).mono'
      ((continuous_inner.comp_aestronglyMeasurable (hp_icc.prodMk hrl_g_icc)).const_mul (α / B))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hMp t ht) (hrl_g_norm_bd t ht) (norm_nonneg _) hMp_nn)) (abs_nonneg _)
  have hrl_swap : (∫ t in a..b, inner ℝ (p t) (MeasureTheory.riemannLiouvilleIntegral α a g t)) =
      ∫ t in a..b, inner ℝ (MeasureTheory.riemannLiouvilleIntegralRight α b p t) (g t) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      show (∫ t in Ioo a b, inner ℝ (p t) (MeasureTheory.riemannLiouvilleIntegral α a g t)) =
          ∫ t in Ioo a b, ∫ u in Ioo a t, (t - u) ^ (α - 1) • F (t, u) from
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [MeasureTheory.riemannLiouvilleIntegral_def, ← innerSL_apply_apply ℝ (p t),
            ← (innerSL ℝ (p t)).integral_comp_comm (hrl_g_int t ht)]
          exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
            dsimp only [F]; rw [innerSL_apply_apply, inner_smul_right, smul_eq_mul, div_eq_mul_inv]
            ring,
      integral_Ioo_swap_rpow_meas hα0 hF_meas hF_bd]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [MeasureTheory.riemannLiouvilleIntegralRight_def,
      real_inner_comm (g u) (∫ t in Ioo u b, _),
      ← innerSL_apply_apply ℝ (g u), ← (innerSL ℝ (g u)).integral_comp_comm (hrl_p_int u hu)]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      dsimp only [F]
      rw [innerSL_apply_apply, inner_smul_right, real_inner_comm (p t) (g u), smul_eq_mul,
        div_eq_mul_inv]
      ring
  rw [show (∫ t in a..b, inner ℝ (p t) (MeasureTheory.abIntegral α B a g t)) =
      ∫ t in a..b, (((1 - α) / B) * inner ℝ (p t) (g t) +
        (α / B) * inner ℝ (p t) (MeasureTheory.riemannLiouvilleIntegral α a g t)) from
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [MeasureTheory.abIntegral_def, inner_add_right, inner_smul_right, inner_smul_right],
    intervalIntegral.integral_add hint1 hint_lhs2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    show (∫ t in a..b, inner ℝ (MeasureTheory.abIntegralRight α B b p t) (g t)) =
      ∫ t in a..b, (((1 - α) / B) * inner ℝ (p t) (g t) +
        (α / B) * inner ℝ (MeasureTheory.riemannLiouvilleIntegralRight α b p t) (g t)) from
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [MeasureTheory.abIntegralRight_def, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real],
    intervalIntegral.integral_add hint1 hint_rhs2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hrl_swap]

/-- Concrete positive rational-square rate parameters admitting an exact interior positive-infection
equilibrium at $x_0 = (1, 1, 1, 1, 2, 1, 1, 1)$ under active maximal control
$u^* \equiv (9/10, 9/10, 9/10)$ and $\alpha = 1/2$. -/
noncomputable def activeWitnessRates : MonkeypoxRates :=
  { θh := 196, θr := 16, β1 := 9 / 25, β2 := 5184, β3 := 81,
    α1 := 25, α2 := 2601 / 100, α3 := 4, φ := 1, τ := 4, γ := 1 / 25,
    μh := 4, μr := 1, δh := 1, δr := 1 }

/-- Definitional unfolding of `activeWitnessRates`. -/
theorem activeWitnessRates_def :
    activeWitnessRates =
      { θh := 196, θr := 16, β1 := 9 / 25, β2 := 5184, β3 := 81,
        α1 := 25, α2 := 2601 / 100, α3 := 4, φ := 1, τ := 4, γ := 1 / 25,
        μh := 4, μr := 1, δh := 1, δr := 1 } := by rfl

private lemma rpow_half_of_sq_act {q : ℝ} (hq : 0 ≤ q) : (q ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num

/-- Strict positivity of all 15 rate constants in `activeWitnessRates`. -/
theorem activeWitnessRates_isPositive : activeWitnessRates.IsPositive := by
  rw [MonkeypoxRates.isPositive_iff, activeWitnessRates_def]; norm_num

/-- Exact half-power values $(r)^{1/2}$ for all 15 parameters in `activeWitnessRates`. -/
theorem activeWitnessRates_rpow_eq :
    let p := activeWitnessRates
    let α : ℝ := 1 / 2
    p.θh ^ α = 14 ∧ p.θr ^ α = 4 ∧ p.β1 ^ α = 3 / 5 ∧ p.β2 ^ α = 72 ∧ p.β3 ^ α = 9 ∧
    p.α1 ^ α = 5 ∧ p.α2 ^ α = 51 / 10 ∧ p.α3 ^ α = 2 ∧ p.φ ^ α = 1 ∧ p.τ ^ α = 2 ∧
    p.γ ^ α = 1 / 5 ∧ p.μh ^ α = 2 ∧ p.μr ^ α = 1 ∧ p.δh ^ α = 1 ∧ p.δr ^ α = 1 := by
  dsimp [activeWitnessRates]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (196 : ℝ) = (14 : ℝ) ^ (2 : ℕ) by norm_num]; exact rpow_half_of_sq_act (by norm_num)
  · rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num]; exact rpow_half_of_sq_act (by norm_num)
  · rw [show (9 / 25 : ℝ) = (3 / 5 : ℝ) ^ (2 : ℕ) by norm_num]
    exact rpow_half_of_sq_act (by norm_num)
  · rw [show (5184 : ℝ) = (72 : ℝ) ^ (2 : ℕ) by norm_num]; exact rpow_half_of_sq_act (by norm_num)
  · rw [show (81 : ℝ) = (9 : ℝ) ^ (2 : ℕ) by norm_num]; exact rpow_half_of_sq_act (by norm_num)
  · rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num]; exact rpow_half_of_sq_act (by norm_num)
  · rw [show (2601 / 100 : ℝ) = (51 / 10 : ℝ) ^ (2 : ℕ) by norm_num]
    exact rpow_half_of_sq_act (by norm_num)
  · rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]; exact rpow_half_of_sq_act (by norm_num)
  · exact Real.one_rpow _
  · rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]; exact rpow_half_of_sq_act (by norm_num)
  · rw [show (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ (2 : ℕ) by norm_num]
    exact rpow_half_of_sq_act (by norm_num)
  · rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]; exact rpow_half_of_sq_act (by norm_num)
  · exact Real.one_rpow _
  · exact Real.one_rpow _
  · exact Real.one_rpow _

private lemma norm_sq_le_sum_rows_act {v : EuclideanSpace ℝ (Fin 8)} {M : EuclideanSpace ℝ (Fin 8)}
    {r : Fin 8 → EuclideanSpace ℝ (Fin 8)} (hM : ∀ i : Fin 8, M.ofLp i = inner ℝ (r i) v)
    {C : ℝ} (hC : 0 ≤ C) (hsum : ∑ i : Fin 8, ‖r i‖ ^ 2 ≤ C ^ 2) :
    ‖M‖ ≤ C * ‖v‖ := by
  have hsq : ‖M‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 8, ‖M.ofLp i‖ ^ 2
        = ∑ i : Fin 8, (inner ℝ (r i) v) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, hM i]
      _ ≤ ∑ i : Fin 8, ‖r i‖ ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have h1 := abs_real_inner_le_norm (r i) v
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            simpa only [sq_abs, mul_pow] using h2
      _ = (∑ i : Fin 8, ‖r i‖ ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ C ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
  have h1 : ‖M‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by simpa only [mul_pow] using hsq
  exact le_of_sq_le_sq h1 (mul_nonneg hC (norm_nonneg _))

/-- Norm bound $\|x_0\| \le 4$ for the interior endemic equilibrium
$x_0 = (1, 1, 1, 1, 2, 1, 1, 1)$. -/
theorem activeWitness_norm_x0_le :
    ‖mkCompartments (1 : ℝ) 1 1 1 2 1 1 1‖ ≤ 4 := by
  have hsq : ‖mkCompartments (1 : ℝ) 1 1 1 2 1 1 1‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    simp only [Real.norm_eq_abs, sq_abs, ← sh_apply, ← eh_apply, ← ih_apply, ← qh_apply,
      ← rh_apply, ← sr_apply, ← er_apply, ← ir_apply, sh_mkCompartments, eh_mkCompartments,
      ih_mkCompartments, qh_mkCompartments, rh_mkCompartments, sr_mkCompartments,
      er_mkCompartments, ir_mkCompartments]
    norm_num
  exact le_of_sq_le_sq hsq (by norm_num)

/-- Operator norm bound $\|B(\mathrm{dv}, y)\| \le 2 \|y\| \sum_{k=0}^2 |\mathrm{dv}_k|$ for the
bilinear control-drift coupling `driftControlBilin`. -/
theorem norm_driftControlBilin_le_act (dv : Fin 3 → ℝ) (y : EuclideanSpace ℝ (Fin 8)) :
    ‖driftControlBilin dv y‖ ≤ 2 * ‖y‖ * ∑ k : Fin 3, |dv k| := by
  let S : ℝ := ∑ k : Fin 3, |dv k|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd0 : |dv 0| ≤ S := Finset.single_le_sum (fun k _ ↦ abs_nonneg (dv k)) (Finset.mem_univ 0)
  have hd2 : |dv 2| ≤ S := Finset.single_le_sum (fun k _ ↦ abs_nonneg (dv k)) (Finset.mem_univ 2)
  have hsh : |sh y| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs, sh_apply] using PiLp.norm_apply_le y (0 : Fin 8)
  have hih : |ih y| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs, ih_apply] using PiLp.norm_apply_le y (2 : Fin 8)
  have hb : driftControlBilin dv y = controlledDrift activeWitnessRates (1 / 2) dv y -
      controlledDrift activeWitnessRates (1 / 2) 0 y :=
    eq_sub_of_add_eq' (controlledDrift_eq_zero_add_bilin activeWitnessRates (1 / 2) dv y).symm
  have hsq : ‖driftControlBilin dv y‖ ^ 2 ≤ (2 * ‖y‖ * S) ^ 2 := by
    rw [hb, EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    simp only [Real.norm_eq_abs, sq_abs, ← sh_apply, ← eh_apply, ← ih_apply, ← qh_apply,
      ← rh_apply, ← sr_apply, ← er_apply, ← ir_apply, sh_sub, eh_sub, ih_sub, qh_sub, rh_sub,
      sr_sub, er_sub, ir_sub, sh_controlledDrift, eh_controlledDrift, ih_controlledDrift,
      qh_controlledDrift, rh_controlledDrift, sr_controlledDrift, er_controlledDrift,
      ir_controlledDrift, Pi.zero_apply]
    have h0 : (-dv 0 * sh y) ^ 2 ≤ (S * ‖y‖) ^ 2 := by
      have ha : |-dv 0 * sh y| ≤ S * ‖y‖ := by
        rw [abs_mul, abs_neg]; exact mul_le_mul hd0 hsh (abs_nonneg _) hS_nn
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h2 : ((-dv 1 - dv 2) * ih y) ^ 2 ≤ (S * ‖y‖) ^ 2 := by
      have ha : |(-dv 1 - dv 2) * ih y| ≤ S * ‖y‖ := by
        rw [abs_mul]
        refine mul_le_mul ((abs_sub _ _).trans (by
          rw [abs_neg]; dsimp [S]; rw [Fin.sum_univ_three]
          linarith [abs_nonneg (dv 0)])) hih (abs_nonneg _) hS_nn
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h3 : (dv 2 * ih y) ^ 2 ≤ (S * ‖y‖) ^ 2 := by
      have ha : |dv 2 * ih y| ≤ S * ‖y‖ := by
        rw [abs_mul]; exact mul_le_mul hd2 hih (abs_nonneg _) hS_nn
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h4 : (dv 0 * sh y + dv 1 * ih y) ^ 2 ≤ (S * ‖y‖) ^ 2 := by
      have ha : |dv 0 * sh y + dv 1 * ih y| ≤ S * ‖y‖ := by
        calc |dv 0 * sh y + dv 1 * ih y|
            ≤ |dv 0| * |sh y| + |dv 1| * |ih y| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ |dv 0| * ‖y‖ + |dv 1| * ‖y‖ := add_le_add
              (mul_le_mul_of_nonneg_left hsh (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hih (abs_nonneg _))
          _ = (|dv 0| + |dv 1|) * ‖y‖ := by ring
          _ ≤ S * ‖y‖ := mul_le_mul_of_nonneg_right
              (by dsimp [S]; rw [Fin.sum_univ_three]; linarith [abs_nonneg (dv 2)])
              (norm_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h0eq : (activeWitnessRates.θh ^ (1 / 2 : ℝ) -
        (activeWitnessRates.β1 ^ (1 / 2 : ℝ) * ir y +
          activeWitnessRates.β2 ^ (1 / 2 : ℝ) * ih y) * sh y / totalHuman y -
        activeWitnessRates.μh ^ (1 / 2 : ℝ) * sh y + activeWitnessRates.φ ^ (1 / 2 : ℝ) * qh y -
        dv 0 * sh y -
        (activeWitnessRates.θh ^ (1 / 2 : ℝ) -
          (activeWitnessRates.β1 ^ (1 / 2 : ℝ) * ir y +
            activeWitnessRates.β2 ^ (1 / 2 : ℝ) * ih y) * sh y / totalHuman y -
          activeWitnessRates.μh ^ (1 / 2 : ℝ) * sh y + activeWitnessRates.φ ^ (1 / 2 : ℝ) * qh y -
          0 * sh y)) ^ 2 = (-dv 0 * sh y) ^ 2 := by ring_nf
    have h2eq : (activeWitnessRates.α1 ^ (1 / 2 : ℝ) * eh y -
        (activeWitnessRates.μh ^ (1 / 2 : ℝ) + activeWitnessRates.δh ^ (1 / 2 : ℝ) +
          activeWitnessRates.γ ^ (1 / 2 : ℝ)) * ih y - dv 1 * ih y - dv 2 * ih y -
        (activeWitnessRates.α1 ^ (1 / 2 : ℝ) * eh y -
          (activeWitnessRates.μh ^ (1 / 2 : ℝ) + activeWitnessRates.δh ^ (1 / 2 : ℝ) +
            activeWitnessRates.γ ^ (1 / 2 : ℝ)) * ih y - 0 * ih y - 0 * ih y)) ^ 2 =
        ((-dv 1 - dv 2) * ih y) ^ 2 := by ring_nf
    have h3eq : (activeWitnessRates.α2 ^ (1 / 2 : ℝ) * eh y -
        (activeWitnessRates.φ ^ (1 / 2 : ℝ) + activeWitnessRates.τ ^ (1 / 2 : ℝ) +
          activeWitnessRates.μh ^ (1 / 2 : ℝ) + activeWitnessRates.δh ^ (1 / 2 : ℝ)) * qh y +
        dv 2 * ih y -
        (activeWitnessRates.α2 ^ (1 / 2 : ℝ) * eh y -
          (activeWitnessRates.φ ^ (1 / 2 : ℝ) + activeWitnessRates.τ ^ (1 / 2 : ℝ) +
            activeWitnessRates.μh ^ (1 / 2 : ℝ) + activeWitnessRates.δh ^ (1 / 2 : ℝ)) * qh y +
          0 * ih y)) ^ 2 = (dv 2 * ih y) ^ 2 := by ring_nf
    have h4eq : (activeWitnessRates.γ ^ (1 / 2 : ℝ) * ih y +
        activeWitnessRates.τ ^ (1 / 2 : ℝ) * qh y -
        activeWitnessRates.μh ^ (1 / 2 : ℝ) * rh y + dv 0 * sh y + dv 1 * ih y -
        (activeWitnessRates.γ ^ (1 / 2 : ℝ) * ih y +
          activeWitnessRates.τ ^ (1 / 2 : ℝ) * qh y -
          activeWitnessRates.μh ^ (1 / 2 : ℝ) * rh y + 0 * sh y + 0 * ih y)) ^ 2 =
        (dv 0 * sh y + dv 1 * ih y) ^ 2 := by ring_nf
    simp only [zero_mul, sub_zero, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    linarith [h0, h2, h3, h4, h0eq, h2eq, h3eq, h4eq]
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) hS_nn)

/-- Pointwise norm comparison $\|{}^\mathrm{AB}I^\alpha_a g(t)\| \le {}^\mathrm{AB}I^\alpha_a
(\|g\|)(t)$ for $0 < \alpha \le 1$ and $B > 0$. -/
theorem abIntegral_norm_le_abIntegral_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α B a t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) {g : ℝ → E} :
    ‖MeasureTheory.abIntegral α B a g t‖ ≤
      MeasureTheory.abIntegral α B a (fun s ↦ ‖g s‖) t := by
  have h1α : 0 ≤ (1 - α) / B := div_nonneg (sub_nonneg.mpr hα1) hB.le
  have hαB : 0 ≤ α / B := div_nonneg hα0.le hB.le
  rw [MeasureTheory.abIntegral_def, MeasureTheory.abIntegral_def]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg h1α, smul_eq_mul]
  · rw [norm_smul, Real.norm_of_nonneg hαB, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hαB
    rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hker : 0 ≤ (t - u) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _) (Real.Gamma_pos_of_pos hα0).le
    rw [norm_smul, Real.norm_of_nonneg hker, smul_eq_mul]

/-- Lower bound $((1 - \alpha)/B) c \le {}^\mathrm{AB}I^\alpha_{b^-} \varphi(t)$ for nonnegative
scalar functions $\varphi \ge c \ge 0$ on $[t, b]$. -/
theorem abIntegralRight_scalar_ge_sq {α B b t c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hB : 0 < B) (htb : t ≤ b) (hc : 0 ≤ c) {φ : ℝ → ℝ}
    (hφ : ∀ s ∈ Set.Icc t b, c ≤ φ s) :
    ((1 - α) / B) * c ≤ MeasureTheory.abIntegralRight α B b φ t := by
  rw [MeasureTheory.abIntegralRight_def, smul_eq_mul, smul_eq_mul]
  have h1 : ((1 - α) / B) * c ≤ ((1 - α) / B) * φ t :=
    mul_le_mul_of_nonneg_left (hφ t ⟨le_rfl, htb⟩) (div_nonneg (sub_nonneg.mpr hα1) hB.le)
  have h2 : 0 ≤ (α / B) * MeasureTheory.riemannLiouvilleIntegralRight α b φ t := by
    refine mul_nonneg (div_nonneg hα0.le hB.le) ?_
    rw [MeasureTheory.riemannLiouvilleIntegralRight_def]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hker : 0 ≤ (s - t) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.1).le _) (Real.Gamma_pos_of_pos hα0).le
    exact mul_nonneg hker (hc.trans (hφ s ⟨hs.1.le, hs.2.le⟩))
  linarith

/-- Explicit $i$-th row vector of the Jacobian $D_x f(u_0, x_0)$ of `controlledDrift` at
`activeWitnessRates`, $\alpha = 1/2$, $u_0 \equiv (9/10, 9/10, 9/10)$, and
$x_0 = (1, 1, 1, 1, 2, 1, 1, 1)$. -/
noncomputable def activeJacRow (i : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  match i with
  | 0 => mkCompartments (-779 / 60) (121 / 60) (-599 / 60) (181 / 60) (121 / 60) 0 0 (-1 / 10)
  | 1 => mkCompartments (121 / 12) (-847 / 60) (599 / 60) (-121 / 60) (-121 / 60) 0 0 (1 / 10)
  | 2 => mkCompartments 0 5 (-5) 0 0 0 0 0
  | 3 => mkCompartments 0 (51 / 10) (9 / 10) (-6) 0 0 0 0
  | 4 => mkCompartments (9 / 10) 0 (11 / 10) 2 (-2) 0 0 0
  | 5 => mkCompartments 0 0 0 0 0 (-3) 1 (-2)
  | 6 => mkCompartments 0 0 0 0 0 2 (-4) 2
  | 7 => mkCompartments 0 0 0 0 0 0 2 (-2)

/-- Unapplied definitional equality for `activeJacRow`. -/
theorem activeJacRow_def :
    activeJacRow = fun i : Fin 8 ↦
      match i with
      | 0 => mkCompartments (-779 / 60) (121 / 60) (-599 / 60) (181 / 60) (121 / 60) 0 0 (-1 / 10)
      | 1 => mkCompartments (121 / 12) (-847 / 60) (599 / 60) (-121 / 60) (-121 / 60) 0 0 (1 / 10)
      | 2 => mkCompartments 0 5 (-5) 0 0 0 0 0
      | 3 => mkCompartments 0 (51 / 10) (9 / 10) (-6) 0 0 0 0
      | 4 => mkCompartments (9 / 10) 0 (11 / 10) 2 (-2) 0 0 0
      | 5 => mkCompartments 0 0 0 0 0 (-3) 1 (-2)
      | 6 => mkCompartments 0 0 0 0 0 2 (-4) 2
      | 7 => mkCompartments 0 0 0 0 0 0 2 (-2) := by rfl

/-- Row `0` of `activeJacRow`. -/
@[simp] theorem activeJacRow_zero :
    activeJacRow 0 =
      mkCompartments (-779 / 60) (121 / 60) (-599 / 60) (181 / 60)
        (121 / 60) 0 0 (-1 / 10) := by rfl

/-- Row `1` of `activeJacRow`. -/
@[simp] theorem activeJacRow_one :
    activeJacRow 1 =
      mkCompartments (121 / 12) (-847 / 60) (599 / 60) (-121 / 60)
        (-121 / 60) 0 0 (1 / 10) := by rfl

/-- Row `2` of `activeJacRow`. -/
@[simp] theorem activeJacRow_two :
    activeJacRow 2 = mkCompartments 0 5 (-5) 0 0 0 0 0 := by rfl

/-- Row `3` of `activeJacRow`. -/
@[simp] theorem activeJacRow_three :
    activeJacRow 3 = mkCompartments 0 (51 / 10) (9 / 10) (-6) 0 0 0 0 := by rfl

/-- Row `4` of `activeJacRow`. -/
@[simp] theorem activeJacRow_four :
    activeJacRow 4 = mkCompartments (9 / 10) 0 (11 / 10) 2 (-2) 0 0 0 := by rfl

/-- Row `5` of `activeJacRow`. -/
@[simp] theorem activeJacRow_five :
    activeJacRow 5 = mkCompartments 0 0 0 0 0 (-3) 1 (-2) := by rfl

/-- Row `6` of `activeJacRow`. -/
@[simp] theorem activeJacRow_six :
    activeJacRow 6 = mkCompartments 0 0 0 0 0 2 (-4) 2 := by rfl

/-- Row `7` of `activeJacRow`. -/
@[simp] theorem activeJacRow_seven :
    activeJacRow 7 = mkCompartments 0 0 0 0 0 0 2 (-2) := by rfl

/-- Coordinate representation of the Jacobian $M = D_x f(u_0, x_0)$ at `activeWitnessRates` via
`activeJacRow`. -/
theorem activeWitness_M_coords (dx : EuclideanSpace ℝ (Fin 8)) :
    let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
    let u₀ : Fin 3 → ℝ := fun _ ↦ 9 / 10
    let M := fderiv ℝ (controlledDrift activeWitnessRates (1 / 2) u₀) x₀
    ∀ i : Fin 8, (M dx).ofLp i = inner ℝ (activeJacRow i) dx := by
  intro x₀ u₀ M i
  have hNh : totalHuman x₀ = 6 := by simp only [x₀, totalHuman_mkCompartments]; ring
  have hNr : totalRodent x₀ = 3 := by simp only [x₀, totalRodent_mkCompartments]; ring
  rcases activeWitnessRates_rpow_eq with
    ⟨_, _, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have hcost : ∀ e : EuclideanSpace ℝ (Fin 8),
      inner ℝ (M dx) e = inner ℝ (costateRHS activeWitnessRates (1 / 2) x₀ u₀ e) dx -
        (ih dx + eh dx) := fun e ↦ by
    have hic := inner_costateRHS_eq activeWitnessRates (1 / 2) u₀ e dx (by rw [hNh]; norm_num)
      (by rw [hNr]; norm_num)
    have hcomm : inner ℝ e (M dx) = inner ℝ (M dx) e := real_inner_comm _ _
    change inner ℝ (costateRHS activeWitnessRates (1 / 2) x₀ u₀ e) dx =
      ih dx + eh dx + inner ℝ e (M dx) at hic
    linarith
  have h0 : (M dx).ofLp 0 = inner ℝ (M dx) (mkCompartments 1 0 0 0 0 0 0 0) := by
    rw [inner_euclidean8_eq, ← sh_apply, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
      qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
      ir_mkCompartments]; ring
  have h1 : (M dx).ofLp 1 = inner ℝ (M dx) (mkCompartments 0 1 0 0 0 0 0 0) := by
    rw [inner_euclidean8_eq, ← eh_apply, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
      qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
      ir_mkCompartments]; ring
  have h2 : (M dx).ofLp 2 = inner ℝ (M dx) (mkCompartments 0 0 1 0 0 0 0 0) := by
    rw [inner_euclidean8_eq, ← ih_apply, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
      qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
      ir_mkCompartments]; ring
  have h3 : (M dx).ofLp 3 = inner ℝ (M dx) (mkCompartments 0 0 0 1 0 0 0 0) := by
    rw [inner_euclidean8_eq, ← qh_apply, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
      qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
      ir_mkCompartments]; ring
  have h4 : (M dx).ofLp 4 = inner ℝ (M dx) (mkCompartments 0 0 0 0 1 0 0 0) := by
    rw [inner_euclidean8_eq, ← rh_apply, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
      qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
      ir_mkCompartments]; ring
  have h5 : (M dx).ofLp 5 = inner ℝ (M dx) (mkCompartments 0 0 0 0 0 1 0 0) := by
    rw [inner_euclidean8_eq, ← sr_apply, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
      qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
      ir_mkCompartments]; ring
  have h6 : (M dx).ofLp 6 = inner ℝ (M dx) (mkCompartments 0 0 0 0 0 0 1 0) := by
    rw [inner_euclidean8_eq, ← er_apply, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
      qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
      ir_mkCompartments]; ring
  have h7 : (M dx).ofLp 7 = inner ℝ (M dx) (mkCompartments 0 0 0 0 0 0 0 1) := by
    rw [inner_euclidean8_eq, ← ir_apply, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
      qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
      ir_mkCompartments]; ring
  fin_cases i
  · change (M dx).ofLp 0 = inner ℝ (activeJacRow 0) dx
    rw [h0, hcost, inner_euclidean8_eq, inner_euclidean8_eq, costateRHS_def]
    simp only [x₀, u₀, activeJacRow_zero, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh,
      hδr, totalHuman_mkCompartments, totalRodent_mkCompartments, sh_mkCompartments,
      eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments,
      sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    ring
  · change (M dx).ofLp 1 = inner ℝ (activeJacRow 1) dx
    rw [h1, hcost, inner_euclidean8_eq, inner_euclidean8_eq, costateRHS_def]
    simp only [x₀, u₀, activeJacRow_one, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh,
      hδr, totalHuman_mkCompartments, totalRodent_mkCompartments, sh_mkCompartments,
      eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments,
      sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    ring
  · change (M dx).ofLp 2 = inner ℝ (activeJacRow 2) dx
    rw [h2, hcost, inner_euclidean8_eq, inner_euclidean8_eq, costateRHS_def]
    simp only [x₀, u₀, activeJacRow_two, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh,
      hδr, totalHuman_mkCompartments, totalRodent_mkCompartments, sh_mkCompartments,
      eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments,
      sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    ring
  · change (M dx).ofLp 3 = inner ℝ (activeJacRow 3) dx
    rw [h3, hcost, inner_euclidean8_eq, inner_euclidean8_eq, costateRHS_def]
    simp only [x₀, u₀, activeJacRow_three, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh,
      hδr, totalHuman_mkCompartments, totalRodent_mkCompartments, sh_mkCompartments,
      eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments,
      sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    ring
  · change (M dx).ofLp 4 = inner ℝ (activeJacRow 4) dx
    rw [h4, hcost, inner_euclidean8_eq, inner_euclidean8_eq, costateRHS_def]
    simp only [x₀, u₀, activeJacRow_four, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh,
      hδr, totalHuman_mkCompartments, totalRodent_mkCompartments, sh_mkCompartments,
      eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments,
      sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    ring
  · change (M dx).ofLp 5 = inner ℝ (activeJacRow 5) dx
    rw [h5, hcost, inner_euclidean8_eq, inner_euclidean8_eq, costateRHS_def]
    simp only [x₀, u₀, activeJacRow_five, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh,
      hδr, totalHuman_mkCompartments, totalRodent_mkCompartments, sh_mkCompartments,
      eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments,
      sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    ring
  · change (M dx).ofLp 6 = inner ℝ (activeJacRow 6) dx
    rw [h6, hcost, inner_euclidean8_eq, inner_euclidean8_eq, costateRHS_def]
    simp only [x₀, u₀, activeJacRow_six, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh,
      hδr, totalHuman_mkCompartments, totalRodent_mkCompartments, sh_mkCompartments,
      eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments,
      sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    ring
  · change (M dx).ofLp 7 = inner ℝ (activeJacRow 7) dx
    rw [h7, hcost, inner_euclidean8_eq, inner_euclidean8_eq, costateRHS_def]
    simp only [x₀, u₀, activeJacRow_seven, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh,
      hδr, totalHuman_mkCompartments, totalRodent_mkCompartments, sh_mkCompartments,
      eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments,
      sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    ring

/-- Operator norm bound $\|D_x f(u_0, x_0)\| \le 30$ at `activeWitnessRates`, $\alpha = 1/2$,
$u_0 \equiv (9/10, 9/10, 9/10)$, and $x_0 = (1, 1, 1, 1, 2, 1, 1, 1)$. -/
theorem activeWitness_M_norm_le :
    let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
    let u₀ : Fin 3 → ℝ := fun _ ↦ 9 / 10
    ‖fderiv ℝ (controlledDrift activeWitnessRates (1 / 2) u₀) x₀‖ ≤ 30 := by
  intro x₀ u₀
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun dx ↦ ?_
  refine norm_sq_le_sum_rows_act (activeWitness_M_coords dx) (by norm_num) ?_
  rw [Fin.sum_univ_eight]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight, Real.norm_eq_abs, sq_abs,
    ← sh_apply, ← eh_apply, ← ih_apply, ← qh_apply, ← rh_apply, ← sr_apply, ← er_apply,
    ← ir_apply, activeJacRow_zero, activeJacRow_one, activeJacRow_two, activeJacRow_three,
    activeJacRow_four, activeJacRow_five, activeJacRow_six, activeJacRow_seven,
    sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
    rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
  norm_num

/-- Exact interior positive-infection equilibrium identity $f(u_0, x_0) = 0$ at
`activeWitnessRates`, $\alpha = 1/2$, $u_0 \equiv (9/10, 9/10, 9/10)$, and
$x_0 = (1, 1, 1, 1, 2, 1, 1, 1)$. -/
theorem activeWitness_drift_at_x0 :
    let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
    let u₀ : Fin 3 → ℝ := fun _ ↦ 9 / 10
    controlledDrift activeWitnessRates (1 / 2) u₀ x₀ = 0 := by
  intro x₀ u₀
  rcases activeWitnessRates_rpow_eq with
    ⟨hθh, hθr, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  apply compartments_ext <;>
    simp only [x₀, u₀, sh_controlledDrift, eh_controlledDrift, ih_controlledDrift,
      qh_controlledDrift, rh_controlledDrift, sr_controlledDrift, er_controlledDrift,
      ir_controlledDrift, sh_zero, eh_zero, ih_zero, qh_zero, rh_zero, sr_zero, er_zero,
      ir_zero, totalHuman_mkCompartments, totalRodent_mkCompartments, sh_mkCompartments,
      eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments,
      sr_mkCompartments, er_mkCompartments, ir_mkCompartments, hθh, hθr, hβ1, hβ2, hβ3,
      hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr]
  all_goals norm_num

private lemma activeWitness_M_coords_eval (dx : EuclideanSpace ℝ (Fin 8)) :
    let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
    let u₀ : Fin 3 → ℝ := fun _ ↦ 9 / 10
    let M := fderiv ℝ (controlledDrift activeWitnessRates (1 / 2) u₀) x₀
    sh (M dx) = (-779 / 60) * dx 0 + (121 / 60) * dx 1 + (-599 / 60) * dx 2 +
        (181 / 60) * dx 3 + (121 / 60) * dx 4 + (-1 / 10) * dx 7 ∧
      eh (M dx) = (121 / 12) * dx 0 + (-847 / 60) * dx 1 + (599 / 60) * dx 2 +
        (-121 / 60) * dx 3 + (-121 / 60) * dx 4 + (1 / 10) * dx 7 ∧
      ih (M dx) = 5 * dx 1 - 5 * dx 2 ∧
      qh (M dx) = (51 / 10) * dx 1 + (9 / 10) * dx 2 - 6 * dx 3 ∧
      rh (M dx) = (9 / 10) * dx 0 + (11 / 10) * dx 2 + 2 * dx 3 - 2 * dx 4 ∧
      sr (M dx) = -3 * dx 5 + dx 6 - 2 * dx 7 ∧
      er (M dx) = 2 * dx 5 - 4 * dx 6 + 2 * dx 7 ∧
      ir (M dx) = 2 * dx 6 - 2 * dx 7 := by
  intro x₀ u₀ M
  have hcoords := activeWitness_M_coords dx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sh_apply, hcoords 0, inner_euclidean8_eq, activeJacRow_zero]
    simp only [sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    simp only [sh_apply, eh_apply, ih_apply, qh_apply, rh_apply, ir_apply, zero_mul, add_zero]
  · rw [eh_apply, hcoords 1, inner_euclidean8_eq, activeJacRow_one]
    simp only [sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    simp only [sh_apply, eh_apply, ih_apply, qh_apply, rh_apply, ir_apply, zero_mul, add_zero]
  · rw [ih_apply, hcoords 2, inner_euclidean8_eq, activeJacRow_two]
    simp only [sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    simp only [eh_apply, ih_apply, zero_mul, zero_add, add_zero]; ring
  · rw [qh_apply, hcoords 3, inner_euclidean8_eq, activeJacRow_three]
    simp only [sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    simp only [eh_apply, ih_apply, qh_apply, zero_mul, zero_add, add_zero]; ring
  · rw [rh_apply, hcoords 4, inner_euclidean8_eq, activeJacRow_four]
    simp only [sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    simp only [sh_apply, ih_apply, qh_apply, rh_apply, zero_mul, add_zero]; ring
  · rw [sr_apply, hcoords 5, inner_euclidean8_eq, activeJacRow_five]
    simp only [sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    simp only [sr_apply, er_apply, ir_apply, zero_mul, zero_add]; ring
  · rw [er_apply, hcoords 6, inner_euclidean8_eq, activeJacRow_six]
    simp only [sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    simp only [sr_apply, er_apply, ir_apply, zero_mul, zero_add]; ring
  · rw [ir_apply, hcoords 7, inner_euclidean8_eq, activeJacRow_seven]
    simp only [sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
    simp only [er_apply, ir_apply, zero_mul, zero_add]; ring

private lemma activeWitness_rem_eh_le {x : EuclideanSpace ℝ (Fin 8)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hNh_ge : (11 / 2 : ℝ) ≤ totalHuman x)
    (hx : ‖x - mkCompartments 1 1 1 1 2 1 1 1‖ ≤ ρ) :
    let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
    let u₀ : Fin 3 → ℝ := fun _ ↦ 9 / 10
    let M := fderiv ℝ (controlledDrift activeWitnessRates (1 / 2) u₀) x₀
    let rem := controlledDrift activeWitnessRates (1 / 2) u₀ x - M (x - x₀)
    sh rem = -(eh rem) ∧ |eh rem| ≤ 50 * ρ * ‖x - x₀‖ := by
  intro x₀ u₀ M rem
  let dx := x - x₀
  have hdx : x = x₀ + dx := (add_sub_cancel x₀ x).symm
  have hcomp : ∀ i : Fin 8, |dx i| ≤ ‖dx‖ := fun i ↦ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le dx i
  rcases activeWitness_M_coords_eval dx with ⟨hMx0, hMx1, _, _, _, _, _, _⟩
  rcases activeWitnessRates_rpow_eq with
    ⟨hθh, _, hβ1, hβ2, _, hα1, hα2, _, hφ, _, _, hμh, _, _, _⟩
  have hx0c : sh x = 1 + dx 0 := by
    rw [hdx, sh_add]; dsimp only [x₀]; rw [sh_mkCompartments, sh_apply]
  have hx1c : eh x = 1 + dx 1 := by
    rw [hdx, eh_add]; dsimp only [x₀]; rw [eh_mkCompartments, eh_apply]
  have hx2c : ih x = 1 + dx 2 := by
    rw [hdx, ih_add]; dsimp only [x₀]; rw [ih_mkCompartments, ih_apply]
  have hx3c : qh x = 1 + dx 3 := by
    rw [hdx, qh_add]; dsimp only [x₀]; rw [qh_mkCompartments, qh_apply]
  have hx7c : ir x = 1 + dx 7 := by
    rw [hdx, ir_add]; dsimp only [x₀]; rw [ir_mkCompartments, ir_apply]
  have hx4c : rh x = 2 + dx 4 := by
    rw [hdx, rh_add]; dsimp only [x₀]; rw [rh_mkCompartments, rh_apply]
  have hxNh : totalHuman x = 6 + (dx 0 + dx 1 + dx 2 + dx 3 + dx 4) := by
    rw [totalHuman_apply, hx0c, hx1c, hx2c, hx3c, hx4c]; ring
  let dL : ℝ := (3 / 5) * dx 7 + 72 * dx 2
  let dN : ℝ := dx 0 + dx 1 + dx 2 + dx 3 + dx 4
  let dS : ℝ := dx 0
  let numH : ℝ := 36 * dL * dS - 6 * dN * (dL + (363 / 5) * dS) + (363 / 5) * dN ^ 2
  have hrem_def : rem = controlledDrift activeWitnessRates (1 / 2) u₀ x - M dx := rfl
  have hrem1_eq : eh rem = numH / (36 * totalHuman x) := by
    simp only [hrem_def, M, x₀, u₀, eh_sub, eh_controlledDrift, hβ1, hβ2, hα1, hα2, hμh, hx0c,
      hx1c, hx2c, hx7c, hMx1, hxNh, numH, dL, dN, dS]
    have hden : 6 + (dx 0 + dx 1 + dx 2 + dx 3 + dx 4) ≠ 0 := by linarith [hxNh, hNh_ge]
    field_simp [hden]; ring
  have hrem0_eq : sh rem = -(eh rem) := by
    apply eq_neg_of_add_eq_zero_left
    simp only [hrem_def, M, x₀, u₀, sh_sub, eh_sub, sh_controlledDrift, eh_controlledDrift, hθh,
      hβ1, hβ2, hα1, hα2, hμh, hφ, hx0c, hx1c, hx2c, hx3c, hx7c, hMx0, hMx1, hxNh]
    have hden : 6 + (dx 0 + dx 1 + dx 2 + dx 3 + dx 4) ≠ 0 := by linarith [hxNh, hNh_ge]
    field_simp [hden]; ring
  have hdL_n : |dL| ≤ (363 / 5) * ‖dx‖ := by
    calc |dL| ≤ (3 / 5) * |dx 7| + 72 * |dx 2| := by
          dsimp [dL]; refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 72)]
      _ ≤ (3 / 5) * ‖dx‖ + 72 * ‖dx‖ := add_le_add
          (mul_le_mul_of_nonneg_left (hcomp 7) (by norm_num))
          (mul_le_mul_of_nonneg_left (hcomp 2) (by norm_num))
      _ = (363 / 5) * ‖dx‖ := by ring
  have hdL_ρ : |dL| ≤ (363 / 5) * ρ :=
    hdL_n.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hdN_n : |dN| ≤ 5 * ‖dx‖ := by
    dsimp [dN]
    have := abs_add_le (dx 0 + dx 1 + dx 2 + dx 3) (dx 4)
    have := abs_add_le (dx 0 + dx 1 + dx 2) (dx 3)
    have := abs_add_le (dx 0 + dx 1) (dx 2)
    have := abs_add_le (dx 0) (dx 1)
    linarith [hcomp 0, hcomp 1, hcomp 2, hcomp 3, hcomp 4]
  have hdN_ρ : |dN| ≤ 5 * ρ := hdN_n.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hdS_n : |dS| ≤ ‖dx‖ := hcomp 0
  have hnumH_bd : |numH| ≤ 9900 * ρ * ‖dx‖ := by
    dsimp [numH]
    have t1 : |36 * dL * dS| ≤ 2614 * ρ * ‖dx‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 36)]
      have hm := mul_le_mul hdL_ρ hdS_n (abs_nonneg _) (by positivity)
      linarith [mul_nonneg hρ (norm_nonneg dx)]
    have t2 : |6 * dN * (dL + (363 / 5) * dS)| ≤ 4356 * ρ * ‖dx‖ := by
      have hsum : |dL + (363 / 5) * dS| ≤ (726 / 5) * ‖dx‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 363 / 5)]
        linarith
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      have hm := mul_le_mul hdN_ρ hsum (abs_nonneg _) (by positivity)
      linarith [mul_nonneg hρ (norm_nonneg dx)]
    have t3 : |(363 / 5) * dN ^ 2| ≤ 1815 * ρ * ‖dx‖ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 363 / 5), sq, abs_mul]
      have hm := mul_le_mul hdN_ρ hdN_n (abs_nonneg _) (by positivity)
      linarith [mul_nonneg hρ (norm_nonneg dx)]
    have htri : |36 * dL * dS - 6 * dN * (dL + (363 / 5) * dS) + (363 / 5) * dN ^ 2| ≤
        |36 * dL * dS| + |6 * dN * (dL + (363 / 5) * dS)| + |(363 / 5) * dN ^ 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith [mul_nonneg hρ (norm_nonneg dx)]
  refine ⟨hrem0_eq, ?_⟩
  rw [hrem1_eq, abs_div, abs_of_pos (by linarith : 0 < 36 * totalHuman x)]
  have hden : (198 : ℝ) ≤ 36 * totalHuman x := by linarith
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden).trans ?_
  exact (div_le_div_of_nonneg_right hnumH_bd (by norm_num)).trans_eq (by ring)

private lemma activeWitness_rem_er_le {x : EuclideanSpace ℝ (Fin 8)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hNr_ge : (5 / 2 : ℝ) ≤ totalRodent x)
    (hx : ‖x - mkCompartments 1 1 1 1 2 1 1 1‖ ≤ ρ) :
    let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
    let u₀ : Fin 3 → ℝ := fun _ ↦ 9 / 10
    let M := fderiv ℝ (controlledDrift activeWitnessRates (1 / 2) u₀) x₀
    let rem := controlledDrift activeWitnessRates (1 / 2) u₀ x - M (x - x₀)
    sr rem = -(er rem) ∧ |er rem| ≤ 18 * ρ * ‖x - x₀‖ := by
  intro x₀ u₀ M rem
  let dx := x - x₀
  have hdx : x = x₀ + dx := (add_sub_cancel x₀ x).symm
  have hcomp : ∀ i : Fin 8, |dx i| ≤ ‖dx‖ := fun i ↦ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le dx i
  rcases activeWitness_M_coords_eval dx with ⟨_, _, _, _, _, hMx5, hMx6, _⟩
  rcases activeWitnessRates_rpow_eq with
    ⟨_, hθr, _, _, hβ3, _, _, hα3, _, _, _, _, hμr, _, _⟩
  have hx5c : sr x = 1 + dx 5 := by
    rw [hdx, sr_add]; dsimp only [x₀]; rw [sr_mkCompartments, sr_apply]
  have hx6c : er x = 1 + dx 6 := by
    rw [hdx, er_add]; dsimp only [x₀]; rw [er_mkCompartments, er_apply]
  have hx7c : ir x = 1 + dx 7 := by
    rw [hdx, ir_add]; dsimp only [x₀]; rw [ir_mkCompartments, ir_apply]
  have hxNr : totalRodent x = 3 + (dx 5 + dx 6 + dx 7) := by
    rw [totalRodent_apply, hx5c, hx6c, hx7c]; ring
  let dLr : ℝ := 9 * dx 7
  let dNr : ℝ := dx 5 + dx 6 + dx 7
  let dSr : ℝ := dx 5
  let numR : ℝ := 9 * dLr * dSr - 3 * dNr * (dLr + 9 * dSr) + 9 * dNr ^ 2
  have hrem_def : rem = controlledDrift activeWitnessRates (1 / 2) u₀ x - M dx := rfl
  have hrem6_eq : er rem = numR / (9 * totalRodent x) := by
    simp only [hrem_def, M, x₀, u₀, er_sub, er_controlledDrift, hβ3, hμr, hα3, hx5c, hx6c, hx7c,
      hMx6, hxNr, numR, dLr, dNr, dSr]
    have hden : 3 + (dx 5 + dx 6 + dx 7) ≠ 0 := by linarith [hxNr, hNr_ge]
    field_simp [hden]; ring
  have hrem5_eq : sr rem = -(er rem) := by
    apply eq_neg_of_add_eq_zero_left
    simp only [hrem_def, M, x₀, u₀, sr_sub, er_sub, sr_controlledDrift, er_controlledDrift, hθr,
      hβ3, hμr, hα3, hx5c, hx6c, hx7c, hMx5, hMx6, hxNr]
    have hden : 3 + (dx 5 + dx 6 + dx 7) ≠ 0 := by linarith [hxNr, hNr_ge]
    field_simp [hden]; ring
  have hdLr_n : |dLr| ≤ 9 * ‖dx‖ := by
    dsimp [dLr]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
    exact mul_le_mul_of_nonneg_left (hcomp 7) (by norm_num)
  have hdLr_ρ : |dLr| ≤ 9 * ρ := hdLr_n.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hdNr_n : |dNr| ≤ 3 * ‖dx‖ := by
    dsimp [dNr]
    have := abs_add_le (dx 5 + dx 6) (dx 7); have := abs_add_le (dx 5) (dx 6)
    linarith [hcomp 5, hcomp 6, hcomp 7]
  have hdNr_ρ : |dNr| ≤ 3 * ρ := hdNr_n.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hdSr_n : |dSr| ≤ ‖dx‖ := hcomp 5
  have hnumR_bd : |numR| ≤ 405 * ρ * ‖dx‖ := by
    dsimp [numR]
    have t1 : |9 * dLr * dSr| ≤ 81 * ρ * ‖dx‖ := by
      calc |9 * dLr * dSr| = 9 * (|dLr| * |dSr|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9), mul_assoc]
        _ ≤ 9 * ((9 * ρ) * ‖dx‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hdLr_ρ hdSr_n (abs_nonneg _) (by positivity))
              (by norm_num)
        _ = 81 * ρ * ‖dx‖ := by ring
    have t2 : |3 * dNr * (dLr + 9 * dSr)| ≤ 162 * ρ * ‖dx‖ := by
      have h9 : |9 * dSr| = 9 * |dSr| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
      have hsum : |dLr + 9 * dSr| ≤ 18 * ‖dx‖ := by
        calc |dLr + 9 * dSr| ≤ |dLr| + |9 * dSr| := abs_add_le _ _
          _ = |dLr| + 9 * |dSr| := by rw [h9]
          _ ≤ 9 * ‖dx‖ + 9 * ‖dx‖ := by linarith [hdLr_n, hdSr_n]
          _ = 18 * ‖dx‖ := by ring
      calc |3 * dNr * (dLr + 9 * dSr)| = 3 * (|dNr| * |dLr + 9 * dSr|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
        _ ≤ 3 * ((3 * ρ) * (18 * ‖dx‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hdNr_ρ hsum (abs_nonneg _) (by positivity))
              (by norm_num)
        _ = 162 * ρ * ‖dx‖ := by ring
    have t3 : |9 * dNr ^ 2| ≤ 81 * ρ * ‖dx‖ := by
      calc |9 * dNr ^ 2| = 9 * (|dNr| * |dNr|) := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9), sq, abs_mul]
        _ ≤ 9 * ((3 * ρ) * (3 * ‖dx‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hdNr_ρ hdNr_n (abs_nonneg _) (by positivity))
              (by norm_num)
        _ = 81 * ρ * ‖dx‖ := by ring
    have htri : |9 * dLr * dSr - 3 * dNr * (dLr + 9 * dSr) + 9 * dNr ^ 2| ≤
        |9 * dLr * dSr| + |3 * dNr * (dLr + 9 * dSr)| + |9 * dNr ^ 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith [mul_nonneg hρ (norm_nonneg dx)]
  refine ⟨hrem5_eq, ?_⟩
  rw [hrem6_eq, abs_div, abs_of_pos (by linarith : 0 < 9 * totalRodent x)]
  have hden : (45 / 2 : ℝ) ≤ 9 * totalRodent x := by linarith
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden).trans ?_
  exact (div_le_div_of_nonneg_right hnumR_bd (by norm_num)).trans_eq (by ring)

/-- Quadratic Taylor remainder bound $\|f(u_0, x) - M (x - x_0)\| \le 500 \rho \|x - x_0\|$ for all
$x$ with $\|x - x_0\| \le \rho \le 1/10$. -/
theorem activeWitness_rem_norm_le {x : EuclideanSpace ℝ (Fin 8)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 10) (hx : ‖x - mkCompartments 1 1 1 1 2 1 1 1‖ ≤ ρ) :
    let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
    let u₀ : Fin 3 → ℝ := fun _ ↦ 9 / 10
    let M := fderiv ℝ (controlledDrift activeWitnessRates (1 / 2) u₀) x₀
    ‖controlledDrift activeWitnessRates (1 / 2) u₀ x - M (x - x₀)‖ ≤ 500 * ρ * ‖x - x₀‖ := by
  intro x₀ u₀ M
  let dx := x - x₀
  have hdx : x = x₀ + dx := (add_sub_cancel x₀ x).symm
  have hcomp : ∀ i : Fin 8, |dx i| ≤ ‖dx‖ := fun i ↦ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le dx i
  have hcomp_ρ : ∀ i : Fin 8, |dx i| ≤ ρ := fun i ↦ (hcomp i).trans hx
  have hNh_ge : (11 / 2 : ℝ) ≤ totalHuman x := by
    have h0 := (abs_le.mp (hcomp_ρ 0)).1; have h1 := (abs_le.mp (hcomp_ρ 1)).1
    have h2 := (abs_le.mp (hcomp_ρ 2)).1; have h3 := (abs_le.mp (hcomp_ρ 3)).1
    have h4 := (abs_le.mp (hcomp_ρ 4)).1
    have hdx_eq : totalHuman x = 6 + (dx 0 + dx 1 + dx 2 + dx 3 + dx 4) := by
      rw [hdx, totalHuman_add, totalHuman_mkCompartments, totalHuman_apply]
      simp only [sh_apply, eh_apply, ih_apply, qh_apply, rh_apply]; ring
    linarith
  have hNr_ge : (5 / 2 : ℝ) ≤ totalRodent x := by
    have h5 := (abs_le.mp (hcomp_ρ 5)).1; have h6 := (abs_le.mp (hcomp_ρ 6)).1
    have h7 := (abs_le.mp (hcomp_ρ 7)).1
    have hdx_eq : totalRodent x = 3 + (dx 5 + dx 6 + dx 7) := by
      rw [hdx, totalRodent_add, totalRodent_mkCompartments, totalRodent_apply]
      simp only [sr_apply, er_apply, ir_apply]; ring
    linarith
  let rem := controlledDrift activeWitnessRates (1 / 2) u₀ x - M dx
  rcases activeWitness_M_coords_eval dx with ⟨_, _, hMx2, hMx3, hMx4, _, _, hMx7⟩
  rcases activeWitnessRates_rpow_eq with
    ⟨_, _, _, _, _, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have hx0c : sh x = 1 + dx 0 := by
    rw [hdx, sh_add]; dsimp only [x₀]; rw [sh_mkCompartments, sh_apply]
  have hx1c : eh x = 1 + dx 1 := by
    rw [hdx, eh_add]; dsimp only [x₀]; rw [eh_mkCompartments, eh_apply]
  have hx2c : ih x = 1 + dx 2 := by
    rw [hdx, ih_add]; dsimp only [x₀]; rw [ih_mkCompartments, ih_apply]
  have hx3c : qh x = 1 + dx 3 := by
    rw [hdx, qh_add]; dsimp only [x₀]; rw [qh_mkCompartments, qh_apply]
  have hx4c : rh x = 2 + dx 4 := by
    rw [hdx, rh_add]; dsimp only [x₀]; rw [rh_mkCompartments, rh_apply]
  have hx6c : er x = 1 + dx 6 := by
    rw [hdx, er_add]; dsimp only [x₀]; rw [er_mkCompartments, er_apply]
  have hx7c : ir x = 1 + dx 7 := by
    rw [hdx, ir_add]; dsimp only [x₀]; rw [ir_mkCompartments, ir_apply]
  have hrem2 : ih rem = 0 := by
    simp only [rem, M, x₀, u₀, ih_sub, ih_controlledDrift, hα1, hμh, hδh, hγ, hx1c, hx2c, hMx2]
    ring
  have hrem3 : qh rem = 0 := by
    simp only [rem, M, x₀, u₀, qh_sub, qh_controlledDrift, hα2, hφ, hτ, hμh, hδh, hx1c, hx2c,
      hx3c, hMx3]; ring
  have hrem4 : rh rem = 0 := by
    simp only [rem, M, x₀, u₀, rh_sub, rh_controlledDrift, hγ, hτ, hμh, hx0c, hx2c, hx3c, hx4c,
      hMx4]; ring
  have hrem7 : ir rem = 0 := by
    simp only [rem, M, x₀, u₀, ir_sub, ir_controlledDrift, hα3, hμr, hδr, hx6c, hx7c, hMx7]; ring
  have hrem01 := activeWitness_rem_eh_le hρ hNh_ge hx
  dsimp only at hrem01
  obtain ⟨hrem0_eq, hrem1_bd⟩ := hrem01
  change sh rem = -(eh rem) at hrem0_eq
  change |eh rem| ≤ 50 * ρ * ‖dx‖ at hrem1_bd
  have hrem56 := activeWitness_rem_er_le hρ hNr_ge hx
  dsimp only at hrem56
  obtain ⟨hrem5_eq, hrem6_bd⟩ := hrem56
  change sr rem = -(er rem) at hrem5_eq
  change |er rem| ≤ 18 * ρ * ‖dx‖ at hrem6_bd
  have hsq : ‖rem‖ ^ 2 ≤ (500 * ρ * ‖dx‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    simp only [Real.norm_eq_abs, sq_abs, ← sh_apply, ← eh_apply, ← ih_apply, ← qh_apply,
      ← rh_apply, ← sr_apply, ← er_apply, ← ir_apply, hrem0_eq, hrem2, hrem3, hrem4, hrem5_eq,
      hrem7, even_two, Even.neg_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hs1 : eh rem ^ 2 ≤ (50 * ρ * ‖dx‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrem1_bd 2
    have hs6 : er rem ^ 2 ≤ (18 * ρ * ‖dx‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrem6_bd 2
    have hnonneg : 0 ≤ (ρ * ‖dx‖) ^ 2 := sq_nonneg _
    calc eh rem ^ 2 + eh rem ^ 2 + 0 + 0 + 0 + er rem ^ 2 + er rem ^ 2 + 0
        ≤ (50 * ρ * ‖dx‖) ^ 2 + (50 * ρ * ‖dx‖) ^ 2 + 0 + 0 + 0 +
            (18 * ρ * ‖dx‖) ^ 2 + (18 * ρ * ‖dx‖) ^ 2 + 0 := by linarith [hs1, hs6]
      _ = 5648 * (ρ * ‖dx‖) ^ 2 := by ring
      _ ≤ 250000 * (ρ * ‖dx‖) ^ 2 := by linarith
      _ = (500 * ρ * ‖dx‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (by norm_num) hρ) (norm_nonneg _))

end Papers.arxiv_2602_13208
