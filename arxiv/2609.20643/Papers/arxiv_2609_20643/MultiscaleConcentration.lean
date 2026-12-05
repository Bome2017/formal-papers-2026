module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.MultiscaleEnergy

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Maximal Concentration, Effective Scale Count, and Extension Concentration

This module formalizes the concentration and scale-selection results of Section 5.1
(`50_multiscale_frostman_RGM-EN.tex:133-271`) and Section 1 (`10_intro_RGM-EN.tex:209-225`) of
`arXiv:2609.20643`:

- `pairMass_eq_setLIntegral` and `normPairMass_le_concentrationFn` (Equation
  `eq:q-less-concentration`): $\mathfrak{q}_R(r; \nu) \le \mathfrak{C}_R(r; \nu)$.
- `quadratic_concentration` (Lemma `lem:quadratic-concentration`):
  $\frac{r}{2} \mathfrak{C}_R(r; \nu)^2 \le \mathfrak{q}_R(2 r; \nu)$.
- `dyadicMaxNormPairMass`, `effectiveScaleCount`, and `effectiveScaleCount_bounds`.
- `one_scale_concentration` and `one_scale_concentration_effective` (Corollary
  `cor:one-scale-concentration`).
- `extension_concentration_monomial` and `extension_concentration_monomial_effective` (Corollary
  `cor:extension-concentration-monomial`).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Correlation vs. Maximal Angular Concentration -/

private lemma bddAbove_concentrationSet {k R r : ℝ} (hr : 0 < r)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hpos : 0 < ν (normalArc k))
    (hfin : ν (normalArc k) ≠ ⊤) :
    BddAbove ((fun ω ↦ (ν (Metric.closedBall ω r ∩ sublevelArc k R r)).toReal /
      ((ν (normalArc k)).toReal * r)) '' normalArc k) := by
  have hm_pos : 0 < (ν (normalArc k)).toReal := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨r⁻¹, ?_⟩
  rintro _ ⟨ω, _, rfl⟩
  have hle : (ν (Metric.closedBall ω r ∩ sublevelArc k R r)).toReal ≤
      (ν (normalArc k)).toReal :=
    ENNReal.toReal_mono hfin (measure_mono fun _ h ↦ sublevelArc_subset_normalArc k R r h.2)
  calc (ν (Metric.closedBall ω r ∩ sublevelArc k R r)).toReal / ((ν (normalArc k)).toReal * r)
      ≤ (ν (normalArc k)).toReal / ((ν (normalArc k)).toReal * r) :=
        div_le_div_of_nonneg_right hle (by positivity)
    _ = r⁻¹ := by field_simp

lemma concentrationFn_nonneg {k R r : ℝ} (_hk : 3 ≤ k) (hr : 0 < r)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hpos : 0 < ν (normalArc k))
    (hfin : ν (normalArc k) ≠ ⊤) :
    0 ≤ concentrationFn k R r ν := by
  rw [concentrationFn_def]
  have hmem : monomialNormal k 0 ∈ normalArc k := by
    rw [normalArc_def]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h0_le : 0 ≤ (ν (Metric.closedBall (monomialNormal k 0) r ∩ sublevelArc k R r)).toReal /
      ((ν (normalArc k)).toReal * r) :=
    div_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg hr.le)
  exact h0_le.trans (le_csSup (bddAbove_concentrationSet hr hpos hfin)
    ⟨monomialNormal k 0, hmem, rfl⟩)

/-- Equation `eq:q-less-concentration` (`50_multiscale_frostman_RGM-EN.tex:150-157`):
for $k \ge 3$, $R > 0$, $r > 0$, and $0 < \nu(\Omega_k) < \infty$,
$\mathfrak{q}_R(r; \nu) \le \mathfrak{C}_R(r; \nu)$. -/
theorem normPairMass_le_concentrationFn {k R r : ℝ} (hk : 3 ≤ k) (hR : 0 < R) (hr : 0 < r)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hpos : 0 < ν (normalArc k))
    (hfin : ν (normalArc k) ≠ ⊤) :
    normPairMass k R r ν ≤ concentrationFn k R r ν := by
  set M := (ν (normalArc k)).toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hpos.ne' hfin
  set C_val := concentrationFn k R r ν
  have hC_nn : 0 ≤ C_val := concentrationFn_nonneg hk hr hpos hfin
  have hbdd := bddAbove_concentrationSet (k := k) (R := R) hr hpos hfin
  have hpw : ∀ ω ∈ sublevelArc k R r,
      ν (Metric.closedBall ω r ∩ sublevelArc k R r) ≤ ENNReal.ofReal (C_val * M * r) := by
    intro ω hω
    have hcs : (ν (Metric.closedBall ω r ∩ sublevelArc k R r)).toReal / (M * r) ≤ C_val := by
      rw [show C_val = concentrationFn k R r ν from rfl, concentrationFn_def]
      exact le_csSup hbdd ⟨ω, sublevelArc_subset_normalArc k R r hω, rfl⟩
    have hmul : (ν (Metric.closedBall ω r ∩ sublevelArc k R r)).toReal ≤ C_val * M * r := by
      have := (div_le_iff₀ (mul_pos hM_pos hr)).mp hcs
      linarith
    have hsub_fin : ν (Metric.closedBall ω r ∩ sublevelArc k R r) ≠ ⊤ :=
      (lt_of_le_of_lt
        (measure_mono (Set.inter_subset_right.trans (sublevelArc_subset_normalArc k R r)))
        (lt_top_iff_ne_top.mpr hfin)).ne
    rw [← ENNReal.ofReal_toReal hsub_fin]
    exact ENNReal.ofReal_le_ofReal hmul
  have hp_le : pairMass k R r ν ≤ ENNReal.ofReal (C_val * M ^ 2 * r) := by
    rw [pairMass_eq_setLIntegral hk hR hfin]
    calc ∫⁻ ω in sublevelArc k R r, ν (Metric.closedBall ω r ∩ sublevelArc k R r) ∂ν
        ≤ ∫⁻ _ω in sublevelArc k R r, ENNReal.ofReal (C_val * M * r) ∂ν :=
          setLIntegral_mono' (measurableSet_sublevelArc hk hR) hpw
      _ = ENNReal.ofReal (C_val * M * r) * ν (sublevelArc k R r) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C_val * M * r) * ν (normalArc k) :=
          mul_le_mul_of_nonneg_left (measure_mono (sublevelArc_subset_normalArc k R r)) bot_le
      _ = ENNReal.ofReal (C_val * M ^ 2 * r) := by
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [M]; ring
  have hp_fin : pairMass k R r ν ≠ ⊤ :=
    (lt_of_le_of_lt (pairMass_le_sq hk hR hfin)
      (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hfin))).ne
  have htr := (ENNReal.toReal_le_toReal hp_fin ENNReal.ofReal_ne_top).mpr hp_le
  rw [ENNReal.toReal_ofReal (by positivity)] at htr
  rw [normPairMass_def]
  exact (div_le_iff₀ (mul_pos (sq_pos_of_pos hM_pos) hr)).mpr (by dsimp [M] at htr; linarith)

/-- Lemma `lem:quadratic-concentration` (`50_multiscale_frostman_RGM-EN.tex:160-179`, Quadratic
relation between correlation and concentration): for $k \ge 3$, $R > 0$, $r > 0$, and
$0 < \nu(\Omega_k) < \infty$,
$\frac{r}{2} \, \mathfrak{C}_R(r; \nu)^2 \le \mathfrak{q}_R(2 r; \nu)$. -/
theorem quadratic_concentration {k R r : ℝ} (hk : 3 ≤ k) (hR : 0 < R) (hr : 0 < r)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hpos : 0 < ν (normalArc k))
    (hfin : ν (normalArc k) ≠ ⊤) :
    (r / 2) * (concentrationFn k R r ν) ^ 2 ≤ normPairMass k R (2 * r) ν := by
  set M := (ν (normalArc k)).toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hpos.ne' hfin
  set q₂ := normPairMass k R (2 * r) ν
  have hq₂_nn : 0 ≤ q₂ := normPairMass_nonneg (by positivity) ν
  have hp2_fin : pairMass k R (2 * r) ν ≠ ⊤ :=
    (lt_of_le_of_lt (pairMass_le_sq hk hR hfin)
      (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hfin))).ne
  have hne : ((fun ω ↦ (ν (Metric.closedBall ω r ∩ sublevelArc k R r)).toReal / (M * r)) ''
      normalArc k).Nonempty := by
    refine ⟨_, monomialNormal k 0, ?_, rfl⟩
    rw [normalArc_def]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hcs_le : concentrationFn k R r ν ≤ Real.sqrt ((2 / r) * q₂) := by
    rw [concentrationFn_def]
    refine csSup_le hne ?_
    rintro _ ⟨ω₀, _, rfl⟩
    let S₀ := Metric.closedBall ω₀ r ∩ sublevelArc k R r
    have hS₀_meas : MeasurableSet S₀ :=
      Metric.isClosed_closedBall.measurableSet.inter (measurableSet_sublevelArc hk hR)
    have hS₀_sub : S₀ ⊆ sublevelArc k R (2 * r) := fun ω hω ↦ by
      have hsub := hω.2
      rw [mem_sublevelArc_iff] at hsub ⊢
      exact ⟨hsub.1, hsub.2.trans (by linarith)⟩
    have : IsFiniteMeasure (ν.restrict (sublevelArc k R (2 * r))) := by
      refine ⟨lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin)⟩
      rw [Measure.restrict_apply_univ]
      exact measure_mono (sublevelArc_subset_normalArc k R (2 * r))
    have hsq_le_p2 : (ν S₀) ^ 2 ≤ pairMass k R (2 * r) ν := by
      have hprod_sub : S₀ ×ˢ S₀ ⊆
          {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ‖p.1 - p.2‖ ≤ 2 * r} := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        rw [mem_ofPred_eq, ← dist_eq_norm]
        have hx_b : dist x ω₀ ≤ r := Metric.mem_closedBall.mp hx.1
        have hy_b : dist ω₀ y ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hy.1
        exact (dist_triangle x ω₀ y).trans (by linarith)
      have hm_eq : ν.restrict (sublevelArc k R (2 * r)) S₀ = ν S₀ := by
        rw [Measure.restrict_apply hS₀_meas, Set.inter_eq_left.mpr hS₀_sub]
      calc (ν S₀) ^ 2
          = ((ν.restrict (sublevelArc k R (2 * r))).prod
              (ν.restrict (sublevelArc k R (2 * r)))) (S₀ ×ˢ S₀) := by
            rw [Measure.prod_prod, hm_eq, sq]
        _ ≤ pairMass k R (2 * r) ν := by rw [pairMass_def]; exact measure_mono hprod_sub
    have htr := (ENNReal.toReal_le_toReal
      (ENNReal.pow_ne_top (lt_of_le_of_lt
        (measure_mono (Set.inter_subset_right.trans (sublevelArc_subset_normalArc k R r)))
        (lt_top_iff_ne_top.mpr hfin)).ne) hp2_fin).mpr hsq_le_p2
    rw [ENNReal.toReal_pow] at htr
    have hquot_sq : ((ν S₀).toReal / (M * r)) ^ 2 ≤ (2 / r) * q₂ := by
      dsimp [q₂]
      rw [normPairMass_def, div_pow]
      have hden_eq : (M * r) ^ 2 = (r / 2) * (M ^ 2 * (2 * r)) := by ring
      rw [hden_eq, div_le_iff₀ (by positivity)]
      calc (ν S₀).toReal ^ 2 ≤ (pairMass k R (2 * r) ν).toReal := htr
        _ = (2 / r) * ((pairMass k R (2 * r) ν).toReal / (M ^ 2 * (2 * r))) *
              ((r / 2) * (M ^ 2 * (2 * r))) := by field_simp
    exact Real.le_sqrt_of_sq_le hquot_sq
  have hsq_C : (concentrationFn k R r ν) ^ 2 ≤ (2 / r) * q₂ := by
    have h1 := pow_le_pow_left₀ (concentrationFn_nonneg hk hr hpos hfin) hcs_le 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hm := mul_le_mul_of_nonneg_left hsq_C (by positivity : 0 ≤ r / 2)
  exact hm.trans_eq (by field_simp)

/-! ### 2. Effective Scale Count and Single-Scale Concentration Corollaries -/

/-- Maximum dyadic normalized pair mass $\max_{0 \le j \le j_R^*} \mathfrak{q}_R(2^{-j}; \nu)$. -/
noncomputable def dyadicMaxNormPairMass (k R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (Finset.range (dyadicScaleMax k R + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun j ↦ normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν)

lemma dyadicMaxNormPairMass_def (k R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    dyadicMaxNormPairMass k R ν =
      (Finset.range (dyadicScaleMax k R + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        (fun j ↦ normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) := by rfl

/-- Effective number of dyadic scales
$n_{\mathrm{eff}}(\nu) = \frac{\sum_{j = 0}^{j_R^*} \mathfrak{q}_R(2^{-j}; \nu)}
{\max_{0 \le j \le j_R^*} \mathfrak{q}_R(2^{-j}; \nu)}$
(`50_multiscale_frostman_RGM-EN.tex:209-215`). -/
noncomputable def effectiveScaleCount (k R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
    normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) /
    dyadicMaxNormPairMass k R ν

lemma effectiveScaleCount_def (k R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    effectiveScaleCount k R ν =
      (∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
        normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) /
        dyadicMaxNormPairMass k R ν := by rfl

/-- Structural bounds $1 \le n_{\mathrm{eff}}(\nu) \le j_R^* + 1 \lesssim_k 1 + \log R$
(`50_multiscale_frostman_RGM-EN.tex:216-225`). -/
theorem effectiveScaleCount_bounds {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))}
    (hmax_pos : 0 < dyadicMaxNormPairMass k R ν) :
    1 ≤ effectiveScaleCount k R ν ∧
      effectiveScaleCount k R ν ≤ (dyadicScaleMax k R : ℝ) + 1 ∧
      effectiveScaleCount k R ν ≤ (3 + (Real.log 2)⁻¹) * (1 + Real.log R) ∧
      dyadicMaxNormPairMass k R ν * effectiveScaleCount k R ν =
        ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
          normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν := by
  set S_fin := Finset.range (dyadicScaleMax k R + 1)
  have hne : S_fin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ :=
    S_fin.exists_mem_eq_sup' hne (fun j ↦ normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν)
  have hmax_eq : dyadicMaxNormPairMass k R ν =
      normPairMass k R ((2 : ℝ) ^ (-(j₀ : ℝ))) ν := by
    rw [dyadicMaxNormPairMass_def]; exact hj₀_eq
  have hge_max : dyadicMaxNormPairMass k R ν ≤
      ∑ j ∈ S_fin, normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν := by
    rw [hmax_eq]
    exact Finset.single_le_sum (f := fun j : ℕ ↦ normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν)
      (fun j _ ↦ normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν) hj₀_mem
  have hle_card : (∑ j ∈ S_fin, normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) ≤
      ((dyadicScaleMax k R : ℝ) + 1) * dyadicMaxNormPairMass k R ν := by
    calc ∑ j ∈ S_fin, normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν
        ≤ ∑ _j ∈ S_fin, dyadicMaxNormPairMass k R ν := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [dyadicMaxNormPairMass_def]
          exact Finset.le_sup' (fun m : ℕ ↦ normPairMass k R ((2 : ℝ) ^ (-(m : ℝ))) ν) hj
      _ = ((dyadicScaleMax k R : ℝ) + 1) * dyadicMaxNormPairMass k R ν := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h1 : 1 ≤ effectiveScaleCount k R ν := by
    rw [effectiveScaleCount_def]; exact (one_le_div hmax_pos).mpr hge_max
  have h2 : effectiveScaleCount k R ν ≤ (dyadicScaleMax k R : ℝ) + 1 := by
    rw [effectiveScaleCount_def]; exact (div_le_iff₀ hmax_pos).mpr hle_card
  exact ⟨h1, h2, h2.trans (dyadicScaleMax_bounds hk hR).2.2, by
    rw [effectiveScaleCount_def, mul_div_cancel₀ _ hmax_pos.ne']⟩

/-- Extraction of a center $\omega_0 \in \Omega_k$ realizing at least half of
$\mathfrak{C}_R(r; \nu)$ inside the open ball $B(\omega_0, 2 r)$. -/
private lemma exists_center_ball_concentration {k R r : ℝ} (hk : 3 ≤ k) (hr : 0 < r)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hpos : 0 < ν (normalArc k))
    (hfin : ν (normalArc k) ≠ ⊤) :
    ∃ ω₀ ∈ normalArc k,
      ENNReal.ofReal ((concentrationFn k R r ν / 2) * r * (ν (normalArc k)).toReal) ≤
        ν (Metric.ball ω₀ (2 * r)) := by
  set M := (ν (normalArc k)).toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hpos.ne' hfin
  rcases eq_or_lt_of_le (concentrationFn_nonneg hk hr hpos hfin) with h0 | hC_pos
  · refine ⟨monomialNormal k 0, ?_, ?_⟩
    · rw [normalArc_def]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · rw [← h0, zero_div, zero_mul, zero_mul, ENNReal.ofReal_zero]
      exact bot_le
  · have hlt : concentrationFn k R r ν / 2 < concentrationFn k R r ν := half_lt_self hC_pos
    rw [concentrationFn_def] at hlt
    have hne : ((fun ω ↦ (ν (Metric.closedBall ω r ∩ sublevelArc k R r)).toReal / (M * r)) ''
        normalArc k).Nonempty := by
      refine ⟨_, monomialNormal k 0, ?_, rfl⟩
      rw [normalArc_def]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    obtain ⟨_, ⟨ω₀, hω₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
    refine ⟨ω₀, hω₀, ?_⟩
    have hm := (lt_div_iff₀ (mul_pos hM_pos hr)).mp hgt
    have hsub : Metric.closedBall ω₀ r ∩ sublevelArc k R r ⊆ Metric.ball ω₀ (2 * r) :=
      fun x hx ↦ Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx.1) (by linarith))
    have hsub_fin : ν (Metric.closedBall ω₀ r ∩ sublevelArc k R r) ≠ ⊤ :=
      (lt_of_le_of_lt
        (measure_mono (Set.inter_subset_right.trans (sublevelArc_subset_normalArc k R r)))
        (lt_top_iff_ne_top.mpr hfin)).ne
    calc ENNReal.ofReal ((concentrationFn k R r ν / 2) * r * M)
        ≤ ENNReal.ofReal ((ν (Metric.closedBall ω₀ r ∩ sublevelArc k R r)).toReal) := by
          apply ENNReal.ofReal_le_ofReal
          rw [concentrationFn_def]
          linarith
      _ = ν (Metric.closedBall ω₀ r ∩ sublevelArc k R r) := ENNReal.ofReal_toReal hsub_fin
      _ ≤ ν (Metric.ball ω₀ (2 * r)) := measure_mono hsub

/-- Corollary `cor:one-scale-concentration` (`50_multiscale_frostman_RGM-EN.tex:181-204`, Selection
of one scale and angular concentration): there exist constants $C_k \ge 1$,
$C_{\mathrm{dil}} \ge 1$, and $c_{\mathrm{conc}} > 0$ depending only on $k$ such that if
$\mathcal{E}_{R, k}(f) \ge \Lambda \|f\|_2^4$ ($R \ge 1$, $0 < \|f\|_2 < \infty$), then there exist
a dyadic scale $r = 2^{-j}$ ($0 \le j \le j_R^*$, so $\frac{1}{2} R^{-(k - 1)/k} \le r \le 1$) and
a center $\omega_0 \in \Omega_k$ with
$\nu_f(B(\omega_0, C_{\mathrm{dil}} r)) \ge c_{\mathrm{conc}} \frac{\Lambda - C_k}{1 + \log R}
r \|f\|_2^2$. -/
theorem one_scale_concentration {k : ℝ} (hk : 3 ≤ k) :
    ∃ C_k C_dil c_conc : ℝ, 1 ≤ C_k ∧ 1 ≤ C_dil ∧ 0 < c_conc ∧
      ∀ {R Λ : ℝ}, 1 ≤ R → ∀ {f : ℝ → ℂ},
        AEStronglyMeasurable f (monomialSigma k) →
        0 < (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) →
        (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ≠ ⊤ →
        ENNReal.ofReal Λ * (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ^ 2 ≤
          monomialEnergy k R f →
        ∃ j ≤ dyadicScaleMax k R, ∃ ω₀ ∈ normalArc k,
          let r := (2 : ℝ) ^ (-(j : ℝ))
          let m₂ := (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k).toReal
          (1 / 2 : ℝ) * R ^ (-((k - 1) / k)) ≤ r ∧ r ≤ 1 ∧
            ENNReal.ofReal (c_conc * ((Λ - C_k) / (1 + Real.log R)) * r * m₂) ≤
              monomialPushforward k f (Metric.ball ω₀ (C_dil * r)) := by
  obtain ⟨C_k, c_k, hCk_ge1, hck_pos, hdet⟩ := multiscale_detection hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K_sc := 3 + (Real.log 2)⁻¹
  have hK_sc_pos : 0 < K_sc := by positivity
  set c_conc := c_k / (2 * K_sc)
  refine ⟨C_k, 2, c_conc, hCk_ge1, by norm_num, by positivity,
    fun {R Λ} hR {f} hf hpos hfin hΛ ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  have h1logR : 0 < 1 + Real.log R := by linarith [Real.log_nonneg hR]
  set ν := monomialPushforward k f
  have hν_eq : ν (normalArc k) = ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k :=
    monomialPushforward_normalArc_eq hk f
  have hν_pos : 0 < ν (normalArc k) := hν_eq.symm ▸ hpos
  have hν_fin : ν (normalArc k) ≠ ⊤ := hν_eq.symm ▸ hfin
  set S_fin := Finset.range (dyadicScaleMax k R + 1)
  have hne : S_fin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ :=
    S_fin.exists_mem_eq_sup' hne (fun j ↦ normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν)
  have hj₀_le : j₀ ≤ dyadicScaleMax k R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem)
  set r := (2 : ℝ) ^ (-(j₀ : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_le1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hr_lo : (1 / 2 : ℝ) * R ^ (-((k - 1) / k)) ≤ r := by
    have h1 := (dyadicScaleMax_bounds hk hR).2.1
    have h2 : (2 : ℝ) ^ (-(dyadicScaleMax k R : ℝ)) ≤ r :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hj₀_le))
    linarith
  have hsum_lo := (hdet hR hf hpos hfin hΛ).1
  have hsum_le : (∑ j ∈ S_fin, normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) ≤
      K_sc * (1 + Real.log R) * normPairMass k R r ν := by
    have hle1 : (∑ j ∈ S_fin, normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) ≤
        ((dyadicScaleMax k R : ℝ) + 1) * normPairMass k R r ν := by
      calc ∑ j ∈ S_fin, normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν
          ≤ ∑ _j ∈ S_fin, normPairMass k R r ν := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            dsimp [r]; rw [← hj₀_eq]
            exact Finset.le_sup' (fun m : ℕ ↦ normPairMass k R ((2 : ℝ) ^ (-(m : ℝ))) ν) hj
        _ = ((dyadicScaleMax k R : ℝ) + 1) * normPairMass k R r ν := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact hle1.trans (mul_le_mul_of_nonneg_right (dyadicScaleMax_bounds hk hR).2.2
      (normPairMass_nonneg hr_pos ν))
  have hC_lo : (c_k / K_sc) * ((Λ - C_k) / (1 + Real.log R)) ≤ concentrationFn k R r ν := by
    have hq_lo : (c_k / K_sc) * ((Λ - C_k) / (1 + Real.log R)) ≤ normPairMass k R r ν := by
      have hm := hsum_lo.trans hsum_le
      have hden_pos : 0 < K_sc * (1 + Real.log R) := mul_pos hK_sc_pos h1logR
      have hd : (c_k * (Λ - C_k)) / (K_sc * (1 + Real.log R)) ≤ normPairMass k R r ν :=
        (div_le_iff₀ hden_pos).mpr (by linarith)
      have heq_alg : (c_k / K_sc) * ((Λ - C_k) / (1 + Real.log R)) =
          (c_k * (Λ - C_k)) / (K_sc * (1 + Real.log R)) := by
        rw [div_mul_div_comm]
      exact heq_alg.le.trans hd
    exact hq_lo.trans (normPairMass_le_concentrationFn hk hRpos hr_pos hν_pos hν_fin)
  obtain ⟨ω₀, hω₀, hball⟩ := exists_center_ball_concentration (R := R) hk hr_pos hν_pos hν_fin
  refine ⟨j₀, hj₀_le, ω₀, hω₀, hr_lo, hr_le1, ?_⟩
  rw [← hν_eq]
  refine (ENNReal.ofReal_le_ofReal ?_).trans hball
  have hc_eq : c_conc * ((Λ - C_k) / (1 + Real.log R)) =
      ((c_k / K_sc) * ((Λ - C_k) / (1 + Real.log R))) / 2 := by
    dsimp [c_conc]; field_simp
  rw [hc_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC_lo two_pos.le) hr_pos.le)
    ENNReal.toReal_nonneg

/-- Effective-scale refinement of Corollary `cor:one-scale-concentration`
(`50_multiscale_frostman_RGM-EN.tex:226-235`): when $\Lambda > C_k$, the factor $1 + \log R$ is
replaced by $n_{\mathrm{eff}}(\nu_f) \in [1, j_R^* + 1]$. -/
theorem one_scale_concentration_effective {k : ℝ} (hk : 3 ≤ k) :
    ∃ C_k C_dil c_eff : ℝ, 1 ≤ C_k ∧ 1 ≤ C_dil ∧ 0 < c_eff ∧
      ∀ {R Λ : ℝ}, 1 ≤ R → C_k < Λ → ∀ {f : ℝ → ℂ},
        AEStronglyMeasurable f (monomialSigma k) →
        0 < (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) →
        (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ≠ ⊤ →
        ENNReal.ofReal Λ * (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ^ 2 ≤
          monomialEnergy k R f →
        0 < dyadicMaxNormPairMass k R (monomialPushforward k f) ∧
          ∃ j ≤ dyadicScaleMax k R, ∃ ω₀ ∈ normalArc k,
            let r := (2 : ℝ) ^ (-(j : ℝ))
            let m₂ := (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k).toReal
            (1 / 2 : ℝ) * R ^ (-((k - 1) / k)) ≤ r ∧ r ≤ 1 ∧
              ENNReal.ofReal
                (c_eff * ((Λ - C_k) / effectiveScaleCount k R (monomialPushforward k f)) *
                  r * m₂) ≤
                monomialPushforward k f (Metric.ball ω₀ (C_dil * r)) := by
  obtain ⟨C_k, c_k, hCk_ge1, hck_pos, hdet⟩ := multiscale_detection hk
  refine ⟨C_k, 2, c_k / 2, hCk_ge1, by norm_num, half_pos hck_pos,
    fun {R Λ} hR hΛ_gt {f} hf hpos hfin hΛ ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set ν := monomialPushforward k f
  have hν_eq : ν (normalArc k) = ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k :=
    monomialPushforward_normalArc_eq hk f
  have hν_pos : 0 < ν (normalArc k) := hν_eq.symm ▸ hpos
  have hν_fin : ν (normalArc k) ≠ ⊤ := hν_eq.symm ▸ hfin
  set S_fin := Finset.range (dyadicScaleMax k R + 1)
  have hne : S_fin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ :=
    S_fin.exists_mem_eq_sup' hne (fun j ↦ normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν)
  have hj₀_le : j₀ ≤ dyadicScaleMax k R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem)
  set r := (2 : ℝ) ^ (-(j₀ : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_le1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hr_lo : (1 / 2 : ℝ) * R ^ (-((k - 1) / k)) ≤ r := by
    have h1 := (dyadicScaleMax_bounds hk hR).2.1
    have h2 : (2 : ℝ) ^ (-(dyadicScaleMax k R : ℝ)) ≤ r :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hj₀_le))
    linarith
  have hsum_lo := (hdet hR hf hpos hfin hΛ).1
  have hsum_pos : 0 < ∑ j ∈ S_fin, normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν :=
    lt_of_lt_of_le (mul_pos hck_pos (by linarith)) hsum_lo
  have hmax_pos : 0 < dyadicMaxNormPairMass k R ν := by
    by_contra hnp
    push Not at hnp
    have hzero : ∑ j ∈ S_fin, normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν ≤ 0 := by
      calc ∑ j ∈ S_fin, normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν
          ≤ ∑ _j ∈ S_fin, (0 : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have := Finset.le_sup' (fun m : ℕ ↦ normPairMass k R ((2 : ℝ) ^ (-(m : ℝ))) ν) hj
            rw [← dyadicMaxNormPairMass_def] at this
            exact this.trans hnp
        _ = 0 := Finset.sum_const_zero
    linarith
  have heff := effectiveScaleCount_bounds hk hR hmax_pos
  have hneff_pos : 0 < effectiveScaleCount k R ν := lt_of_lt_of_le zero_lt_one heff.1
  have hq_lo : c_k * ((Λ - C_k) / effectiveScaleCount k R ν) ≤ concentrationFn k R r ν := by
    have hmax_eq : dyadicMaxNormPairMass k R ν = normPairMass k R r ν := by
      rw [dyadicMaxNormPairMass_def]; exact hj₀_eq
    have h1 : c_k * (Λ - C_k) ≤ normPairMass k R r ν * effectiveScaleCount k R ν := by
      rw [← hmax_eq, heff.2.2.2]; exact hsum_lo
    have h2 : c_k * ((Λ - C_k) / effectiveScaleCount k R ν) ≤ normPairMass k R r ν := by
      rw [← mul_div_assoc]; exact (div_le_iff₀ hneff_pos).mpr h1
    exact h2.trans (normPairMass_le_concentrationFn hk hRpos hr_pos hν_pos hν_fin)
  obtain ⟨ω₀, hω₀, hball⟩ := exists_center_ball_concentration (R := R) hk hr_pos hν_pos hν_fin
  refine ⟨hmax_pos, j₀, hj₀_le, ω₀, hω₀, hr_lo, hr_le1, ?_⟩
  rw [← hν_eq]
  refine (ENNReal.ofReal_le_ofReal ?_).trans hball
  have hc_eq : (c_k / 2) * ((Λ - C_k) / effectiveScaleCount k R ν) =
      (c_k * ((Λ - C_k) / effectiveScaleCount k R ν)) / 2 := by ring
  rw [hc_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_lo two_pos.le) hr_pos.le)
    ENNReal.toReal_nonneg

/-- Corollary `cor:extension-concentration-monomial`
(`50_multiscale_frostman_RGM-EN.tex:240-269`, `10_intro_RGM-EN.tex:209-225`, Concentration from a
large local $L^4$ norm): for real $k \ge 3$, there exist $\Lambda_0 \ge 1$,
$C_{\mathrm{dil}} \ge 1$, and $c > 0$ depending only on $k$ such that if $R \ge 1$,
$x_0 \in \mathbb{R}^2$, $0 < \|f\|_2 < \infty$, $\Lambda \ge \Lambda_0$, and
$\int_{B(x_0, R)} |E_{\gamma_k} f|^4 \ge \Lambda \|f\|_2^4$, then there exist a dyadic scale
$r = 2^{-j}$ ($0 \le j \le j_R^*$) and $\omega_0 \in \Omega_k$ satisfying BOTH:
1. $\nu_f(B(\omega_0, C_{\mathrm{dil}} r)) \ge c \frac{\Lambda}{1 + \log R} r \|f\|_2^2$;
2. $\nu_f(B(\omega_0, C_{\mathrm{dil}} r)) \ge c \frac{\Lambda}{n_{\mathrm{eff}}(\nu_f)}
   r \|f\|_2^2$. -/
theorem extension_concentration_monomial {k : ℝ} (hk : 3 ≤ k) :
    ∃ Λ₀ C_dil c_ext : ℝ, 1 ≤ Λ₀ ∧ 1 ≤ C_dil ∧ 0 < c_ext ∧
      ∀ {R Λ : ℝ}, 1 ≤ R → Λ₀ ≤ Λ → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
        {f : ℝ → ℂ}, AEStronglyMeasurable f (monomialSigma k) →
        0 < (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) →
        (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ≠ ⊤ →
        ENNReal.ofReal Λ * (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ^ 2 ≤
          ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖monomialExtensionOp k f x‖ ^ 4) →
        0 < dyadicMaxNormPairMass k R (monomialPushforward k f) ∧
          ∃ j ≤ dyadicScaleMax k R, ∃ ω₀ ∈ normalArc k,
            let r := (2 : ℝ) ^ (-(j : ℝ))
            let m₂ := (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k).toReal
            (1 / 2 : ℝ) * R ^ (-((k - 1) / k)) ≤ r ∧ r ≤ 1 ∧
              ENNReal.ofReal (c_ext * (Λ / (1 + Real.log R)) * r * m₂) ≤
                monomialPushforward k f (Metric.ball ω₀ (C_dil * r)) ∧
              ENNReal.ofReal
                (c_ext * (Λ / effectiveScaleCount k R (monomialPushforward k f)) * r * m₂) ≤
                monomialPushforward k f (Metric.ball ω₀ (C_dil * r)) := by
  obtain ⟨C_ball, hC_ball, hball⟩ := ball_direct_monomial hk
  obtain ⟨C_k, C_dil, c_eff, hCk_ge1, hCdil_ge1, hceff_pos, hone_eff⟩ :=
    one_scale_concentration_effective hk
  set A_k := max 1 C_ball
  have hAk_ge1 : 1 ≤ A_k := le_max_left _ _
  have hAk_pos : 0 < A_k := lt_of_lt_of_le zero_lt_one hAk_ge1
  set Λ₀ := 2 * A_k * C_k
  have hΛ₀_ge1 : 1 ≤ Λ₀ := by dsimp [Λ₀]; nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K_sc := 3 + (Real.log 2)⁻¹
  have hK_sc_pos : 0 < K_sc := by positivity
  set c_ext := c_eff / (2 * A_k * K_sc)
  refine ⟨Λ₀, C_dil, c_ext, hΛ₀_ge1, hCdil_ge1, by positivity,
    fun {R Λ} hR hΛ_ge x₀ {f} hf hpos hfin hL4 ↦ ?_⟩
  set m_enn := ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k
  have hE_lo : ENNReal.ofReal (A_k⁻¹ * Λ) * m_enn ^ 2 ≤ monomialEnergy k R f := by
    have h1 : ENNReal.ofReal Λ * m_enn ^ 2 ≤ ENNReal.ofReal A_k * monomialEnergy k R f :=
      hL4.trans ((hball hR x₀ hf).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) bot_le))
    calc ENNReal.ofReal (A_k⁻¹ * Λ) * m_enn ^ 2
        = ENNReal.ofReal A_k⁻¹ * (ENNReal.ofReal Λ * m_enn ^ 2) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hAk_pos.le), mul_assoc]
      _ ≤ ENNReal.ofReal A_k⁻¹ * (ENNReal.ofReal A_k * monomialEnergy k R f) :=
          mul_le_mul_of_nonneg_left h1 bot_le
      _ = monomialEnergy k R f := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hAk_pos.le),
            inv_mul_cancel₀ hAk_pos.ne', ENNReal.ofReal_one, one_mul]
  have hΛ'_ge : 2 * C_k ≤ A_k⁻¹ * Λ := by
    have hm := mul_le_mul_of_nonneg_left hΛ_ge (inv_nonneg.mpr hAk_pos.le)
    rwa [show A_k⁻¹ * Λ₀ = 2 * C_k by dsimp [Λ₀]; field_simp] at hm
  have hΛ'_gt : C_k < A_k⁻¹ * Λ := by linarith
  obtain ⟨hmax_pos, j, hj, ω₀, hω₀, hr_lo, hr_le1, hconc⟩ :=
    hone_eff hR hΛ'_gt hf hpos hfin hE_lo
  set r := (2 : ℝ) ^ (-(j : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  set ν := monomialPushforward k f
  have heff_bds := effectiveScaleCount_bounds hk hR hmax_pos
  have hneff_pos : 0 < effectiveScaleCount k R ν := lt_of_lt_of_le zero_lt_one heff_bds.1
  have h1logR : 0 < 1 + Real.log R := by linarith [Real.log_nonneg hR]
  have hΛ_nn : 0 ≤ Λ := by linarith [hΛ₀_ge1, hΛ_ge]
  have hsub_ge : (2 * A_k)⁻¹ * Λ ≤ A_k⁻¹ * Λ - C_k := by
    have hhalf_eq : (2 * A_k)⁻¹ * Λ = (A_k⁻¹ * Λ) / 2 := by field_simp
    rw [hhalf_eq]
    linarith
  have hK_ge1 : 1 ≤ K_sc := by
    dsimp [K_sc]; linarith [inv_pos.mpr hlog2_pos]
  have hcext_le_eff : c_ext * (Λ / effectiveScaleCount k R ν) ≤
      c_eff * ((A_k⁻¹ * Λ - C_k) / effectiveScaleCount k R ν) := by
    have h1 : c_ext * Λ ≤ c_eff * ((2 * A_k)⁻¹ * Λ) := by
      have hc_le : c_ext ≤ c_eff * (2 * A_k)⁻¹ := by
        dsimp [c_ext]
        rw [div_le_iff₀ (by positivity)]
        calc c_eff = c_eff * 1 := (mul_one _).symm
          _ ≤ c_eff * K_sc := mul_le_mul_of_nonneg_left hK_ge1 hceff_pos.le
          _ = c_eff * (2 * A_k)⁻¹ * (2 * A_k * K_sc) := by field_simp
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc_le hΛ_nn
    have h2 : c_eff * ((2 * A_k)⁻¹ * Λ) ≤ c_eff * (A_k⁻¹ * Λ - C_k) :=
      mul_le_mul_of_nonneg_left hsub_ge hceff_pos.le
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h1.trans h2) hneff_pos.le
  have hcext_le_log : c_ext * (Λ / (1 + Real.log R)) ≤
      c_eff * ((A_k⁻¹ * Λ - C_k) / effectiveScaleCount k R ν) := by
    have hdiv_le : (effectiveScaleCount k R ν)⁻¹ ≥ (K_sc * (1 + Real.log R))⁻¹ :=
      inv_anti₀ hneff_pos heff_bds.2.2.1
    calc c_ext * (Λ / (1 + Real.log R))
        = (c_eff * ((2 * A_k)⁻¹ * Λ)) * (K_sc * (1 + Real.log R))⁻¹ := by
          dsimp [c_ext]; field_simp
      _ ≤ (c_eff * ((2 * A_k)⁻¹ * Λ)) * (effectiveScaleCount k R ν)⁻¹ :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ ≤ (c_eff * (A_k⁻¹ * Λ - C_k)) * (effectiveScaleCount k R ν)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsub_ge hceff_pos.le) (inv_nonneg.mpr hneff_pos.le)
      _ = c_eff * ((A_k⁻¹ * Λ - C_k) / effectiveScaleCount k R ν) := by ring
  refine ⟨hmax_pos, j, hj, ω₀, hω₀, hr_lo, hr_le1, ?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcext_le_log hr_pos.le) ENNReal.toReal_nonneg)).trans hconc
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcext_le_eff hr_pos.le) ENNReal.toReal_nonneg)).trans hconc

end Papers.arxiv_2609_20643
