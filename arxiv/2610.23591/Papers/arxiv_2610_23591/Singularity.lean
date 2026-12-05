module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.LowerBound
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

/-!
# Mutual Singularity Under the Periodic Navier–Stokes and Heat Flows

Formalizes Section 1.1, Section 1.3, and Section 5.2 of Niko Nikov and Leonardo Tolomeo,
*"Gaussian measures under the Navier--Stokes and heat flows are mutually singular"*,
`arXiv:2610.23591`, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
* `singularity_of_isFiniteMeasure`, `thm_main_precise`, `thm_main_precise_dist`: for $\alpha > d
  + 6$, $\frac{d}{2} + 6 < \sigma < \alpha -
  \frac{d}{2}$, $s_0 \ge 0$, and any finite/probability Borel measure $\nu_0$ on
  $\dot{H}^\sigma(\mathbb{T}^d)$, $(\Phi_t)_\# (\mathbf{1}_{\mathrm{WP}(t)} \nu_0) \perp
  \mu_{s_0 + t}$ for Lebesgue-a.e. $t > 0$.
* `jumpTimes`, `lem_J_countable_countable`, `lem_J_countable_mem`, `lem_J_countable`:
  countability of left-singular / right-smooth jump times
  $\mathscr{J}(u_0)$.
* `cor_extension`, `cor_extension_null`: mutual singularity
  $(\tilde\Phi_t)_\# \nu_0 \perp \mu_t$ for a.e. $t > 0$ for any Borel consistent flow extension
  $\tilde\Phi_t \colon \mathscr{E} \to \mathscr{E}$.
* `l2DivDist`, `gaussianMeasureDist_l2DivDist_eq_one`, `rmk_d2`, `rmk_nu0_eq_mu0`,
  `tvDist_eq_two_of_mutuallySingular`, `iSup_abs_measure_sub_eq_one_of_mutuallySingular`,
  `rmk_Nickl`: 2D specialization,
  $\nu_0 = \mu_0$ positivity of $\mu_0(\mathrm{WP}(t))$, and total-variation distance saturation.
* Joint non-vacuity checks on the genuine intended-domain witness
  $(d = 2, \alpha = 9, \sigma = 15 / 2, \nu_0 = \mu_0, s_0 = 0)$.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 1.1 (Theorem `\label{thm:main precise}`, Corollary `\label{cor:extension}`, lines
  159–193), Section 1.3 (Remarks `\label{rmk:d2}`,
  lines 326–338), and Section 5.2 (`\label{subsec:pf pf}`, Lemma `\label{lem:J countable}`,
  lines 1220–1309).

## Formalization Notes

None (the `(2, 2, \infty)` endpoint note for `\eqref{eqn:NSE Hoelder}` is formalized in
`TrilinearCounterexample.lean`).
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Filter
open scoped BigOperators Real Topology ENNReal

/-! ### 1. Main Mutual Singularity Theorem (`thm:main precise`) -/

private theorem singularity_slice_null {d : ℕ} (hd : 2 ≤ d) {σ s : ℝ}
    (hσ : (d : ℝ) / 2 + 6 < σ) (hs : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6)
    {lam δ τ η₀ η₁ η₂ : ℝ} (hlam_gt : lam₀_localTheory < lam) (hlam_lt : lam < 2)
    (hδ0 : 0 < δ) (hδ_lt : δ < δ₀_localTheory) (h2lamδ : 2 - lam < δ)
    (hτ : 0 < τ) (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₂_lt : η₂ < η_localTheory)
    (hsmall : 2 * τ + η₀ + 2 * η₁ + 2 * η₂ < (2 - lam) / 4)
    {M₀ M₁ k₀ : ℕ} (hM₀ : 1 ≤ M₀) (hk₀ : 1 ≤ k₀) (s₀ : ℝ) (hs₀ : 0 ≤ s₀) (N : ℕ)
    (u₀ : Hdot d σ) :
    volume {t ∈ Set.Ioo (0 : ℝ) N | u₀ ∈ WPSet d σ hσ t ∧
      nseFlow d σ hσ t u₀ ∈
        goodSetMk0 d hd σ s hs (by linarith : s + 1 ≤ σ) lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀} =
      0 := by
  set S : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) N | u₀ ∈ WPSet d σ hσ t ∧
    nseFlow d σ hσ t u₀ ∈
      goodSetMk0 d hd σ s hs (by linarith : s + 1 ≤ σ) lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀}
  by_cases hu₀ : IsDivFree u₀
  · have hcov : S ⊆ ⋃ (q : ℚ)
        (_ : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < maxExistTime d σ hσ u₀),
        {t ∈ Set.Icc (0 : ℝ) q | nseFlow d σ hσ t u₀ ∈
          goodSetMk0 d hd σ s hs (by linarith : s + 1 ≤ σ) lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀} := by
      intro t ⟨htI, htwp, htgood⟩
      have ht_lt : ENNReal.ofReal t < maxExistTime d σ hσ u₀ :=
        (mem_WPSet_iff_ofReal_lt_maxExistTime htI.1.le).mp htwp
      obtain ⟨q, hq_lo, hq_hi⟩ : ∃ q : ℚ, t < (q : ℝ) ∧
          ENNReal.ofReal (q : ℝ) < maxExistTime d σ hσ u₀ := by
        rcases eq_or_lt_of_le (le_top : maxExistTime d σ hσ u₀ ≤ ⊤) with htop | hfin
        · obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_one t)
          exact ⟨q, hq1, htop ▸ ENNReal.ofReal_lt_top⟩
        · have htr : t < (maxExistTime d σ hσ u₀).toReal := by
            rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
              (zero_lt_maxExistTime hu₀).ne' hfin.ne), ENNReal.ofReal_toReal hfin.ne]
            exact ht_lt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn htr
          refine ⟨q, hq1, ?_⟩
          rw [← ENNReal.ofReal_toReal hfin.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
            (zero_lt_maxExistTime hu₀).ne' hfin.ne)).mpr hq2
      refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr
        ⟨⟨htI.1.trans hq_lo, hq_hi⟩, ⟨htI.1.le, hq_lo.le⟩, htgood⟩⟩
    refine measure_mono_null hcov (measure_iUnion_null fun q ↦ measure_iUnion_null fun hq ↦ ?_)
    have hq_wp : u₀ ∈ WPSet d σ hσ (q : ℝ) :=
      (mem_WPSet_iff_ofReal_lt_maxExistTime hq.1.le).mpr hq.2
    let v : ℝ → Hdot d σ := fun r ↦ nseFlow d σ hσ (r - s₀) u₀
    have hv_mild : IsMildSolutionOn d σ hσ s₀ (s₀ + (q : ℝ)) v := by
      have hm := isMildSolution_nseFlow hq_wp
      have hm' : IsMildSolution d σ hσ ((s₀ + (q : ℝ)) - s₀) (fun τ ↦ v (s₀ + τ)) := by
        simpa [v, add_sub_cancel_left] using hm
      exact isMildSolution_shift_iff.mp hm'
    have hnull := cor_solnNotTooSmooth hd hσ hs hs_hi hlam_gt hlam_lt hδ0 hδ_lt h2lamδ hτ hη₀
      hη₁ hη₂ hη₂_lt hsmall (M₁ := M₁) hM₀ hk₀ hs₀ (by linarith [hq.1]) hv_mild
    have hsub : {t ∈ Set.Icc (0 : ℝ) q | nseFlow d σ hσ t u₀ ∈
        goodSetMk0 d hd σ s hs (by linarith : s + 1 ≤ σ) lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀} ⊆
        (fun t : ℝ ↦ s₀ + t) ⁻¹'
          goodTimes d hd σ s hs (by linarith : s + 1 ≤ σ) lam η₀ η₁ η₂ s₀ (s₀ + q) M₀ M₁ k₀ v := by
      intro t ⟨ht, htg⟩
      rw [Set.mem_preimage, goodTimes_def]
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
        by simpa [v, add_sub_cancel_left] using htg⟩
    refine measure_mono_null hsub ?_
    rwa [MeasureTheory.measure_preimage_add]
  · have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ⟨_, htwp, _⟩ ↦
      hu₀ (isDivFree_of_mem_WPSet htwp)
    rw [hemp, measure_empty]

private theorem singularity_lintegral_Mk0_eq_zero {d : ℕ} (hd : 2 ≤ d) {σ s : ℝ}
    (hσ : (d : ℝ) / 2 + 6 < σ) (hs : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6)
    {lam δ τ η₀ η₁ η₂ : ℝ} (hlam_gt : lam₀_localTheory < lam) (hlam_lt : lam < 2)
    (hδ0 : 0 < δ) (hδ_lt : δ < δ₀_localTheory) (h2lamδ : 2 - lam < δ)
    (hτ : 0 < τ) (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₂_lt : η₂ < η_localTheory)
    (hsmall : 2 * τ + η₀ + 2 * η₁ + 2 * η₂ < (2 - lam) / 4)
    {M₀ M₁ k₀ : ℕ} (hM₀ : 1 ≤ M₀) (hk₀ : 1 ≤ k₀) (s₀ : ℝ) (hs₀ : 0 ≤ s₀) (N : ℕ)
    (ν₀ : Measure (Hdot d σ)) [IsFiniteMeasure ν₀] :
    ∫⁻ t in Set.Ioo (0 : ℝ) N,
        ((ν₀.restrict (WPSet d σ hσ t)).map (nseFlow d σ hσ t))
          (goodSetMk0 d hd σ s hs (by linarith : s + 1 ≤ σ) lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀) =
      0 := by
  classical
  have hsσ : s + 1 ≤ σ := by linarith
  let E : Set (ℝ × Hdot d σ) := (Set.Ioo (0 : ℝ) N ×ˢ Set.univ) ∩
    goodEventMk0Hdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀
  have hE_meas : MeasurableSet E := (measurableSet_Ioo.prod MeasurableSet.univ).inter
    (measurableSet_goodEventMk0Hdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀)
  let f : ℝ → Hdot d σ → ℝ≥0∞ := fun t u₀ ↦ E.indicator (fun _ ↦ 1) (t, u₀)
  have hf_meas : Measurable (Function.uncurry f) := measurable_const.indicator hE_meas
  have hlhs : ∫⁻ t in Set.Ioo (0 : ℝ) N,
        ((ν₀.restrict (WPSet d σ hσ t)).map (nseFlow d σ hσ t))
          (goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀) =
      ∫⁻ t : ℝ, ∫⁻ u₀ : Hdot d σ, f t u₀ ∂ν₀ ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) N
    · rw [Set.indicator_of_mem ht,
        Measure.map_apply (measurable_nseFlow hσ t)
          (measurableSet_goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀),
        Measure.restrict_apply ((measurable_nseFlow hσ t)
          (measurableSet_goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀))]
      have hpre : nseFlow d σ hσ t ⁻¹'
            goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀ ∩ WPSet d σ hσ t =
          Prod.mk t ⁻¹' E := by
        ext u₀
        simp [E, goodEventMk0Hdot_def, ht, ht.1, and_comm]
      rw [hpre, ← lintegral_indicator_one (measurable_prodMk_left hE_meas)]
      refine lintegral_congr fun u₀ ↦ ?_
      simp [f, Set.indicator_apply]
    · rw [Set.indicator_of_notMem ht]
      symm
      refine lintegral_eq_zero_iff' (hf_meas.comp measurable_prodMk_left).aemeasurable |>.mpr ?_
      have hnt : ¬(0 < t ∧ t < (N : ℝ)) := ht
      exact Eventually.of_forall fun u₀ ↦ by simp [f, E, Set.indicator_apply, hnt]
  rw [hlhs, MeasureTheory.lintegral_lintegral_swap hf_meas.aemeasurable]
  refine lintegral_eq_zero_iff' (by fun_prop) |>.mpr (Eventually.of_forall fun u₀ ↦ ?_)
  have hslice_meas : MeasurableSet ((fun t : ℝ ↦ (t, u₀)) ⁻¹' E) :=
    measurable_prodMk_right hE_meas
  have hslice_eq : (fun t : ℝ ↦ f t u₀) =
      ((fun t : ℝ ↦ (t, u₀)) ⁻¹' E).indicator 1 := by
    funext t; simp [f, Set.indicator_apply]
  simp only [Pi.zero_apply]
  rw [hslice_eq, lintegral_indicator_one hslice_meas]
  have hsub_null : (fun t : ℝ ↦ (t, u₀)) ⁻¹' E = {t ∈ Set.Ioo (0 : ℝ) N | u₀ ∈ WPSet d σ hσ t ∧
      nseFlow d σ hσ t u₀ ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo,
      Set.mem_univ, and_true, E, goodEventMk0Hdot_def]
    tauto
  rw [hsub_null]
  exact singularity_slice_null hd hσ hs hs_hi hlam_gt hlam_lt hδ0 hδ_lt h2lamδ hτ hη₀ hη₁ hη₂
    hη₂_lt hsmall hM₀ hk₀ s₀ hs₀ N u₀

/-- Generalized version of Theorem 1.1 for arbitrary finite Borel
initial measures $\nu_0$ on $\dot{H}^\sigma(\mathbb{T}^d)$:
for every $s_0 \ge 0$, $(\Phi_t)_\#(\mathbf{1}_{\mathrm{WP}(t)} \nu_0) \perp \mu_{s_0 + t}$ for
Lebesgue-a.e. $t > 0$. -/
theorem singularity_of_isFiniteMeasure {d : ℕ} (hd : 2 ≤ d) {α σ : ℝ}
    (hσ_lo : (d : ℝ) / 2 + 6 < σ) (hσ_hi : σ < α - (d : ℝ) / 2)
    (ν₀ : Measure (Hdot d σ)) [IsFiniteMeasure ν₀] {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    volume {t : ℝ | 0 < t ∧
      ¬ (((ν₀.restrict (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t)) ⟂ₘ
        ((gaussianMeasureHdot d α σ (by linarith)).map (heatSemigroup (s₀ + t))))} = 0 := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  set s : ℝ := σ - 6
  have hs : (d : ℝ) / 2 < s := by dsimp [s]; linarith
  have hs_hi : s ≤ σ - 6 := by dsimp [s]; rfl
  have hsσ : s + 1 ≤ σ := by dsimp [s]; linarith
  obtain ⟨lam, δ, τ, η₀, η₁, η₂, hlam1, hlam_gt, hlam_lt, hδ0, hδ_lt, h2lamδ, hτ, hη₀, hη₁,
    η₂_val⟩ := exists_sing_exponents
  obtain ⟨hη₂, hη₂_lt, hsmall⟩ := η₂_val
  have hcov : {t : ℝ | 0 < t ∧
      ¬ (((ν₀.restrict (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t)) ⟂ₘ
        ((gaussianMeasureHdot d α σ (by linarith)).map (heatSemigroup (s₀ + t))))} ⊆
      ⋃ (N : ℕ) (M₀ : ℕ) (_ : 1 ≤ M₀) (M₁ : ℕ) (k₀ : ℕ) (_ : 1 ≤ k₀),
        {t ∈ Set.Ioo (0 : ℝ) N |
          ((ν₀.restrict (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t))
            (goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀) ≠ 0} := by
    intro t ⟨ht, hnot⟩
    have hμ_pos : 0 < s₀ + t := add_pos_of_nonneg_of_pos hs₀ ht
    have hG_meas := measurableSet_goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t)
    have hμG : ((gaussianMeasureHdot d α σ (by linarith)).map (heatSemigroup (s₀ + t)))
        (goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t)) = 1 := by
      rw [map_heatSemigroup_gaussianMeasureHdot _ hμ_pos]
      exact prop_gaussian hd α σ s lam η₀ η₁ η₂ (s₀ + t) hs hsσ hlam1 hlam_lt hη₀ hη₁ hη₂ hμ_pos
    have hμGc : ((gaussianMeasureHdot d α σ (by linarith)).map (heatSemigroup (s₀ + t)))
        (goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t))ᶜ = 0 := by
      have : IsProbabilityMeasure
          ((gaussianMeasureHdot d α σ (by linarith)).map (heatSemigroup (s₀ + t))) := by
        rw [map_heatSemigroup_gaussianMeasureHdot _ hμ_pos]; infer_instance
      exact (prob_compl_eq_zero_iff hG_meas).mpr hμG
    have hνG_ne : ((ν₀.restrict (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t))
        (goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t)) ≠ 0 := fun h0 ↦
      hnot (Measure.MutuallySingular.mk h0 hμGc (by rw [Set.union_compl_self]))
    rw [goodSet_eq_iUnion_goodSetMk0] at hνG_ne
    have hex : ∃ M₀ M₁ k₀ : ℕ, 1 ≤ M₀ ∧ 1 ≤ k₀ ∧
        ((ν₀.restrict (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t))
          (goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀) ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hνG_ne
      exact measure_iUnion_null fun M₀ ↦ measure_iUnion_null fun hM₀ ↦
        measure_iUnion_null fun M₁ ↦ measure_iUnion_null fun k₀ ↦
          measure_iUnion_null fun hk₀ ↦ hnone M₀ M₁ k₀ hM₀ hk₀
    obtain ⟨M₀, M₁, k₀, hM₀, hk₀, hne⟩ := hex
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨M₀, Set.mem_iUnion.mpr ⟨hM₀,
      Set.mem_iUnion.mpr ⟨M₁, Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr
        ⟨hk₀, ⟨⟨ht, hN⟩, hne⟩⟩⟩⟩⟩⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun N ↦ measure_iUnion_null fun M₀ ↦
    measure_iUnion_null fun hM₀ ↦ measure_iUnion_null fun M₁ ↦ measure_iUnion_null fun k₀ ↦
      measure_iUnion_null fun hk₀ ↦ ?_)
  have hlint := singularity_lintegral_Mk0_eq_zero hd hσ_lo hs hs_hi hlam_gt hlam_lt hδ0 hδ_lt
    h2lamδ hτ hη₀ hη₁ hη₂ hη₂_lt hsmall (M₁ := M₁) hM₀ hk₀ s₀ hs₀ N ν₀
  have hmeas : AEMeasurable (fun t : ℝ ↦
      ((ν₀.restrict (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t))
        (goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀)) volume :=
    (measurable_flowMeasure_goodSetMk0 hd hσ_lo s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀ ν₀).aemeasurable
  have hae := (setLIntegral_eq_zero_iff' measurableSet_Ioo hmeas.restrict).mp hlint
  rw [ae_iff] at hae
  exact measure_mono_null
    (fun t ht ↦ by simp only [Set.mem_ofPred_eq, not_forall]; exact ⟨ht.1, ht.2⟩) hae

/-- Theorem 1.1: for $\frac{d}{2} + 6 < \sigma < \alpha - \frac{d}{2}$
(so $\alpha > d + 6$), any Borel probability measure $\nu_0$ on $\dot{H}^\sigma(\mathbb{T}^d)$,
and every $s_0 \ge 0$, the set $\{ t > 0 : (\Phi_t)_\#(\mathbf{1}_{\mathrm{WP}(t)}\nu_0)
\not\perp \mu_{s_0 + t} \}$ has Lebesgue measure zero. -/
theorem thm_main_precise {d : ℕ} (hd : 2 ≤ d) {α σ : ℝ}
    (hσ_lo : (d : ℝ) / 2 + 6 < σ) (hσ_hi : σ < α - (d : ℝ) / 2)
    (ν₀ : Measure (Hdot d σ)) [IsProbabilityMeasure ν₀] {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    volume {t : ℝ | 0 < t ∧
      ¬ (((ν₀.restrict (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t)) ⟂ₘ
        ((gaussianMeasureHdot d α σ (by linarith)).map (heatSemigroup (s₀ + t))))} = 0 :=
  singularity_of_isFiniteMeasure hd hσ_lo hσ_hi ν₀ hs₀

/-- Distributional version of Theorem 1.1 on
$\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ with respect to `heatGaussianMeasureDist`. -/
theorem thm_main_precise_dist {d : ℕ} (hd : 2 ≤ d) {α σ : ℝ}
    (hσ_lo : (d : ℝ) / 2 + 6 < σ) (hσ_hi : σ < α - (d : ℝ) / 2)
    (ν₀ : Measure (Hdot d σ)) [IsProbabilityMeasure ν₀] {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    volume {t : ℝ | 0 < t ∧
      ¬ ((((ν₀.restrict (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t)).map Hdot.toDist) ⟂ₘ
        heatGaussianMeasureDist d α (by linarith [Nat.cast_nonneg (α := ℝ) d]) (s₀ + t))} = 0 := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  refine measure_mono_null (t := {t : ℝ | 0 < t ∧
      ¬ (((ν₀.restrict (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t)) ⟂ₘ
        ((gaussianMeasureHdot d α σ (by linarith)).map (heatSemigroup (s₀ + t))))})
    (fun t ⟨ht, hnot⟩ ↦ ⟨ht, fun hms ↦ ?_⟩)
    (thm_main_precise hd hσ_lo hσ_hi ν₀ hs₀)
  apply hnot
  have hμ_pos : 0 < s₀ + t := add_pos_of_nonneg_of_pos hs₀ ht
  have hμ_eq : ((gaussianMeasureHdot d α σ (by linarith)).map (heatSemigroup (s₀ + t))).map
      Hdot.toDist = heatGaussianMeasureDist d α (by linarith) (s₀ + t) := by
    rw [map_heatSemigroup_gaussianMeasureHdot _ hμ_pos]
    exact map_toDist_heatGaussianMeasureHdot _ hμ_pos
  rw [← hμ_eq]
  exact Hdot.measurableEmbedding_toDist.mutuallySingular_map hms

/-! ### 2. Countability of Jump Times (`lem:J countable`) -/

/-- Set $\mathscr{J}(u_0)$ of times $t > 0$ where $\tilde\Phi$ cannot be represented by $\Phi$ on
any $[s, t]$ ($0 < s < t$) yet extends via $\Phi$ on some $(t, r)$. -/
def jumpTimes (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d) (u₀ : PeriodicVecDist d) : Set ℝ :=
  {t : ℝ | 0 < t ∧
    (∀ s : ℝ, 0 < s → s < t → tildePhi s u₀ ∉ WPSetDist d σ hσ (t - s)) ∧
    ∃ r : ℝ, t < r ∧ ∀ s : ℝ, t < s → s < r → tildePhi s u₀ ∈ WPSetDist d σ hσ (r - s)}

theorem jumpTimes_def (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d) (u₀ : PeriodicVecDist d) :
    jumpTimes d σ hσ tildePhi u₀ = {t : ℝ | 0 < t ∧
      (∀ s : ℝ, 0 < s → s < t → tildePhi s u₀ ∉ WPSetDist d σ hσ (t - s)) ∧
      ∃ r : ℝ, t < r ∧ ∀ s : ℝ, t < s → s < r → tildePhi s u₀ ∈ WPSetDist d σ hσ (r - s)} := by
  rw [jumpTimes]

private theorem wpsetDist_mono {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : WPSetDist d σ hσ t ⊆ WPSetDist d σ hσ s := by
  rw [WPSetDist_def, WPSetDist_def]
  exact Set.image_mono (WPSet_mono hs hst)

/-- First claim of Lemma 5.3: $\mathscr{J}(u_0)$ is countable. -/
theorem lem_J_countable_countable (d : ℕ) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d) (u₀ : PeriodicVecDist d) :
    (jumpTimes d σ hσ tildePhi u₀).Countable := by
  classical
  have hq_ex : ∀ t : jumpTimes d σ hσ tildePhi u₀,
      ∃ q : ℚ, (t : ℝ) < (q : ℝ) ∧
        ∀ s : ℝ, (t : ℝ) < s → s < (q : ℝ) → tildePhi s u₀ ∈ WPSetDist d σ hσ ((q : ℝ) - s) := by
    rintro ⟨t, _, _, r, htr, hr⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn htr
    exact ⟨q, hq1, fun s hts hsq ↦
      wpsetDist_mono (sub_nonneg.mpr hsq.le) (by linarith) (hr s hts (hsq.trans hq2))⟩
  let ι : jumpTimes d σ hσ tildePhi u₀ → ℚ := fun t ↦ (hq_ex t).choose
  have hinj : Function.Injective ι := fun t₁ t₂ heq ↦ by
    have h₁ := (hq_ex t₁).choose_spec
    have h₂ := (hq_ex t₂).choose_spec
    rcases lt_trichotomy (t₁ : ℝ) (t₂ : ℝ) with hlt | he | hgt
    · let s : ℝ := ((t₁ : ℝ) + (t₂ : ℝ)) / 2
      have hts₁ : (t₁ : ℝ) < s := by dsimp [s]; linarith
      have hst₂ : s < (t₂ : ℝ) := by dsimp [s]; linarith
      have hsq₁ : s < (ι t₁ : ℝ) := hst₂.trans (heq ▸ h₂.1)
      have hs_mem : tildePhi s u₀ ∈ WPSetDist d σ hσ ((ι t₁ : ℝ) - s) := h₁.2 s hts₁ hsq₁
      have heqR : (ι t₁ : ℝ) = (ι t₂ : ℝ) := congrArg (fun x : ℚ ↦ (x : ℝ)) heq
      have hs_mem' : tildePhi s u₀ ∈ WPSetDist d σ hσ ((t₂ : ℝ) - s) :=
        wpsetDist_mono (sub_nonneg.mpr hst₂.le) (by linarith [h₂.1, heqR]) hs_mem
      exact False.elim (t₂.2.2.1 s (t₁.2.1.trans hts₁) hst₂ hs_mem')
    · exact Subtype.ext he
    · let s : ℝ := ((t₂ : ℝ) + (t₁ : ℝ)) / 2
      have hts₂ : (t₂ : ℝ) < s := by dsimp [s]; linarith
      have hst₁ : s < (t₁ : ℝ) := by dsimp [s]; linarith
      have hsq₂ : s < (ι t₂ : ℝ) := hst₁.trans (heq.symm ▸ h₁.1)
      have hs_mem : tildePhi s u₀ ∈ WPSetDist d σ hσ ((ι t₂ : ℝ) - s) := h₂.2 s hts₂ hsq₂
      have heqR : (ι t₂ : ℝ) = (ι t₁ : ℝ) := congrArg (fun x : ℚ ↦ (x : ℝ)) heq.symm
      have hs_mem' : tildePhi s u₀ ∈ WPSetDist d σ hσ ((t₁ : ℝ) - s) :=
        wpsetDist_mono (sub_nonneg.mpr hst₁.le) (by linarith [h₁.1, heqR]) hs_mem
      exact False.elim (t₁.2.2.1 s (t₂.2.1.trans hts₂) hst₁ hs_mem')
  exact hinj.countable

/-- Second claim of Lemma 5.3: if $t > 0$, $\tilde\Phi_t(u_0) \in
\dot{H}^\sigma \cap \mathscr{E}$, and $\tilde\Phi_s(u_0) \notin \mathrm{WP}(t - s)$ for all
$s \in (0, t)$, then $t \in \mathscr{J}(u_0)$. -/
theorem lem_J_countable_mem {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    {cE : Set (PeriodicVecDist d)} (hcE_div : ∀ T ∈ cE, IsDivFreeDist T)
    {tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d}
    (htilde_mem : ∀ t : ℝ, 0 ≤ t → ∀ u₀ ∈ cE, tildePhi t u₀ ∈ cE)
    (hcons : ∀ (s r : ℝ), 0 ≤ s → 0 < r → ∀ u₀ ∈ cE, tildePhi s u₀ ∈ WPSetDist d σ hσ r →
      tildePhi (s + r) u₀ = Hdot.toDist (nseFlow d σ hσ r (toHdotOrZero d σ (tildePhi s u₀))))
    {u₀ : PeriodicVecDist d} (hu₀ : u₀ ∈ cE) {t : ℝ} (ht : 0 < t)
    (ht_sob : tildePhi t u₀ ∈ Set.range (Hdot.toDist (d := d) (s := σ)))
    (hnot : ∀ s : ℝ, 0 < s → s < t → tildePhi s u₀ ∉ WPSetDist d σ hσ (t - s)) :
    t ∈ jumpTimes d σ hσ tildePhi u₀ := by
  let v : Hdot d σ := toHdotOrZero d σ (tildePhi t u₀)
  have hv_dist : Hdot.toDist v = tildePhi t u₀ := toDist_toHdotOrZero ht_sob
  have hv_div : IsDivFree v :=
    isDivFree_iff_isDivFreeDist.mpr (hv_dist ▸ hcE_div _ (htilde_mem t ht.le u₀ hu₀))
  have hTpos : 0 < maxExistTime d σ hσ v := zero_lt_maxExistTime hv_div
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < maxExistTime d σ hσ v := by
    rcases eq_or_lt_of_le (le_top : maxExistTime d σ hσ v ≤ ⊤) with htop | hfin
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · have htr : 0 < (maxExistTime d σ hσ v).toReal :=
        ENNReal.toReal_pos hTpos.ne' hfin.ne
      refine ⟨(maxExistTime d σ hσ v).toReal / 2, half_pos htr, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff htr).mpr (by linarith)
  refine ⟨ht, hnot, t + δ, by linarith, fun s hts hsr ↦ ?_⟩
  have hst_pos : 0 < s - t := sub_pos.mpr hts
  have hrs_pos : 0 < (t + δ) - s := sub_pos.mpr hsr
  have hv_δ : v ∈ WPSet d σ hσ δ :=
    (mem_WPSet_iff_ofReal_lt_maxExistTime hδ_pos.le).mpr hδ_lt
  have hv_add : v ∈ WPSet d σ hσ ((s - t) + ((t + δ) - s)) := by
    simpa [show (s - t) + ((t + δ) - s) = δ by ring] using hv_δ
  have hv_st := (mem_WPSet_add_iff hst_pos.le hrs_pos.le v).mp hv_add
  have ht_wp : tildePhi t u₀ ∈ WPSetDist d σ hσ (s - t) :=
    hv_dist ▸ toDist_mem_WPSetDist_iff.mpr hv_st.1
  have hs_eq := hcons t (s - t) ht.le hst_pos u₀ hu₀ ht_wp
  rw [add_sub_cancel] at hs_eq
  rw [hs_eq, ← hv_dist, toHdotOrZero_toDist]
  exact toDist_mem_WPSetDist_iff.mpr hv_st.2

/-- Lemma 5.3: $\mathscr{J}(u_0)$ is countable, and any $t > 0$
with $\tilde\Phi_t(u_0) \in \dot{H}^\sigma$ and $\tilde\Phi_s(u_0) \notin \mathrm{WP}(t - s)$
for all $s \in (0, t)$ lies in $\mathscr{J}(u_0)$. -/
theorem lem_J_countable {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    {cE : Set (PeriodicVecDist d)} (hcE_div : ∀ T ∈ cE, IsDivFreeDist T)
    {tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d}
    (htilde_mem : ∀ t : ℝ, 0 ≤ t → ∀ u₀ ∈ cE, tildePhi t u₀ ∈ cE)
    (hcons : ∀ (s r : ℝ), 0 ≤ s → 0 < r → ∀ u₀ ∈ cE, tildePhi s u₀ ∈ WPSetDist d σ hσ r →
      tildePhi (s + r) u₀ = Hdot.toDist (nseFlow d σ hσ r (toHdotOrZero d σ (tildePhi s u₀))))
    (u₀ : PeriodicVecDist d) (hu₀ : u₀ ∈ cE) :
    (jumpTimes d σ hσ tildePhi u₀).Countable ∧
      ∀ t : ℝ, 0 < t → tildePhi t u₀ ∈ Set.range (Hdot.toDist (d := d) (s := σ)) →
        (∀ s : ℝ, 0 < s → s < t → tildePhi s u₀ ∉ WPSetDist d σ hσ (t - s)) →
        t ∈ jumpTimes d σ hσ tildePhi u₀ :=
  ⟨lem_J_countable_countable d σ hσ tildePhi u₀,
    fun _ ht ht_sob hnot ↦
      lem_J_countable_mem hcE_div htilde_mem hcons hu₀ ht ht_sob hnot⟩

/-! ### 3. Flow Extension Singularity (`cor:extension`) -/

private def extSmoothPre {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (cE : Set (PeriodicVecDist d)) (tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d)
    (s t : ℝ) : Set (PeriodicVecDist d) :=
  {u₀ ∈ cE | tildePhi s u₀ ∈ WPSetDist d σ hσ (t - s)}

private def extRegSet {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (cE : Set (PeriodicVecDist d)) (tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d)
    (t : ℝ) : Set (PeriodicVecDist d) :=
  ⋃ (s : ℚ) (_ : 0 < (s : ℝ) ∧ (s : ℝ) < t), extSmoothPre hσ cE tildePhi s t

private theorem measurableSet_extSmoothPre {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    {cE : Set (PeriodicVecDist d)} (hcE_meas : MeasurableSet cE)
    {tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d}
    {s : ℝ} (hmeas : Measurable (fun x : cE ↦ tildePhi s x.1)) (t : ℝ) :
    MeasurableSet (extSmoothPre hσ cE tildePhi s t) := by
  have heq : extSmoothPre hσ cE tildePhi s t =
      Subtype.val '' ((fun x : cE ↦ tildePhi s x.1) ⁻¹' WPSetDist d σ hσ (t - s)) := by
    ext u₀; simp [extSmoothPre, Subtype.exists, and_comm]
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hcE_meas).measurableSet_image.mpr
    ((measurableSet_WPSetDist hσ (t - s)).preimage hmeas)

private theorem measurableSet_extRegSet {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    {cE : Set (PeriodicVecDist d)} (hcE_meas : MeasurableSet cE)
    {tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d}
    (htilde_meas : ∀ t : ℝ, 0 ≤ t → Measurable (fun x : cE ↦ tildePhi t x.1)) (t : ℝ) :
    MeasurableSet (extRegSet hσ cE tildePhi t) :=
  MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun hst ↦
    measurableSet_extSmoothPre hcE_meas (htilde_meas s hst.1.le) t

private theorem extSmoothPre_mono_left {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    {cE : Set (PeriodicVecDist d)} {tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d}
    (hcons : ∀ (s r : ℝ), 0 ≤ s → 0 < r → ∀ u₀ ∈ cE, tildePhi s u₀ ∈ WPSetDist d σ hσ r →
      tildePhi (s + r) u₀ = Hdot.toDist (nseFlow d σ hσ r (toHdotOrZero d σ (tildePhi s u₀))))
    {s s' t : ℝ} (hs : 0 ≤ s) (hss' : s ≤ s') (hs't : s' < t) :
    extSmoothPre hσ cE tildePhi s t ⊆ extSmoothPre hσ cE tildePhi s' t := by
  intro u₀ ⟨hu₀, hmem⟩
  rcases eq_or_lt_of_le hss' with rfl | hlt
  · exact ⟨hu₀, hmem⟩
  · have hr_pos : 0 < s' - s := sub_pos.mpr hlt
    have hts'_pos : 0 < t - s' := sub_pos.mpr hs't
    rw [WPSetDist_def] at hmem
    obtain ⟨v, hv_wp, hv_eq⟩ := hmem
    have hv_add : v ∈ WPSet d σ hσ ((s' - s) + (t - s')) := by
      simpa [show (s' - s) + (t - s') = t - s by ring] using hv_wp
    have hv_split := (mem_WPSet_add_iff hr_pos.le hts'_pos.le v).mp hv_add
    have hmem_r : tildePhi s u₀ ∈ WPSetDist d σ hσ (s' - s) :=
      hv_eq ▸ toDist_mem_WPSetDist_iff.mpr hv_split.1
    have hs'_eq := hcons s (s' - s) hs hr_pos u₀ hu₀ hmem_r
    rw [add_sub_cancel] at hs'_eq
    refine ⟨hu₀, ?_⟩
    rw [hs'_eq, ← hv_eq, toHdotOrZero_toDist]
    exact toDist_mem_WPSetDist_iff.mpr hv_split.2

private theorem extSmoothPre_eq_iUnion_rat {d : ℕ} {σ : ℝ} {hσ : (d : ℝ) / 2 + 6 < σ}
    (cE : Set (PeriodicVecDist d)) (tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d)
    {s t : ℝ} (hst : s < t) :
    extSmoothPre hσ cE tildePhi s t =
      ⋃ (q : ℚ) (_ : t < (q : ℝ)), extSmoothPre hσ cE tildePhi s q := by
  ext u₀; refine ⟨fun ⟨hu₀, hmem⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rw [WPSetDist_def] at hmem
    obtain ⟨v, hv_wp, hv_eq⟩ := hmem
    have hts_pos : 0 < t - s := sub_pos.mpr hst
    let w : Hdot d σ := nseFlow d σ hσ (t - s) v
    have hw_div : IsDivFree w := isDivFree_nseFlow (t - s) v
    have hw_pos : 0 < maxExistTime d σ hσ w := zero_lt_maxExistTime hw_div
    obtain ⟨q, hqt, hq_wp⟩ : ∃ q : ℚ, t < (q : ℝ) ∧ w ∈ WPSet d σ hσ ((q : ℝ) - t) := by
      rcases eq_or_lt_of_le (le_top : maxExistTime d σ hσ w ≤ ⊤) with htop | hfin
      · obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_one t)
        exact ⟨q, hq1, (mem_WPSet_iff_ofReal_lt_maxExistTime (sub_pos.mpr hq1).le).mpr
          (htop ▸ ENNReal.ofReal_lt_top)⟩
      · have htr : t < t + (maxExistTime d σ hσ w).toReal := by
          linarith [ENNReal.toReal_pos hw_pos.ne' hfin.ne]
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn htr
        refine ⟨q, hq1, (mem_WPSet_iff_ofReal_lt_maxExistTime (sub_pos.mpr hq1).le).mpr ?_⟩
        rw [← ENNReal.ofReal_toReal hfin.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hw_pos.ne' hfin.ne)).mpr
          (by linarith)
    have hv_q : v ∈ WPSet d σ hσ ((q : ℝ) - s) := by
      rw [show (q : ℝ) - s = (t - s) + ((q : ℝ) - t) by ring]
      exact (mem_WPSet_add_iff hts_pos.le (sub_pos.mpr hqt).le v).mpr ⟨hv_wp, hq_wp⟩
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr
      ⟨hqt, hu₀, hv_eq ▸ toDist_mem_WPSetDist_iff.mpr hv_q⟩⟩
  · obtain ⟨q, hqt, hu₀, hmemq⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨hu₀, wpsetDist_mono (sub_pos.mpr hst).le (by linarith) hmemq⟩

private theorem measurable_piecewise_of_subtype {d : ℕ} {cE : Set (PeriodicVecDist d)}
    [DecidablePred (· ∈ cE)]
    (hcE_meas : MeasurableSet cE) {f : PeriodicVecDist d → PeriodicVecDist d}
    (hf : Measurable (fun x : cE ↦ f x.1)) : Measurable (cE.piecewise f 0) := by
  classical
  intro B hB
  have himg : MeasurableSet (Subtype.val '' ((fun x : cE ↦ f x.1) ⁻¹' B)) :=
    (MeasurableEmbedding.subtype_coe hcE_meas).measurableSet_image.mpr (hf hB)
  have hpre : cE.piecewise f 0 ⁻¹' B =
      (Subtype.val '' ((fun x : cE ↦ f x.1) ⁻¹' B)) ∪
        (if (0 : PeriodicVecDist d) ∈ B then cEᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ cE <;> split_ifs with h0 <;> simp [hx, h0]
  rw [hpre]
  exact himg.union (by split_ifs; exacts [hcE_meas.compl, MeasurableSet.empty])

private theorem cor_extension_piecewise_slice {d : ℕ} (hd : 2 ≤ d) {α σ : ℝ}
    (hσ_lo : (d : ℝ) / 2 + 6 < σ) (hσ_hi : σ < α - (d : ℝ) / 2)
    {cE : Set (PeriodicVecDist d)} [DecidablePred (· ∈ cE)] (hcE_meas : MeasurableSet cE)
    {tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d}
    (htilde_meas : ∀ t : ℝ, 0 ≤ t → Measurable (fun x : cE ↦ tildePhi t x.1))
    (hcons : ∀ (s r : ℝ), 0 ≤ s → 0 < r → ∀ u₀ ∈ cE, tildePhi s u₀ ∈ WPSetDist d σ hσ_lo r →
      tildePhi (s + r) u₀ = Hdot.toDist (nseFlow d σ hσ_lo r (toHdotOrZero d σ (tildePhi s u₀))))
    (ν₀ : Measure (PeriodicVecDist d)) [IsProbabilityMeasure ν₀] (s : ℚ) (hs : 0 < (s : ℝ)) :
    volume {t : ℝ | (s : ℝ) < t ∧
      ¬ (((ν₀.restrict (extSmoothPre hσ_lo cE tildePhi s t)).map
          (cE.piecewise (tildePhi t) 0)) ⟂ₘ
        heatGaussianMeasureDist d α (by linarith [Nat.cast_nonneg (α := ℝ) d]) t)} = 0 := by
  classical
  let f_s : PeriodicVecDist d → PeriodicVecDist d := cE.piecewise (tildePhi s) 0
  have hf_s : Measurable f_s := measurable_piecewise_of_subtype hcE_meas (htilde_meas s hs.le)
  let g_s : PeriodicVecDist d → Hdot d σ := fun u₀ ↦ toHdotOrZero d σ (f_s u₀)
  have hg_s : Measurable g_s := (measurable_toHdotOrZero d σ).comp hf_s
  let D_s : Set (PeriodicVecDist d) :=
    cE ∩ tildePhi s ⁻¹' Set.range (Hdot.toDist (d := d) (s := σ))
  let ρ_s : Measure (Hdot d σ) := (ν₀.restrict D_s).map g_s
  have : IsFiniteMeasure ρ_s :=
    ⟨by
      rw [Measure.map_apply hg_s MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]
      exact measure_lt_top ν₀ D_s⟩
  have hsing := singularity_of_isFiniteMeasure hd hσ_lo hσ_hi ρ_s hs.le
  let N_s : Set ℝ := {r : ℝ | 0 < r ∧
    ¬ (((ρ_s.restrict (WPSet d σ hσ_lo r)).map (nseFlow d σ hσ_lo r)) ⟂ₘ
      ((gaussianMeasureHdot d α σ (by linarith)).map (heatSemigroup ((s : ℝ) + r))))}
  have hN_pre : volume ((fun t : ℝ ↦ t - (s : ℝ)) ⁻¹' N_s) = 0 := by
    rw [show (fun t : ℝ ↦ t - (s : ℝ)) = fun t : ℝ ↦ (-s : ℝ) + t by funext t; ring,
      MeasureTheory.measure_preimage_add]
    exact hsing
  refine measure_mono_null (fun t ⟨hst, hnot⟩ ↦ ?_) hN_pre
  have hr : 0 < t - (s : ℝ) := sub_pos.mpr hst
  refine ⟨hr, fun hms ↦ hnot ?_⟩
  have hms_dist := Hdot.measurableEmbedding_toDist.mutuallySingular_map hms
  have hμ_eq : ((gaussianMeasureHdot d α σ (by linarith)).map
      (heatSemigroup ((s : ℝ) + (t - (s : ℝ))))).map Hdot.toDist =
      heatGaussianMeasureDist d α (by linarith [Nat.cast_nonneg (α := ℝ) d]) t := by
    have hpos : 0 < (s : ℝ) + (t - (s : ℝ)) := by linarith
    rw [map_heatSemigroup_gaussianMeasureHdot _ hpos, map_toDist_heatGaussianMeasureHdot _ hpos,
      add_sub_cancel]
  have hν_eq : (((ρ_s.restrict (WPSet d σ hσ_lo (t - (s : ℝ)))).map
      (nseFlow d σ hσ_lo (t - (s : ℝ)))).map Hdot.toDist) =
      (ν₀.restrict (extSmoothPre hσ_lo cE tildePhi s t)).map
        (cE.piecewise (tildePhi t) 0) := by
    ext A hA
    have hm1 := measurableSet_WPSet hσ_lo (t - (s : ℝ))
    have hm2 := measurable_nseFlow hσ_lo (t - (s : ℝ))
    have hf_t := measurable_piecewise_of_subtype hcE_meas (htilde_meas t (hs.le.trans hst.le))
    rw [Measure.map_apply Hdot.continuous_toDist.measurable hA,
      Measure.map_apply hm2 (Hdot.continuous_toDist.measurable hA),
      Measure.restrict_apply (hm2 (Hdot.continuous_toDist.measurable hA)),
      Measure.map_apply hg_s ((hm2 (Hdot.continuous_toDist.measurable hA)).inter hm1),
      Measure.restrict_apply (hg_s ((hm2 (Hdot.continuous_toDist.measurable hA)).inter hm1)),
      Measure.map_apply hf_t hA, Measure.restrict_apply (hf_t hA)]
    congr 1; ext u₀
    simp only [Set.mem_inter_iff, Set.mem_preimage, D_s, extSmoothPre, g_s, f_s,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hwin, hflow⟩, hu₀, hrg⟩
      have hfs_eq : cE.piecewise (tildePhi s) 0 u₀ = tildePhi s u₀ :=
        Set.piecewise_eq_of_mem _ _ _ hu₀
      rw [hfs_eq] at hwin hflow
      have hwp_dist : tildePhi s u₀ ∈ WPSetDist d σ hσ_lo (t - (s : ℝ)) := by
        rw [← toDist_toHdotOrZero hrg]
        exact toDist_mem_WPSetDist_iff.mpr hflow
      refine ⟨?_, hu₀, hwp_dist⟩
      have ht_eq := hcons s (t - (s : ℝ)) hs.le hr u₀ hu₀ hwp_dist
      rw [add_sub_cancel] at ht_eq
      rwa [Set.piecewise_eq_of_mem _ _ _ hu₀, ht_eq]
    · rintro ⟨hA_ft, hu₀, hwp_dist⟩
      have hrg : tildePhi s u₀ ∈ Set.range (Hdot.toDist (d := d) (s := σ)) := by
        rw [WPSetDist_def] at hwp_dist
        obtain ⟨w, _, hw_eq⟩ := hwp_dist
        exact ⟨w, hw_eq⟩
      have hfs_eq : cE.piecewise (tildePhi s) 0 u₀ = tildePhi s u₀ :=
        Set.piecewise_eq_of_mem _ _ _ hu₀
      have hwin : toHdotOrZero d σ (cE.piecewise (tildePhi s) 0 u₀) ∈
          WPSet d σ hσ_lo (t - (s : ℝ)) := by
        rw [hfs_eq, ← toDist_mem_WPSetDist_iff (d := d) (σ := σ) (hσ := hσ_lo),
          toDist_toHdotOrZero hrg]
        exact hwp_dist
      have ht_eq := hcons s (t - (s : ℝ)) hs.le hr u₀ hu₀ hwp_dist
      rw [add_sub_cancel] at ht_eq
      rw [Set.piecewise_eq_of_mem _ _ _ hu₀, ht_eq, ← hfs_eq] at hA_ft
      exact ⟨⟨hA_ft, hwin⟩, hu₀, hrg⟩
  rwa [hν_eq, hμ_eq] at hms_dist

private theorem cor_extension_jump_ae_null {d : ℕ} {σ : ℝ} (hσ_lo : (d : ℝ) / 2 + 6 < σ)
    {cE : Set (PeriodicVecDist d)} (hcE_meas : MeasurableSet cE)
    (hcE_div : ∀ T ∈ cE, IsDivFreeDist T)
    {tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d}
    (htilde_mem : ∀ t : ℝ, 0 ≤ t → ∀ u₀ ∈ cE, tildePhi t u₀ ∈ cE)
    (htilde_meas : ∀ t : ℝ, 0 ≤ t → Measurable (fun x : cE ↦ tildePhi t x.1))
    (hcons : ∀ (s r : ℝ), 0 ≤ s → 0 < r → ∀ u₀ ∈ cE, tildePhi s u₀ ∈ WPSetDist d σ hσ_lo r →
      tildePhi (s + r) u₀ = Hdot.toDist (nseFlow d σ hσ_lo r (toHdotOrZero d σ (tildePhi s u₀))))
    (ν₀ : Measure (PeriodicVecDist d)) [IsProbabilityMeasure ν₀] :
    volume {t : ℝ | 0 < t ∧
      ν₀ ((cE ∩ tildePhi t ⁻¹' Set.range (Hdot.toDist (d := d) (s := σ))) \
        extRegSet hσ_lo cE tildePhi t) ≠ 0} = 0 := by
  let R_joint : Set (ℝ × PeriodicVecDist d) :=
    ⋃ (s : ℚ) (q : ℚ) (_ : 0 < (s : ℝ) ∧ s < q),
      Set.Ioo (s : ℝ) (q : ℝ) ×ˢ extSmoothPre hσ_lo cE tildePhi s q
  have hR_joint_meas : MeasurableSet R_joint :=
    MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hsq ↦
      measurableSet_Ioo.prod (measurableSet_extSmoothPre hcE_meas (htilde_meas s hsq.1.le) q)
  have hR_joint_iff : ∀ t u₀, (t, u₀) ∈ R_joint ↔ 0 < t ∧ u₀ ∈ extRegSet hσ_lo cE tildePhi t := by
    intro t u₀; constructor
    · intro hmem
      obtain ⟨s, q, ⟨hs0, hsq⟩, htsq, hu₀⟩ := by
        simpa only [R_joint, Set.mem_iUnion, Set.mem_prod, exists_prop] using hmem
      refine ⟨hs0.trans htsq.1, Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨⟨hs0, htsq.1⟩, ?_⟩⟩⟩
      exact ⟨hu₀.1, wpsetDist_mono (sub_pos.mpr htsq.1).le (by linarith [htsq.2]) hu₀.2⟩
    · rintro ⟨_, hreg⟩
      obtain ⟨s, ⟨hs0, hst⟩, hu₀⟩ := Set.mem_iUnion₂.mp hreg
      rw [extSmoothPre_eq_iUnion_rat cE tildePhi hst] at hu₀
      obtain ⟨q, hqt, hu₀q⟩ := Set.mem_iUnion₂.mp hu₀
      have hsq : s < q := Rat.cast_lt.mp (hst.trans hqt)
      exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr
        ⟨⟨hs0, hsq⟩, ⟨hst, hqt⟩, hu₀q⟩⟩⟩
  let B_q (q : ℚ) : Set (ℝ × PeriodicVecDist d) :=
    ((Set.Ioo (0 : ℝ) (q : ℝ)) ×ˢ Set.univ) ∩
      ⋂ (s : ℚ) (_ : 0 < (s : ℝ) ∧ (s : ℝ) < (q : ℝ)),
        ((Set.Ici (s : ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ extSmoothPre hσ_lo cE tildePhi s q))
  have hB_meas (q : ℚ) : MeasurableSet (B_q q) :=
    (measurableSet_Ioo.prod MeasurableSet.univ).inter
      (MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun hsq ↦
        (measurableSet_Ici.prod MeasurableSet.univ).union
          (MeasurableSet.univ.prod (measurableSet_extSmoothPre hcE_meas
            (htilde_meas s hsq.1.le) q)))
  let J_joint : Set (ℝ × PeriodicVecDist d) := (⋃ (q : ℚ) (_ : 0 < (q : ℝ)), B_q q) \ R_joint
  have hJ_meas : MeasurableSet J_joint :=
    (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ hB_meas q).diff hR_joint_meas
  have hJ_sub : ∀ t u₀, (t, u₀) ∈ J_joint → t ∈ jumpTimes d σ hσ_lo tildePhi u₀ := by
    intro t u₀ ⟨hB, hnR⟩
    obtain ⟨q, hq0, ⟨ht0, htq⟩, hfor⟩ := by
      simpa only [B_q, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo,
        Set.mem_univ, and_true, Set.mem_iInter, exists_prop] using hB
    have hu₀_cE : u₀ ∈ cE := by
      obtain ⟨s, hts, hsq⟩ := exists_rat_btwn htq
      rcases hfor s ⟨ht0.trans hts, hsq⟩ with hge | hs_mem
      · exact absurd hts (not_lt.mpr hge.1)
      · exact hs_mem.2.1
    refine ⟨ht0, fun τ hτ0 hτt ↦ ?_, (q : ℝ), htq, fun τ htτ hτq ↦ ?_⟩
    · intro hwp
      obtain ⟨s, hτs, hst⟩ := exists_rat_btwn hτt
      have hs_mem := extSmoothPre_mono_left hcons hτ0.le hτs.le hst ⟨hu₀_cE, hwp⟩
      exact hnR ((hR_joint_iff t u₀).mpr
        ⟨ht0, Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨⟨hτ0.trans hτs, hst⟩, hs_mem⟩⟩⟩)
    · obtain ⟨s, hts, hsτ⟩ := exists_rat_btwn htτ
      rcases hfor s ⟨ht0.trans hts, hsτ.trans hτq⟩ with hge | hs_mem
      · exact absurd hts (not_lt.mpr hge.1)
      · exact (extSmoothPre_mono_left hcons (ht0.trans hts).le hsτ.le hτq hs_mem.2).2
  have hS_sub_J : ∀ t : ℝ, 0 < t →
      (cE ∩ tildePhi t ⁻¹' Set.range (Hdot.toDist (d := d) (s := σ))) \
        extRegSet hσ_lo cE tildePhi t ⊆ {u₀ : PeriodicVecDist d | (t, u₀) ∈ J_joint} := by
    intro t ht u₀ ⟨⟨hu₀, ht_sob⟩, hnR⟩
    have hnot : ∀ τ : ℝ, 0 < τ → τ < t → tildePhi τ u₀ ∉ WPSetDist d σ hσ_lo (t - τ) := by
      intro τ hτ0 hτt hwp
      obtain ⟨s, hτs, hst⟩ := exists_rat_btwn hτt
      have hs_mem := extSmoothPre_mono_left hcons hτ0.le hτs.le hst ⟨hu₀, hwp⟩
      exact hnR (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨⟨hτ0.trans hτs, hst⟩, hs_mem⟩⟩)
    have hjt := lem_J_countable_mem hcE_div htilde_mem hcons hu₀ ht ht_sob hnot
    obtain ⟨_, _, r, htr, hr⟩ := hjt
    obtain ⟨q, htq, hqr⟩ := exists_rat_btwn htr
    refine ⟨?_, fun hR ↦ hnR ((hR_joint_iff t u₀).mp hR).2⟩
    refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨ht.trans htq, ⟨⟨ht, htq⟩, trivial⟩, ?_⟩⟩
    simp only [Set.mem_iInter, Set.mem_union, Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true,
      true_and]
    intro s ⟨hs0, hsq⟩
    rcases le_or_gt (s : ℝ) t with hst | hts
    · exact Or.inl hst
    · exact Or.inr ⟨hu₀, wpsetDist_mono (sub_pos.mpr hsq).le (by linarith)
        (hr s hts (hsq.trans hqr))⟩
  let g : ℝ → PeriodicVecDist d → ℝ≥0∞ := fun t u₀ ↦ J_joint.indicator (fun _ ↦ 1) (t, u₀)
  have hg_meas : Measurable (Function.uncurry g) := measurable_const.indicator hJ_meas
  have hnu_eq : (fun t : ℝ ↦ ν₀ {u₀ : PeriodicVecDist d | (t, u₀) ∈ J_joint}) =
      fun t : ℝ ↦ ∫⁻ u₀ : PeriodicVecDist d, g t u₀ ∂ν₀ := by
    funext t
    have hpre : {u₀ : PeriodicVecDist d | (t, u₀) ∈ J_joint} = Prod.mk t ⁻¹' J_joint := rfl
    rw [hpre, ← lintegral_indicator_one (measurable_prodMk_left hJ_meas)]
    refine lintegral_congr fun u₀ ↦ ?_
    by_cases h : (t, u₀) ∈ J_joint <;> simp [g, h]
  have hnu_meas : Measurable (fun t : ℝ ↦ ν₀ {u₀ : PeriodicVecDist d | (t, u₀) ∈ J_joint}) := by
    rw [hnu_eq]; exact hg_meas.lintegral_prod_right'
  have hton : ∫⁻ t : ℝ, ν₀ {u₀ : PeriodicVecDist d | (t, u₀) ∈ J_joint} ∂volume = 0 := by
    calc ∫⁻ t : ℝ, ν₀ {u₀ : PeriodicVecDist d | (t, u₀) ∈ J_joint} ∂volume
        = ∫⁻ t : ℝ, ∫⁻ u₀ : PeriodicVecDist d, g t u₀ ∂ν₀ ∂volume := by rw [hnu_eq]
      _ = ∫⁻ u₀ : PeriodicVecDist d, ∫⁻ t : ℝ, g t u₀ ∂volume ∂ν₀ :=
          MeasureTheory.lintegral_lintegral_swap hg_meas.aemeasurable
      _ = 0 := by
          refine lintegral_eq_zero_iff' hg_meas.lintegral_prod_left'.aemeasurable |>.mpr
            (Eventually.of_forall fun u₀ ↦ ?_)
          have hslice : (fun t : ℝ ↦ Function.uncurry g (t, u₀)) =
              ((fun t : ℝ ↦ (t, u₀)) ⁻¹' J_joint).indicator 1 := by
            funext t; by_cases h : (t, u₀) ∈ J_joint <;> simp [g, h]
          dsimp only; simp only [Pi.zero_apply]
          rw [hslice, lintegral_indicator_one (measurable_prodMk_right hJ_meas)]
          exact measure_mono_null (fun t ht ↦ hJ_sub t u₀ ht)
            ((lem_J_countable_countable d σ hσ_lo tildePhi u₀).measure_zero volume)
  have hae : ∀ᵐ t ∂volume, ν₀ {u₀ : PeriodicVecDist d | (t, u₀) ∈ J_joint} = 0 :=
    (lintegral_eq_zero_iff hnu_meas).mp hton
  rw [ae_iff] at hae
  refine measure_mono_null (fun t ⟨ht, hne⟩ ↦ fun h0 ↦ hne ?_) hae
  exact le_antisymm ((measure_mono (hS_sub_J t ht)).trans_eq h0) zero_le

/-- Corollary 1.2 for any Borel set $\mathscr{E} \subseteq
\mathscr{D}'(\mathbb{T}^d)$ of divergence-free distributions, any Borel semiflow extension
$\tilde\Phi_t \colon \mathscr{E} \to \mathscr{E}$ ($t \ge 0$) satisfying `\eqref{eqn:consistency}`
for $\frac{d}{2} + 6 < \sigma < \alpha - \frac{d}{2}$, and any Borel probability measure $\nu_0$
with $\nu_0(\mathscr{E}) = 1$, we have $(\tilde\Phi_t)_\# \nu_0 \perp \mu_t$ for Lebesgue-a.e.
$t > 0$. -/
theorem cor_extension_null {d : ℕ} (hd : 2 ≤ d) {α σ : ℝ}
    (hσ_lo : (d : ℝ) / 2 + 6 < σ) (hσ_hi : σ < α - (d : ℝ) / 2)
    (cE : Set (PeriodicVecDist d)) (hcE_meas : MeasurableSet cE)
    (hcE_div : ∀ T ∈ cE, IsDivFreeDist T)
    (tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d)
    (htilde_mem : ∀ t : ℝ, 0 ≤ t → ∀ u₀ ∈ cE, tildePhi t u₀ ∈ cE)
    (htilde_meas : ∀ t : ℝ, 0 ≤ t → Measurable (fun x : cE ↦ tildePhi t x.1))
    (hcons : ∀ (s r : ℝ), 0 ≤ s → 0 < r → ∀ u₀ ∈ cE, tildePhi s u₀ ∈ WPSetDist d σ hσ_lo r →
      tildePhi (s + r) u₀ = Hdot.toDist (nseFlow d σ hσ_lo r (toHdotOrZero d σ (tildePhi s u₀))))
    (ν₀ : Measure (PeriodicVecDist d)) [IsProbabilityMeasure ν₀] (hν₀ : ν₀ cE = 1) :
    volume {t : ℝ | 0 < t ∧
      ¬ ((ν₀.map (tildePhi t)) ⟂ₘ
        heatGaussianMeasureDist d α (by linarith [Nat.cast_nonneg (α := ℝ) d]) t)} = 0 := by
  classical
  let N_slice (s : ℚ) : Set ℝ := {t : ℝ | (s : ℝ) < t ∧
    ¬ (((ν₀.restrict (extSmoothPre hσ_lo cE tildePhi s t)).map
        (cE.piecewise (tildePhi t) 0)) ⟂ₘ
      heatGaussianMeasureDist d α (by linarith [Nat.cast_nonneg (α := ℝ) d]) t)}
  let N_jump : Set ℝ := {t : ℝ | 0 < t ∧
    ν₀ ((cE ∩ tildePhi t ⁻¹' Set.range (Hdot.toDist (d := d) (s := σ))) \
      extRegSet hσ_lo cE tildePhi t) ≠ 0}
  have hN_jump : volume N_jump = 0 :=
    cor_extension_jump_ae_null hσ_lo hcE_meas hcE_div htilde_mem htilde_meas hcons ν₀
  have hcov : {t : ℝ | 0 < t ∧
      ¬ ((ν₀.map (tildePhi t)) ⟂ₘ
        heatGaussianMeasureDist d α (by linarith [Nat.cast_nonneg (α := ℝ) d]) t)} ⊆
      N_jump ∪ ⋃ (s : ℚ) (_ : 0 < (s : ℝ)), N_slice s := by
    intro t ⟨ht, hnot⟩
    by_contra hmem
    rw [Set.mem_union, Set.mem_iUnion₂, not_or] at hmem
    have hS0 : ν₀ ((cE ∩ tildePhi t ⁻¹' Set.range (Hdot.toDist (d := d) (s := σ))) \
        extRegSet hσ_lo cE tildePhi t) = 0 := by
      by_contra hne; exact hmem.1 ⟨ht, hne⟩
    have hRs : ∀ (s : ℚ), 0 < (s : ℝ) → (s : ℝ) < t →
        ((ν₀.restrict (extSmoothPre hσ_lo cE tildePhi s t)).map
          (cE.piecewise (tildePhi t) 0)) ⟂ₘ
          heatGaussianMeasureDist d α (by linarith [Nat.cast_nonneg (α := ℝ) d]) t := by
      intro s hs hst; by_contra hns
      exact hmem.2 ⟨s, hs, hst, hns⟩
    let f_t : PeriodicVecDist d → PeriodicVecDist d := cE.piecewise (tildePhi t) 0
    have hf_t : Measurable f_t := measurable_piecewise_of_subtype hcE_meas (htilde_meas t ht.le)
    have hcEc : ν₀ cEᶜ = 0 := (prob_compl_eq_zero_iff hcE_meas).mpr hν₀
    have hae_eq : tildePhi t =ᵐ[ν₀] f_t := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (fun u₀ hne ↦ fun hu₀ ↦ hne (Set.piecewise_eq_of_mem _ _ _ hu₀).symm)
        hcEc
    have hmap_eq : ν₀.map (tildePhi t) = ν₀.map f_t := Measure.map_congr hae_eq
    let μ_t := heatGaussianMeasureDist d α (by linarith [Nat.cast_nonneg (α := ℝ) d]) t
    have hR_sing : ((ν₀.restrict (extRegSet hσ_lo cE tildePhi t)).map f_t) ⟂ₘ μ_t := by
      let idx := {s : ℚ // 0 < (s : ℝ) ∧ (s : ℝ) < t}
      have hle : (ν₀.restrict (extRegSet hσ_lo cE tildePhi t)).map f_t ≤
          Measure.sum (fun s : idx ↦
            (ν₀.restrict (extSmoothPre hσ_lo cE tildePhi s.1 t)).map f_t) := by
        rw [Measure.le_iff]; intro A hA
        rw [Measure.map_apply hf_t hA, Measure.restrict_apply (hf_t hA), Measure.sum_apply _ hA]
        simp_rw [Measure.map_apply hf_t hA, Measure.restrict_apply (hf_t hA)]
        have himg_eq : f_t ⁻¹' A ∩ extRegSet hσ_lo cE tildePhi t =
            ⋃ s : idx, (f_t ⁻¹' A ∩ extSmoothPre hσ_lo cE tildePhi s.1 t) := by
          ext u₀
          simp only [extRegSet, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop,
            idx, Subtype.exists]
          constructor
          · rintro ⟨h1, s, hs, h2⟩; exact ⟨s, hs, h1, h2⟩
          · rintro ⟨s, hs, h1, h2⟩; exact ⟨h1, s, hs, h2⟩
        rw [himg_eq]
        exact measure_iUnion_le _
      exact (Measure.MutuallySingular.sum_left.mpr fun (s : idx) ↦ hRs s.1 s.2.1 s.2.2).mono hle
        le_rfl
    let E_miss : Set (PeriodicVecDist d) :=
      cE \ (tildePhi t ⁻¹' Set.range (Hdot.toDist (d := d) (s := σ)))
    have hmiss_sing : ((ν₀.restrict E_miss).map f_t) ⟂ₘ μ_t := by
      let R := Set.range (Hdot.toDist (d := d) (s := σ))
      have hμRc : μ_t Rᶜ = 0 := by
        have : IsProbabilityMeasure μ_t := inferInstance
        exact (prob_compl_eq_zero_iff Hdot.measurableSet_range_toDist).mpr
          (heatGaussianMeasureDist_range_toDist_eq_one _ ht)
      have hνR : ((ν₀.restrict E_miss).map f_t) R = 0 := by
        rw [Measure.map_apply hf_t Hdot.measurableSet_range_toDist,
          Measure.restrict_apply (hf_t Hdot.measurableSet_range_toDist)]
        have hemp : f_t ⁻¹' R ∩ E_miss = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u₀ ⟨h1, h2⟩ ↦
          h2.2 (by
            simp only [Set.mem_preimage, f_t, R, Set.piecewise_eq_of_mem _ _ _ h2.1] at h1
            exact h1)
        rw [hemp, measure_empty]
      exact Measure.MutuallySingular.mk hνR hμRc (by rw [Set.union_compl_self])
    let S_t : Set (PeriodicVecDist d) :=
      (cE ∩ tildePhi t ⁻¹' Set.range (Hdot.toDist (d := d) (s := σ))) \
        extRegSet hσ_lo cE tildePhi t
    have hν_le : ν₀.map (tildePhi t) ≤
        ((ν₀.restrict (extRegSet hσ_lo cE tildePhi t)).map f_t) +
        ((ν₀.restrict E_miss).map f_t) := by
      rw [hmap_eq, Measure.le_iff]; intro A hA
      rw [add_apply, Measure.map_apply hf_t hA, Measure.map_apply hf_t hA,
        Measure.map_apply hf_t hA, Measure.restrict_apply (hf_t hA),
        Measure.restrict_apply (hf_t hA)]
      have hsub : f_t ⁻¹' A ∩ cE ⊆
          (f_t ⁻¹' A ∩ extRegSet hσ_lo cE tildePhi t) ∪ (f_t ⁻¹' A ∩ E_miss) ∪ S_t := by
        intro u₀ ⟨hA_u, hu₀⟩
        by_cases hR : u₀ ∈ extRegSet hσ_lo cE tildePhi t
        · exact Or.inl (Or.inl ⟨hA_u, hR⟩)
        · by_cases hrg : tildePhi t u₀ ∈ Set.range (Hdot.toDist (d := d) (s := σ))
          · exact Or.inr ⟨⟨hu₀, hrg⟩, hR⟩
          · exact Or.inl (Or.inr ⟨hA_u, hu₀, hrg⟩)
      have hsplit : ν₀ (f_t ⁻¹' A) = ν₀ (f_t ⁻¹' A ∩ cE) := by
        have hsum := measure_inter_add_sdiff (f_t ⁻¹' A) hcE_meas (μ := ν₀)
        have hd0 : ν₀ (f_t ⁻¹' A \ cE) = 0 :=
          measure_mono_null (fun _ h ↦ h.2) hcEc
        rw [hd0, add_zero] at hsum
        exact hsum.symm
      rw [hsplit]
      calc ν₀ (f_t ⁻¹' A ∩ cE)
          ≤ ν₀ ((f_t ⁻¹' A ∩ extRegSet hσ_lo cE tildePhi t) ∪ (f_t ⁻¹' A ∩ E_miss) ∪ S_t) :=
            measure_mono hsub
        _ ≤ ν₀ ((f_t ⁻¹' A ∩ extRegSet hσ_lo cE tildePhi t) ∪ (f_t ⁻¹' A ∩ E_miss)) + ν₀ S_t :=
            measure_union_le _ _
        _ = ν₀ ((f_t ⁻¹' A ∩ extRegSet hσ_lo cE tildePhi t) ∪ (f_t ⁻¹' A ∩ E_miss)) := by
            rw [hS0, add_zero]
        _ ≤ ν₀ (f_t ⁻¹' A ∩ extRegSet hσ_lo cE tildePhi t) + ν₀ (f_t ⁻¹' A ∩ E_miss) :=
            measure_union_le _ _
    exact hnot ((hR_sing.add_left hmiss_sing).mono hν_le le_rfl)
  refine measure_mono_null hcov (measure_union_null hN_jump (measure_iUnion_null fun s ↦
    measure_iUnion_null fun hs ↦ ?_))
  exact cor_extension_piecewise_slice hd hσ_lo hσ_hi hcE_meas htilde_meas hcons ν₀ s hs

/-- Corollary 1.2 stated with Lebesgue almost-everywhere quantifier on
$(0, \infty)$. -/
theorem cor_extension {d : ℕ} (hd : 2 ≤ d) {α σ : ℝ}
    (hσ_lo : (d : ℝ) / 2 + 6 < σ) (hσ_hi : σ < α - (d : ℝ) / 2)
    (cE : Set (PeriodicVecDist d)) (hcE_meas : MeasurableSet cE)
    (hcE_div : ∀ T ∈ cE, IsDivFreeDist T)
    (tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d)
    (htilde_mem : ∀ t : ℝ, 0 ≤ t → ∀ u₀ ∈ cE, tildePhi t u₀ ∈ cE)
    (htilde_meas : ∀ t : ℝ, 0 ≤ t → Measurable (fun x : cE ↦ tildePhi t x.1))
    (hcons : ∀ (s r : ℝ), 0 ≤ s → 0 < r → ∀ u₀ ∈ cE, tildePhi s u₀ ∈ WPSetDist d σ hσ_lo r →
      tildePhi (s + r) u₀ = Hdot.toDist (nseFlow d σ hσ_lo r (toHdotOrZero d σ (tildePhi s u₀))))
    (ν₀ : Measure (PeriodicVecDist d)) [IsProbabilityMeasure ν₀] (hν₀ : ν₀ cE = 1) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (ν₀.map (tildePhi t)) ⟂ₘ
        heatGaussianMeasureDist d α (by linarith [Nat.cast_nonneg (α := ℝ) d]) t := by
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  simpa [not_imp] using
    cor_extension_null hd hσ_lo hσ_hi cE hcE_meas hcE_div tildePhi htilde_mem htilde_meas hcons ν₀
      hν₀

/-! ### 4. Remarks 1.3, 1.4, and 1.5 (`rmk:d2`, `rmk:nu0=mu0`, `rmk:Nickl`) -/

/-- Space $L^2_{\mathrm{div}}(\mathbb{T}^d) \subseteq \mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$
of mean-zero divergence-free periodic $L^2$ vector fields. -/
def l2DivDist (d : ℕ) : Set (PeriodicVecDist d) :=
  Hdot.toDist '' (HdotDiv d 0 : Set (Hdot d 0))

theorem l2DivDist_def (d : ℕ) :
    l2DivDist d = Hdot.toDist '' (HdotDiv d 0 : Set (Hdot d 0)) := by
  rw [l2DivDist]

theorem measurableSet_l2DivDist (d : ℕ) : MeasurableSet (l2DivDist d) :=
  Hdot.measurableEmbedding_toDist.measurableSet_image.mpr isClosed_hdotDiv.measurableSet

theorem isDivFreeDist_of_mem_l2DivDist {d : ℕ} {T : PeriodicVecDist d} (hT : T ∈ l2DivDist d) :
    IsDivFreeDist T := by
  obtain ⟨u, hu, rfl⟩ := hT
  exact isDivFree_iff_isDivFreeDist.mp (mem_hdotDiv_iff.mp hu)

/-- For $\alpha > d / 2$, $\mu_0(L^2_{\mathrm{div}}(\mathbb{T}^d)) = 1$. -/
theorem gaussianMeasureDist_l2DivDist_eq_one {d : ℕ} {α : ℝ} (hα : (d : ℝ) / 2 < α) :
    gaussianMeasureDist d α hα (l2DivDist d) = 1 := by
  rw [gaussianMeasureDist_def, l2DivDist_def,
    Hdot.measurableEmbedding_toDist.map_apply, Set.preimage_image_eq _ Hdot.toDist_injective]
  exact gaussianMeasureHdot_hdotDiv_eq_one d α 0 (by linarith)

/-- Remark 1.3: in dimension $d = 2$, any Borel consistent flow $\tilde\Phi_t$
on $L^2_{\mathrm{div}}(\mathbb{T}^2)$ maps any probability measure $\nu_0$ concentrated on
$L^2_{\mathrm{div}}(\mathbb{T}^2)$ (including $\nu_0 = \mu_0$ for $\alpha > 1$) to a measure
singular with respect to $\mu_t$ for $\alpha > 8$ and a.e. $t > 0$. -/
theorem rmk_d2 {α : ℝ} (hα : 8 < α)
    (tildePhi : ℝ → PeriodicVecDist 2 → PeriodicVecDist 2)
    (htilde_mem : ∀ t : ℝ, 0 ≤ t → ∀ u₀ ∈ l2DivDist 2, tildePhi t u₀ ∈ l2DivDist 2)
    (htilde_meas : ∀ t : ℝ, 0 ≤ t → Measurable (fun x : l2DivDist 2 ↦ tildePhi t x.1))
    (hcons : ∀ (s r : ℝ), 0 ≤ s → 0 < r → ∀ u₀ ∈ l2DivDist 2,
      tildePhi s u₀ ∈ WPSetDist 2 ((α + 6) / 2) (by norm_num; linarith) r →
      tildePhi (s + r) u₀ = Hdot.toDist (nseFlow 2 ((α + 6) / 2) (by norm_num; linarith) r
        (toHdotOrZero 2 ((α + 6) / 2) (tildePhi s u₀))))
    (ν₀ : Measure (PeriodicVecDist 2)) [IsProbabilityMeasure ν₀] (hν₀ : ν₀ (l2DivDist 2) = 1) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (ν₀.map (tildePhi t)) ⟂ₘ heatGaussianMeasureDist 2 α (by norm_num; linarith) t :=
  cor_extension le_rfl (α := α) (σ := (α + 6) / 2) (by norm_num; linarith) (by norm_num; linarith)
    (l2DivDist 2) (measurableSet_l2DivDist 2) (fun _ hT ↦ isDivFreeDist_of_mem_l2DivDist hT)
    tildePhi htilde_mem htilde_meas hcons ν₀ hν₀

/-- Remark 1.4: setting $\nu_0 = \mu_0$, the Navier–Stokes pushforward
$(\Phi_t)_\#(\mathbf{1}_{\mathrm{WP}(t)} \mu_0)$ and the heat flow $\mu_t$ are mutually singular
for a.e. $t > 0$, while $\mu_0(\mathrm{WP}(t)) > 0$ for sufficiently small $t > 0$. -/
theorem rmk_nu0_eq_mu0 {d : ℕ} (hd : 2 ≤ d) {α σ : ℝ}
    (hσ_lo : (d : ℝ) / 2 + 6 < σ) (hσ_hi : σ < α - (d : ℝ) / 2) :
    (volume {t : ℝ | 0 < t ∧
      ¬ (((((gaussianMeasureHdot d α σ (by linarith)).restrict
          (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t))) ⟂ₘ
        ((gaussianMeasureHdot d α σ (by linarith)).map (heatSemigroup t)))} = 0) ∧
    (∃ t : ℝ, 0 < t ∧
      0 < gaussianMeasureHdot d α σ (by linarith) (WPSet d σ hσ_lo t)) := by
  refine ⟨?_, ?_⟩
  · simpa using thm_main_precise hd hσ_lo hσ_hi (gaussianMeasureHdot d α σ (by linarith)) le_rfl
  have hcov : (HdotDiv d σ : Set (Hdot d σ)) ⊆
      ⋃ k : ℕ, WPSet d σ hσ_lo (1 / ((k : ℝ) + 1)) := by
    intro u₀ hu₀
    have hTpos : 0 < maxExistTime d σ hσ_lo u₀ :=
      zero_lt_maxExistTime (mem_hdotDiv_iff.mp hu₀)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1)) < maxExistTime d σ hσ_lo u₀ := by
      rcases eq_or_lt_of_le (le_top : maxExistTime d σ hσ_lo u₀ ≤ ⊤) with htop | hfin
      · exact ⟨0, htop ▸ ENNReal.ofReal_lt_top⟩
      · have htr : 0 < (maxExistTime d σ hσ_lo u₀).toReal :=
          ENNReal.toReal_pos hTpos.ne' hfin.ne
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt htr
        refine ⟨k, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal hfin.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff htr).mpr hk
    exact Set.mem_iUnion.mpr ⟨k, (mem_WPSet_iff_ofReal_lt_maxExistTime (by positivity)).mpr hk⟩
  by_contra hnone; push Not at hnone
  have h0 : gaussianMeasureHdot d α σ (by linarith) (HdotDiv d σ : Set (Hdot d σ)) = 0 :=
    measure_mono_null hcov (measure_iUnion_null fun k ↦ le_antisymm (hnone _ (by positivity))
      zero_le)
  rw [gaussianMeasureHdot_hdotDiv_eq_one] at h0
  exact one_ne_zero h0

/-- For mutually singular probability measures $\nu \perp \mu$, Mathlib's `tvDist ν μ` equals
$2$. -/
theorem tvDist_eq_two_of_mutuallySingular {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (h : ν ⟂ₘ μ) :
    tvDist ν μ = 2 := by
  let S : Set X := h.nullSet
  have hS : MeasurableSet S := h.measurableSet_nullSet
  have hνS : ν S = 0 := h.measure_nullSet
  have hμSc : μ Sᶜ = 0 := h.measure_compl_nullSet
  have hνr : ν.restrict S = 0 := Measure.restrict_eq_zero.mpr hνS
  have hμrc : μ.restrict Sᶜ = 0 := Measure.restrict_eq_zero.mpr hμSc
  have hsplit := tvDist_restrict_add_compl (μ := ν) (ν := μ) hS
  rw [hνr, hμrc, tvDist_zero_left, tvDist_zero_right] at hsplit
  have hμS : (μ.restrict S).real Set.univ = 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    have hsum : μ S + μ Sᶜ = 1 := by
      have := measure_add_measure_compl hS (μ := μ)
      rwa [measure_univ] at this
    rw [hμSc, add_zero] at hsum
    rw [hsum, ENNReal.toReal_one]
  have hνSc : (ν.restrict Sᶜ).real Set.univ = 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    have hsum : ν S + ν Sᶜ = 1 := by
      have := measure_add_measure_compl hS (μ := ν)
      rwa [measure_univ] at this
    rw [hνS, zero_add] at hsum
    rw [hsum, ENNReal.toReal_one]
  linarith

/-- For mutually singular probability measures $\nu \perp \mu$, the supremum convention
$\sup_A |\nu(A) - \mu(A)|$ equals $1$. -/
theorem iSup_abs_measure_sub_eq_one_of_mutuallySingular {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (h : ν ⟂ₘ μ) :
    (⨆ A : {A : Set X // MeasurableSet A}, |(ν A.1).toReal - (μ A.1).toReal|) = 1 := by
  let S : Set X := h.nullSet
  have hS : MeasurableSet S := h.measurableSet_nullSet
  have hνS : ν S = 0 := h.measure_nullSet
  have hμSc : μ Sᶜ = 0 := h.measure_compl_nullSet
  have hμS : μ S = 1 := by
    have hsum := measure_add_measure_compl hS (μ := μ)
    rw [measure_univ, hμSc, add_zero] at hsum
    exact hsum
  have hbdd : BddAbove (Set.range fun A : {A : Set X // MeasurableSet A} ↦
      |(ν A.1).toReal - (μ A.1).toReal|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨A, rfl⟩
    have h1 : 0 ≤ (ν A.1).toReal := ENNReal.toReal_nonneg
    have h2 : (ν A.1).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])
    have h3 : 0 ≤ (μ A.1).toReal := ENNReal.toReal_nonneg
    have h4 : (μ A.1).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine le_antisymm (ciSup_le fun A ↦ ?_) ?_
  · have h1 : 0 ≤ (ν A.1).toReal := ENNReal.toReal_nonneg
    have h2 : (ν A.1).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])
    have h3 : 0 ≤ (μ A.1).toReal := ENNReal.toReal_nonneg
    have h4 : (μ A.1).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hval : |(ν S).toReal - (μ S).toReal| = 1 := by
      rw [hνS, hμS]; norm_num
    exact hval ▸ le_ciSup hbdd ⟨S, hS⟩

/-- Remark 1.5: in the 2D setting with $\alpha > 8$, for every Borel
consistent flow $\tilde\Phi_t$ on $L^2_{\mathrm{div}}(\mathbb{T}^2)$ and Borel probability
measure $\nu_0$ concentrated on $L^2_{\mathrm{div}}(\mathbb{T}^2)$, for Lebesgue-a.e. $t > 0$
the law $\nu_t = (\tilde\Phi_t)_\# \nu_0$ and $\mu_t$ satisfy both
$\sup_A |\nu_t(A) - \mu_t(A)| = 1$ and $\mathrm{tvDist}(\nu_t, \mu_t) = 2$. -/
theorem rmk_Nickl {α : ℝ} (hα : 8 < α)
    (tildePhi : ℝ → PeriodicVecDist 2 → PeriodicVecDist 2)
    (htilde_mem : ∀ t : ℝ, 0 ≤ t → ∀ u₀ ∈ l2DivDist 2, tildePhi t u₀ ∈ l2DivDist 2)
    (htilde_meas : ∀ t : ℝ, 0 ≤ t → Measurable (fun x : l2DivDist 2 ↦ tildePhi t x.1))
    (hcons : ∀ (s r : ℝ), 0 ≤ s → 0 < r → ∀ u₀ ∈ l2DivDist 2,
      tildePhi s u₀ ∈ WPSetDist 2 ((α + 6) / 2) (by norm_num; linarith) r →
      tildePhi (s + r) u₀ = Hdot.toDist (nseFlow 2 ((α + 6) / 2) (by norm_num; linarith) r
        (toHdotOrZero 2 ((α + 6) / 2) (tildePhi s u₀))))
    (ν₀ : Measure (PeriodicVecDist 2)) [IsProbabilityMeasure ν₀] (hν₀ : ν₀ (l2DivDist 2) = 1) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (⨆ A : {A : Set (PeriodicVecDist 2) // MeasurableSet A},
        |((ν₀.map (tildePhi t)) A.1).toReal -
          (heatGaussianMeasureDist 2 α (by norm_num; linarith) t A.1).toReal|) = 1 ∧
      tvDist (ν₀.map (tildePhi t))
        (heatGaussianMeasureDist 2 α (by norm_num; linarith) t) = 2 := by
  classical
  have hae := rmk_d2 hα tildePhi htilde_mem htilde_meas hcons ν₀ hν₀
  rw [ae_restrict_iff' measurableSet_Ioi] at hae ⊢
  filter_upwards [hae] with t hft ht
  have hsing := hft ht
  have hf_meas : Measurable (fun x : l2DivDist 2 ↦ tildePhi t x.1) :=
    htilde_meas t ht.le
  have hpw := measurable_piecewise_of_subtype (measurableSet_l2DivDist 2) hf_meas
  have hcEc : ν₀ (l2DivDist 2)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_l2DivDist 2)).mpr hν₀
  have hae_eq : tildePhi t =ᵐ[ν₀] (l2DivDist 2).piecewise (tildePhi t) 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun u₀ hne ↦ fun hu₀ ↦ hne (Set.piecewise_eq_of_mem _ _ _ hu₀).symm)
      hcEc
  have hae_meas : AEMeasurable (tildePhi t) ν₀ := hpw.aemeasurable.congr hae_eq.symm
  have : IsProbabilityMeasure (ν₀.map (tildePhi t)) :=
    (Measure.isProbabilityMeasure_map_iff hae_meas).mpr inferInstance
  exact ⟨iSup_abs_measure_sub_eq_one_of_mutuallySingular hsing,
    tvDist_eq_two_of_mutuallySingular hsing⟩

/-! ### 5. Joint Non-Vacuity on Genuine Intended-Domain Witnesses -/

/-- Genuine intended-domain witness $(d = 2, \alpha = 9, \sigma = 15 / 2, \nu_0 = \mu_0, s_0 = 0)$
jointly satisfying all hypotheses of Theorem 1.1, Corollary 1.2, Lemma 5.3, and Remark 1.4. -/
theorem witness_intended_domain_nonvacuous :
    let d : ℕ := 2
    let α : ℝ := 9
    let σ : ℝ := 15 / 2
    let hσ_lo : (d : ℝ) / 2 + 6 < σ := by norm_num
    let _hσ_hi : σ < α - (d : ℝ) / 2 := by norm_num
    let has : (d : ℝ) / 2 < α - σ := by linarith
    let cE : Set (PeriodicVecDist d) := Hdot.toDist '' (HdotDiv d σ : Set (Hdot d σ))
    let tildePhi : ℝ → PeriodicVecDist d → PeriodicVecDist d := fun t u₀ ↦
      @ite _ (u₀ ∈ WPSetDist d σ hσ_lo t) (Classical.propDecidable _)
        (Hdot.toDist (nseFlow d σ hσ_lo t (toHdotOrZero d σ u₀))) 0
    let ν₀ : Measure (Hdot d σ) := gaussianMeasureHdot d α σ has
    let ν₀Dist : Measure (PeriodicVecDist d) := gaussianMeasureDist d α (by norm_num)
    (2 ≤ d ∧ (d : ℝ) + 6 < α) ∧
    (volume {t : ℝ | 0 < t ∧
      ¬ (((ν₀.restrict (WPSet d σ hσ_lo t)).map (nseFlow d σ hσ_lo t)) ⟂ₘ
        (ν₀.map (heatSemigroup t)))} = 0) ∧
    (∃ t : ℝ, 0 < t ∧ 0 < ν₀ (WPSet d σ hσ_lo t)) ∧
    (MeasurableSet cE ∧ (∀ T ∈ cE, IsDivFreeDist T) ∧
      (∀ u₀ ∈ cE, tildePhi 0 u₀ = u₀) ∧ ν₀Dist cE = 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        (ν₀Dist.map (tildePhi t)) ⟂ₘ heatGaussianMeasureDist d α (by norm_num) t) := by
  classical
  intro d α σ hσ_lo hσ_hi has cE tildePhi ν₀ ν₀Dist
  have hrmk := rmk_nu0_eq_mu0 (d := d) le_rfl hσ_lo hσ_hi
  have hcE_meas : MeasurableSet cE :=
    Hdot.measurableEmbedding_toDist.measurableSet_image.mpr isClosed_hdotDiv.measurableSet
  have hcE_div : ∀ T ∈ cE, IsDivFreeDist T := by
    rintro T ⟨u, hu, rfl⟩; exact isDivFree_iff_isDivFreeDist.mp (mem_hdotDiv_iff.mp hu)
  have htilde_mem : ∀ t : ℝ, 0 ≤ t → ∀ u₀ ∈ cE, tildePhi t u₀ ∈ cE := by
    intro t _ u₀ _
    dsimp only [tildePhi]; split_ifs
    · exact ⟨_, mem_hdotDiv_iff.mpr (isDivFree_nseFlow t _), rfl⟩
    · exact ⟨0, mem_hdotDiv_iff.mpr isDivFree_zero, Hdot.toDist_zero⟩
  have htilde_meas : ∀ t : ℝ, 0 ≤ t → Measurable (fun x : cE ↦ tildePhi t x.1) := by
    intro t _
    dsimp only [tildePhi]
    have hwp : MeasurableSet {x : cE | x.1 ∈ WPSetDist d σ hσ_lo t} :=
      (measurableSet_WPSetDist hσ_lo t).preimage measurable_subtype_coe
    exact Measurable.ite hwp
      (Hdot.continuous_toDist.measurable.comp ((measurable_nseFlow hσ_lo t).comp
        ((measurable_toHdotOrZero d σ).comp measurable_subtype_coe)))
      measurable_const
  have hcons : ∀ (s r : ℝ), 0 ≤ s → 0 < r → ∀ u₀ ∈ cE,
      tildePhi s u₀ ∈ WPSetDist d σ hσ_lo r →
      tildePhi (s + r) u₀ =
        Hdot.toDist (nseFlow d σ hσ_lo r (toHdotOrZero d σ (tildePhi s u₀))) := by
    intro s r hs hr u₀ _ hsr
    by_cases hus : u₀ ∈ WPSetDist d σ hσ_lo s
    · have hus' := hus
      rw [WPSetDist_def] at hus'
      obtain ⟨v, hv_wp, hv_eq⟩ := hus'
      have hts : tildePhi s u₀ = Hdot.toDist (nseFlow d σ hσ_lo s v) := by
        dsimp only [tildePhi]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hus h), ← hv_eq,
          toHdotOrZero_toDist]
      rw [hts, toDist_mem_WPSetDist_iff] at hsr
      have hv_sr : v ∈ WPSet d σ hσ_lo (s + r) :=
        (mem_WPSet_add_iff hs hr.le v).mpr ⟨hv_wp, hsr⟩
      have husr : u₀ ∈ WPSetDist d σ hσ_lo (s + r) := hv_eq ▸ toDist_mem_WPSetDist_iff.mpr hv_sr
      dsimp only [tildePhi]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd husr h), ite_eq_left_iff.mpr (fun h ↦ absurd hus h),
        ← hv_eq, toHdotOrZero_toDist, toHdotOrZero_toDist, nseFlow_add hs hr.le hv_sr]
    · have hts : tildePhi s u₀ = 0 := by
        dsimp only [tildePhi]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hus)
      have husr : u₀ ∉ WPSetDist d σ hσ_lo (s + r) := fun hmem ↦
        hus (wpsetDist_mono hs (by linarith [hr.le]) hmem)
      have hzero : toHdotOrZero d σ (0 : PeriodicVecDist d) = 0 := by
        rw [← Hdot.toDist_zero, toHdotOrZero_toDist]
      rw [hts, hzero,
        nseFlow_eq_of_isMildSolution (isMildSolution_iff.mpr
          (isMildSolutionOn_of_duhamel hσ_lo hr.le continuousOn_const isDivFree_zero fun τ _ ↦ by
            simp [duhamelNSE_def, duhamelNSEIntegrand_def])) rfl,
        Hdot.toDist_zero]
      dsimp only [tildePhi]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h husr)
  have htilde_zero : ∀ u₀ ∈ cE, tildePhi 0 u₀ = u₀ := by
    rintro u₀ ⟨u, hu, rfl⟩
    have hwp : Hdot.toDist u ∈ WPSetDist d σ hσ_lo 0 := by
      rw [toDist_mem_WPSetDist_iff, WPSet_zero_eq]; exact mem_hdotDiv_iff.mp hu
    dsimp only [tildePhi]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwp h), toHdotOrZero_toDist,
      nseFlow_zero (mem_hdotDiv_iff.mp hu)]
  have hν₀_cE : ν₀Dist cE = 1 := by
    dsimp only [ν₀Dist, cE]
    rw [← map_toDist_gaussianMeasureHdot (s := σ) (by norm_num) has,
      Hdot.measurableEmbedding_toDist.map_apply, Set.preimage_image_eq _ Hdot.toDist_injective]
    exact gaussianMeasureHdot_hdotDiv_eq_one d α σ has
  exact ⟨⟨le_rfl, by norm_num⟩, hrmk.1, hrmk.2, hcE_meas, hcE_div, htilde_zero, hν₀_cE,
    cor_extension le_rfl hσ_lo hσ_hi cE hcE_meas hcE_div tildePhi htilde_mem htilde_meas hcons
      ν₀Dist hν₀_cE⟩

end Papers.arxiv_2610_23591
