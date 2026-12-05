module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.WlsCriterionAsymptotics

import Mathlib.MeasureTheory.Integral.Prod

/-! # Asymptotic Limit Lemmas for Poisson–Laguerre WLS Inversion

Formalization of the Section 2–4 asymptotic prerequisites for Theorem 4 of `arXiv:2606.02065v1`,
proved under standard Lean axioms:
- `ae_isGeneralPositionSiteSet`: almost-sure general position of Poisson–Laguerre generators
  (`main.tex:222`).
- `expected_critFun_strictMinOn`: strict global optimality of `(λ₀, c₀)` for `E[T_n(λ, c)]`
  (`main.tex:390`).
- `ae_tendsto_Dn`, `ae_tendsto_Bn`, `lemma_common_limits`: **Lemma 6**
  (`\label{lemma_common_limits}`, `main.tex:497–504`), almost-sure convergence `D_n → 1` and
  `B_n → 0`.
- `Mn_eq`, `Mn0_limit_lemma`: **Lemma 7** (`\label{Mn0_limit_lemma}`, `main.tex:545–547`),
  almost-sure divergence `M_n → ∞`.
- `corr_consistentcy_lambda_c`: **Corollary 1** (`\label{corr_consistentcy_lambda_c}`,
  `main.tex:571–573`), strong consistency of the profile estimator `\bar{λ}_n(c) → λ₀`.
-/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal Topology BigOperators
open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2606_02065

section GeneralPositionAndExpectedMin

/-- Almost surely a Poisson point process `N` on `ℝ^d × ℝ` (`2 ≤ d`) with intensity
`volume.prod Fmeas` satisfies the general position condition `IsGeneralPositionSiteSet d`
(`main.tex:222`). -/
theorem ae_isGeneralPositionSiteSet {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 2 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, IsGeneralPositionSiteSet d (N ω).support := by
  have : NeZero d := ⟨by omega⟩
  filter_upwards [ae_no_affine_dependent_support hd hN,
    ae_no_equal_power_support hN] with ω h3 h4
  rw [isGeneralPositionSiteSet_iff]
  exact ⟨h3, h4⟩

private lemma volumeReal_pos_of_nonempty_interior {d : ℕ} [NeZero d]
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWb : Bornology.IsBounded W)
    (hWint : (interior W).Nonempty) :
    0 < volume.real W := by
  obtain ⟨x₀, hx₀⟩ := hWint
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hsub : Metric.ball x₀ r ⊆ W := hr_sub.trans interior_subset
  have hW_lt : volume W < ∞ :=
    (measure_mono subset_closure).trans_lt hWb.isCompact_closure.measure_lt_top
  have hpos : 0 < volume W := by
    have hb : 0 < volume (Metric.ball x₀ r) := by
      rw [volume_ball_eq_unitBallVol x₀ hr.le]
      exact ENNReal.ofReal_pos.mpr (mul_pos (unitBallVol_pos d) (pow_pos hr d))
    exact hb.trans_le (measure_mono hsub)
  exact ENNReal.toReal_pos hpos.ne' hW_lt.ne

/-- **Strict global optimality (`main.tex:390`)**: when `W` is bounded, measurable, and has
nonempty interior (`1 ≤ d`), `(λ₀, c₀)` is the unique global minimizer of the expected criterion
function `(λ, c) ↦ E[T_n(λ, c)]` on `ℝ × ℝ^d`. -/
theorem expected_critFun_strictMinOn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) (hWint : (interior W).Nonempty)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ ω, critFun W lam0 c0 (N ω) q.1 q.2 ∂P) Set.univ (lam0, c0) ∧
      ∀ (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)), (lam, c) ≠ (lam0, c0) →
        ∫ ω, critFun W lam0 c0 (N ω) lam0 c0 ∂P <
          ∫ ω, critFun W lam0 c0 (N ω) lam c ∂P := by
  have : NeZero d := ⟨by omega⟩
  have hWpos : 0 < volume.real W := volumeReal_pos_of_nonempty_interior hWb hWint
  have hmin : IsMinOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ ω, critFun W lam0 c0 (N ω) q.1 q.2 ∂P) Set.univ (lam0, c0) :=
    fun ⟨lam, c⟩ _ ↦
      (criterion_function_expected_value_lemma hF0 hFpos hN hWm hWb hWpos hlam0 c0 lam0 c0).2.2
        lam c
  refine ⟨hmin, fun lam c hne ↦ lt_of_le_of_ne (hmin (mem_univ (lam, c))) fun heq ↦ hne ?_⟩
  have h1 := (criterion_function_expected_value_lemma hF0 hFpos hN hWm hWb hWpos hlam0 c0 lam c).1
  have h2 :=
    (criterion_function_expected_value_lemma hF0 hFpos hN hWm hWb hWpos hlam0 c0 lam0 c0).2.1
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h2
  have hint_zero : ∫ x in W, ‖(lam / lam0 - 1) • x + c - (lam / lam0) • c0‖ ^ 2 = 0 := by
    have hmul0 : (volume.real W)⁻¹ *
        (∫ x in W, ‖(lam / lam0 - 1) • x + c - (lam / lam0) • c0‖ ^ 2) = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero hWpos.ne')
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ‖(lam / lam0 - 1) • x + c - (lam / lam0) • c0‖ ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hg_int : IntegrableOn g W volume :=
    (hg_cont.continuousOn.integrableOn_compact hWb.isCompact_closure).mono_set subset_closure
  have hae : g =ᵐ[volume.restrict W] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hg_int).mp hint_zero
  have hinterior : ∀ x ∈ interior W, (lam / lam0 - 1) • x + c - (lam / lam0) • c0 = 0 := by
    intro x hx
    by_contra hx0
    have hgx_pos : 0 < g x := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hx0)
    obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_const hg_cont) x hgx_pos
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hball_W : Metric.ball x r ⊆ W :=
      (Metric.ball_subset_ball (min_le_right r₁ r₂)).trans (hr₂_sub.trans interior_subset)
    have hball_ne : Metric.ball x r ⊆ {y | g y ≠ 0} := fun y hy ↦
      (hr₁_sub (Metric.ball_subset_ball (min_le_left r₁ r₂) hy)).ne'
    have hnull : (volume.restrict W) {y | g y ≠ 0} = 0 := ae_iff.mp hae
    have hzero : volume (Metric.ball x r) = 0 := by
      have hres : (volume.restrict W) (Metric.ball x r) = volume (Metric.ball x r) := by
        rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hball_W]
      exact hres ▸ measure_mono_null hball_ne hnull
    rw [volume_ball_eq_unitBallVol x hr.le, ENNReal.ofReal_eq_zero] at hzero
    exact absurd hzero (not_le_of_gt (mul_pos (unitBallVol_pos d) (pow_pos hr d)))
  obtain ⟨x₀, hx₀⟩ := hWint
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let i : Fin d := ⟨0, hd⟩
  let x₁ : EuclideanSpace ℝ (Fin d) := x₀ + (r / 2) • EuclideanSpace.single i (1 : ℝ)
  have hx₁ : x₁ ∈ interior W := by
    have hnorm : ‖(r / 2) • EuclideanSpace.single i (1 : ℝ)‖ = r / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [i, Real.sqrt_sq (half_pos hr).le]
    refine hr_sub ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
    exact half_lt_self hr
  have eq₀ := hinterior x₀ hx₀
  have eq₁ := hinterior x₁ hx₁
  have hdiff : ((lam / lam0 - 1) * (r / 2)) • EuclideanSpace.single i (1 : ℝ) = 0 := by
    have hsub : ((lam / lam0 - 1) • x₁ + c - (lam / lam0) • c0) -
        ((lam / lam0 - 1) • x₀ + c - (lam / lam0) • c0) = 0 := by
      rw [eq₁, eq₀, sub_zero]
    have hlin : ((lam / lam0 - 1) • x₁ + c - (lam / lam0) • c0) -
        ((lam / lam0 - 1) • x₀ + c - (lam / lam0) • c0) =
        ((lam / lam0 - 1) * (r / 2)) • EuclideanSpace.single i (1 : ℝ) := by
      dsimp only [x₁]
      rw [smul_add, smul_smul]
      abel
    exact hlin ▸ hsub
  have hcoef : (lam / lam0 - 1) * (r / 2) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hdiff
  have hratio : lam / lam0 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcoef).resolve_right (half_pos hr).ne')
  have hlam_eq : lam = lam0 := (div_eq_one_iff_eq hlam0.ne').mp hratio
  subst hlam_eq
  rw [hratio, sub_self, zero_smul, zero_add, one_smul, sub_eq_zero] at eq₀
  exact Prod.ext rfl eq₀

end GeneralPositionAndExpectedMin

section Lemma6CommonLimits

/-- **Lemma 6 (Part 1, `\label{lemma_common_limits}`, `main.tex:503`)**: along any convex
averaging sequence `W_n`, the mean observed cell volume `D_n` converges almost surely to `1`. -/
theorem ae_tendsto_Dn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsAveragingSeq W) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Dn (W n) (N ω)) atTop (𝓝 1) := by
  have : NeZero d := ⟨by omega⟩
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0,
      fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h⟩⟩
  let Q := ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw
  have hQ : IsPoissonRandomMeasure Q id ((volume : Measure _).prod Fmeas) :=
    isPoissonRandomMeasure_volume_prod_poissonLaw d Fmeas
  let f : ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun q ↦ cellVol q.2 (0, q.1)
  have hf_m : Measurable f :=
    (measurable_cellVol d).comp
      (measurable_snd.prodMk ((measurable_const (a := (0 : EuclideanSpace ℝ (Fin d)))).prodMk
        measurable_fst))
  have hshift_eq (m : ℝ) (η : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
      f (m, η + Measure.dirac (0, m)) = cellVol η (0, m) := by
    dsimp only [f]
    rw [cellVol_def, cellVol_def, laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]
  have hf_int : ∫⁻ m, ∫⁻ η, ‖f (m, η + Measure.dirac (0, m))‖ₑ ∂Q ∂Fmeas < ∞ := by
    have hle : ∫⁻ m, ∫⁻ η, ‖f (m, η + Measure.dirac (0, m))‖ₑ ∂Q ∂Fmeas ≤
        ∫⁻ m, ∫⁻ η, volume (Metric.laguerreCell η.support (0, m)) ∂Q ∂Fmeas := by
      refine lintegral_mono fun m ↦ lintegral_mono fun η ↦ ?_
      rw [hshift_eq m η, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (cellVol_nonneg η (0, m)),
        cellVol_def, Measure.real]
      exact ENNReal.ofReal_toReal_le
    refine hle.trans_lt ?_
    have hmean_enn : ∫⁻ h in Set.Ioi (0 : ℝ),
        ∫⁻ η, volume (Metric.laguerreCell η.support (0, h)) ∂Q ∂Fmeas = 1 := by
      simpa only [id_eq] using (mean_cell_volume1 hF0 hFpos hQ 0).1
    rw [← lintegral_add_compl _ measurableSet_Ioi, show (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 by ext; simp,
      setLIntegral_measure_zero _ _ hF0, add_zero, hmean_enn]
    exact ENNReal.one_lt_top
  have herg := hN.ae_tendsto_spatialAvg_markedShift hW hf_m hf_int
  have hvol1 : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1) /
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = 1 :=
    div_self
      (Convex.isConvexBody_closedBall (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).volumeReal_pos.ne'
  have hmean1 : ∫ m, ∫ η, f (m, η + Measure.dirac (0, m)) ∂Q ∂Fmeas = 1 := by
    let g : ℝ → ℝ := fun m ↦ ∫ η, cellVol η (0, m) ∂Q
    have hg_eq : (fun m ↦ ∫ η, f (m, η + Measure.dirac (0, m)) ∂Q) = g :=
      funext fun m ↦ integral_congr_ae (.of_forall fun η ↦ hshift_eq m η)
    have hg_ioi : IntegrableOn g (Set.Ioi (0 : ℝ)) Fmeas := by
      simpa only [id_eq] using (mean_cell_volume1 hF0 hFpos hQ 0).2.1
    have hg_iic : IntegrableOn g (Set.Iic (0 : ℝ)) Fmeas := by
      rw [IntegrableOn, Measure.restrict_eq_zero.mpr hF0]
      exact integrable_zero_measure
    have hg_int : Integrable g Fmeas := by
      rw [← integrableOn_univ, ← Set.Ioi_union_Iic]
      exact hg_ioi.union hg_iic
    have hmean_real : ∫ h in Set.Ioi (0 : ℝ), g h ∂Fmeas = 1 := by
      simpa only [id_eq] using (mean_cell_volume1 hF0 hFpos hQ 0).2.2
    have hint_iic : ∫ x in Set.Iic (0 : ℝ), g x ∂Fmeas = 0 := by
      simp [Measure.restrict_eq_zero.mpr hF0]
    rw [hg_eq, ← integral_add_compl measurableSet_Ioi hg_int,
      show (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 by ext; simp, hmean_real, hint_iic, add_zero]
  rw [hvol1, one_mul, hmean1] at herg
  filter_upwards [herg] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [Dn_def]
  congr 1
  refine setIntegral_congr_fun ((hW.isCompact n).measurableSet.prod MeasurableSet.univ)
    fun p _ ↦ ?_
  dsimp only [f]
  simpa only [sub_self] using cellVol_markedShift p.1 (N ω) p

private lemma measurable_innerCritReal {d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ y in Metric.laguerreCell p.2.2.support (p.1, p.2.1), ‖y - (p.1 + a₀)‖ ^ 2 := by
  let S : Set ((EuclideanSpace ℝ (Fin d) × ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
      EuclideanSpace ℝ (Fin d)) :=
    {t | t.2 ∈ Metric.laguerreCell t.1.2.2.support (t.1.1, t.1.2.1)}
  have hS : MeasurableSet S := (measurableSet_mem_laguerreCell_support d).preimage
    (measurable_fst.snd.snd.prodMk
      ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd))
  let F : (EuclideanSpace ℝ (Fin d) × ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    S.indicator fun r ↦ ‖r.2 - (r.1.1 + a₀)‖ ^ 2
  have hF_m : Measurable F := (by fun_prop : Measurable fun r :
      (EuclideanSpace ℝ (Fin d) × ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
        EuclideanSpace ℝ (Fin d) ↦ ‖r.2 - (r.1.1 + a₀)‖ ^ 2).indicator hS
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ y in Metric.laguerreCell p.2.2.support (p.1, p.2.1), ‖y - (p.1 + a₀)‖ ^ 2) =
      fun p ↦ ∫ y, F (p, y) := by
    ext1 p
    rw [← integral_indicator (Metric.measurableSet_laguerreCell _ _)]
    congr 1 with y
  exact heq ▸ hF_m.stronglyMeasurable.integral_prod_right'.measurable

private lemma integrableOn_innerCritReal {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hbd : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      Bornology.IsBounded (Metric.laguerreCell μ.support p))
    (hV : IntegrableOn (cellVol μ) (W ×ˢ Set.univ) μ)
    (hX2 : IntegrableOn (fun p ↦ cellVol μ p * ‖p.1‖ ^ 2) (W ×ˢ Set.univ) μ)
    (hC2 : IntegrableOn (fun p ↦ cellVol μ p * ‖cellCentroid μ p‖ ^ 2) (W ×ˢ Set.univ) μ)
    (hwithin : IntegrableOn
      (fun p ↦ ∫ y in Metric.laguerreCell μ.support p, ‖y - cellCentroid μ p‖ ^ 2)
      (W ×ˢ Set.univ) μ)
    (a₀ : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun p ↦ ∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + a₀)‖ ^ 2)
      (W ×ˢ Set.univ) μ := by
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + a₀)‖ ^ 2 :=
    (measurable_innerCritReal a₀).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hdom : IntegrableOn (fun p ↦
      (∫ y in Metric.laguerreCell μ.support p, ‖y - cellCentroid μ p‖ ^ 2) +
      4 * (cellVol μ p * ‖p.1‖ ^ 2) + (4 * ‖a₀‖ ^ 2) * cellVol μ p +
      4 * (cellVol μ p * ‖cellCentroid μ p‖ ^ 2)) (W ×ˢ Set.univ) μ :=
    ((hwithin.add (hX2.const_mul 4)).add (hV.const_mul (4 * ‖a₀‖ ^ 2))).add (hC2.const_mul 4)
  refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  have hid := centroid_sq_dist_identity (Metric.measurableSet_laguerreCell μ.support p)
    (hbd p) (p.1 + a₀)
  change ‖∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + a₀)‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hid, ← cellVol_def,
    ← cellCentroid_def]
  have hnorm_sq : ‖p.1 + a₀ - cellCentroid μ p‖ ^ 2 ≤
      4 * ‖p.1‖ ^ 2 + 4 * ‖a₀‖ ^ 2 + 4 * ‖cellCentroid μ p‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (p.1 + a₀) (cellCentroid μ p)) 2
    have h2 := two_mul_le_add_sq ‖p.1 + a₀‖ ‖cellCentroid μ p‖
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p.1 a₀) 2
    have h4 := two_mul_le_add_sq ‖p.1‖ ‖a₀‖
    nlinarith [sq_nonneg ‖cellCentroid μ p‖]
  have hmul := mul_le_mul_of_nonneg_left hnorm_sq (cellVol_nonneg μ p)
  nlinarith [sq_nonneg ‖p.1‖]

private lemma inner_sub_Bn_eq {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 c : EuclideanSpace ℝ (Fin d)) {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hbd : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      Bornology.IsBounded (Metric.laguerreCell μ.support p))
    (hV : IntegrableOn (cellVol μ) (W ×ˢ Set.univ) μ)
    (hX : IntegrableOn (fun p ↦ cellVol μ p • p.1) (W ×ˢ Set.univ) μ)
    (hC : IntegrableOn (fun p ↦ cellVol μ p • cellCentroid μ p) (W ×ˢ Set.univ) μ)
    (hX2 : IntegrableOn (fun p ↦ cellVol μ p * ‖p.1‖ ^ 2) (W ×ˢ Set.univ) μ)
    (hC2 : IntegrableOn (fun p ↦ cellVol μ p * ‖cellCentroid μ p‖ ^ 2) (W ×ˢ Set.univ) μ)
    (hwithin : IntegrableOn
      (fun p ↦ ∫ y in Metric.laguerreCell μ.support p, ‖y - cellCentroid μ p‖ ^ 2)
      (W ×ˢ Set.univ) μ) :
    ⟪c - c0, Bn W μ⟫ = (1 / 2 : ℝ) *
      (Dn W μ * ‖c - c0‖ ^ 2 + critFun W lam0 c0 μ lam0 c0 - critFun W lam0 c0 μ lam0 c) := by
  have hint_c := integrableOn_innerCritReal hbd hV hX2 hC2 hwithin (c - c0)
  have hint_0 := integrableOn_innerCritReal hbd hV hX2 hC2 hwithin 0
  have hcrit_c : critFun W lam0 c0 μ lam0 c =
      (volume.real W)⁻¹ * ∫ p in W ×ˢ Set.univ,
        (∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + (c - c0))‖ ^ 2) ∂μ := by
    rw [critFun_eq hlam0]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    congr 1 with y
    rw [norm_sub_rev]
    congr 1
    simp_rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul]
    abel_nf
  have hcrit_0 : critFun W lam0 c0 μ lam0 c0 =
      (volume.real W)⁻¹ * ∫ p in W ×ˢ Set.univ,
        (∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + 0)‖ ^ 2) ∂μ := by
    rw [critFun_eq hlam0]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    congr 1 with y
    rw [norm_sub_rev]
    congr 1
    simp_rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul]
    abel_nf
  have hpt (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      (∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + (c - c0))‖ ^ 2) -
        (∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + 0)‖ ^ 2) =
      cellVol μ p * ‖c - c0‖ ^ 2 - 2 * ⟪c - c0, cellVol μ p • (cellCentroid μ p - p.1)⟫ := by
    have hid1 := centroid_sq_dist_identity (Metric.measurableSet_laguerreCell μ.support p)
      (hbd p) (p.1 + (c - c0))
    have hid0 := centroid_sq_dist_identity (Metric.measurableSet_laguerreCell μ.support p)
      (hbd p) (p.1 + 0)
    rw [hid1, hid0, ← cellVol_def, ← cellCentroid_def]
    have hsq1 : ‖p.1 + (c - c0) - cellCentroid μ p‖ ^ 2 =
        ‖c - c0‖ ^ 2 - 2 * ⟪c - c0, cellCentroid μ p - p.1⟫ +
          ‖p.1 + 0 - cellCentroid μ p‖ ^ 2 := by
      have hvec1 : p.1 + (c - c0) - cellCentroid μ p =
          (c - c0) - (cellCentroid μ p - p.1) := by abel
      have hvec0 : p.1 + 0 - cellCentroid μ p = -(cellCentroid μ p - p.1) := by abel
      rw [hvec1, hvec0, norm_sub_sq_real, norm_neg]
    rw [hsq1, real_inner_smul_right]
    ring
  have hpt' (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      (∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + (c - c0))‖ ^ 2) -
        (∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + 0)‖ ^ 2) =
      cellVol μ p * ‖c - c0‖ ^ 2 -
        2 * ((innerSL ℝ (c - c0))
          (((fun q ↦ cellVol μ q • cellCentroid μ q) - fun q ↦ cellVol μ q • q.1) p)) := by
    rw [hpt p, smul_sub]
    rfl
  have hsub_int : ∫ a in W ×ˢ Set.univ,
      (cellVol μ a * ‖c - c0‖ ^ 2 -
        2 * ((innerSL ℝ (c - c0))
          (((fun p ↦ cellVol μ p • cellCentroid μ p) - fun p ↦ cellVol μ p • p.1) a))) ∂μ =
      (∫ a in W ×ˢ Set.univ, cellVol μ a * ‖c - c0‖ ^ 2 ∂μ) -
        ∫ a in W ×ˢ Set.univ,
          2 * ((innerSL ℝ (c - c0))
            (((fun p ↦ cellVol μ p • cellCentroid μ p) - fun p ↦ cellVol μ p • p.1) a)) ∂μ :=
    integral_sub (hV.mul_const (‖c - c0‖ ^ 2))
      (((innerSL ℝ (c - c0)).integrable_comp (hC.sub hX)).const_mul 2)
  have hint_vec : ∫ a in W ×ˢ Set.univ,
      (((fun p ↦ cellVol μ p • cellCentroid μ p) - fun p ↦ cellVol μ p • p.1) a) ∂μ =
      ∫ p in W ×ˢ Set.univ, cellVol μ p • (cellCentroid μ p - p.1) ∂μ :=
    integral_congr_ae (.of_forall fun p ↦ (smul_sub _ _ _).symm)
  have hint_diff : ∫ p in W ×ˢ Set.univ,
      ((∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + (c - c0))‖ ^ 2) -
        (∫ y in Metric.laguerreCell μ.support p, ‖y - (p.1 + 0)‖ ^ 2)) ∂μ =
      (∫ p in W ×ˢ Set.univ, cellVol μ p ∂μ) * ‖c - c0‖ ^ 2 -
        2 * ⟪c - c0, ∫ p in W ×ˢ Set.univ, cellVol μ p • (cellCentroid μ p - p.1) ∂μ⟫ := by
    rw [integral_congr_ae (.of_forall hpt'), hsub_int,
      integral_mul_const, integral_const_mul,
      (innerSL ℝ (c - c0)).integral_comp_comm (hC.sub hX), hint_vec]
    rfl
  have hdiff_eq : critFun W lam0 c0 μ lam0 c - critFun W lam0 c0 μ lam0 c0 =
      Dn W μ * ‖c - c0‖ ^ 2 - 2 * ⟪c - c0, Bn W μ⟫ := by
    rw [hcrit_c, hcrit_0, ← mul_sub, ← integral_sub hint_c hint_0, hint_diff, Dn_def, Bn_def,
      real_inner_smul_right]
    ring
  linarith

private lemma ae_wlsIntegrable_seq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsAveragingSeq W) :
    ∀ n : ℕ, ∀ᵐ ω ∂P,
      IntegrableOn (cellVol (N ω)) (W n ×ˢ Set.univ) (N ω) ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p • p.1) (W n ×ˢ Set.univ) (N ω) ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p • cellCentroid (N ω) p) (W n ×ˢ Set.univ) (N ω) ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p * ‖p.1‖ ^ 2) (W n ×ˢ Set.univ) (N ω) ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p * ‖cellCentroid (N ω) p‖ ^ 2)
        (W n ×ˢ Set.univ) (N ω) ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p * ⟪cellCentroid (N ω) p, p.1⟫)
        (W n ×ˢ Set.univ) (N ω) ∧
      IntegrableOn
        (fun p ↦ ∫ y in Metric.laguerreCell (N ω).support p, ‖y - cellCentroid (N ω) p‖ ^ 2)
        (W n ×ˢ Set.univ) (N ω) :=
  fun n ↦ ae_wlsIntegrable_of_isBounded hF0 hFpos hN
    (hW.isCompact n).measurableSet (hW.isCompact n).isBounded

/-- **Lemma 6 (Part 2, `\label{lemma_common_limits}`, `main.tex:503`)**: along any convex
averaging sequence `W_n`, the volume-weighted centered cell centroid sum `B_n` converges
almost surely to `0`. -/
theorem ae_tendsto_Bn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsAveragingSeq W) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Bn (W n) (N ω)) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  have hDn := ae_tendsto_Dn hd hF0 hFpos hN hW
  have hT0 := criterion_func_asymptotics hd hF0 hFpos hN hW one_pos 0 1 0
  have hTj : ∀ j : Fin d, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ENNReal.ofReal
        (critFun (W n) 1 0 (N ω) 1 (EuclideanSpace.single j (1 : ℝ)))) atTop
        (𝓝 (critLimit Fmeas 1 0 1 (EuclideanSpace.single j (1 : ℝ)))) :=
    fun j ↦ criterion_func_asymptotics hd hF0 hFpos hN hW one_pos 0 1
      (EuclideanSpace.single j (1 : ℝ))
  have hbd := ae_isBounded_laguerreCell_all hF0 hFpos hN
  have hwls := ae_wlsIntegrable_seq hF0 hFpos hN hW
  filter_upwards [hDn, hT0, ae_all_iff.mpr hTj, hbd, ae_all_iff.mpr hwls] with
    ω hω_Dn hω_T0 hω_Tj hω_bd hω_wls
  have hlim_real (c : EuclideanSpace ℝ (Fin d))
      (hc : Tendsto (fun n ↦ ENNReal.ofReal (critFun (W n) 1 0 (N ω) 1 c)) atTop
        (𝓝 (critLimit Fmeas 1 0 1 c))) :
      Tendsto (fun n ↦ critFun (W n) 1 0 (N ω) 1 c) atTop
        (𝓝 (‖c - 0‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y)) := by
    rw [critLimit_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hc
    have hnn : 0 ≤ ‖c - 0‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y :=
      add_nonneg (sq_nonneg _)
        (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (pF_nonneg d Fmeas y))
    have hcomp := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hc
    rw [ENNReal.toReal_ofReal hnn] at hcomp
    exact hcomp.congr fun n ↦ ENNReal.toReal_ofReal (critFun_nonneg (W n) 1 0 (N ω) 1 c)
  have hT0_r := hlim_real 0 hω_T0
  have hcoord : ∀ j : Fin d, Tendsto (fun n ↦ Bn (W n) (N ω) j) atTop (𝓝 0) := by
    intro j
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hTj_r := hlim_real ej (hω_Tj j)
    have hsub_eq : ∀ n, Bn (W n) (N ω) j = (1 / 2 : ℝ) *
        (Dn (W n) (N ω) * ‖ej - 0‖ ^ 2 +
          critFun (W n) 1 0 (N ω) 1 0 - critFun (W n) 1 0 (N ω) 1 ej) := by
      intro n
      obtain ⟨hV, hX, hC, hX2, hC2, _, hwithin⟩ := hω_wls n
      have hid := inner_sub_Bn_eq one_pos 0 ej hω_bd hV hX hC hX2 hC2 hwithin
      simpa [ej, EuclideanSpace.inner_single_left] using hid
    have hlim_j : Tendsto (fun n ↦ (1 / 2 : ℝ) *
        (Dn (W n) (N ω) * ‖ej - 0‖ ^ 2 +
          critFun (W n) 1 0 (N ω) 1 0 - critFun (W n) 1 0 (N ω) 1 ej)) atTop (𝓝 0) := by
      have h0 : (1 / 2 : ℝ) * (1 * ‖ej - 0‖ ^ 2 +
          (‖(0 : EuclideanSpace ℝ (Fin d)) - 0‖ ^ 2 +
            ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y) -
          (‖ej - 0‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y)) = 0 := by
        simp only [sub_self, norm_zero, zero_pow two_ne_zero]
        ring
      rw [← h0]
      exact tendsto_const_nhds.mul
        (((hω_Dn.mul tendsto_const_nhds).add hT0_r).sub hTj_r)
    exact hlim_j.congr fun n ↦ (hsub_eq n).symm
  have heq_pi : (fun n ↦ Bn (W n) (N ω)) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ (fun n j ↦ Bn (W n) (N ω) j) := by
    ext n j; rfl
  rw [heq_pi]
  have hpi : Tendsto (fun n (j : Fin d) ↦ Bn (W n) (N ω) j) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr hcoord
  simpa using (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto 0 |>.comp hpi

/-- **Lemma 6 (`\label{lemma_common_limits}`, `main.tex:497–504`)**: along any convex averaging
sequence `W_n`, `D_n → 1` and `B_n → 0` almost surely as `n → ∞`. -/
theorem lemma_common_limits {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsAveragingSeq W) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ Dn (W n) (N ω)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ Bn (W n) (N ω)) atTop (𝓝 0) :=
  (ae_tendsto_Dn hd hF0 hFpos hN hW).and (ae_tendsto_Bn hd hF0 hFpos hN hW)

end Lemma6CommonLimits

section Lemma7AndCorollary1

/-- Change-of-variables representation of `M_n` directly over `μ` (`main.tex:552`). -/
lemma Mn_eq {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Mn W lam0 c0 μ = (volume.real W)⁻¹ *
      ∫ p in W ×ˢ (Set.univ : Set ℝ),
        cellVol μ p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 ∂μ := by
  rw [Mn_def, ← wlsMeas_def, wlsMeas_integral_eq hlam0]
  simp_rw [cellVol_map_f0 hlam0, f0_apply, smul_sub]

/-- **Lemma 7 (`\label{Mn0_limit_lemma}`, `main.tex:545–547`)**: along any convex averaging
sequence `W_n`, the strong convexity parameter `M_n` diverges to `∞` almost surely as
`n → ∞`. -/
theorem Mn0_limit_lemma {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsAveragingSeq W)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Mn (W n) lam0 c0 (N ω)) atTop atTop := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0,
      fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h⟩⟩
  have hDn := ae_tendsto_Dn hd hF0 hFpos hN hW
  have hwls := ae_wlsIntegrable_seq hF0 hFpos hN hW
  have h_nat : ∀ K : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ((K : ℝ) + 1) < Mn (W n) lam0 c0 (N ω) := by
    intro K
    let M : ℝ := 2 * ((K : ℝ) + 1)
    have hM_pos : 0 < M := by positivity
    let R : ℝ := lam0 * Real.sqrt M
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall c0 R
    have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hBb : Bornology.IsBounded B := Metric.isBounded_closedBall
    have hB_wls := ae_wlsIntegrable_of_isBounded hF0 hFpos hN hBm hBb
    filter_upwards [hDn, hB_wls, ae_all_iff.mpr hwls] with ω hω_Dn hω_B hω_wls
    let C_B : ℝ := ∫ p in B ×ˢ (Set.univ : Set ℝ), cellVol (N ω) p ∂(N ω)
    have hineq : ∀ᶠ n in atTop,
        M * Dn (W n) (N ω) - M * C_B / volume.real (W n) ≤ Mn (W n) lam0 c0 (N ω) := by
      filter_upwards [hW.volumeReal_pos] with n _
      obtain ⟨hV, _, _, hX2, _, _, _⟩ := hω_wls n
      have hBn_m : MeasurableSet (B ×ˢ (Set.univ : Set ℝ)) := hBm.prod MeasurableSet.univ
      have hint_quad : IntegrableOn
          (fun p ↦ cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2)
          (W n ×ˢ (Set.univ : Set ℝ)) (N ω) := by
        have hm_q : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 :=
          ((measurable_cellVol d).comp (measurable_const.prodMk measurable_id)).mul (by fun_prop)
        have hdom : IntegrableOn
            (fun p ↦ (2 * lam0⁻¹ ^ 2) * (cellVol (N ω) p * ‖p.1‖ ^ 2) +
              (2 * lam0⁻¹ ^ 2 * ‖c0‖ ^ 2) * cellVol (N ω) p)
            (W n ×ˢ (Set.univ : Set ℝ)) (N ω) :=
          (hX2.const_mul _).add (hV.const_mul _)
        refine hdom.mono' hm_q.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        have h1 : ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 = lam0⁻¹ ^ 2 * ‖p.1 - c0‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le), mul_pow]
        have h2 : ‖p.1 - c0‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖c0‖ ^ 2 := by
          have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le p.1 c0) 2
          have hb := two_mul_le_add_sq ‖p.1‖ ‖c0‖
          linarith
        rw [Real.norm_of_nonneg (mul_nonneg (cellVol_nonneg _ _) (sq_nonneg _)), h1]
        have hmul := mul_le_mul_of_nonneg_left h2
          (mul_nonneg (cellVol_nonneg (N ω) p) (sq_nonneg lam0⁻¹))
        nlinarith [sq_nonneg ‖p.1‖]
      have hint_ind : IntegrableOn
          (fun p ↦ M * (B ×ˢ (Set.univ : Set ℝ)).indicator (cellVol (N ω)) p)
          (W n ×ˢ (Set.univ : Set ℝ)) (N ω) := by
        have hm_i : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            M * (B ×ˢ (Set.univ : Set ℝ)).indicator (cellVol (N ω)) p :=
          measurable_const.mul
            (((measurable_cellVol d).comp (measurable_const.prodMk measurable_id)).indicator hBn_m)
        refine (hV.const_mul M).mono' hm_i.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        by_cases hp : p ∈ B ×ˢ (Set.univ : Set ℝ)
        · rw [indicator_of_mem hp]
          exact le_of_eq (Real.norm_of_nonneg (mul_nonneg hM_pos.le (cellVol_nonneg (N ω) p)))
        · rw [indicator_of_notMem hp, mul_zero, norm_zero]
          exact mul_nonneg hM_pos.le (cellVol_nonneg (N ω) p)
      have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
          M * cellVol (N ω) p ≤
            cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 +
              M * (B ×ˢ (Set.univ : Set ℝ)).indicator (cellVol (N ω)) p := by
        intro p
        have hv := cellVol_nonneg (N ω) p
        by_cases hp : p.1 ∈ B
        · have hp' : p ∈ B ×ˢ (Set.univ : Set ℝ) := ⟨hp, mem_univ _⟩
          rw [indicator_of_mem hp']
          nlinarith [sq_nonneg ‖lam0⁻¹ • (p.1 - c0)‖]
        · have hp' : p ∉ B ×ˢ (Set.univ : Set ℝ) := fun h ↦ hp h.1
          rw [indicator_of_notMem hp', mul_zero, add_zero]
          have hdist : R < ‖p.1 - c0‖ := by
            simpa [B, Metric.mem_closedBall, dist_eq_norm, not_le] using hp
          have hsqrt : Real.sqrt M < ‖lam0⁻¹ • (p.1 - c0)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le), inv_mul_eq_div,
              lt_div_iff₀ hlam0, mul_comm]
            exact hdist
          have hsq : M ≤ ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 := by
            calc M = Real.sqrt M ^ 2 := (Real.sq_sqrt hM_pos.le).symm
              _ ≤ ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 :=
                  pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt.le 2
          rw [mul_comm M]
          exact mul_le_mul_of_nonneg_left hsq hv
      have hint_sum : IntegrableOn
          (fun p ↦ cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 +
            M * (B ×ˢ (Set.univ : Set ℝ)).indicator (cellVol (N ω)) p)
          (W n ×ˢ (Set.univ : Set ℝ)) (N ω) :=
        hint_quad.add hint_ind
      have hint_mono :
          M * ∫ p in W n ×ˢ (Set.univ : Set ℝ), cellVol (N ω) p ∂(N ω) ≤
            (∫ p in W n ×ˢ (Set.univ : Set ℝ),
              cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 ∂(N ω)) + M * C_B := by
        calc M * ∫ p in W n ×ˢ (Set.univ : Set ℝ), cellVol (N ω) p ∂(N ω)
            = ∫ p in W n ×ˢ (Set.univ : Set ℝ), M * cellVol (N ω) p ∂(N ω) :=
                (integral_const_mul _ _).symm
          _ ≤ ∫ p in W n ×ˢ (Set.univ : Set ℝ),
                (cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 +
                  M * (B ×ˢ (Set.univ : Set ℝ)).indicator (cellVol (N ω)) p) ∂(N ω) :=
                integral_mono (hV.const_mul M) hint_sum hpt
          _ = (∫ p in W n ×ˢ (Set.univ : Set ℝ),
                  cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 ∂(N ω)) +
                ∫ p in W n ×ˢ (Set.univ : Set ℝ),
                  M * (B ×ˢ (Set.univ : Set ℝ)).indicator (cellVol (N ω)) p ∂(N ω) :=
                integral_add hint_quad hint_ind
          _ ≤ (∫ p in W n ×ˢ (Set.univ : Set ℝ),
                  cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 ∂(N ω)) + M * C_B := by
                refine add_le_add_right ?_ _
                rw [integral_const_mul, setIntegral_indicator hBn_m]
                refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
                exact setIntegral_mono_set hω_B.1
                  (ae_restrict_of_ae (.of_forall fun p ↦ cellVol_nonneg (N ω) p))
                  Set.inter_subset_right.eventuallySubset
      have hmul_inv := mul_le_mul_of_nonneg_left hint_mono
        (inv_nonneg.mpr (measureReal_nonneg (μ := volume) (s := W n)))
      rw [Mn_eq (W n) hlam0 c0 (N ω), Dn_def]
      calc M * ((volume.real (W n))⁻¹ * ∫ p in W n ×ˢ Set.univ, cellVol (N ω) p ∂N ω) -
            M * C_B / volume.real (W n)
          = (volume.real (W n))⁻¹ *
              (M * ∫ p in W n ×ˢ Set.univ, cellVol (N ω) p ∂N ω) -
            (volume.real (W n))⁻¹ * (M * C_B) := by ring
        _ ≤ (volume.real (W n))⁻¹ *
              ((∫ p in W n ×ˢ Set.univ,
                  cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 ∂N ω) + M * C_B) -
            (volume.real (W n))⁻¹ * (M * C_B) := sub_le_sub_right hmul_inv _
        _ = (volume.real (W n))⁻¹ *
              ∫ p in W n ×ˢ Set.univ,
                cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 ∂N ω := by ring
    have hlim : Tendsto (fun n ↦ M * Dn (W n) (N ω) - M * C_B / volume.real (W n)) atTop
        (𝓝 M) := by
      have h1 : Tendsto (fun n ↦ M * Dn (W n) (N ω)) atTop (𝓝 M) := by
        simpa using tendsto_const_nhds.mul hω_Dn
      have h2 : Tendsto (fun n ↦ M * C_B / volume.real (W n)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hW.tendsto_volumeReal_atTop
      simpa using h1.sub h2
    have hgt : ∀ᶠ n in atTop, ((K : ℝ) + 1) <
        M * Dn (W n) (N ω) - M * C_B / volume.real (W n) :=
      hlim.eventually (Ioi_mem_nhds (by dsimp only [M]; linarith))
    filter_upwards [hineq, hgt] with n h1 h2
    exact h2.trans_le h1
  filter_upwards [ae_all_iff.mpr h_nat] with ω hω
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_ge b
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hω K)
  exact ⟨N₀, fun n hn ↦ hK.trans (by linarith [hN₀ n hn])⟩

/-- **Corollary 1 (`\label{corr_consistentcy_lambda_c}`, `main.tex:571–573`)**: for any fixed
`c ∈ ℝ^d`, the profile minimizer `\bar{λ}_n(c)` converges almost surely to `λ₀` along any
convex averaging sequence `W_n`. -/
theorem corr_consistentcy_lambda_c {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsAveragingSeq W)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 c : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ lambdaOfC (W n) lam0 c0 (N ω) c) atTop (𝓝 lam0) := by
  have : NeZero d := ⟨by omega⟩
  have hT := criterion_func_asymptotics hd hF0 hFpos hN hW hlam0 c0 lam0 c
  have hM := Mn0_limit_lemma hd hF0 hFpos hN hW hlam0 c0
  have hbd := ae_isBounded_laguerreCell_all hF0 hFpos hN
  have hwls := ae_wlsIntegrable_seq hF0 hFpos hN hW
  filter_upwards [hT, hM, hbd, ae_all_iff.mpr hwls] with ω hω_T hω_M hω_bd hω_wls
  rw [critLimit_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hω_T
  let L : ℝ := ‖c - c0‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y
  have hL_nn : 0 ≤ L := add_nonneg (sq_nonneg _)
    (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (pF_nonneg d Fmeas y))
  have hT_r : Tendsto (fun n ↦ critFun (W n) lam0 c0 (N ω) lam0 c) atTop (𝓝 L) := by
    have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hω_T
    rw [ENNReal.toReal_ofReal hL_nn] at h
    exact h.congr fun n ↦ ENNReal.toReal_ofReal (critFun_nonneg (W n) lam0 c0 (N ω) lam0 c)
  have hsq_le : ∀ᶠ n in atTop,
      (lam0 - lambdaOfC (W n) lam0 c0 (N ω) c) ^ 2 ≤
        critFun (W n) lam0 c0 (N ω) lam0 c / Mn (W n) lam0 c0 (N ω) := by
    filter_upwards [hW.volumeReal_pos, hω_M.eventually_gt_atTop 0] with
      n hn_vol hn_Mn
    obtain ⟨hV, hX, hC, hX2, hC2, hCX, hwithin⟩ := hω_wls n
    have hquad := critFun_sub_lambdaOfC_eq (hW.isCompact n).measurableSet hn_vol hlam0 c0 (N ω)
      (fun p _ _ ↦ hω_bd p) hV hX hC hX2 hC2 hCX hwithin hn_Mn c
    rw [le_div_iff₀ hn_Mn, mul_comm]
    exact hquad
  have hsq_tend : Tendsto (fun n ↦ (lam0 - lambdaOfC (W n) lam0 c0 (N ω) c) ^ 2) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hT_r.div_atTop hω_M) (.of_forall fun _ ↦ sq_nonneg _) hsq_le
  have habs_tend : Tendsto (fun n ↦ |lam0 - lambdaOfC (W n) lam0 c0 (N ω) c|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hsq_tend.sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs, abs_sub_comm] using habs_tend

end Lemma7AndCorollary1

end Papers.arxiv_2606_02065
end

