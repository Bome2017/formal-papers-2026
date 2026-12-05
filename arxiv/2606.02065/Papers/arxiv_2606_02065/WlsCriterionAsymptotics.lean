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

public import Papers.arxiv_2606_02065.WlsEstimatorIdentities
public import Papers.arxiv_2606_02065.PoissonMeanExample
public import PaperLib.Probability.Ergodic.SpatialErgodic

import PaperLib.Probability.PointProcess.StationaryPalm.Stationarity
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Integral.Prod

/-! # Pointwise Asymptotics of the WLS Criterion Function (Theorem 2)

Formalization of Theorem 2 (`\label{criterion_func_asymptotics}`, `main.tex:488–493`, proof at
`main.tex:1031–1125`) of `arXiv:2606.02065v1`, proved under standard Lean axioms:
- `criterion_func_asymptotics`: for any `λ > 0` and `c ∈ ℝ^d`, `T_n(λ, c) → T(λ, c)` almost
  surely along any convex averaging sequence `W_n`, converging to `‖c - c₀‖² + ∫ ‖y‖² p_F(y) dy`
  when `λ = λ₀` and diverging to `∞` when `λ ≠ λ₀`.
-/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal Topology BigOperators
open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2606_02065

section CriterionFunctionAsymptotics

private lemma nontrivial_euclidean (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0,
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h⟩⟩

private lemma measurable_critKernel_real {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ y in Metric.laguerreCell q.2.support q.1,
        ‖lam • (lam0⁻¹ • q.1.1 - lam0⁻¹ • c0) + c - y‖ ^ 2 := by
  let S : Set (((EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
      EuclideanSpace ℝ (Fin d)) :=
    {t | t.2 ∈ Metric.laguerreCell t.1.2.support t.1.1}
  have hS : MeasurableSet S := (measurableSet_mem_laguerreCell_support d).preimage
    (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  let F : ((EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    S.indicator fun r ↦ ‖lam • (lam0⁻¹ • r.1.1.1 - lam0⁻¹ • c0) + c - r.2‖ ^ 2
  have hF_m : Measurable F := (by fun_prop : Measurable fun r :
      ((EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
        EuclideanSpace ℝ (Fin d) ↦
      ‖lam • (lam0⁻¹ • r.1.1.1 - lam0⁻¹ • c0) + c - r.2‖ ^ 2).indicator hS
  have heq : (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ y in Metric.laguerreCell q.2.support q.1,
        ‖lam • (lam0⁻¹ • q.1.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) = fun q ↦ ∫ y, F (q, y) := by
    ext1 q; rw [← integral_indicator (Metric.measurableSet_laguerreCell _ _)]; congr 1 with y
  exact heq ▸ hF_m.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_critShiftIntegrand {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Measurable fun q : ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ u in Metric.laguerreCell q.2.support (0, q.1), ‖v - u‖ ^ 2 := by
  have h := (measurable_critKernel_real 1 0 1 v).comp
    (((measurable_const (a := (0 : EuclideanSpace ℝ (Fin d)))).prodMk measurable_fst).prodMk
      measurable_snd)
  simpa only [Function.comp_def, inv_one, smul_zero, sub_self, one_smul, zero_add] using h

private lemma measurable_critKernelENN_eval {d : ℕ} (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      critKernelENN lam0 c0 lam c q.1 q.2 := by
  let S : Set (((EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
      EuclideanSpace ℝ (Fin d)) :=
    {t | t.2 ∈ Metric.laguerreCell t.1.2.support t.1.1}
  have hS : MeasurableSet S := (measurableSet_mem_laguerreCell_support d).preimage
    (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  let F : ((EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
      EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    S.indicator fun r ↦
      ENNReal.ofReal (‖lam • (lam0⁻¹ • r.1.1.1 - lam0⁻¹ • c0) + c - r.2‖ ^ 2)
  have hF_m : Measurable F := (by fun_prop : Measurable fun r :
      ((EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
        EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖lam • (lam0⁻¹ • r.1.1.1 - lam0⁻¹ • c0) + c - r.2‖ ^ 2)).indicator hS
  have heq : (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      critKernelENN lam0 c0 lam c q.1 q.2) = fun q ↦ ∫⁻ y, F (q, y) := by
    ext1 q; rw [critKernelENN_def, ← lintegral_indicator (Metric.measurableSet_laguerreCell _ _)]
    congr 1 with y
  exact heq ▸ hF_m.lintegral_prod_right'

private lemma integral_laguerreCell_markedShift_eq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (p : EuclideanSpace ℝ (Fin d) × ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ u in Metric.laguerreCell (μ.markedShift p.1).support (0, p.2), ‖v - u‖ ^ 2 =
      ∫ y in Metric.laguerreCell μ.support p, ‖p.1 + v - y‖ ^ 2 := by
  have hcell : Metric.laguerreCell (μ.markedShift p.1).support (0, p.2) =
      (-p.1) +ᵥ Metric.laguerreCell μ.support p := by
    simpa only [sub_self] using laguerreCell_support_markedShift p.1 μ p
  let C := Metric.laguerreCell μ.support p
  have hCm : MeasurableSet C := Metric.measurableSet_laguerreCell μ.support p
  rw [hcell, ← integral_indicator (hCm.const_vadd (-p.1)),
    ← integral_sub_right_eq_self _ p.1, ← integral_indicator hCm]
  congr 1; ext1 y
  by_cases hy : y ∈ C
  · have hmem : y - p.1 ∈ (-p.1) +ᵥ C := by
      rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
      simpa [sub_eq_add_neg, add_assoc] using hy
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
    congr 1; rw [show p.1 + v - y = v - (y - p.1) by abel]
  · have hmem : y - p.1 ∉ (-p.1) +ᵥ C := by
      rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
      simpa [sub_eq_add_neg, add_assoc] using hy
    simp [hy, hmem]

private lemma critFun_eq_spatialAvg_at_lam0 {d : ℕ}
    (W : Set (EuclideanSpace ℝ (Fin d))) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (c : EuclideanSpace ℝ (Fin d)) :
    critFun W lam0 c0 μ lam0 c =
      (volume.real W)⁻¹ *
        ∫ p in W ×ˢ (Set.univ : Set ℝ),
          (∫ u in Metric.laguerreCell (μ.markedShift p.1).support (0, p.2),
            ‖c - c0 - u‖ ^ 2) ∂μ := by
  rw [critFun_eq hlam0]; congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  have heq : (∫ y in Metric.laguerreCell μ.support p,
        ‖lam0 • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) =
      ∫ y in Metric.laguerreCell μ.support p, ‖p.1 + (c - c0) - y‖ ^ 2 := by
    refine setIntegral_congr_fun (Metric.measurableSet_laguerreCell _ _) fun y _ ↦ ?_
    rw [show lam0 • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y = p.1 + (c - c0) - y by
      simp_rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul]; abel]
  rw [heq, ← integral_laguerreCell_markedShift_eq μ p (c - c0)]

private lemma integrableOn_crit_of_wls {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hbd : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      Bornology.IsBounded (Metric.laguerreCell μ.support p))
    (hV : IntegrableOn (cellVol μ) (W ×ˢ Set.univ) μ)
    (hX2 : IntegrableOn (fun p ↦ cellVol μ p * ‖p.1‖ ^ 2) (W ×ˢ Set.univ) μ)
    (hC2 : IntegrableOn (fun p ↦ cellVol μ p * ‖cellCentroid μ p‖ ^ 2) (W ×ˢ Set.univ) μ)
    (hwithin : IntegrableOn
      (fun p ↦ ∫ y in Metric.laguerreCell μ.support p, ‖y - cellCentroid μ p‖ ^ 2)
      (W ×ˢ Set.univ) μ)
    (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun p ↦ ∫ y in Metric.laguerreCell μ.support p,
      ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) (W ×ˢ Set.univ) μ := by
  let g := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
    ∫ y in Metric.laguerreCell μ.support p, ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2
  have hm : Measurable g :=
    (measurable_critKernel_real lam0 c0 lam c).comp (measurable_id.prodMk measurable_const)
  let c₁ : ℝ := 4 * (lam / lam0) ^ 2
  let c₂ : ℝ := 4 * ‖c - (lam / lam0) • c0‖ ^ 2
  have hdom : IntegrableOn (fun p ↦
      (∫ y in Metric.laguerreCell μ.support p, ‖y - cellCentroid μ p‖ ^ 2) +
      c₁ * (cellVol μ p * ‖p.1‖ ^ 2) + c₂ * cellVol μ p +
      4 * (cellVol μ p * ‖cellCentroid μ p‖ ^ 2)) (W ×ˢ Set.univ) μ :=
    ((hwithin.add (hX2.const_mul c₁)).add (hV.const_mul c₂)).add (hC2.const_mul 4)
  refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  have hid := centroid_sq_dist_identity (Metric.measurableSet_laguerreCell μ.support p)
    (hbd p) (lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c)
  have hrev : ∫ y in Metric.laguerreCell μ.support p,
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2 =
      ∫ y in Metric.laguerreCell μ.support p,
        ‖y - (lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c)‖ ^ 2 := by
    congr 1 with y; rw [norm_sub_rev]
  change ‖∫ y in Metric.laguerreCell μ.support p,
      ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hrev, hid,
    ← cellVol_def, ← cellCentroid_def]
  have hvec : lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - cellCentroid μ p =
      ((lam / lam0) • p.1 + (c - (lam / lam0) • c0)) - cellCentroid μ p := by
    simp_rw [smul_sub, smul_smul, div_eq_mul_inv, mul_comm lam lam0⁻¹]; abel
  have hnorm_sq : ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - cellCentroid μ p‖ ^ 2 ≤
      c₁ * ‖p.1‖ ^ 2 + c₂ + 4 * ‖cellCentroid μ p‖ ^ 2 := by
    rw [hvec]
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le ((lam / lam0) • p.1 + (c - (lam / lam0) • c0)) (cellCentroid μ p)) 2
    have h2 := two_mul_le_add_sq ‖(lam / lam0) • p.1 + (c - (lam / lam0) • c0)‖
      ‖cellCentroid μ p‖
    have h3 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le ((lam / lam0) • p.1) (c - (lam / lam0) • c0)) 2
    have h4 := two_mul_le_add_sq ‖(lam / lam0) • p.1‖ ‖c - (lam / lam0) • c0‖
    have h5 : ‖(lam / lam0) • p.1‖ ^ 2 = (lam / lam0) ^ 2 * ‖p.1‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [c₁, c₂]
    nlinarith [sq_nonneg ‖cellCentroid μ p‖]
  have hmul := mul_le_mul_of_nonneg_left hnorm_sq (cellVol_nonneg μ p)
  nlinarith [sq_nonneg ‖p.1‖]

private lemma lintegral_critFun_unitCube_eq_palm {d : ℕ} [NeZero d]
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ η, ENNReal.ofReal (critFun (cubeWindow d 1) 1 0 η 1 v)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw =
      ∫⁻ m, ∫⁻ η, critKernelENN 1 0 1 v (0, m) η
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw ∂Fmeas := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  let Λ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := (volume : Measure _).prod Fmeas
  let Q := Λ.poissonLaw
  have hQ : IsPoissonRandomMeasure Q id Λ := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let W₀ := cubeWindow d 1
  have hW₀_body : Convex.IsConvexBody W₀ := isConvexBody_cubeWindow (d := d) le_rfl
  have hW₀m : MeasurableSet W₀ := hW₀_body.measurableSet
  have hW₀b : Bornology.IsBounded W₀ := hW₀_body.isBounded
  have hW₀vol1 : volume.real W₀ = 1 := by simpa using volumeReal_cubeWindow (NeZero.pos d) le_rfl
  have hW₀vol : volume W₀ = 1 := by
    rw [← ENNReal.ofReal_one, ← hW₀vol1, Measure.real, ENNReal.ofReal_toReal hW₀_body.volume_ne_top]
  have h1inv : (volume.real W₀)⁻¹ = 1 := by rw [hW₀vol1, inv_one]
  have hL_eq : ∫⁻ η, ENNReal.ofReal (critFun W₀ 1 0 η 1 v) ∂Q =
      ∫⁻ η, ∫⁻ p in W₀ ×ˢ Set.Ioi (0 : ℝ), critKernelENN 1 0 1 v p η ∂η ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_measure_upperHalf_compl_eq_zero hF0 hQ,
      ae_isBounded_laguerreCell_all hF0 hFpos hQ,
      ae_wlsIntegrable_of_isBounded hF0 hFpos hQ hW₀m hW₀b] with η hU hbd ⟨hV, _, _, hX2, hC2, _,
        hw⟩
    dsimp only [id_eq] at hU hbd hV hX2 hC2 hw
    have hint_k : IntegrableOn (fun p ↦ ∫ y in Metric.laguerreCell η.support p,
        ‖(1 : ℝ) • ((1 : ℝ)⁻¹ • p.1 - (1 : ℝ)⁻¹ • (0 : EuclideanSpace ℝ (Fin d))) + v - y‖ ^ 2)
        (W₀ ×ˢ Set.Ioi (0 : ℝ)) η :=
      (integrableOn_crit_of_wls hbd hV hX2 hC2 hw 1 0 1 v).mono_set
        (Set.prod_mono Subset.rfl (Set.subset_univ _))
    rw [critFun_eq one_pos, h1inv, one_mul,
      setIntegral_congr_set (ae_prod_univ_eq_Ioi (Set.compl_Ioi (a := (0 : ℝ)) ▸ hU) W₀),
      ofReal_integral_eq_lintegral_ofReal hint_k
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    refine setLIntegral_congr_fun (hW₀m.prod measurableSet_Ioi) fun p _ ↦ ?_
    obtain ⟨R, hR⟩ := (hbd p).subset_closedBall 0
    have hint_y : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖(1 : ℝ) • ((1 : ℝ)⁻¹ • p.1 - (1 : ℝ)⁻¹ • (0 : EuclideanSpace ℝ (Fin d))) + v - y‖ ^ 2)
        (Metric.laguerreCell η.support p) volume :=
      ((continuousOn_const.sub continuousOn_id).norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R) |>.mono_set hR
    rw [critKernelENN_def, ← ofReal_integral_eq_lintegral_ofReal hint_y
      (.of_forall fun _ ↦ sq_nonneg _)]
  change ∫⁻ η, ENNReal.ofReal (critFun W₀ 1 0 η 1 v) ∂Q = _
  rw [hL_eq]
  let B := W₀ ×ˢ Set.Ioi (0 : ℝ)
  have hB : MeasurableSet B := hW₀m.prod measurableSet_Ioi
  let g : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
    (B ×ˢ (univ : Set _)).indicator fun q ↦ critKernelENN 1 0 1 v q.1 q.2
  have hg : Measurable g :=
    (measurable_critKernelENN_eval 1 0 1 v).indicator (hB.prod MeasurableSet.univ)
  have hrew : (∫⁻ η, ∫⁻ p in W₀ ×ˢ Set.Ioi (0 : ℝ), critKernelENN 1 0 1 v p η ∂η ∂Q) =
      ∫⁻ η, ∫⁻ p, g (p, id η) ∂id η ∂Q := by
    refine lintegral_congr fun η ↦ ?_
    rw [← lintegral_indicator hB]
    exact lintegral_congr fun p ↦ by by_cases hp : p ∈ B <;> simp [g, B, hp]
  have hstat := isStationaryMarkedMeasureLaw_iff.mp
    (isStationaryMarkedMeasureLaw_poissonLaw_prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
      Fmeas)
  have hshift (x : EuclideanSpace ℝ (Fin d)) (m : ℝ) :
      ∫⁻ η, critKernelENN 1 0 1 v (x, m) (η + Measure.dirac (x, m)) ∂Q =
        ∫⁻ η, critKernelENN 1 0 1 v (0, m) η ∂Q := by
    have hadd : (fun η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        critKernelENN 1 0 1 v (x, m) (η + Measure.dirac (x, m))) =
        fun η ↦ critKernelENN 1 0 1 v (x, m) η := by
      ext1 η; simp only [critKernelENN_def, laguerreCell_support_add_dirac,
        Metric.laguerreCell_insert_self]
    rw [hadd]
    change ∫⁻ η, critKernelENN 1 0 1 v (x, m) η ∂Λ.poissonLaw = _
    rw [← (hstat (-x))]
    have hm_ck : Measurable fun η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        critKernelENN 1 0 1 v (x, m) η :=
      (measurable_critKernelENN_eval 1 0 1 v).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hm_ck (Measure.measurable_markedShift (-x))]
    refine lintegral_congr fun η ↦ ?_
    simp only [critKernelENN_def, inv_one, one_smul, smul_zero, sub_zero]
    have hcell : Metric.laguerreCell (η.markedShift (-x)).support (x, m) =
        x +ᵥ Metric.laguerreCell η.support (0, m) := by
      simpa only [zero_sub, neg_neg] using laguerreCell_support_markedShift (-x) η (0, m)
    rw [hcell]
    let C := Metric.laguerreCell η.support (0, m)
    have hCm : MeasurableSet C := Metric.measurableSet_laguerreCell η.support (0, m)
    rw [← lintegral_indicator (hCm.const_vadd x), ← lintegral_add_left_eq_self _ x,
      ← lintegral_indicator hCm]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ C
    · have hmem : x + u ∈ x +ᵥ C := ⟨u, hu, rfl⟩
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hu]
      congr 1; simp [show x + v - (x + u) = v - u by abel]
    · have hmem : x + u ∉ x +ᵥ C := fun ⟨w, hw, hweq⟩ ↦
        hu ((add_left_cancel (show x + w = x + u from hweq)) ▸ hw)
      simp [hu, hmem]
  have hinner (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      ∫⁻ η, g (p, id η + Measure.dirac p) ∂Q =
        B.indicator (fun q ↦ ∫⁻ η, critKernelENN 1 0 1 v (0, q.2) η ∂Q) p := by
    by_cases hp : p ∈ B
    · simp only [g, indicator_of_mem (mk_mem_prod hp (mem_univ _)), indicator_of_mem hp, id_eq]
      exact hshift p.1 p.2
    · simp [g, hp]
  have hm_m : Measurable fun m : ℝ ↦ ∫⁻ η, critKernelENN 1 0 1 v (0, m) η ∂Q :=
    ((measurable_critKernelENN_eval 1 0 1 v).comp
      (((measurable_const (a := (0 : EuclideanSpace ℝ (Fin d)))).prodMk
        measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  rw [hrew, hQ.lintegral_mecke hg, lintegral_congr hinner, lintegral_indicator hB,
    ← Measure.prod_restrict]
  have heq_f : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫⁻ η, critKernelENN 1 0 1 v (0, q.2) η ∂Q) =
      fun q ↦ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) q.1 *
        (fun m : ℝ ↦ ∫⁻ η, critKernelENN 1 0 1 v (0, m) η ∂Q) q.2 := by
    ext1 q; rw [one_mul]
  rw [heq_f, lintegral_prod_mul (f := fun _ ↦ (1 : ℝ≥0∞)) (by fun_prop) hm_m.aemeasurable,
    setLIntegral_const, one_mul, hW₀vol, one_mul,
    ← lintegral_add_compl (fun m ↦ ∫⁻ η, critKernelENN 1 0 1 v (0, m) η ∂Q) measurableSet_Ioi
      (μ := Fmeas),
    show (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 by ext; simp,
    setLIntegral_measure_zero _ _ hF0, add_zero]

private lemma palm_critShift_eq_and_lt_top {d : ℕ} [NeZero d]
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    let Q := ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw
    let f : ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun q ↦
      ∫ u in Metric.laguerreCell q.2.support (0, q.1), ‖v - u‖ ^ 2
    (∫⁻ m, ∫⁻ η, ‖f (m, η + Measure.dirac (0, m))‖ₑ ∂Q ∂Fmeas < ∞) ∧
    (∫ m, ∫ η, f (m, η + Measure.dirac (0, m)) ∂Q ∂Fmeas =
      ‖v‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y) := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  let Λ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := (volume : Measure _).prod Fmeas
  let Q := Λ.poissonLaw
  let f : ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun q ↦
    ∫ u in Metric.laguerreCell q.2.support (0, q.1), ‖v - u‖ ^ 2
  have hQ : IsPoissonRandomMeasure Q id Λ := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let W₀ := cubeWindow d 1
  have hW₀_body : Convex.IsConvexBody W₀ := isConvexBody_cubeWindow (d := d) le_rfl
  have hE := criterion_function_expected_value_lemma hF0 hFpos hQ hW₀_body.measurableSet
    hW₀_body.isBounded hW₀_body.volumeReal_pos one_pos 0 1 v
  have hint := integrable_critFun hF0 hFpos hQ hW₀_body.measurableSet hW₀_body.isBounded
    one_pos 0 1 v
  dsimp only [id_eq] at hint hE
  have hL : ∫⁻ η, ENNReal.ofReal (critFun W₀ 1 0 η 1 v) ∂Q =
      ENNReal.ofReal (‖v‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun η ↦ critFun_nonneg _ _ _ η _ _),
      hE.2.1, sub_zero]
  have hpalm_eq : ∀ m : ℝ, ∀ᵐ η ∂Q,
      ‖f (m, η + Measure.dirac (0, m))‖ₑ = critKernelENN 1 0 1 v (0, m) η := fun m ↦ by
    filter_upwards [ae_isBounded_laguerreCell_all hF0 hFpos hQ] with η hbd
    dsimp only [f]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]
    obtain ⟨R, hR⟩ := (hbd (0, m)).subset_closedBall 0
    have hint_u : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖v - u‖ ^ 2)
        (Metric.laguerreCell η.support (0, m)) volume :=
      ((continuousOn_const.sub continuousOn_id).norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R) |>.mono_set hR
    rw [critKernelENN_def, ofReal_integral_eq_lintegral_ofReal hint_u
      (.of_forall fun _ ↦ sq_nonneg _)]
    congr 1; ext1 u; simp
  have hpalm_enn : ∫⁻ m, ∫⁻ η, ‖f (m, η + Measure.dirac (0, m))‖ₑ ∂Q ∂Fmeas =
      ENNReal.ofReal (‖v‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y) := by
    calc ∫⁻ m, ∫⁻ η, ‖f (m, η + Measure.dirac (0, m))‖ₑ ∂Q ∂Fmeas
        = ∫⁻ m, ∫⁻ η, critKernelENN 1 0 1 v (0, m) η ∂Q ∂Fmeas :=
          lintegral_congr fun m ↦ lintegral_congr_ae (hpalm_eq m)
      _ = ENNReal.ofReal (‖v‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y) :=
          (lintegral_critFun_unitCube_eq_palm hF0 hFpos v).symm.trans hL
  have hfin : ∫⁻ m, ∫⁻ η, ‖f (m, η + Measure.dirac (0, m))‖ₑ ∂Q ∂Fmeas < ∞ :=
    hpalm_enn ▸ ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  let F : ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun q ↦ f (q.1, q.2 + Measure.dirac (0, q.1))
  have hF_m : Measurable F := (measurable_critShiftIntegrand v).comp
    (measurable_fst.prodMk (measurable_snd.add
      (Measure.measurable_dirac.comp
        ((measurable_const (a := (0 : EuclideanSpace ℝ (Fin d)))).prodMk measurable_fst))))
  have hF_int : Integrable F (Fmeas.prod Q) := ⟨hF_m.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_m.eNorm.aemeasurable]; exact hfin⟩
  have hF_nn : 0 ≤ F := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hreal : ENNReal.ofReal (∫ m, ∫ η, F (m, η) ∂Q ∂Fmeas) =
      ENNReal.ofReal (‖v‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y) := by
    rw [← integral_prod _ hF_int, ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn),
      lintegral_prod _ hF_m.ennreal_ofReal.aemeasurable]
    have hof : (fun m ↦ ∫⁻ η, ENNReal.ofReal (F (m, η)) ∂Q) =
        fun m ↦ ∫⁻ η, ‖F (m, η)‖ₑ ∂Q := by
      ext1 m; congr 1 with η; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn (m, η))]
    rw [hof]; exact hpalm_enn
  have hlhs_nn : 0 ≤ ∫ m, ∫ η, F (m, η) ∂Q ∂Fmeas :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hrhs_nn : 0 ≤ ‖v‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y :=
    add_nonneg (sq_nonneg _)
      (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (pF_nonneg d Fmeas y))
  have htoReal := congrArg ENNReal.toReal hreal
  rwa [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal hrhs_nn] at htoReal

private lemma criterion_func_asymptotics_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsAveragingSeq W)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 c : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ENNReal.ofReal (critFun (W n) lam0 c0 (N ω) lam0 c)) atTop
        (𝓝 (critLimit Fmeas lam0 c0 lam0 c)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean d
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  obtain ⟨hf_int, hf_mean⟩ := palm_critShift_eq_and_lt_top (d := d) hF0 hFpos (c - c0)
  have herg := hN.ae_tendsto_spatialAvg_markedShift hW (measurable_critShiftIntegrand (c - c0))
    hf_int
  have hvol1 : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1) /
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = 1 :=
    div_self
      (Convex.isConvexBody_closedBall (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).volumeReal_pos.ne'
  rw [hvol1, one_mul, hf_mean] at herg
  filter_upwards [herg] with ω hω
  rw [critLimit_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  refine (ENNReal.tendsto_ofReal hω).congr fun n ↦ ?_
  rw [critFun_eq_spatialAvg_at_lam0 (W n) hlam0 c0 (N ω) c]

private lemma centroid_sub_norm_le_of_subset_ball {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKm : MeasurableSet K)
    {x : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hK : K ⊆ Metric.ball x R) (hpos : 0 < volume.real K) :
    ‖Convex.centroid K - x‖ ≤ R := by
  have hK_lt : volume K < ∞ :=
    (measure_mono (hK.trans Metric.ball_subset_closedBall)).trans_lt
      (isCompact_closedBall x R).measure_lt_top
  have hfm : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_lt⟩
  have hint_id : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ y) K volume :=
    (continuousOn_id.integrableOn_compact (isCompact_closedBall x R)).mono_set
      (hK.trans Metric.ball_subset_closedBall)
  have hdiff : ∫ y in K, (y - x) = volume.real K • (Convex.centroid K - x) := by
    rw [integral_sub hint_id (integrableOn_const hK_lt.ne), integral_const, measureReal_def,
      Measure.restrict_apply_univ, ← measureReal_def, Convex.centroid_def, smul_sub, smul_smul,
      mul_inv_cancel₀ hpos.ne', one_smul]
  have hnorm_int : ‖∫ y in K, (y - x)‖ ≤ volume.real K * R := by
    calc ‖∫ y in K, (y - x)‖ ≤ ∫ y in K, ‖y - x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K, R := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (integrableOn_const hK_lt.ne) ((ae_restrict_mem hKm).mono fun _ hy ↦
              (Metric.mem_ball.mp (hK hy)).le)
      _ = volume.real K * R := by
          rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
            ← measureReal_def]
  rw [hdiff, norm_smul, Real.norm_of_nonneg hpos.le] at hnorm_int
  exact (mul_le_mul_iff_right₀ hpos).mp (by simpa [mul_comm] using hnorm_int)

private def asympD (d : ℕ) (z : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {q | q.2 < (Real.sqrt z / 2) ^ 2 + z + z / 4 ∧
    ‖q.1‖ < Real.sqrt z / 2 + Real.sqrt ((Real.sqrt z / 2) ^ 2 + z + z / 4 - q.2)}

private def asympB (d : ℕ) (z : ℝ) (j : Metric.StdConeIdx d) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ((Metric.ball 0 (2 * Real.sqrt z + 1) \ Metric.closedBall 0 (2 * Real.sqrt z)) ∩
    interior (Metric.stdConeFamily d j)) ×ˢ Set.Ioc 0 z

private def asympEv (d : ℕ) (z : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :=
  {η | η (asympD d z) = 0 ∧ ∀ j : Metric.StdConeIdx d, 0 < η (asympB d z j)}

private def asympInd (d : ℕ) (z : ℝ) :
    ℝ × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
  (Set.Ioc 0 z ×ˢ asympEv d z).indicator fun _ ↦ 1

private lemma isOpen_asympD (d : ℕ) (z : ℝ) : IsOpen (asympD d z) :=
  (isOpen_lt continuous_snd continuous_const).inter
    (isOpen_lt (continuous_norm.comp continuous_fst)
      (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub continuous_snd))))

private lemma measurableSet_asympB (d : ℕ) (z : ℝ) (j : Metric.StdConeIdx d) :
    MeasurableSet (asympB d z j) :=
  ((Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).inter isOpen_interior).measurableSet.prod
    measurableSet_Ioc

private lemma measurableSet_asympEv (d : ℕ) (z : ℝ) : MeasurableSet (asympEv d z) := by
  have heq : asympEv d z =
      (fun η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ η (asympD d z)) ⁻¹' {0} ∩
        ⋂ j : Metric.StdConeIdx d,
          {η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) | (0 : ℝ≥0∞) < η (asympB d z j)} := by
    ext η; simp [asympEv]
  rw [heq]
  exact ((measurableSet_singleton 0).preimage
    (Measure.measurable_coe (isOpen_asympD d z).measurableSet)).inter
    (MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_const (Measure.measurable_coe (measurableSet_asympB d z j)))

private lemma asympEv_measure_pos {d : ℕ} (hd : 1 ≤ d)
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) {z : ℝ} (hz_pos : 0 < z)
    (hz_meas_pos : 0 < Fmeas (Set.Ioc 0 z)) :
    0 < ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw (asympEv d z) := by
  have : NeZero d := ⟨by omega⟩
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  let Λ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := (volume : Measure _).prod Fmeas
  let Q := Λ.poissonLaw
  have hQ : IsPoissonRandomMeasure Q id Λ := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let A : Option (Metric.StdConeIdx d) → Set (EuclideanSpace ℝ (Fin d) × ℝ)
    | none => asympD d z
    | some j => asympB d z j
  have hA_m (i : Option (Metric.StdConeIdx d)) : MeasurableSet (A i) := by
    cases i with
    | none => exact (isOpen_asympD d z).measurableSet
    | some j => exact measurableSet_asympB d z j
  have hD_disj (j : Metric.StdConeIdx d) : Disjoint (asympD d z) (asympB d z j) := by
    rw [Set.disjoint_left]; intro q hqD hqB
    have hq2_pos : 0 < q.2 := hqB.2.1
    have hq1_gt : 2 * Real.sqrt z < ‖q.1‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hqB.1.1.2
    have hr2 : (Real.sqrt z / 2) ^ 2 = z / 4 := by
      rw [div_pow, Real.sq_sqrt hz_pos.le]; norm_num
    have hsqrt_lt :
        Real.sqrt ((Real.sqrt z / 2) ^ 2 + z + z / 4 - q.2) < (3 / 2 : ℝ) * Real.sqrt z := by
      have hnn : 0 ≤ (Real.sqrt z / 2) ^ 2 + z + z / 4 - q.2 := by linarith [hqB.2.2]
      calc Real.sqrt ((Real.sqrt z / 2) ^ 2 + z + z / 4 - q.2)
          < Real.sqrt ((9 / 4 : ℝ) * z) := Real.sqrt_lt_sqrt hnn (by linarith)
        _ = (3 / 2 : ℝ) * Real.sqrt z := by
            rw [Real.sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have hq1_lt : ‖q.1‖ < 2 * Real.sqrt z := by linarith [hqD.2]
    linarith
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i₁ i₂ hii
    cases i₁ with
    | none => cases i₂ with
      | none => exact absurd rfl hii
      | some j => exact hD_disj j
    | some j₁ => cases i₂ with
      | none => exact (hD_disj j₁).symm
      | some j₂ =>
        rw [Function.onFun, Set.disjoint_left]; intro q hq1 hq2
        exact Set.disjoint_left.mp (Metric.pairwise_disjoint_interior_stdConeFamily d
          fun h ↦ hii (congrArg some h)) hq1.1.2 hq2.1.2
  have hD_fin : Λ (asympD d z) < ∞ := by
    let R_D : ℝ := Real.sqrt z / 2 + Real.sqrt ((Real.sqrt z / 2) ^ 2 + z + z / 4)
    have hsub : asympD d z ⊆
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_D ×ˢ
          Set.Icc 0 ((Real.sqrt z / 2) ^ 2 + z + z / 4)) ∪ (Set.univ ×ˢ Set.Iic 0) := by
      intro q hq; by_cases hq2 : 0 ≤ q.2
      · left; refine ⟨?_, ⟨hq2, hq.1.le⟩⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle : Real.sqrt ((Real.sqrt z / 2) ^ 2 + z + z / 4 - q.2) ≤
            Real.sqrt ((Real.sqrt z / 2) ^ 2 + z + z / 4) :=
          Real.sqrt_le_sqrt (by linarith)
        have hlt := hq.2
        dsimp only [R_D]
        linarith
      · right; exact ⟨mem_univ _, (not_le.mp hq2).le⟩
    have hnull : Λ (Set.univ ×ˢ Set.Iic 0) = 0 := by
      dsimp only [Λ]; rw [Measure.prod_prod, hF0, mul_zero]
    exact (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨((isCompact_closedBall 0 R_D).prod isCompact_Icc).measure_lt_top,
        by rw [hnull]; exact ENNReal.zero_lt_top⟩))
  have hB_pos (j : Metric.StdConeIdx d) : 0 < Λ (asympB d z j) := by
    dsimp only [Λ, asympB]; rw [Measure.prod_prod]
    exact ENNReal.mul_pos (Metric.volume_annulus_inter_interior_stdConeFamily_pos hd j
      (by positivity) (by linarith : 2 * Real.sqrt z < 2 * Real.sqrt z + 1)).ne' hz_meas_pos.ne'
  let S_ind : Option (Metric.StdConeIdx d) → Set ℝ≥0∞
    | none => {0}
    | some _ => Set.Ioi 0
  have hS_ind_m (i : Option (Metric.StdConeIdx d)) : MeasurableSet (S_ind i) := by
    cases i with | none => exact measurableSet_singleton 0 | some _ => exact measurableSet_Ioi
  have hE_eq : asympEv d z =
      ⋂ i : Option (Metric.StdConeIdx d), (fun η ↦ (id η) (A i)) ⁻¹' S_ind i := by
    ext η
    simp only [asympEv, mem_ofPred_eq, mem_iInter, mem_preimage, Option.forall, S_ind,
      mem_singleton_iff, mem_Ioi]
    rfl
  rw [hE_eq]
  have hind_m := (hQ.iIndepFun_eval hA_m hA_disj).meas_iInter
    (s := fun i ↦ (fun η ↦ (id η) (A i)) ⁻¹' S_ind i) (fun i ↦ ⟨S_ind i, hS_ind_m i, rfl⟩)
  change 0 < Q (⋂ i, (fun η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ id η (A i)) ⁻¹' S_ind i)
  rw [hind_m, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [← pos_iff_ne_zero]
  cases i with
  | none =>
    have hvoid : Q {η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) | η (asympD d z) = 0} =
        Q.voidProb id (asympD d z) := (Measure.voidProb_def Q id (asympD d z)).symm
    have heq : (fun η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ id η (asympD d z)) ⁻¹'
        ({0} : Set ℝ≥0∞) = {η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) | η (asympD d z) = 0} :=
      rfl
    rw [heq, hvoid, hQ.voidProb_eq (isOpen_asympD d z).measurableSet]
    exact ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (mt ENNReal.expNeg_eq_zero_iff.mp hD_fin.ne))
  | some j =>
    have hvoid : Q {η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) | η (asympB d z j) = 0} =
        Q.voidProb id (asympB d z j) := (Measure.voidProb_def Q id (asympB d z j)).symm
    have hcompl : ((fun η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ id η (asympB d z j)) ⁻¹'
        Set.Ioi 0 : Set _) =
        {η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) | η (asympB d z j) = 0}ᶜ := by
      ext η; simp [pos_iff_ne_zero]
    have hm0 : MeasurableSet ({η : Measure (EuclideanSpace ℝ (Fin d) × ℝ) |
        η (asympB d z j) = 0} : Set _) :=
      (measurableSet_singleton 0).preimage (Measure.measurable_coe (measurableSet_asympB d z j))
    rw [hcompl, measure_compl hm0 (measure_ne_top Q _), measure_univ, hvoid,
      hQ.voidProb_eq (measurableSet_asympB d z j)]
    exact tsub_pos_of_lt (ENNReal.expNeg_lt_one (hB_pos j).ne')

private lemma cell_bounds_of_goodPt {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz_pos : 0 < z)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hfst_inj : ∀ p ∈ μ.support, ∀ q ∈ μ.support, p.1 = q.1 → p = q)
    (hbd : ∀ p ∈ μ.support, Bornology.IsBounded (Metric.laguerreCell μ.support p))
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp_supp : p ∈ μ.support) (hp2 : p.2 ∈ Set.Ioc 0 z)
    (hEv : (μ.markedShift p.1).restrict (({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) ×ˢ Set.univ) ∈
      asympEv d z) :
    unitBallVol d * (Real.sqrt z / 2) ^ d ≤ cellVol μ p ∧
      ‖cellCentroid μ p - p.1‖ ≤ 2 * Real.sqrt z + 1 := by
  have : NeZero d := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin d)
  let r : ℝ := Real.sqrt z / 2
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr hz_pos) two_pos
  let S₀ : Set (E × ℝ) := ({(0 : E)}ᶜ) ×ˢ Set.univ
  have hS₀_open : IsOpen S₀ := isClosed_singleton.isOpen_compl.prod isOpen_univ
  have hball : Metric.closedBall p.1 r ⊆ Metric.laguerreCell μ.support p := by
    refine Metric.closedBall_subset_laguerreCell_of_disjoint fun q hq hqp hreg ↦ ?_
    have hq1_ne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr fun heq ↦ hqp (hfst_inj q hq p hp_supp heq)
    have hq_mem_D : (q.1 - p.1, q.2) ∈ asympD d z := by
      rw [Metric.mem_laguerreEmptyBallRegion_iff, norm_sub_rev] at hreg
      have hre : r ^ 2 = (Real.sqrt z / 2) ^ 2 := rfl
      have hr2_val : r ^ 2 = z / 4 := by
        rw [hre, div_pow, Real.sq_sqrt hz_pos.le]; norm_num
      refine ⟨?_, ?_⟩
      · change q.2 < (Real.sqrt z / 2) ^ 2 + z + z / 4
        linarith [hp2.2, hreg.1, hz_pos, hre, hr2_val]
      · change ‖q.1 - p.1‖ < Real.sqrt z / 2 + Real.sqrt ((Real.sqrt z / 2) ^ 2 + z + z / 4 - q.2)
        refine hreg.2.trans_le ?_
        exact add_le_add_right (Real.sqrt_le_sqrt (by linarith [hp2.2, hre, hr2_val])) _
    have hq_supp_shift : (q.1 - p.1, q.2) ∈ (μ.markedShift p.1).support := by
      rw [support_markedShift]; exact ⟨q, hq, rfl⟩
    have hpos_m : 0 < (μ.markedShift p.1) (asympD d z ∩ S₀) :=
      (Measure.mem_support_iff_forall (q.1 - p.1, q.2)).mp hq_supp_shift (asympD d z ∩ S₀)
        (((isOpen_asympD d z).inter hS₀_open).mem_nhds ⟨hq_mem_D, ⟨hq1_ne, mem_univ _⟩⟩)
    rw [← Measure.restrict_apply (isOpen_asympD d z).measurableSet] at hpos_m
    exact hpos_m.ne' hEv.1
  have hvol_ge : unitBallVol d * r ^ d ≤ cellVol μ p := by
    rw [cellVol_def, ← volumeReal_closedBall_eq_unitBallVol p.1 hr_pos.le]
    obtain ⟨R₀, hR₀⟩ := (hbd p hp_supp).subset_closedBall p.1
    exact measureReal_mono hball
      ((measure_mono hR₀).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have hcone : Metric.laguerreCell μ.support p ⊆ Metric.ball p.1 (2 * Real.sqrt z + 1) := by
    refine Metric.laguerreCell_subset_ball_of_stdConeFamily hd hz_pos.le hp2.1.le fun j ↦ ?_
    have hj_pos : 0 < (μ.markedShift p.1) (asympB d z j ∩ S₀) := by
      rw [← Measure.restrict_apply (measurableSet_asympB d z j)]; exact hEv.2 j
    have hne_inter : ((asympB d z j ∩ S₀) ∩ (μ.markedShift p.1).support).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hj_pos.ne' (measure_mono_null (t := (μ.markedShift p.1).supportᶜ)
        (fun x hx hxs ↦ Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hx, hxs⟩)
        (μ.markedShift p.1).measure_compl_support)
    obtain ⟨q', ⟨hq'B, _⟩, hq'_supp⟩ := hne_inter
    rw [support_markedShift] at hq'_supp
    obtain ⟨q, hq_supp, rfl⟩ := hq'_supp
    refine ⟨q, hq_supp, hq'B.2.2, ?_, ?_, interior_subset hq'B.1.2⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hq'B.1.1.2
    · simpa [Metric.mem_ball, dist_zero_right] using hq'B.1.1.1
  have hcent_le : ‖cellCentroid μ p - p.1‖ ≤ 2 * Real.sqrt z + 1 := by
    rw [cellCentroid_def]
    exact centroid_sub_norm_le_of_subset_ball (Metric.measurableSet_laguerreCell _ _) hcone
      (cellVol_def μ p ▸ lt_of_lt_of_le (mul_pos (unitBallVol_pos d) (pow_pos hr_pos d)) hvol_ge)
  exact ⟨hvol_ge, hcent_le⟩

private lemma critFun_lower_bound_step {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz_pos : 0 < z)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWpos : 0 < volume.real W) (hW_ne_top : volume W ≠ ∞)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hfst_inj : ∀ p ∈ μ.support, ∀ q ∈ μ.support, p.1 = q.1 → p = q)
    (hbd : ∀ p ∈ μ.support, Bornology.IsBounded (Metric.laguerreCell μ.support p))
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (c : EuclideanSpace ℝ (Fin d))
    (hint : IntegrableOn (fun p ↦ ∫ y in Metric.laguerreCell μ.support p,
      ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) (W ×ˢ (Set.univ : Set ℝ)) μ)
    {K : ℝ} (hK_pos1 : 0 ≤
      |lam / lam0 - 1| * K - (‖c - (lam / lam0) • c0‖ + (2 * Real.sqrt z + 1))) :
    let E := EuclideanSpace ℝ (Fin d)
    let S₀ : Set (E × ℝ) := ({(0 : E)}ᶜ) ×ˢ Set.univ
    let c_lo : ℝ := (unitBallVol d * (Real.sqrt z / 2) ^ d) *
      (|lam / lam0 - 1| * K - (‖c - (lam / lam0) • c0‖ + (2 * Real.sqrt z + 1))) ^ 2
    ENNReal.ofReal c_lo * ((volume W)⁻¹ *
      ∫⁻ p in W ×ˢ (univ : Set ℝ), asympInd d z (p.2, (μ.markedShift p.1).restrict S₀) ∂μ) ≤
      ENNReal.ofReal (critFun W lam0 c0 μ lam c) +
        ENNReal.ofReal c_lo * ((volume W)⁻¹ * μ (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z)) := by
  have : NeZero d := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin d)
  let S₀ : Set (E × ℝ) := ({(0 : E)}ᶜ) ×ˢ Set.univ
  let gω : E × ℝ → ℝ≥0∞ := fun p ↦ asympInd d z (p.2, (μ.markedShift p.1).restrict S₀)
  let δ : ℝ := |lam / lam0 - 1|
  let C₁ : ℝ := ‖c - (lam / lam0) • c0‖ + (2 * Real.sqrt z + 1)
  let c_lo : ℝ := (unitBallVol d * (Real.sqrt z / 2) ^ d) * (δ * K - C₁) ^ 2
  have hsplit : ∫⁻ p in W ×ˢ (univ : Set ℝ), gω p ∂μ ≤
      (∫⁻ p in (W \ Metric.closedBall (0 : E) K) ×ˢ (univ : Set ℝ), gω p ∂μ) +
      μ (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z) := by
    have hpt : ∀ p : E × ℝ,
        (W ×ˢ (univ : Set ℝ)).indicator gω p ≤
          ((W \ Metric.closedBall (0 : E) K) ×ˢ (univ : Set ℝ)).indicator gω p +
          (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z).indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
      intro p
      by_cases hpW : p ∈ W ×ˢ (univ : Set ℝ)
      · rw [indicator_of_mem hpW]
        by_cases hpK : p.1 ∈ Metric.closedBall (0 : E) K
        · by_cases hp2 : p.2 ∈ Set.Ioc 0 z
          · have h1 : gω p ≤ 1 := by
              dsimp only [gω, asympInd]
              by_cases hmem : (p.2, (μ.markedShift p.1).restrict S₀) ∈ Set.Ioc 0 z ×ˢ asympEv d z
              · simp [hmem]
              · simp [hmem]
            have hmemK : p ∈ Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z := ⟨hpK, hp2⟩
            rw [indicator_of_mem hmemK]
            exact le_add_self.trans' h1
          · have h0 : gω p = 0 := by
              dsimp only [gω, asympInd]
              exact indicator_of_notMem (fun h : _ ∈ Set.Ioc 0 z ×ˢ asympEv d z ↦ hp2 h.1) _
            rw [h0]; exact bot_le
        · have hmem : p ∈ (W \ Metric.closedBall (0 : E) K) ×ˢ (univ : Set ℝ) :=
            ⟨⟨hpW.1, hpK⟩, mem_univ _⟩
          rw [indicator_of_mem hmem]; exact le_self_add
      · rw [indicator_of_notMem hpW]; exact bot_le
    rw [← lintegral_indicator (hWm.prod MeasurableSet.univ),
      ← lintegral_indicator ((hWm.diff measurableSet_closedBall).prod MeasurableSet.univ)]
    refine (lintegral_mono hpt).trans ?_
    have hm_ind : Measurable ((Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z).indicator
        (fun _ : E × ℝ ↦ (1 : ℝ≥0∞))) :=
      measurable_one.indicator (measurableSet_closedBall.prod measurableSet_Ioc)
    rw [lintegral_add_right _ hm_ind, lintegral_indicator (measurableSet_closedBall.prod
      measurableSet_Ioc), setLIntegral_one]
  have hcrit_ge : ENNReal.ofReal c_lo *
      ∫⁻ p in (W \ Metric.closedBall (0 : E) K) ×ˢ (univ : Set ℝ), gω p ∂μ ≤
      ∫⁻ p in W ×ˢ (univ : Set ℝ), ENNReal.ofReal (∫ y in Metric.laguerreCell μ.support p,
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hae_supp : ∀ᵐ p ∂(μ.restrict ((W \ Metric.closedBall (0 : E) K) ×ˢ (univ : Set ℝ))),
        p ∈ μ.support := ae_restrict_of_ae (mem_ae_iff.mpr μ.measure_compl_support)
    have hmono1 :
        ∫⁻ p in (W \ Metric.closedBall (0 : E) K) ×ˢ (univ : Set ℝ), ENNReal.ofReal c_lo * gω p ∂μ ≤
        ∫⁻ p in (W \ Metric.closedBall (0 : E) K) ×ˢ (univ : Set ℝ),
          ENNReal.ofReal (∫ y in Metric.laguerreCell μ.support p,
            ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_supp,
        ae_restrict_mem ((hWm.diff measurableSet_closedBall).prod MeasurableSet.univ)]
        with p hp_supp hpW
      dsimp only [gω, asympInd]
      by_cases hmem : (p.2, (μ.markedShift p.1).restrict S₀) ∈ Set.Ioc 0 z ×ˢ asympEv d z
      · rw [indicator_of_mem hmem, mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        obtain ⟨hvol_ge, hcent_le⟩ := cell_bounds_of_goodPt hd hz_pos hfst_inj hbd hp_supp
          hmem.1 hmem.2
        have hK_lt : K < ‖p.1‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hpW.1.2
        have hid2 := centroid_sq_dist_identity (Metric.measurableSet_laguerreCell μ.support p)
          (hbd p hp_supp) (lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c)
        have hsub_eq : ∫ y in Metric.laguerreCell μ.support p,
              ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2 =
            ∫ y in Metric.laguerreCell μ.support p,
              ‖y - (lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c)‖ ^ 2 := by
          congr 1 with y; rw [norm_sub_rev]
        rw [hsub_eq, hid2, ← cellVol_def, ← cellCentroid_def]
        have hwithin_nn : 0 ≤ ∫ y in Metric.laguerreCell μ.support p,
            ‖y - cellCentroid μ p‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        have hvec_eq : lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - cellCentroid μ p =
            (lam / lam0 - 1) • p.1 + ((c - (lam / lam0) • c0) - (cellCentroid μ p - p.1)) := by
          simp_rw [smul_sub, smul_smul, sub_smul, one_smul, div_eq_mul_inv, mul_comm lam lam0⁻¹]
          abel
        have hnorm_ge : δ * K - C₁ ≤
            ‖cellCentroid μ p - (lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c)‖ := by
          rw [norm_sub_rev, hvec_eq]
          have h1 : δ * K ≤ ‖(lam / lam0 - 1) • p.1‖ := by
            rw [norm_smul,
              Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hK_lt.le (abs_nonneg _)
          have h2 : ‖(c - (lam / lam0) • c0) - (cellCentroid μ p - p.1)‖ ≤ C₁ :=
            (norm_sub_le _ _).trans (add_le_add le_rfl hcent_le)
          have hsub := norm_sub_le_norm_add ((lam / lam0 - 1) • p.1)
            ((c - (lam / lam0) • c0) - (cellCentroid μ p - p.1))
          linarith
        have hsq_ge : (δ * K - C₁) ^ 2 ≤
            ‖cellCentroid μ p - (lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c)‖ ^ 2 :=
          pow_le_pow_left₀ hK_pos1 hnorm_ge 2
        calc c_lo = (unitBallVol d * (Real.sqrt z / 2) ^ d) * (δ * K - C₁) ^ 2 := rfl
          _ ≤ cellVol μ p *
              ‖cellCentroid μ p - (lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c)‖ ^ 2 :=
            mul_le_mul hvol_ge hsq_ge (sq_nonneg _) (cellVol_nonneg _ _)
          _ ≤ _ := by rw [norm_sub_rev (cellCentroid μ p)]; linarith
      · rw [indicator_of_notMem hmem, mul_zero]; exact bot_le
    exact hmono1.trans (lintegral_mono_set (Set.prod_mono Set.sdiff_subset Subset.rfl))
  have hcrit_eq : ENNReal.ofReal (critFun W lam0 c0 μ lam c) = (volume W)⁻¹ *
      ∫⁻ p in W ×ˢ (univ : Set ℝ), ENNReal.ofReal (∫ y in Metric.laguerreCell μ.support p,
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) ∂μ := by
    rw [critFun_eq hlam0, ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ integral_nonneg fun _ ↦
        sq_nonneg _), ENNReal.ofReal_inv_of_pos hWpos, measureReal_def,
      ENNReal.ofReal_toReal hW_ne_top]
  calc ENNReal.ofReal c_lo * ((volume W)⁻¹ * ∫⁻ p in W ×ˢ (univ : Set ℝ), gω p ∂μ)
      ≤ ENNReal.ofReal c_lo * ((volume W)⁻¹ *
          ((∫⁻ p in (W \ Metric.closedBall (0 : E) K) ×ˢ (univ : Set ℝ), gω p ∂μ) +
          μ (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit bot_le) bot_le
    _ = (volume W)⁻¹ * (ENNReal.ofReal c_lo *
          ∫⁻ p in (W \ Metric.closedBall (0 : E) K) ×ˢ (univ : Set ℝ), gω p ∂μ) +
        ENNReal.ofReal c_lo * ((volume W)⁻¹ * μ (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z)) := by
        ring
    _ ≤ (volume W)⁻¹ * (∫⁻ p in W ×ˢ (univ : Set ℝ), ENNReal.ofReal
          (∫ y in Metric.laguerreCell μ.support p,
            ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) ∂μ) +
        ENNReal.ofReal c_lo * ((volume W)⁻¹ * μ (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z)) :=
        add_le_add (mul_le_mul_of_nonneg_left hcrit_ge bot_le) le_rfl
    _ = ENNReal.ofReal (critFun W lam0 c0 μ lam c) +
        ENNReal.ofReal c_lo * ((volume W)⁻¹ * μ (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z)) := by
        rw [← hcrit_eq]

private lemma criterion_func_asymptotics_ne {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsAveragingSeq W)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (c : EuclideanSpace ℝ (Fin d)) (hne : lam ≠ lam0) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ENNReal.ofReal (critFun (W n) lam0 c0 (N ω) lam c)) atTop (𝓝 ∞) := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean d
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  let E := EuclideanSpace ℝ (Fin d)
  let Q := ((volume : Measure E).prod Fmeas).poissonLaw
  obtain ⟨z, hz_pos, hcz⟩ := exists_cdfOfMeasure_pos hFpos
  have hz_meas_pos : 0 < Fmeas (Set.Ioc 0 z) := by
    rw [← ennreal_ofReal_cdfOfMeasure Fmeas z]; exact ENNReal.ofReal_pos.mpr hcz
  have hz_meas_lt : Fmeas (Set.Ioc 0 z) < ∞ :=
    (Fmeas.mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have hQ_E_pos := asympEv_measure_pos hd hF0 hz_pos hz_meas_pos
  have hE_m : MeasurableSet (asympEv d z) := measurableSet_asympEv d z
  have hg_m : Measurable (asympInd d z) :=
    measurable_one.indicator (measurableSet_Ioc.prod hE_m)
  have herg := hN.ae_tendsto_reduced_spatialAvg_markedShift_ennreal hW hg_m
  let α : ℝ≥0∞ := Fmeas (Set.Ioc 0 z) * Q (asympEv d z)
  have hα_pos : 0 < α := ENNReal.mul_pos hz_meas_pos.ne' hQ_E_pos.ne'
  have hα_lt : α < ∞ := ENNReal.mul_lt_top hz_meas_lt (measure_lt_top Q (asympEv d z))
  have hα_real_pos : 0 < α.toReal := ENNReal.toReal_pos hα_pos.ne' hα_lt.ne
  have hlim_eq : ((volume : Measure E) (Metric.closedBall 0 1) /
      volume (Metric.closedBall (0 : E) 1)) *
      ∫⁻ m, ∫⁻ η, asympInd d z (m, η) ∂Q ∂Fmeas = α := by
    rw [ENNReal.div_self (Convex.isConvexBody_closedBall (0 : E) zero_lt_one).volume_pos.ne'
      (Convex.isConvexBody_closedBall (0 : E) zero_lt_one).volume_ne_top, one_mul]
    have hinner (m : ℝ) : ∫⁻ η, asympInd d z (m, η) ∂Q =
        (Set.Ioc 0 z).indicator (fun _ ↦ Q (asympEv d z)) m := by
      by_cases hm : m ∈ Set.Ioc 0 z
      · rw [indicator_of_mem hm]
        have heq : (fun η : Measure (E × ℝ) ↦ asympInd d z (m, η)) =
            (asympEv d z).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext1 η; by_cases hη : η ∈ asympEv d z <;> simp [asympInd, hm, hη]
        rw [heq, lintegral_indicator hE_m, lintegral_one, Measure.restrict_apply_univ]
      · rw [indicator_of_notMem hm]; simp [asympInd, hm]
    simp_rw [hinner, lintegral_indicator measurableSet_Ioc, setLIntegral_const, mul_comm]; rfl
  rw [hlim_eq] at herg
  have hint_all : ∀ᵐ ω ∂P, ∀ n : ℕ, IntegrableOn
      (fun p ↦ ∫ y in Metric.laguerreCell (N ω).support p,
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2)
      (W n ×ˢ (Set.univ : Set ℝ)) (N ω) := ae_all_iff.mpr fun n ↦ by
    filter_upwards [ae_isBounded_laguerreCell_all hF0 hFpos hN,
      ae_wlsIntegrable_of_isBounded hF0 hFpos hN (hW.isCompact n).measurableSet
        (hW.isCompact n).isBounded] with ω hbd ⟨hV, _, _, hX2, hC2, _, hw⟩
    exact integrableOn_crit_of_wls hbd hV hX2 hC2 hw lam0 c0 lam c
  have h_nat : ∀ M : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (M : ℝ≥0∞) < ENNReal.ofReal (critFun (W n) lam0 c0 (N ω) lam c) := by
    intro M
    let δ : ℝ := |lam / lam0 - 1|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (fun h ↦
      hne (by rw [div_eq_one_iff_eq hlam0.ne'] at h; exact h)))
    let C₁ : ℝ := ‖c - (lam / lam0) • c0‖ + (2 * Real.sqrt z + 1)
    let c_g : ℝ := unitBallVol d * (Real.sqrt z / 2) ^ d
    have hcg_pos : 0 < c_g :=
      mul_pos (unitBallVol_pos d) (pow_pos (div_pos (Real.sqrt_pos.mpr hz_pos) two_pos) d)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt
      (max (C₁ / δ) ((Real.sqrt ((M + 1 : ℝ) / (c_g * (α.toReal / 2))) + C₁) / δ))
    let K : ℝ := (K₀ : ℝ)
    have hK_pos1 : 0 < δ * K - C₁ := by
      have h1 : C₁ / δ < K := (le_max_left _ _).trans_lt hK₀
      linarith [(div_lt_iff₀ hδ_pos).mp h1]
    have hK_big : (M : ℝ) + 1 < c_g * (δ * K - C₁) ^ 2 * (α.toReal / 2) := by
      have h1 : (Real.sqrt ((M + 1 : ℝ) / (c_g * (α.toReal / 2))) + C₁) / δ < K :=
        (le_max_right _ _).trans_lt hK₀
      have h2 : Real.sqrt ((M + 1 : ℝ) / (c_g * (α.toReal / 2))) < δ * K - C₁ := by
        linarith [(div_lt_iff₀ hδ_pos).mp h1]
      have hsq : (M + 1 : ℝ) / (c_g * (α.toReal / 2)) < (δ * K - C₁) ^ 2 := by
        have hsq' := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at hsq'
      have hca : 0 < c_g * (α.toReal / 2) := mul_pos hcg_pos (half_pos hα_real_pos)
      calc (M : ℝ) + 1 < (δ * K - C₁) ^ 2 * (c_g * (α.toReal / 2)) := (div_lt_iff₀ hca).mp hsq
        _ = c_g * (δ * K - C₁) ^ 2 * (α.toReal / 2) := by ring
    let c_lo : ℝ := c_g * (δ * K - C₁) ^ 2
    have hclo_pos : 0 < c_lo := mul_pos hcg_pos (sq_pos_of_pos hK_pos1)
    filter_upwards [herg, ae_simple_support_and_fst_injective hF0 hN,
      ae_bounded_laguerreCell hF0 hFpos hN, hint_all]
      with ω hω ⟨_, hLF, _, _, hfst_inj⟩ hbd hint_seq
    have : IsLocallyFiniteMeasure (N ω) := hLF
    have hfin_K : N ω (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z) < ∞ :=
      (N ω).mono (Set.prod_mono Subset.rfl Set.Ioc_subset_Icc_self) |>.trans_lt
        ((isCompact_closedBall (0 : E) K).prod isCompact_Icc).measure_lt_top
    let S₀ : Set (E × ℝ) := ({(0 : E)}ᶜ) ×ˢ Set.univ
    have hev_g : ∀ᶠ n in atTop, ENNReal.ofReal (α.toReal * 3 / 4) <
        (volume (W n))⁻¹ * ∫⁻ p in W n ×ˢ (univ : Set ℝ),
          asympInd d z (p.2, ((N ω).markedShift p.1).restrict S₀) ∂N ω := by
      refine hω.eventually (lt_mem_nhds ?_)
      have hlt_a : ENNReal.ofReal (α.toReal * 3 / 4) < ENNReal.ofReal α.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hα_real_pos).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal hα_lt.ne] at hlt_a
    have htend_K : Tendsto (fun n ↦ ENNReal.ofReal c_lo *
        ((volume (W n))⁻¹ * N ω (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ (volume (W n))⁻¹) atTop (𝓝 0) :=
        ENNReal.inv_top ▸ tendsto_inv_iff.2 hW.tendsto_volume_atTop
      simpa using (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.mul_const h0 (.inr hfin_K.ne)) (.inr ENNReal.ofReal_ne_top))
    have hev_K : ∀ᶠ n in atTop,
        ENNReal.ofReal c_lo *
            ((volume (W n))⁻¹ * N ω (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z)) <
          ENNReal.ofReal (c_lo * (α.toReal / 4)) :=
      htend_K.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
        (mul_pos hclo_pos (by linarith))))
    filter_upwards [hev_g, hev_K, hW.volumeReal_pos] with n hn_g hn_K hWn_pos
    have hcrit_ge := critFun_lower_bound_step hd hz_pos (hW.isCompact n).measurableSet hWn_pos
      (hW.volume_ne_top n) hfst_inj hbd hlam0 c0 c (hint_seq n) hK_pos1.le
    have hmul_g : ENNReal.ofReal (c_lo * (α.toReal * 3 / 4)) ≤
        ENNReal.ofReal c_lo * ((volume (W n))⁻¹ * ∫⁻ p in W n ×ˢ (univ : Set ℝ),
          asympInd d z (p.2, ((N ω).markedShift p.1).restrict S₀) ∂N ω) := by
      rw [ENNReal.ofReal_mul hclo_pos.le]
      exact mul_le_mul_of_nonneg_left hn_g.le bot_le
    have hsum : ENNReal.ofReal (c_lo * (α.toReal / 2)) + ENNReal.ofReal (c_lo * (α.toReal / 4)) ≤
        ENNReal.ofReal (critFun (W n) lam0 c0 (N ω) lam c) +
          ENNReal.ofReal c_lo *
            ((volume (W n))⁻¹ * N ω (Metric.closedBall (0 : E) K ×ˢ Set.Ioc 0 z)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show c_lo * (α.toReal / 2) + c_lo * (α.toReal / 4) = c_lo * (α.toReal * 3 / 4) by ring]
      exact hmul_g.trans hcrit_ge
    have hlt_main : ENNReal.ofReal (c_lo * (α.toReal / 2)) <
        ENNReal.ofReal (critFun (W n) lam0 c0 (N ω) lam c) := by
      by_contra! hle
      have hbad := ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top hle hn_K
      exact not_lt_of_ge hsum hbad
    have hM_lt : (M : ℝ≥0∞) < ENNReal.ofReal (c_lo * (α.toReal / 2)) := by
      rw [← ENNReal.ofReal_natCast M]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hclo_pos (half_pos hα_real_pos))).mpr
        (by linarith)
    exact hM_lt.trans hlt_main
  filter_upwards [ae_all_iff.mpr h_nat] with ω hω
  exact ENNReal.tendsto_nhds_top hω

/-- **Theorem 2** (`\label{criterion_func_asymptotics}`, `main.tex:488–493`): for any `λ > 0`
and `c ∈ ℝ^d`, `T_n(λ, c) → T(λ, c)` almost surely along any convex averaging sequence `W_n`,
where `T(λ, c) = ‖c - c₀‖² + ∫ ‖y‖² p_F(y) dy` if `λ = λ₀` and `∞` otherwise. -/
theorem criterion_func_asymptotics {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsAveragingSeq W)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ENNReal.ofReal (critFun (W n) lam0 c0 (N ω) lam c)) atTop
        (𝓝 (critLimit Fmeas lam0 c0 lam c)) := by
  have : NeZero d := ⟨by omega⟩
  by_cases hlam_eq : lam = lam0
  · subst hlam_eq
    exact criterion_func_asymptotics_eq hF0 hFpos hN hW hlam0 c0 c
  · exact (criterion_func_asymptotics_ne hd hF0 hFpos hN hW hlam0 c0 c hlam_eq).mono fun ω hω ↦ by
      rwa [critLimit_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlam_eq]

end CriterionFunctionAsymptotics

end Papers.arxiv_2606_02065
end
