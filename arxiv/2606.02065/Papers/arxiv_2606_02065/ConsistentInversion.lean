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

public import Papers.arxiv_2606_02065.AsymptoticLimits
public import Papers.arxiv_2606_02065.AnConsistencyBound

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! # Consistency of the Poisson–Laguerre WLS Inversion Procedure (Theorem 4)

Formalization of Theorem 4 (`\label{thm_consistent_inversion}`, `main.tex:639–646`, proof at
`main.tex:648–676`) and its bounded-weight consequence (`main.tex:695, 774–778`) for
`arXiv:2606.02065v1`, proved under standard Lean axioms:
- `thm_consistent_inversion`: along any convex averaging sequence `W_n`,
  1. if `(A_n)` is uniformly tight, then `(\hat{λ}_n, \hat{c}_n) → (λ₀, c₀)` in probability;
  2. if `sup_n ‖A_n‖ < ∞` almost surely, then `(\hat{λ}_n, \hat{c}_n) → (λ₀, c₀)` almost surely.
- `consistent_inversion_of_bounded_weights`: weak consistency in `d ≥ 2` for homothetic convex
  averaging windows when the weight distribution is supported on `(0, M)`.
-/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal Topology BigOperators
open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2606_02065

section MeasurabilityAndTubeHelpers

private lemma aestronglyMeasurable_setIntegral_wls_real {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W)
    {f : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    (hf : Measurable f)
    (hint : ∀ᵐ ω ∂P, IntegrableOn (fun p ↦ f (p, N ω)) (W ×ˢ Set.univ) (N ω)) :
    AEStronglyMeasurable (fun ω ↦ ∫ p in W ×ˢ Set.univ, f (p, N ω) ∂N ω) P := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  obtain ⟨R₀, hR₀⟩ := hWb.subset_closedBall 0
  let R := max R₀ 0
  have hW_lt : volume W < ∞ :=
    (measure_mono (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0)))).trans_lt
      (isCompact_closedBall 0 R).measure_lt_top
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    fun K ↦ W ×ˢ Set.Icc (-(K : ℝ)) (K : ℝ)
  have hB_m : ∀ K, MeasurableSet (B K) := fun K ↦ hWm.prod measurableSet_Icc
  let S : ℕ → Set ((EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    fun K ↦ {q | q.1 ∈ B K ∧ ‖f q‖ ≤ (K : ℝ)}
  have hS_m : ∀ K, MeasurableSet (S K) := fun K ↦
    ((hB_m K).preimage measurable_fst).inter (measurableSet_le hf.norm measurable_const)
  let u : ℕ → (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun K ↦ (S K).indicator f
  have hu_m : ∀ K, Measurable (u K) := fun K ↦ hf.indicator (hS_m K)
  have hu_int : ∀ K : ℕ, AEStronglyMeasurable (fun ω ↦ ∫ p, u K (p, N ω) ∂N ω) P := by
    intro K
    have hint_mecke : Integrable
        (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × Ω ↦ u K (q.1, N q.2 + Measure.dirac q.1))
        (((volume : Measure _).prod Fmeas).prod P) := by
      have hm : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × Ω ↦
          u K (q.1, N q.2 + Measure.dirac q.1) :=
        (hu_m K).comp (measurable_fst.prodMk
          ((hN.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)))
      refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      let bd : (EuclideanSpace ℝ (Fin d) × ℝ) × Ω → ℝ≥0∞ :=
        (B K ×ˢ (univ : Set Ω)).indicator (fun _ ↦ ENNReal.ofReal K)
      have hle : ∀ q, ‖u K (q.1, N q.2 + Measure.dirac q.1)‖ₑ ≤ bd q := by
        rintro ⟨p, ω⟩
        by_cases hmem : (p, N ω + Measure.dirac p) ∈ S K
        · have hpB : p ∈ B K := hmem.1
          simp only [u, bd, indicator_of_mem hmem,
            indicator_of_mem (mk_mem_prod hpB (mem_univ _)), Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal hmem.2
        · simp [u, hmem]
      have hlt : ∫⁻ q, bd q ∂(((volume : Measure _).prod Fmeas).prod P) < ∞ := by
        rw [lintegral_indicator ((hB_m K).prod MeasurableSet.univ), setLIntegral_const,
          Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top hW_lt isCompact_Icc.measure_lt_top)
      exact (lintegral_mono hle).trans_lt hlt
    exact (hN.integral_mecke (hu_m K) hint_mecke).2.1.aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hu_int ?_
  filter_upwards [hint] with ω hω
  let Fω : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    (W ×ˢ (Set.univ : Set ℝ)).indicator (fun p ↦ f (p, N ω))
  have hFω_int : Integrable Fω (N ω) := hω.integrable_indicator (hWm.prod MeasurableSet.univ)
  have hu_aem : ∀ K : ℕ, AEStronglyMeasurable (fun p ↦ u K (p, N ω)) (N ω) := fun K ↦
    ((hu_m K).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hbound : ∀ K : ℕ, ∀ᵐ p ∂N ω, ‖u K (p, N ω)‖ ≤ ‖Fω p‖ := fun K ↦ .of_forall fun p ↦ by
    dsimp only [Fω]
    by_cases hp : p ∈ W ×ˢ (Set.univ : Set ℝ)
    · simp only [indicator_of_mem hp]
      by_cases hmem : (p, N ω) ∈ S K <;> simp [u, hmem]
    · have hnB : p ∉ B K := fun h ↦ hp ⟨h.1, mem_univ _⟩
      have hnS : (p, N ω) ∉ S K := fun h ↦ hnB h.1
      simp [hp, u, hnS]
  have hlim : ∀ᵐ p ∂N ω, Tendsto (fun K : ℕ ↦ u K (p, N ω)) atTop (𝓝 (Fω p)) :=
    .of_forall fun p ↦ by
      dsimp only [Fω]
      by_cases hp : p ∈ W ×ˢ (Set.univ : Set ℝ)
      · rw [indicator_of_mem hp]
        obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max |p.2| ‖f (p, N ω)‖)
        refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
        have hK0K : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have hp2 : p.2 ∈ Set.Icc (-(K : ℝ)) (K : ℝ) :=
          abs_le.mp ((le_max_left _ _).trans (hK₀.trans hK0K))
        have hfn : ‖f (p, N ω)‖ ≤ (K : ℝ) := (le_max_right _ _).trans (hK₀.trans hK0K)
        have hmem : (p, N ω) ∈ S K := ⟨⟨hp.1, hp2⟩, hfn⟩
        simp [u, hmem]
      · rw [indicator_of_notMem hp]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun K _ ↦ ?_
        have hnS : (p, N ω) ∉ S K := fun h ↦ hp ⟨h.1.1, mem_univ _⟩
        simp [u, hnS]
  have htend := tendsto_integral_of_dominated_convergence (fun p ↦ ‖Fω p‖)
    hu_aem hFω_int.norm hbound hlim
  simpa only [Fω, integral_indicator (hWm.prod MeasurableSet.univ)] using htend

private lemma aestronglyMeasurable_setIntegral_wls_vec {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W)
    {f : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f)
    (hint : ∀ᵐ ω ∂P, IntegrableOn (fun p ↦ f (p, N ω)) (W ×ˢ Set.univ) (N ω)) :
    AEStronglyMeasurable (fun ω ↦ ∫ p in W ×ˢ Set.univ, f (p, N ω) ∂N ω) P := by
  have hcoord : ∀ j : Fin d, AEStronglyMeasurable
      (fun ω ↦ (∫ p in W ×ˢ Set.univ, f (p, N ω) ∂N ω) j) P := by
    intro j
    let πj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hπ : ∀ v : EuclideanSpace ℝ (Fin d), πj v = v j := fun _ ↦ rfl
    have hfj : Measurable fun q ↦ πj (f q) := πj.continuous.measurable.comp hf
    have hintj : ∀ᵐ ω ∂P, IntegrableOn (fun p ↦ πj (f (p, N ω))) (W ×ˢ Set.univ) (N ω) :=
      hint.mono fun ω hω ↦ πj.integrable_comp hω
    exact (aestronglyMeasurable_setIntegral_wls_real hN hWm hWb hfj hintj).congr
      (hint.mono fun ω hω ↦ (πj.integral_comp_comm hω).trans (hπ _))
  have hsum : AEStronglyMeasurable (fun ω ↦
      ∑ j : Fin d, ((∫ p in W ×ˢ Set.univ, f (p, N ω) ∂N ω) j) •
        EuclideanSpace.single j (1 : ℝ)) P := by
    have h0 : AEStronglyMeasurable
        (∑ j : Fin d, fun ω ↦ ((∫ p in W ×ˢ Set.univ, f (p, N ω) ∂N ω) j) •
          EuclideanSpace.single j (1 : ℝ)) P :=
      Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
        (hcoord j).smul_const (EuclideanSpace.single j (1 : ℝ))
    refine h0.congr (.of_forall fun ω ↦ ?_)
    rw [Finset.sum_apply]
  refine hsum.congr (.of_forall fun ω ↦ ?_)
  ext i
  let πi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hi : ∀ v : EuclideanSpace ℝ (Fin d), πi v = v i := fun _ ↦ rfl
  have h := map_sum πi
    (fun j : Fin d ↦ ((∫ p in W ×ˢ Set.univ, f (p, N ω) ∂N ω) j) •
      EuclideanSpace.single j (1 : ℝ)) Finset.univ
  rw [← hi, h]
  simp [hi]

private lemma wlsMeas_moments_eq {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    (∫ p, cellVol (μ.map (f0 lam0 c0)) p ∂wlsMeas W lam0 c0 μ =
      ∫ p in W ×ˢ Set.univ, cellVol μ p ∂μ) ∧
    (∫ p, cellVol (μ.map (f0 lam0 c0)) p • p.1 ∂wlsMeas W lam0 c0 μ =
      ∫ p in W ×ˢ Set.univ, cellVol μ p • (lam0⁻¹ • (p.1 - c0)) ∂μ) ∧
    (∫ p, cellVol (μ.map (f0 lam0 c0)) p • cellCentroid (μ.map (f0 lam0 c0)) p
        ∂wlsMeas W lam0 c0 μ =
      ∫ p in W ×ˢ Set.univ, cellVol μ p • cellCentroid μ p ∂μ) ∧
    (∫ p, cellVol (μ.map (f0 lam0 c0)) p * ‖p.1‖ ^ 2 ∂wlsMeas W lam0 c0 μ =
      ∫ p in W ×ˢ Set.univ, cellVol μ p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 ∂μ) ∧
    (∫ p, cellVol (μ.map (f0 lam0 c0)) p *
        ⟪cellCentroid (μ.map (f0 lam0 c0)) p, p.1⟫ ∂wlsMeas W lam0 c0 μ =
      ∫ p in W ×ˢ Set.univ,
        cellVol μ p * ⟪cellCentroid μ p, lam0⁻¹ • (p.1 - c0)⟫ ∂μ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [wlsMeas_integral_eq hlam0 c0 μ]
    exact integral_congr_ae (.of_forall fun p ↦ cellVol_map_f0 hlam0 c0 μ p)
  · rw [wlsMeas_integral_eq hlam0 c0 μ]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [cellVol_map_f0 hlam0, f0_apply]
    simp only [smul_sub]
  · rw [wlsMeas_integral_eq hlam0 c0 μ]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [cellVol_map_f0 hlam0, cellCentroid_map_f0 hlam0]
  · rw [wlsMeas_integral_eq hlam0 c0 μ]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [cellVol_map_f0 hlam0, f0_apply, smul_sub]
  · rw [wlsMeas_integral_eq hlam0 c0 μ]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [cellVol_map_f0 hlam0, cellCentroid_map_f0 hlam0, f0_apply, smul_sub]

private lemma aestronglyMeasurable_wls_quad_integrals {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun ω ↦ ∫ p in W ×ˢ Set.univ, cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 ∂N ω) P ∧
    AEStronglyMeasurable (fun ω ↦ ∫ p in W ×ˢ Set.univ,
      cellVol (N ω) p * ⟪cellCentroid (N ω) p, lam0⁻¹ • (p.1 - c0)⟫ ∂N ω) P := by
  have hwls := ae_wlsIntegrable_of_isBounded hF0 hFpos hN hWm hWb
  have hmV : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ cellVol q.2 q.1 :=
    (measurable_cellVol d).comp measurable_swap
  have hmC : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ cellCentroid q.2 q.1 :=
    (measurable_cellCentroid d).comp measurable_swap
  have hint_IX2 : ∀ᵐ ω ∂P, IntegrableOn
      (fun p ↦ cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2) (W ×ˢ Set.univ) (N ω) := by
    filter_upwards [hwls] with ω ⟨hV, _, _, hX2, _, _, _⟩
    have hm_q : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 :=
      ((measurable_cellVol d).comp (measurable_const.prodMk measurable_id)).mul (by fun_prop)
    have hdom : IntegrableOn
        (fun p ↦ (2 * lam0⁻¹ ^ 2) * (cellVol (N ω) p * ‖p.1‖ ^ 2) +
          (2 * lam0⁻¹ ^ 2 * ‖c0‖ ^ 2) * cellVol (N ω) p) (W ×ˢ Set.univ) (N ω) :=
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
  have hint_ICX : ∀ᵐ ω ∂P, IntegrableOn
      (fun p ↦ cellVol (N ω) p * ⟪cellCentroid (N ω) p, lam0⁻¹ • (p.1 - c0)⟫)
      (W ×ˢ Set.univ) (N ω) := by
    filter_upwards [hwls] with ω ⟨_, _, hC, _, _, hCX, _⟩
    have hm_q : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        cellVol (N ω) p * ⟪cellCentroid (N ω) p, lam0⁻¹ • (p.1 - c0)⟫ :=
      ((measurable_cellVol d).comp (measurable_const.prodMk measurable_id)).mul
        (continuous_inner.measurable.comp
          (((measurable_cellCentroid d).comp (measurable_const.prodMk measurable_id)).prodMk
            (by fun_prop)))
    have hdom : IntegrableOn
        (fun p ↦ lam0⁻¹ * ‖cellVol (N ω) p * ⟪cellCentroid (N ω) p, p.1⟫‖ +
          (lam0⁻¹ * ‖c0‖) * ‖cellVol (N ω) p • cellCentroid (N ω) p‖)
        (W ×ˢ Set.univ) (N ω) :=
      (hCX.norm.const_mul _).add (hC.norm.const_mul _)
    refine hdom.mono' hm_q.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hv := cellVol_nonneg (N ω) p
    have hlin : ⟪cellCentroid (N ω) p, lam0⁻¹ • (p.1 - c0)⟫ =
        lam0⁻¹ * ⟪cellCentroid (N ω) p, p.1⟫ - lam0⁻¹ * ⟪cellCentroid (N ω) p, c0⟫ := by
      rw [real_inner_smul_right, inner_sub_right]; ring
    rw [hlin, mul_sub, Real.norm_eq_abs]
    have habs1 : |cellVol (N ω) p * (lam0⁻¹ * ⟪cellCentroid (N ω) p, p.1⟫)| =
        lam0⁻¹ * ‖cellVol (N ω) p * ⟪cellCentroid (N ω) p, p.1⟫‖ := by
      rw [show cellVol (N ω) p * (lam0⁻¹ * ⟪cellCentroid (N ω) p, p.1⟫) =
        lam0⁻¹ * (cellVol (N ω) p * ⟪cellCentroid (N ω) p, p.1⟫) by ring,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr hlam0.le), Real.norm_eq_abs]
    have habs2 : |cellVol (N ω) p * (lam0⁻¹ * ⟪cellCentroid (N ω) p, c0⟫)| ≤
        (lam0⁻¹ * ‖c0‖) * ‖cellVol (N ω) p • cellCentroid (N ω) p‖ := by
      rw [norm_smul, Real.norm_of_nonneg hv, abs_mul, abs_of_nonneg hv, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hlam0.le)]
      calc cellVol (N ω) p * (lam0⁻¹ * |⟪cellCentroid (N ω) p, c0⟫|)
          ≤ cellVol (N ω) p * (lam0⁻¹ * (‖cellCentroid (N ω) p‖ * ‖c0‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hlam0.le)) hv
        _ = (lam0⁻¹ * ‖c0‖) * (cellVol (N ω) p * ‖cellCentroid (N ω) p‖) := by ring
    exact (abs_sub _ _).trans (add_le_add habs1.le habs2)
  have hlin : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ lam0⁻¹ • (q.1.1 - c0) := by fun_prop
  exact ⟨aestronglyMeasurable_setIntegral_wls_real hN hWm hWb (hmV.mul (hlin.norm.pow_const 2))
      hint_IX2,
    aestronglyMeasurable_setIntegral_wls_real hN hWm hWb
      (hmV.mul (continuous_inner.measurable.comp (hmC.prodMk hlin))) hint_ICX⟩

private lemma aestronglyMeasurable_wls_estimators {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun ω ↦ Dn W (N ω)) P ∧
    AEStronglyMeasurable (fun ω ↦ Bn W (N ω)) P ∧
    AEStronglyMeasurable (fun ω ↦ Mn W lam0 c0 (N ω)) P ∧
    AEStronglyMeasurable (fun ω ↦ lambdaOfC W lam0 c0 (N ω) 0) P ∧
    AEStronglyMeasurable (fun ω ↦ hatLambda W lam0 c0 (N ω)) P ∧
    AEStronglyMeasurable (fun ω ↦ hatC W lam0 c0 (N ω)) P := by
  have hwls := ae_wlsIntegrable_of_isBounded hF0 hFpos hN hWm hWb
  have hmV : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ cellVol q.2 q.1 :=
    (measurable_cellVol d).comp measurable_swap
  have hmC : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ cellCentroid q.2 q.1 :=
    (measurable_cellCentroid d).comp measurable_swap
  have hlin : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ lam0⁻¹ • (q.1.1 - c0) := by fun_prop
  let fIV : Ω → ℝ := fun ω ↦ ∫ p in W ×ˢ Set.univ, cellVol (N ω) p ∂N ω
  let fIC : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ∫ p in W ×ˢ Set.univ, cellVol (N ω) p • cellCentroid (N ω) p ∂N ω
  let fIX : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ∫ p in W ×ˢ Set.univ, cellVol (N ω) p • (lam0⁻¹ • (p.1 - c0)) ∂N ω
  let fIX2 : Ω → ℝ :=
    fun ω ↦ ∫ p in W ×ˢ Set.univ, cellVol (N ω) p * ‖lam0⁻¹ • (p.1 - c0)‖ ^ 2 ∂N ω
  let fICX : Ω → ℝ :=
    fun ω ↦ ∫ p in W ×ˢ Set.univ,
      cellVol (N ω) p * ⟪cellCentroid (N ω) p, lam0⁻¹ • (p.1 - c0)⟫ ∂N ω
  have hIV : AEStronglyMeasurable fIV P :=
    aestronglyMeasurable_setIntegral_wls_real hN hWm hWb hmV (hwls.mono fun _ h ↦ h.1)
  have hIC : AEStronglyMeasurable fIC P :=
    aestronglyMeasurable_setIntegral_wls_vec hN hWm hWb (hmV.smul hmC)
      (hwls.mono fun _ h ↦ h.2.2.1)
  have hint_IX : ∀ᵐ ω ∂P, IntegrableOn
      (fun p ↦ cellVol (N ω) p • (lam0⁻¹ • (p.1 - c0))) (W ×ˢ Set.univ) (N ω) := by
    filter_upwards [hwls] with ω ⟨hV, hX, _, _, _, _, _⟩
    refine ((hX.sub (hV.smul_const c0)).smul lam0⁻¹).congr (.of_forall fun p ↦ ?_)
    dsimp only [Pi.smul_apply, Pi.sub_apply]
    rw [← smul_sub, smul_comm]
  have hIX : AEStronglyMeasurable fIX P :=
    aestronglyMeasurable_setIntegral_wls_vec hN hWm hWb (hmV.smul hlin) hint_IX
  obtain ⟨hIX2, hICX⟩ :=
    aestronglyMeasurable_wls_quad_integrals hF0 hFpos hN hWm hWb hlam0 c0
  have hIX2' : AEStronglyMeasurable fIX2 P := hIX2
  have hICX' : AEStronglyMeasurable fICX P := hICX
  have hDn : AEStronglyMeasurable (fun ω ↦ Dn W (N ω)) P :=
    (hIV.const_mul (volume.real W)⁻¹).congr (.of_forall fun ω ↦ (Dn_def W (N ω)).symm)
  have hBn : AEStronglyMeasurable (fun ω ↦ Bn W (N ω)) P :=
    ((aestronglyMeasurable_setIntegral_wls_vec hN hWm hWb
      (hmV.smul (hmC.sub measurable_fst.fst))
      (hwls.mono fun _ h ↦ (h.2.2.1.sub h.2.1).congr
        (.of_forall fun p ↦ (smul_sub _ _ _).symm))).const_smul (volume.real W)⁻¹).congr
      (.of_forall fun ω ↦ (Bn_def W (N ω)).symm)
  have hMn : AEStronglyMeasurable (fun ω ↦ Mn W lam0 c0 (N ω)) P :=
    (hIX2'.const_mul (volume.real W)⁻¹).congr (.of_forall fun ω ↦ (Mn_eq W hlam0 c0 (N ω)).symm)
  have inv_asm : ∀ {g : Ω → ℝ}, AEStronglyMeasurable g P →
      AEStronglyMeasurable (fun ω ↦ (g ω)⁻¹) P :=
    fun hg ↦ (measurable_inv.comp_aemeasurable hg.aemeasurable).aestronglyMeasurable
  have hlam0C : AEStronglyMeasurable (fun ω ↦ lambdaOfC W lam0 c0 (N ω) 0) P := by
    have heq : ∀ ω, (fICX * fun ω ↦ (fIX2 ω)⁻¹) ω = lambdaOfC W lam0 c0 (N ω) 0 := by
      intro ω
      simp only [Pi.mul_apply, fICX, fIX2]
      rw [← div_eq_mul_inv]
      obtain ⟨_, _, _, h4, h5⟩ := wlsMeas_moments_eq W hlam0 c0 (N ω)
      rw [lambdaOfC_def, ← wlsMeas_def]
      simp_rw [sub_zero]
      rw [h4, h5]
    exact (hICX'.mul (inv_asm hIX2')).congr (.of_forall heq)
  have hhatLam : AEStronglyMeasurable (fun ω ↦ hatLambda W lam0 c0 (N ω)) P := by
    have hnum : AEStronglyMeasurable (fIV * fICX - fun ω ↦ ⟪fIC ω, fIX ω⟫) P :=
      (hIV.mul hICX').sub (hIC.inner hIX)
    have hden : AEStronglyMeasurable (fIV * fIX2 - fun ω ↦ ‖fIX ω‖ ^ 2) P :=
      (hIV.mul hIX2').sub (hIX.norm.pow 2)
    have heq : ∀ ω,
        ((fIV * fICX - fun ω ↦ ⟪fIC ω, fIX ω⟫) *
          fun ω ↦ ((fIV * fIX2 - fun ω ↦ ‖fIX ω‖ ^ 2) ω)⁻¹) ω =
          hatLambda W lam0 c0 (N ω) := by
      intro ω
      simp only [Pi.mul_apply, Pi.sub_apply, fIV, fIC, fIX, fIX2, fICX]
      rw [← div_eq_mul_inv]
      obtain ⟨h1, h2, h3, h4, h5⟩ := wlsMeas_moments_eq W hlam0 c0 (N ω)
      rw [hatLambda_def, hatDenom_def, h1, h2, h3, h4, h5]
    exact (hnum.mul (inv_asm hden)).congr (.of_forall heq)
  have hhatC : AEStronglyMeasurable (fun ω ↦ hatC W lam0 c0 (N ω)) P := by
    let fIV_inv : Ω → ℝ := fun ω ↦ (fIV ω)⁻¹
    have hIV_inv : AEStronglyMeasurable fIV_inv P := inv_asm hIV
    have heq : ∀ ω,
        ((fIV_inv • fIC) - (fun ω ↦ hatLambda W lam0 c0 (N ω)) • (fIV_inv • fIX)) ω =
          hatC W lam0 c0 (N ω) := by
      intro ω
      change (fIV ω)⁻¹ • fIC ω - hatLambda W lam0 c0 (N ω) • ((fIV ω)⁻¹ • fIX ω) =
        hatC W lam0 c0 (N ω)
      dsimp only [fIV, fIC, fIX]
      obtain ⟨h1, h2, h3, _, _⟩ := wlsMeas_moments_eq W hlam0 c0 (N ω)
      rw [hatC_def, h1, h2, h3]
    exact ((hIV_inv.smul hIC).sub (hhatLam.smul (hIV_inv.smul hIX))).congr (.of_forall heq)
  exact ⟨hDn, hBn, hMn, hlam0C, hhatLam, hhatC⟩

private lemma tendstoInMeasure_prod_of {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f₁ : ℕ → Ω → E₁} {g₁ : Ω → E₁} {f₂ : ℕ → Ω → E₂} {g₂ : Ω → E₂}
    (hf₁ : TendstoInMeasure P f₁ atTop g₁) (hf₂ : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun n ω ↦ (f₁ n ω, f₂ n ω)) atTop (fun ω ↦ (g₁ ω, g₂ ω)) := by
  rw [tendstoInMeasure_iff_norm] at hf₁ hf₂ ⊢
  intro ε hε
  have hsub (n : ℕ) : {ω | ε ≤ ‖(f₁ n ω, f₂ n ω) - (g₁ ω, g₂ ω)‖} ⊆
      {ω | ε ≤ ‖f₁ n ω - g₁ ω‖} ∪ {ω | ε ≤ ‖f₂ n ω - g₂ ω‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, Prod.norm_def, le_max_iff] at hω
    exact hω.imp (fun h ↦ h) (fun h ↦ h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hf₁ ε hε).add (hf₂ ε hε))
    (fun _ ↦ zero_le)
    (fun n ↦ (measure_mono (hsub n)).trans (measure_union_le _ _))

private lemma measureReal_union_le_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (A B : Set Ω) :
    P.real (A ∪ B) ≤ P.real A + P.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P B)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P B⟩)
    (measure_union_le A B)

private def psiLam {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (p : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  let tA := lam0⁻¹ • (p.2 - p.1.1 • c0)
  (p.1.2.2.2 - ⟪p.1.2.1 + p.2, tA⟫ * p.1.2.2.1 / p.1.1) /
    (1 - ‖tA‖ ^ 2 * p.1.2.2.1 / p.1.1)

private def psiC {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (p : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let hL := psiLam lam0 c0 p
  p.1.1⁻¹ • p.1.2.1 + ((lam0 - hL) / (lam0 * p.1.1)) • p.2 + (hL / lam0) • c0

private lemma exists_tube_nhds_wls {d : ℕ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (R ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ (q : ℝ × EuclideanSpace ℝ (Fin d) × ℝ × ℝ) (a : EuclideanSpace ℝ (Fin d)),
        ‖q - (1, 0, 0, lam0)‖ < η → ‖a‖ ≤ R →
        ‖(psiLam lam0 c0 (q, a), psiC lam0 c0 (q, a)) - (lam0, c0)‖ < ε := by
  let PSpace := (ℝ × EuclideanSpace ℝ (Fin d) × ℝ × ℝ) × EuclideanSpace ℝ (Fin d)
  let V₀ : Set PSpace := {p | p.1.1 ≠ 0}
  have hV₀ : IsOpen V₀ := isOpen_ne.preimage continuous_fst.fst
  let num : PSpace → ℝ :=
    fun p ↦ p.1.2.2.2 - ⟪p.1.2.1 + p.2, lam0⁻¹ • (p.2 - p.1.1 • c0)⟫ * p.1.2.2.1 / p.1.1
  let den : PSpace → ℝ :=
    fun p ↦ 1 - ‖lam0⁻¹ • (p.2 - p.1.1 • c0)‖ ^ 2 * p.1.2.2.1 / p.1.1
  have hnum_cont : ContinuousOn num V₀ :=
    (Continuous.continuousOn (by fun_prop : Continuous fun p : PSpace ↦ p.1.2.2.2)).sub
      ((Continuous.continuousOn (by fun_prop : Continuous fun p : PSpace ↦
        ⟪p.1.2.1 + p.2, lam0⁻¹ • (p.2 - p.1.1 • c0)⟫ * p.1.2.2.1)).div
        (Continuous.continuousOn continuous_fst.fst) fun _ hp ↦ hp)
  have hden_cont : ContinuousOn den V₀ :=
    continuousOn_const.sub ((Continuous.continuousOn (by fun_prop : Continuous fun p : PSpace ↦
      ‖lam0⁻¹ • (p.2 - p.1.1 • c0)‖ ^ 2 * p.1.2.2.1)).div
      (Continuous.continuousOn continuous_fst.fst) fun _ hp ↦ hp)
  let U_dom : Set PSpace := V₀ ∩ {p | den p ≠ 0}
  have hU_open : IsOpen U_dom := hden_cont.isOpen_inter_preimage hV₀ isOpen_ne
  have hpsiLam_cont : ContinuousOn (psiLam lam0 c0) U_dom :=
    (hnum_cont.mono inter_subset_left).div (hden_cont.mono inter_subset_left) fun _ hp ↦ hp.2
  have hinv_cont : ContinuousOn (fun p : PSpace ↦ p.1.1⁻¹) U_dom :=
    (Continuous.continuousOn continuous_fst.fst).inv₀ fun _ hp ↦ hp.1
  have hscal_cont : ContinuousOn (fun p : PSpace ↦ (lam0 - psiLam lam0 c0 p) / (lam0 * p.1.1))
      U_dom :=
    (continuousOn_const.sub hpsiLam_cont).div
      (Continuous.continuousOn (by fun_prop)) fun _ hp ↦ mul_ne_zero hlam0.ne' hp.1
  have hpsiC_cont : ContinuousOn (psiC lam0 c0) U_dom :=
    ((hinv_cont.smul (Continuous.continuousOn (by fun_prop))).add
      (hscal_cont.smul (Continuous.continuousOn continuous_snd))).add
      ((hpsiLam_cont.div_const lam0).smul continuousOn_const)
  let W_open : Set PSpace :=
    U_dom ∩ (fun p ↦ (psiLam lam0 c0 p, psiC lam0 c0 p)) ⁻¹' Metric.ball (lam0, c0) ε
  have hW_open : IsOpen W_open :=
    (hpsiLam_cont.prodMk hpsiC_cont).isOpen_inter_preimage hU_open Metric.isOpen_ball
  let q₀ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ × ℝ := (1, 0, 0, lam0)
  have hsub : ({q₀} : Set _) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ W_open := by
    rintro ⟨q, a⟩ ⟨hq, _⟩
    obtain rfl : q = q₀ := hq
    have hden1 : den (q₀, a) = 1 := by simp [den, q₀]
    have hdom : (q₀, a) ∈ U_dom := by
      refine ⟨by simp [V₀, q₀], ?_⟩
      change den (q₀, a) ≠ 0
      rw [hden1]
      exact one_ne_zero
    have hlam_val : psiLam lam0 c0 (q₀, a) = lam0 := by simp [psiLam, q₀]
    have hc_val : psiC lam0 c0 (q₀, a) = c0 := by
      simp [psiC, hlam_val, q₀, div_self hlam0.ne']
    refine ⟨hdom, ?_⟩
    change (psiLam lam0 c0 (q₀, a), psiC lam0 c0 (q₀, a)) ∈ Metric.ball (lam0, c0) ε
    rw [hlam_val, hc_val]
    exact Metric.mem_ball_self hε
  obtain ⟨U, V, hU_isOpen, _, hq₀U, hRV, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall 0 R) hW_open hsub
  obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ :=
    Metric.isOpen_iff.mp hU_isOpen q₀ (hq₀U (mem_singleton q₀))
  refine ⟨min η₀ (1 / 2), lt_min hη₀_pos (by norm_num), min_le_right _ _, fun q a hq ha ↦ ?_⟩
  have hqU : q ∈ U := hη₀_sub (Metric.ball_subset_ball (min_le_left _ _)
    (by simpa [Metric.mem_ball, dist_eq_norm, q₀] using hq))
  have haV : a ∈ V := hRV (by simpa [Metric.mem_closedBall, dist_zero_right] using ha)
  have hW_mem : (q, a) ∈ W_open := hUV_sub ⟨hqU, haV⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hW_mem.2

end MeasurabilityAndTubeHelpers

section Theorem3ConsistentInversion

/-- **Theorem 4 (`\label{thm_consistent_inversion}`, `main.tex:639–646`, proof at
`main.tex:648–676`)**: along any convex averaging sequence `W_n`,
1. if `(A_n)` is uniformly tight, then `(\hat{λ}_n, \hat{c}_n) → (λ₀, c₀)` in probability;
2. if `sup_n ‖A_n‖ < ∞` almost surely, then `(\hat{λ}_n, \hat{c}_n) → (λ₀, c₀)` almost
   surely. -/
theorem thm_consistent_inversion {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsAveragingSeq W)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d)) :
    (IsUniformlyTight P (fun n ω ↦ An (W n) (N ω)) →
      TendstoInMeasure P
        (fun n ω ↦ (hatLambda (W n) lam0 c0 (N ω), hatC (W n) lam0 c0 (N ω)))
        atTop (fun _ ↦ (lam0, c0))) ∧
    ((∀ᵐ ω ∂P, BddAbove (Set.range fun n ↦ ‖An (W n) (N ω)‖)) →
      ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ (hatLambda (W n) lam0 c0 (N ω), hatC (W n) lam0 c0 (N ω)))
          atTop (𝓝 (lam0, c0))) := by
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hDn := ae_tendsto_Dn hd hF0 hFpos hN hW
  have hBn := ae_tendsto_Bn hd hF0 hFpos hN hW
  have hMn := Mn0_limit_lemma hd hF0 hFpos hN hW hlam0 c0
  have hLamC := corr_consistentcy_lambda_c hd hF0 hFpos hN hW hlam0 c0 0
  let WlsOk : ℕ → Ω → Prop := fun n ω ↦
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
      (W n ×ˢ Set.univ) (N ω)
  have hwls : ∀ n : ℕ, ∀ᵐ ω ∂P, WlsOk n ω := fun n ↦
    ae_wlsIntegrable_of_isBounded hF0 hFpos hN
      (hW.isCompact n).measurableSet (hW.isCompact n).isBounded
  refine ⟨?_, ?_⟩
  · intro hTight
    have hasm : ∀ n : ℕ,
        AEStronglyMeasurable (fun ω ↦ Dn (W n) (N ω)) P ∧
        AEStronglyMeasurable (fun ω ↦ Bn (W n) (N ω)) P ∧
        AEStronglyMeasurable (fun ω ↦ Mn (W n) lam0 c0 (N ω)) P ∧
        AEStronglyMeasurable (fun ω ↦ lambdaOfC (W n) lam0 c0 (N ω) 0) P ∧
        AEStronglyMeasurable (fun ω ↦ hatLambda (W n) lam0 c0 (N ω)) P ∧
        AEStronglyMeasurable (fun ω ↦ hatC (W n) lam0 c0 (N ω)) P :=
      fun n ↦ aestronglyMeasurable_wls_estimators hF0 hFpos hN
        (hW.isCompact n).measurableSet (hW.isCompact n).isBounded hlam0 c0
    let uMn : ℕ → Ω → ℝ :=
      fun n ω ↦ if 1 ≤ Mn (W n) lam0 c0 (N ω) then (Mn (W n) lam0 c0 (N ω))⁻¹ else 1
    have huMn_asm : ∀ n, AEStronglyMeasurable (uMn n) P := by
      intro n
      let g : ℝ → ℝ := fun x ↦ if 1 ≤ x then x⁻¹ else 1
      have hg : Measurable g := Measurable.ite measurableSet_Ici measurable_inv measurable_const
      exact (hg.comp_aemeasurable (hasm n).2.2.1.aemeasurable).aestronglyMeasurable
    have huMn_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ uMn n ω) atTop (𝓝 0) := by
      filter_upwards [hMn] with ω hω
      have hev : ∀ᶠ n in atTop, uMn n ω = (Mn (W n) lam0 c0 (N ω))⁻¹ := by
        filter_upwards [hω.eventually_ge_atTop 1] with n hn
        simp [uMn, hn]
      exact (tendsto_inv_atTop_zero.comp hω).congr' (EventuallyEq.symm hev)
    let Z : ℕ → Ω → ℝ × EuclideanSpace ℝ (Fin d) × ℝ × ℝ :=
      fun n ω ↦ (Dn (W n) (N ω), Bn (W n) (N ω), uMn n ω, lambdaOfC (W n) lam0 c0 (N ω) 0)
    let q₀ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ × ℝ := (1, 0, 0, lam0)
    have htm_Z : TendstoInMeasure P Z atTop (fun _ ↦ q₀) :=
      tendstoInMeasure_prod_of
        (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hasm n).1) hDn)
        (tendstoInMeasure_prod_of
          (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hasm n).2.1) hBn)
          (tendstoInMeasure_prod_of
            (tendstoInMeasure_of_tendsto_ae huMn_asm huMn_ae)
            (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hasm n).2.2.2.1) hLamC)))
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨R, _, hR_tight⟩ := (isUniformlyTight_iff.mp hTight) (δ / 2) (half_pos hδ)
    obtain ⟨η, hη_pos, hη_half, htube⟩ := exists_tube_nhds_wls hlam0 c0 R ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hW.volumeReal_pos
    have htm_Z' := (tendstoInMeasure_iff_measureReal_norm.mp htm_Z) η hη_pos
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htm_Z') (δ / 2) (half_pos hδ)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn_vol : 0 < volume.real (W n) := hN₁ n ((le_max_left N₁ N₂).trans hn)
    have hnull_wls : P {ω | ¬ WlsOk n ω} = 0 := ae_iff.mp (hwls n)
    have hinc : {ω | ε ≤ ‖(hatLambda (W n) lam0 c0 (N ω), hatC (W n) lam0 c0 (N ω)) -
          (lam0, c0)‖} ⊆
        ({ω | ¬ WlsOk n ω} ∪ {ω | η ≤ ‖Z n ω - q₀‖}) ∪ {ω | R < ‖An (W n) (N ω)‖} := by
      intro ω hmem
      simp only [mem_ofPred_eq] at hmem
      by_cases h1 : ¬ WlsOk n ω
      · exact Or.inl (Or.inl h1)
      push Not at h1
      by_cases h2 : η ≤ ‖Z n ω - q₀‖
      · exact Or.inl (Or.inr h2)
      push Not at h2
      by_cases h3 : R < ‖An (W n) (N ω)‖
      · exact Or.inr h3
      push Not at h3
      exfalso
      have hdist_lt := htube (Z n ω) (An (W n) (N ω)) h2 h3
      have huMn_norm : ‖uMn n ω - 0‖ < 1 / 2 := by
        have hlt : ‖Z n ω - q₀‖ < 1 / 2 := h2.trans_le hη_half
        rw [Prod.norm_def, Prod.norm_def, Prod.norm_def] at hlt
        exact (le_max_left _ _).trans_lt
          ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hlt))
      have hMn_ge1 : 1 ≤ Mn (W n) lam0 c0 (N ω) := by
        by_contra hnot
        have hu1 : uMn n ω = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        rw [hu1, sub_zero, norm_one] at huMn_norm
        linarith
      have hDn_pos : 0 < Dn (W n) (N ω) := by
        have hlt : ‖Z n ω - q₀‖ < 1 / 2 := h2.trans_le hη_half
        rw [Prod.norm_def] at hlt
        have hcomp : |Dn (W n) (N ω) - 1| < 1 / 2 := (le_max_left _ _).trans_lt hlt
        linarith [abs_lt.mp hcomp]
      have hMn_pos : 0 < Mn (W n) lam0 c0 (N ω) := by linarith
      obtain ⟨hV, hX, hC, _, _, _, _⟩ := h1
      have hlam_eq :
          hatLambda (W n) lam0 c0 (N ω) = psiLam lam0 c0 (Z n ω, An (W n) (N ω)) := by
        rw [hatLambda_eq_profile_formula hn_vol.ne' hlam0 c0 (N ω) hV hX hC hDn_pos.ne' hMn_pos.ne']
        dsimp only [psiLam, Z, uMn]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hMn_ge1 h]
        congr 1
        · congr 1; field_simp [hDn_pos.ne', hMn_pos.ne']
        · congr 1; field_simp [hDn_pos.ne', hMn_pos.ne']
      have hc_eq : hatC (W n) lam0 c0 (N ω) = psiC lam0 c0 (Z n ω, An (W n) (N ω)) := by
        rw [hatC_eq_simplified hn_vol.ne' hlam0 c0 (N ω) hV hX hC hDn_pos.ne', hlam_eq]
        rfl
      rw [← hlam_eq, ← hc_eq] at hdist_lt
      exact absurd hdist_lt (not_lt.mpr hmem)
    have hm1 : P.real ({ω | ¬ WlsOk n ω} ∪ {ω | η ≤ ‖Z n ω - q₀‖}) ≤
        P.real {ω | ¬ WlsOk n ω} + P.real {ω | η ≤ ‖Z n ω - q₀‖} :=
      measureReal_union_le_prob P _ _
    have hm2 : P.real {ω | ε ≤ ‖(hatLambda (W n) lam0 c0 (N ω), hatC (W n) lam0 c0 (N ω)) -
          (lam0, c0)‖} ≤
        P.real ({ω | ¬ WlsOk n ω} ∪ {ω | η ≤ ‖Z n ω - q₀‖}) +
          P.real {ω | R < ‖An (W n) (N ω)‖} :=
      (measureReal_mono hinc).trans (measureReal_union_le_prob P _ _)
    have hm1_0 : P.real {ω | ¬ WlsOk n ω} = 0 := by simp [Measure.real, hnull_wls]
    have hmZ_lt : P.real {ω | η ≤ ‖Z n ω - q₀‖} < δ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using
        hN₂ n ((le_max_right N₁ N₂).trans hn)
    have hmA_le : P.real {ω | R < ‖An (W n) (N ω)‖} ≤ δ / 2 := hR_tight n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  · intro hA_bd
    filter_upwards [hA_bd, hDn, hBn, hMn, hLamC, ae_all_iff.mpr hwls] with
      ω hω_A hω_Dn hω_Bn hω_Mn hω_LamC hω_wls
    obtain ⟨C_A, hCA⟩ := hω_A
    let C_A' : ℝ := max C_A 0
    have hCA' : ∀ n, ‖An (W n) (N ω)‖ ≤ C_A' := fun n ↦
      (hCA (mem_range_self n)).trans (le_max_left C_A 0)
    let tildeA : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun n ↦ lam0⁻¹ • (An (W n) (N ω) - Dn (W n) (N ω) • c0)
    have hDM_top : Tendsto (fun n ↦ Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω)) atTop atTop :=
      Tendsto.pos_mul_atTop zero_lt_one hω_Dn hω_Mn
    have htA_bd : ∀ᶠ n in atTop, ‖tildeA n‖ ≤ lam0⁻¹ * (C_A' + 2 * ‖c0‖) := by
      have hDn_ball : ∀ᶠ n in atTop, |Dn (W n) (N ω) - 1| ≤ 1 := by
        filter_upwards [hω_Dn.eventually (Metric.ball_mem_nhds 1 zero_lt_one)] with n hn
        exact (by simpa [Real.dist_eq] using hn : |Dn (W n) (N ω) - 1| < 1).le
      filter_upwards [hDn_ball] with n hn
      have hDn_abs : |Dn (W n) (N ω)| ≤ 2 := by
        obtain ⟨h1, h2⟩ := abs_le.mp hn
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      dsimp only [tildeA]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlam0.le)
      calc ‖An (W n) (N ω) - Dn (W n) (N ω) • c0‖
          ≤ ‖An (W n) (N ω)‖ + ‖Dn (W n) (N ω) • c0‖ := norm_sub_le _ _
        _ = ‖An (W n) (N ω)‖ + |Dn (W n) (N ω)| * ‖c0‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ C_A' + 2 * ‖c0‖ :=
            add_le_add (hCA' n) (mul_le_mul_of_nonneg_right hDn_abs (norm_nonneg _))
    let R_t : ℝ := lam0⁻¹ * (C_A' + 2 * ‖c0‖)
    have hterm_den : Tendsto
        (fun n ↦ ‖tildeA n‖ ^ 2 / (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω))) atTop (𝓝 0) := by
      have hle : ∀ᶠ n in atTop,
          ‖tildeA n‖ ^ 2 / (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω)) ≤
            R_t ^ 2 / (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω)) := by
        filter_upwards [htA_bd, hDM_top.eventually_gt_atTop 0] with n h1 h2
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2.le
      have hnn : ∀ᶠ n in atTop,
          0 ≤ ‖tildeA n‖ ^ 2 / (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω)) := by
        filter_upwards [hDM_top.eventually_gt_atTop 0] with n h2
        exact div_nonneg (sq_nonneg _) h2.le
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop hDM_top) hnn hle
    have hterm_num : Tendsto
        (fun n ↦ ⟪Bn (W n) (N ω) + An (W n) (N ω), tildeA n⟫ /
          (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hBn_bd : ∀ᶠ n in atTop, ‖Bn (W n) (N ω)‖ ≤ 1 := by
        filter_upwards [hω_Bn.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
        exact (by simpa [dist_zero_right] using hn : ‖Bn (W n) (N ω)‖ < 1).le
      let R_b : ℝ := (1 + C_A') * R_t
      have hle : ∀ᶠ n in atTop,
          ‖⟪Bn (W n) (N ω) + An (W n) (N ω), tildeA n⟫ /
            (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω))‖ ≤
            R_b / (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω)) := by
        filter_upwards [hBn_bd, htA_bd, hDM_top.eventually_gt_atTop 0] with
          n h1 h2 h3
        rw [Real.norm_eq_abs, abs_div, abs_of_pos h3]
        refine div_le_div_of_nonneg_right ?_ h3.le
        calc |⟪Bn (W n) (N ω) + An (W n) (N ω), tildeA n⟫|
            ≤ ‖Bn (W n) (N ω) + An (W n) (N ω)‖ * ‖tildeA n‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖Bn (W n) (N ω)‖ + ‖An (W n) (N ω)‖) * ‖tildeA n‖ :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
          _ ≤ (1 + C_A') * R_t :=
              mul_le_mul (add_le_add h1 (hCA' n)) h2 (norm_nonneg _) (by positivity)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop hDM_top) (.of_forall fun _ ↦ norm_nonneg _) hle
    have hhatLam_eq : ∀ᶠ n in atTop,
        hatLambda (W n) lam0 c0 (N ω) =
          (lambdaOfC (W n) lam0 c0 (N ω) 0 -
            ⟪Bn (W n) (N ω) + An (W n) (N ω), tildeA n⟫ /
              (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω))) /
          (1 - ‖tildeA n‖ ^ 2 / (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω))) := by
      filter_upwards [hW.volumeReal_pos,
        hω_Dn.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        hω_Mn.eventually_gt_atTop 0] with n hn_vol hn_Dn hn_Mn
      obtain ⟨hV, hX, hC, _, _, _, _⟩ := hω_wls n
      exact hatLambda_eq_profile_formula hn_vol.ne' hlam0 c0 (N ω) hV hX hC hn_Dn.ne' hn_Mn.ne'
    have hhatLam_tend : Tendsto (fun n ↦ hatLambda (W n) lam0 c0 (N ω)) atTop (𝓝 lam0) := by
      have hlim : Tendsto (fun n ↦
          (lambdaOfC (W n) lam0 c0 (N ω) 0 -
            ⟪Bn (W n) (N ω) + An (W n) (N ω), tildeA n⟫ /
              (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω))) /
          (1 - ‖tildeA n‖ ^ 2 / (Dn (W n) (N ω) * Mn (W n) lam0 c0 (N ω)))) atTop (𝓝 lam0) := by
        have hlim0 := (hω_LamC.sub hterm_num).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hterm_den) (by norm_num)
        rwa [sub_zero, sub_zero, div_one] at hlim0
      exact hlim.congr' (EventuallyEq.symm hhatLam_eq)
    have hhatC_eq : ∀ᶠ n in atTop,
        hatC (W n) lam0 c0 (N ω) =
          (Dn (W n) (N ω))⁻¹ • Bn (W n) (N ω) +
            ((lam0 - hatLambda (W n) lam0 c0 (N ω)) / (lam0 * Dn (W n) (N ω))) • An (W n) (N ω) +
            (hatLambda (W n) lam0 c0 (N ω) / lam0) • c0 := by
      filter_upwards [hW.volumeReal_pos,
        hω_Dn.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn_vol hn_Dn
      obtain ⟨hV, hX, hC, _, _, _, _⟩ := hω_wls n
      exact hatC_eq_simplified hn_vol.ne' hlam0 c0 (N ω) hV hX hC hn_Dn.ne'
    have hhatC_tend : Tendsto (fun n ↦ hatC (W n) lam0 c0 (N ω)) atTop (𝓝 c0) := by
      have ht1 : Tendsto (fun n ↦ (Dn (W n) (N ω))⁻¹ • Bn (W n) (N ω)) atTop (𝓝 0) := by
        have h0 : (1 : ℝ)⁻¹ • (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp
        rw [← h0]
        exact (hω_Dn.inv₀ one_ne_zero).smul hω_Bn
      have ht2 : Tendsto (fun n ↦
          ((lam0 - hatLambda (W n) lam0 c0 (N ω)) / (lam0 * Dn (W n) (N ω))) •
            An (W n) (N ω)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hscal : Tendsto (fun n ↦
            |(lam0 - hatLambda (W n) lam0 c0 (N ω)) / (lam0 * Dn (W n) (N ω))| * C_A')
            atTop (𝓝 0) := by
          have h0 : |(lam0 - lam0) / (lam0 * 1)| * C_A' = 0 := by simp
          rw [← h0]
          exact (((tendsto_const_nhds.sub hhatLam_tend).div
            (tendsto_const_nhds.mul hω_Dn) (mul_ne_zero hlam0.ne' one_ne_zero)).abs).mul
            tendsto_const_nhds
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscal
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hCA' n) (abs_nonneg _)
      have ht3 : Tendsto (fun n ↦ (hatLambda (W n) lam0 c0 (N ω) / lam0) • c0) atTop (𝓝 c0) := by
        have hlim : Tendsto (fun n ↦ (hatLambda (W n) lam0 c0 (N ω) / lam0) • c0) atTop
            (𝓝 ((lam0 / lam0) • c0)) :=
          (hhatLam_tend.div_const lam0).smul tendsto_const_nhds
        rwa [div_self hlam0.ne', one_smul] at hlim
      have hsum : Tendsto (fun n ↦
          (Dn (W n) (N ω))⁻¹ • Bn (W n) (N ω) +
            ((lam0 - hatLambda (W n) lam0 c0 (N ω)) / (lam0 * Dn (W n) (N ω))) • An (W n) (N ω) +
            (hatLambda (W n) lam0 c0 (N ω) / lam0) • c0) atTop (𝓝 c0) := by
        have hlim := (ht1.add ht2).add ht3
        rwa [zero_add, zero_add] at hlim
      exact hsum.congr' (EventuallyEq.symm hhatC_eq)
    exact hhatLam_tend.prodMk_nhds hhatC_tend

/-- **Consistency under bounded weights (`main.tex:695, 774–778`)**: for `d ≥ 2`, a convex body
`W` with `ν_d(W) = 1` and `c(W) = 0`, and weight measure `Fmeas` concentrated on `(0, M)`, the
WLS estimator `(\hat{λ}_n, \hat{c}_n)` on `W_n = (n + 1)^{1/d} W` converges in probability to
`(λ₀, c₀)`. -/
theorem consistent_inversion_of_bounded_weights {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 2 ≤ d) {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Set.Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsConvexBody W)
    (hWvol : volume.real W = 1) (hWc : Convex.centroid W = 0)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d)) :
    TendstoInMeasure P
      (fun n ω ↦ (hatLambda (homotheticWindow W n) lam0 c0 (N ω),
        hatC (homotheticWindow W n) lam0 c0 (N ω)))
      atTop (fun _ ↦ (lam0, c0)) := by
  have hd1 : 1 ≤ d := by omega
  have hAvg := isAveragingSeq_homotheticWindow hd1 hW hWc
  have hTight :=
    (thm_an_L2_bound hd1 hF0 hFpos hM hFM hN hW hWvol hWc).2.2 hd
  exact (thm_consistent_inversion hd1 hF0 hFpos hN hAvg hlam0 c0).1 hTight

end Theorem3ConsistentInversion

end Papers.arxiv_2606_02065
end
