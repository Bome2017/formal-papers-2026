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

public import Papers.arxiv_2606_02065.AnMoments

import Mathlib.MeasureTheory.Integral.Prod

/-! # Quantitative `L²` Consistency Bound for `A_n` (Theorem 7)

Formalization of Theorem 7 (`\label{thm_an_L2_bound}`, `main.tex:774–778`, proof at
`main.tex:1268–1370`) of `arXiv:2606.02065v1`, proved under standard Lean axioms. -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal NNReal Topology ProbabilityTheory
open Filter MeasureTheory Set ProbabilityTheory TauCeti.Probability
open Metric (closedBall laguerreCell diam mem_closedBall isClosed_closedBall)
open ENNReal (ofReal ofReal_mul ofReal_add ofReal_pow ofReal_toReal ofReal_lt_top ofReal_ne_top
  ofReal_le_ofReal ofReal_toReal_le)

namespace Papers.arxiv_2606_02065

section Helpers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

private lemma mCoord {d : ℕ} (j : Fin d) : Measurable fun p : E(d) × ℝ ↦ p.1 j :=
  (EuclideanSpace.proj j).continuous.measurable.comp measurable_fst

private lemma mCellFst {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Measure (E(d) × ℝ)}
    (hN : Measurable N) :
    Measurable fun q : (E(d) × ℝ) × Ω ↦ volume (laguerreCell (N q.2).support q.1) :=
  (measurable_volume_laguerreCell_support d).comp ((hN.comp measurable_snd).prodMk measurable_fst)

private def cLint {d : ℕ} (Wn : Set (E(d))) (M : ℝ) (j : Fin d) (s : ℝ)
    (μ : Measure (E(d) × ℝ)) : ℝ≥0∞ :=
  {ν : Measure _ | ν (Wn ×ˢ Ioo 0 M) < ∞}.indicator
    (fun ν ↦ ∫⁻ p in Wn ×ˢ Ioo 0 M, ofReal (cellVol ν p * max (s * p.1 j) 0) ∂ν) μ

private def cTrunc {d : ℕ} (Wn : Set (E(d))) (M : ℝ) (j : Fin d)
    (μ : Measure (E(d) × ℝ)) : ℝ :=
  (volume.real Wn)⁻¹ * ((cLint Wn M j 1 μ).toReal - (cLint Wn M j (-1) μ).toReal)

private lemma mCTrunc {d : ℕ} {Wn : Set (E(d))} (hWn : MeasurableSet Wn) (M : ℝ) (j : Fin d) :
    Measurable (cTrunc Wn M j) := by
  have hm (s : ℝ) : Measurable (cLint Wn M j s) :=
    Measure.measurable_indicator_lt_top_setLIntegral (hWn.prod measurableSet_Ioo)
      (((measurable_cellVol d).comp measurable_swap).mul ((measurable_const.mul
        ((mCoord j).comp measurable_fst)).max measurable_const)).ennreal_ofReal
  exact ((hm 1).ennreal_toReal.sub (hm (-1)).ennreal_toReal).const_mul _

private lemma cTrunc_eq {d : ℕ} {Wn : Set (E(d))} {M : ℝ} (j : Fin d) {μ : Measure (E(d) × ℝ)}
    (hμB : μ (Wn ×ˢ Ioo 0 M) < ∞)
    (hInt : IntegrableOn (fun p ↦ cellVol μ p * p.1 j) (Wn ×ˢ Ioo 0 M) μ) :
    cTrunc Wn M j μ = (volume.real Wn)⁻¹ * ∫ p in Wn ×ˢ Ioo 0 M, cellVol μ p * p.1 j ∂μ := by
  let B := Wn ×ˢ Ioo (0 : ℝ) M
  have hS (s : ℝ) (hs : |s| ≤ 1) : IntegrableOn (fun p ↦ cellVol μ p * max (s * p.1 j) 0) B μ :=
    Integrable.mono hInt (((measurable_cellVol d).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_const.mul (mCoord j)).max measurable_const)).aestronglyMeasurable
      (.of_forall fun p ↦ by
        have hc := cellVol_nonneg μ p
        rw [Real.norm_of_nonneg (mul_nonneg hc (le_max_right _ _)), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hc]
        refine mul_le_mul_of_nonneg_left (max_le ((le_abs_self _).trans ?_) (abs_nonneg _)) hc
        simpa [abs_mul] using mul_le_mul_of_nonneg_right hs (abs_nonneg (p.1 j)))
  have hP (s : ℝ) (hs : |s| ≤ 1) :
      (cLint Wn M j s μ).toReal = ∫ p in B, cellVol μ p * max (s * p.1 j) 0 ∂μ := by
    rw [cLint, indicator_of_mem hμB, ← ofReal_integral_eq_lintegral_ofReal (hS s hs)
        (.of_forall fun p ↦ mul_nonneg (cellVol_nonneg μ p) (le_max_right _ _)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
        mul_nonneg (cellVol_nonneg _ _) (le_max_right _ _))]
  have hsub : (fun p : E(d) × ℝ ↦ cellVol μ p * max (1 * p.1 j) 0 -
      cellVol μ p * max (-1 * p.1 j) 0) = fun p ↦ cellVol μ p * p.1 j := by
    ext p; rw [← mul_sub, one_mul, neg_one_mul]; congr 1
    rcases le_total (p.1 j) 0 with h | h <;> simp [h]
  rw [cTrunc, hP 1 (by norm_num), hP (-1) (by norm_num),
    ← integral_sub (hS 1 (by norm_num)) (hS (-1) (by norm_num)), hsub]

private lemma ae_mecke {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {N : Ω → Measure (E(d) × ℝ)} {Fmeas : Measure ℝ}
    [SigmaFinite Fmeas] (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {B : Set (E(d) × ℝ)} (hB : MeasurableSet B) (hΛB : ((volume : Measure _).prod Fmeas) B < ∞)
    {g : (E(d) × ℝ) × Measure (E(d) × ℝ) → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun ω ↦ ∫⁻ p in B, g (p, N ω) ∂N ω) P ∧
      ∫⁻ ω, ∫⁻ p in B, g (p, N ω) ∂N ω ∂P =
        ∫⁻ p in B, ∫⁻ ω, g (p, N ω + Measure.dirac p) ∂P ∂((volume : Measure _).prod Fmeas) := by
  classical
  let ind := (B ×ˢ (univ : Set _)).indicator g; have hind_m := hg.indicator (hB.prod .univ)
  let Ψ : Measure (E(d) × ℝ) → ℝ≥0∞ :=
    {ν : Measure _ | ν B < ∞}.indicator (fun ν ↦ ∫⁻ p in B, ind (p, ν) ∂ν)
  have hae : (fun ω ↦ Ψ (N ω)) =ᵐ[P] fun ω ↦ ∫⁻ p in B, g (p, N ω) ∂N ω :=
    (hN.ae_lt_top hB hΛB).mono fun ω hω ↦ by
      dsimp only
      rw [show Ψ (N ω) = ∫⁻ p in B, ind (p, N ω) ∂N ω from indicator_of_mem hω _]
      exact setLIntegral_congr_fun hB fun p hp ↦ by simp [ind, hp]
  refine ⟨((Measure.measurable_indicator_lt_top_setLIntegral hB hind_m).comp
    hN.measurable).aemeasurable.congr hae, ?_⟩
  have h1 : (∫⁻ ω, ∫⁻ p in B, g (p, N ω) ∂N ω ∂P) = ∫⁻ ω, ∫⁻ p, ind (p, N ω) ∂N ω ∂P :=
    lintegral_congr fun ω ↦ by
      rw [← lintegral_indicator hB]
      exact lintegral_congr fun p ↦ by by_cases hp : p ∈ B <;> simp [ind, hp]
  rw [h1, hN.lintegral_mecke hind_m, ← lintegral_indicator hB]
  exact lintegral_congr fun p ↦ by by_cases hp : p ∈ B <;> simp [hp]

private lemma norm_le_win {d : ℕ} {W : Set (E(d))} (hW : Convex.IsConvexBody W)
    (hWc : Convex.centroid W = 0) (n : ℕ) {x : E(d)} (hx : x ∈ homotheticWindow W n) :
    ‖x‖ ≤ diam (homotheticWindow W n) := by
  have h0 : (0 : E(d)) ∈ homotheticWindow W n := by
    rw [homotheticWindow_def]
    exact ⟨0, zero_mem_of_isConvexBody_centroid_eq_zero hW hWc, smul_zero _⟩
  simpa [dist_zero_right] using
    Metric.dist_le_diam_of_mem (isConvexBody_homotheticWindow hW n).isBounded hx h0

private lemma enn_add_sq (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  rcases eq_or_ne b ⊤ with rfl | hb; · simp
  rw [← ofReal_toReal ha, ← ofReal_toReal hb,
    ← ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ofReal_pow (by positivity), ← ofReal_pow ENNReal.toReal_nonneg,
    ← ofReal_pow ENNReal.toReal_nonneg,
    ← ofReal_add (sq_nonneg _) (sq_nonneg _), show (2 : ℝ≥0∞) = ofReal 2 by norm_num,
    ← ofReal_mul (by positivity)]
  exact ofReal_le_ofReal (by nlinarith [sq_nonneg (a.toReal - b.toReal)])

private lemma meas_Ioo (Fmeas : Measure ℝ) [IsFiniteMeasureOnCompacts Fmeas] (M : ℝ) :
    Fmeas (Ioo (0 : ℝ) M) = ofReal (Fmeas.real (Ioo 0 M)) := by
  rw [Measure.real, ofReal_toReal
    ((measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne]

private lemma prod_Ioo {d : ℕ} (hd : 1 ≤ d) {Fmeas : Measure ℝ}
    [IsFiniteMeasureOnCompacts Fmeas] [SigmaFinite Fmeas] {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1) (M : ℝ) (n : ℕ) :
    ((volume : Measure _).prod Fmeas) (homotheticWindow W n ×ˢ Ioo 0 M) =
      ofReal (Fmeas.real (Ioo 0 M) * ((n + 1 : ℕ) : ℝ)) := by
  have hWn : volume (homotheticWindow W n) = ofReal ((n + 1 : ℕ) : ℝ) := by
    rw [← volumeReal_homotheticWindow hd hWvol n, Measure.real,
      ofReal_toReal (isConvexBody_homotheticWindow hW n).volume_ne_top]
  rw [Measure.prod_prod, hWn, meas_Ioo Fmeas M, mul_comm (ofReal ((n + 1 : ℕ) : ℝ)),
    ← ofReal_mul measureReal_nonneg]

private noncomputable def stabG {d : ℕ} (M : ℝ) (Wn : Set (E(d)))
    (q : E(d) × (E(d) × ℝ) × Measure (E(d) × ℝ)) : ℝ≥0∞ :=
  @ite _ (q.2.1 ∈ Wn ×ˢ Ioo (0 : ℝ) M ∧ ‖q.2.1.1 - q.1‖ ≤ stabRadius d M q.2.2 q.2.1.1)
    (Classical.propDecidable _) (volume (laguerreCell q.2.2.support q.2.1)) 0

private lemma mStabG {d : ℕ} (M : ℝ) {Wn : Set (E(d))} (hWn : MeasurableSet Wn) :
    Measurable (stabG M Wn) := by
  classical
  rw [show stabG M Wn = fun q ↦ if q.2.1 ∈ Wn ×ˢ Ioo (0 : ℝ) M ∧
      ‖q.2.1.1 - q.1‖ ≤ stabRadius d M q.2.2 q.2.1.1
      then volume (laguerreCell q.2.2.support q.2.1) else 0 from by ext q; dsimp [stabG]; congr 1]
  have hn : Measurable fun q : E(d) × (E(d) × ℝ) × Measure (E(d) × ℝ) ↦ ‖q.2.1.1 - q.1‖ :=
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.comp
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)
  exact Measurable.ite (((hWn.prod measurableSet_Ioo).preimage
      (measurable_fst.comp measurable_snd)).inter (measurableSet_le hn
    ((measurable_stabRadius_prod d M).comp ((measurable_fst.comp (measurable_fst.comp
      measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))))
    ((measurable_volume_laguerreCell_support d).comp
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
    measurable_const

private noncomputable def stabU {d : ℕ} (M : ℝ)
    (q : ((E(d) × ℝ) × (E(d) × ℝ)) × Measure (E(d) × ℝ)) : ℝ≥0∞ :=
  @ite _ (q.1.1.1 ∈ closedBall q.1.2.1 (2 * stabRadius d M q.2 q.1.2.1))
    (Classical.propDecidable _)
    (ofReal (unitBallVol d ^ 3 * stabRadius d M q.2 q.1.2.1 ^ (3 * d))) 0

private lemma mStabU {d : ℕ} (M : ℝ) : Measurable (stabU (d := d) M) := by
  classical
  have hr_m : Measurable fun q : ((E(d) × ℝ) × (E(d) × ℝ)) × Measure (E(d) × ℝ) ↦
      stabRadius d M q.2 q.1.2.1 := (measurable_stabRadius_prod d M).comp
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  rw [show stabU (d := d) M = fun q ↦
      if q.1.1.1 ∈ closedBall q.1.2.1 (2 * stabRadius d M q.2 q.1.2.1)
      then ofReal (unitBallVol d ^ 3 * stabRadius d M q.2 q.1.2.1 ^ (3 * d)) else 0 from by
    ext q; dsimp [stabU]]
  refine Measurable.ite ?_
    (measurable_const.mul (hr_m.pow_const (3 * d))).ennreal_ofReal measurable_const
  rw [show {q : ((E(d) × ℝ) × (E(d) × ℝ)) × Measure (E(d) × ℝ) |
      q.1.1.1 ∈ closedBall q.1.2.1 (2 * stabRadius d M q.2 q.1.2.1)} =
      {q | ‖q.1.1.1 - q.1.2.1‖ ≤ 2 * stabRadius d M q.2 q.1.2.1} from by
    ext q; simp [mem_closedBall, dist_eq_norm]]
  exact measurableSet_le ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.comp
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))) (measurable_const.mul hr_m)

private noncomputable def stabUInt {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (M : ℝ)
    (P : Measure Ω) (N : Ω → Measure (E(d) × ℝ)) (p₁ p₂ : E(d) × ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, stabU M ((p₁, p₂), N ω) ∂P

private lemma mStabUInt {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (M : ℝ) {P : Measure Ω}
    {N : Ω → Measure (E(d) × ℝ)} (hN : Measurable N) (hP : SFinite P) :
    Measurable fun q : (E(d) × ℝ) × (E(d) × ℝ) ↦ stabUInt M P N q.1 q.2 :=
  ((mStabU M).comp (measurable_fst.prodMk (hN.comp measurable_snd))).lintegral_prod_right' (ν := P)

private lemma ball_inter_le {d : ℕ} [NeZero d] {x₁ x₂ : E(d)} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR₂ : 0 ≤ R₂) (hle : R₁ ≤ R₂) :
    volume (closedBall x₁ R₁ ∩ closedBall x₂ R₂) * ofReal (unitBallVol d ^ 2 * R₁ ^ d * R₂ ^ d) ≤
      @ite _ (x₁ ∈ closedBall x₂ (2 * R₂)) (Classical.propDecidable _)
        (ofReal (unitBallVol d ^ 3 * R₂ ^ (3 * d))) 0 := by
  classical
  by_cases hball : x₁ ∈ closedBall x₂ (2 * R₂)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hball h)]
    have hS := (measure_mono (inter_subset_right (s := closedBall x₁ R₁))).trans_eq
      (volume_closedBall_eq_unitBallVol x₂ hR₂)
    have hpow : unitBallVol d ^ 2 * R₁ ^ d * R₂ ^ d ≤ unitBallVol d ^ 2 * R₂ ^ (2 * d) := by
      have h1 : R₁ ^ d ≤ R₂ ^ d := pow_le_pow_left₀ hR₁ hle d
      calc unitBallVol d ^ 2 * R₁ ^ d * R₂ ^ d ≤ unitBallVol d ^ 2 * R₂ ^ d * R₂ ^ d := by gcongr
        _ = unitBallVol d ^ 2 * R₂ ^ (2 * d) := by rw [mul_assoc, ← pow_add, two_mul]
    refine (mul_le_mul' hS (ofReal_le_ofReal hpow)).trans_eq ?_
    rw [← ofReal_mul (mul_nonneg (unitBallVol_pos d).le (pow_nonneg hR₂ d))]
    congr 1; rw [show (3 : ℕ) * d = d + 2 * d by omega, pow_add]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hball)]
    have hS_empty : closedBall x₁ R₁ ∩ closedBall x₂ R₂ = ∅ := by
      ext z; simp only [mem_inter_iff, mem_closedBall, mem_empty_iff_false, iff_false, not_and,
        not_le]
      intro hz₁; by_contra! hz₂; apply hball; rw [mem_closedBall]
      calc dist x₁ x₂ ≤ dist x₁ z + dist z x₂ := dist_triangle _ _ _
        _ ≤ R₁ + R₂ := add_le_add (by simpa [dist_comm] using hz₁) hz₂
        _ ≤ 2 * R₂ := by linarith
    simp [hS_empty]

end Helpers

section MainProof

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {Fmeas : Measure ℝ}
  [IsFiniteMeasureOnCompacts Fmeas]

private lemma mWinIoo {W : Set (E(d))} (hW : Convex.IsConvexBody W) (M : ℝ) (n : ℕ) :
    MeasurableSet (homotheticWindow W n ×ˢ Ioo 0 M) :=
  (isConvexBody_homotheticWindow hW n).measurableSet.prod measurableSet_Ioo

private lemma prod_Ioo_lt (hd : 1 ≤ d) [SigmaFinite Fmeas] {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1) (M : ℝ) (n : ℕ) :
    ((volume : Measure (E(d))).prod Fmeas) (homotheticWindow W n ×ˢ Ioo 0 M) < ∞ := by
  rw [prod_Ioo hd hW hWvol M n]; exact ofReal_lt_top

omit [IsFiniteMeasureOnCompacts Fmeas] in
private lemma stab_nn (P : Measure Ω) (N : Ω → Measure (E(d) × ℝ)) (M : ℝ) (m : ℕ) :
    0 ≤ ∫ ω, stabRadius d M (N ω) 0 ^ m ∂P :=
  integral_nonneg fun ω ↦ pow_nonneg (stabRadius_nonneg d M (N ω) 0) _

private lemma ae_cellVol_lt (hd : 1 ≤ d) [NeZero d] [SigmaFinite Fmeas]
    (hF0 : Fmeas (Iic 0) = 0) (hFpos : Fmeas (Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1) (M : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, ∫⁻ p in homotheticWindow W n ×ˢ Ioo 0 M,
        volume (laguerreCell (N ω).support p) ∂N ω < ∞ := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let Wn := homotheticWindow W n; have hWn := isConvexBody_homotheticWindow hW n
  have hmecke := ae_mecke hN (mWinIoo hW M n) (prod_Ioo_lt hd hW hWvol M n)
    ((measurable_volume_laguerreCell_support d).comp measurable_swap)
  refine ae_lt_top' hmecke.1 (lt_of_le_of_lt ?_ hWn.volume_ne_top.lt_top).ne
  have h2 := hmecke.2; dsimp only [Function.comp_def, Prod.swap] at h2
  rw [h2]; simp_rw [laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]
  rw [← Measure.prod_restrict, lintegral_prod _
    ((mCellFst hN.measurable).lintegral_prod_right').aemeasurable]
  calc ∫⁻ x in Wn, ∫⁻ h in Ioo (0 : ℝ) M, ∫⁻ ω, volume (laguerreCell (N ω).support (x, h)) ∂P
        ∂Fmeas ∂volume
      ≤ ∫⁻ x in Wn, ∫⁻ h in Ioi (0 : ℝ), ∫⁻ ω, volume (laguerreCell (N ω).support (x, h)) ∂P
          ∂Fmeas ∂volume :=
        setLIntegral_mono' hWn.measurableSet fun x _ ↦ lintegral_mono_set Ioo_subset_Ioi_self
    _ = volume Wn := by
        rw [setLIntegral_congr_fun hWn.measurableSet fun x _ ↦ (mean_cell_volume1 hF0 hFpos hN x).1,
          setLIntegral_const, one_mul]

private lemma int_cell_smul {W : Set (E(d))} (hW : Convex.IsConvexBody W)
    (hWc : Convex.centroid W = 0) (M : ℝ) (n : ℕ) {μ : Measure (E(d) × ℝ)}
    (hlt : ∫⁻ p in homotheticWindow W n ×ˢ Ioo 0 M, volume (laguerreCell μ.support p) ∂μ < ∞) :
    IntegrableOn (fun p ↦ cellVol μ p • p.1) (homotheticWindow W n ×ˢ Ioo 0 M) μ := by
  let Wn := homotheticWindow W n
  refine ⟨(((measurable_cellVol d).comp (measurable_const.prodMk measurable_id)).smul
    measurable_fst).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hle : ∫⁻ p in Wn ×ˢ Ioo 0 M, ‖cellVol μ p • p.1‖ₑ ∂μ ≤
      ofReal (diam Wn) * ∫⁻ p in Wn ×ˢ Ioo 0 M, volume (laguerreCell μ.support p) ∂μ := by
    rw [← lintegral_const_mul' (ofReal (diam Wn)) _ ofReal_ne_top]
    refine setLIntegral_mono' (mWinIoo hW M n) fun p hp ↦ ?_
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (cellVol_nonneg _ _), ← ofReal_norm,
      mul_comm (ofReal (diam Wn))]
    exact mul_le_mul' (by rw [cellVol_def, Measure.real]; exact ofReal_toReal_le)
      (ofReal_le_ofReal (norm_le_win hW hWc n hp.1))
  exact hle.trans_lt (ENNReal.mul_lt_top ofReal_lt_top hlt)

private lemma int_cell_coord {W : Set (E(d))} (hW : Convex.IsConvexBody W)
    (hWc : Convex.centroid W = 0) (M : ℝ) (n : ℕ) (j : Fin d) {μ : Measure (E(d) × ℝ)}
    (hlt : ∫⁻ p in homotheticWindow W n ×ˢ Ioo 0 M, volume (laguerreCell μ.support p) ∂μ < ∞) :
    IntegrableOn (fun p ↦ cellVol μ p * p.1 j) (homotheticWindow W n ×ˢ Ioo 0 M) μ :=
  ((EuclideanSpace.proj j : E(d) →L[ℝ] ℝ).integrable_comp
    (int_cell_smul hW hWc M n hlt)).congr (.of_forall fun _ ↦ rfl)

private lemma ae_cTrunc_eq (hd : 1 ≤ d) [NeZero d] [SigmaFinite Fmeas]
    (hF0 : Fmeas (Iic 0) = 0) (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1) (hWc : Convex.centroid W = 0)
    (n : ℕ) (j : Fin d) :
    ∀ᵐ ω ∂P, cTrunc (homotheticWindow W n) M j (N ω) = An (homotheticWindow W n) (N ω) j := by
  let Wn := homotheticWindow W n; let B := Wn ×ˢ Ioo (0 : ℝ) M
  have hIci : ∀ᵐ ω ∂P, N ω (univ ×ˢ Ici M) = 0 := by
    have hS : MeasurableSet ((univ : Set (E(d))) ×ˢ Ici M) :=
      MeasurableSet.univ.prod measurableSet_Ici
    refine (lintegral_eq_zero_iff ((Measure.measurable_coe hS).comp hN.measurable)).mp ?_
    change ∫⁻ ω, N ω ((univ : Set _) ×ˢ Ici M) ∂P = 0
    rw [lintegral_congr fun ω ↦ (lintegral_indicator_one hS).symm, hN.lintegral_lintegral_eq
      (measurable_one.indicator hS), lintegral_indicator_one hS, Measure.prod_prod, hFM, mul_zero]
  filter_upwards [hN.ae_lt_top (mWinIoo hW M n) (prod_Ioo_lt hd hW hWvol M n),
    ae_measure_upperHalf_compl_eq_zero hF0 hN, hIci,
    ae_cellVol_lt hd hF0 hFpos hN hW hWvol M n] with ω hωB h0 hM hlt
  have hae_set : (Wn ×ˢ (univ : Set ℝ) : Set _) =ᵐ[N ω] B := by
    rw [MeasureTheory.ae_eq_set]
    have h1 : (Wn ×ˢ (univ : Set ℝ)) \ B ⊆ (univ ×ˢ Iic (0 : ℝ)) ∪ (univ ×ˢ Ici M) := by
      rintro ⟨x, h⟩ ⟨hx, hn⟩; by_contra hnot
      simp only [mem_union, mem_prod, mem_univ, true_and, mem_Iic, mem_Ici, not_or, not_le] at hnot
      exact hn ⟨hx.1, hnot⟩
    exact ⟨measure_mono_null h1 (measure_union_null h0 hM),
      by rw [sdiff_eq_empty.mpr (prod_mono Subset.rfl (subset_univ _)), measure_empty]⟩
  have hsmul := int_cell_smul hW hWc M n hlt
  rw [cTrunc_eq j hωB (int_cell_coord hW hWc M n j hlt), An_def, PiLp.smul_apply, smul_eq_mul]
  congr 1; change _ = (EuclideanSpace.proj j) (∫ p in Wn ×ˢ univ, cellVol (N ω) p • p.1 ∂N ω)
  rw [← (EuclideanSpace.proj j).integral_comp_comm (hsmul.congr_set_ae hae_set),
    setIntegral_congr_set hae_set]
  rfl

private lemma ae_stab_ne_top (hd : 1 ≤ d) [SigmaFinite Fmeas]
    (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂((N ω).restrict (homotheticWindow W n ×ˢ Ioo 0 M)),
      stabRadiusENN d M (N ω) p.1 ≠ ⊤ := by
  classical
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let B := homotheticWindow W n ×ˢ Ioo (0 : ℝ) M
  let g : (E(d) × ℝ) × Measure (E(d) × ℝ) → ℝ≥0∞ :=
    fun t ↦ if stabRadiusENN d M t.2 t.1.1 = ⊤ then 1 else 0
  have hg : Measurable g := Measurable.ite
    (measurableSet_eq_fun ((measurable_stabRadiusENN_prod d M).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const)
    measurable_const measurable_const
  have hmecke := ae_mecke hN (mWinIoo hW M n) (prod_Ioo_lt hd hW hWvol M n) hg
  have h0 : ∫⁻ ω, ∫⁻ p in B, g (p, N ω) ∂N ω ∂P = 0 := by
    rw [hmecke.2]
    have hfun (p : E(d) × ℝ) : ∫⁻ ω, g (p, N ω + Measure.dirac p) ∂P = 0 := by
      refine (lintegral_eq_zero_iff' (hg.comp (measurable_const.prodMk
        (hN.measurable.add measurable_const))).aemeasurable).mpr ?_
      filter_upwards [ae_stabRadiusENN_ne_top hd hFpos hFM hN p.1] with ω hω
      simp [g, stabRadiusENN_add_dirac_self d M (N ω) rfl, hω]
    simp_rw [hfun]; simp
  filter_upwards [(lintegral_eq_zero_iff' hmecke.1).mp h0] with ω hω
  filter_upwards [(lintegral_eq_zero_iff (hg.comp (measurable_id.prodMk measurable_const))).mp hω]
    with p hp htop
  simp [g, htop] at hp

private lemma cTrunc_diff_le (hd : 1 ≤ d) [NeZero d] [SigmaFinite Fmeas]
    (hF0 : Fmeas (Iic 0) = 0) (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M)
    (hFM : Fmeas (Ici M) = 0) (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (E(d))} (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1)
    (hWc : Convex.centroid W = 0) (n : ℕ) (j : Fin d) {p' : E(d) × ℝ} (hp' : p'.2 ∈ Ioo 0 M) :
    ∀ᵐ ω ∂P, ‖cTrunc (homotheticWindow W n) M j (N ω + Measure.dirac p') -
        cTrunc (homotheticWindow W n) M j (N ω)‖ₑ ≤
      ofReal (((n + 1 : ℕ) : ℝ)⁻¹ * diam (homotheticWindow W n)) *
        ((homotheticWindow W n).indicator (fun _ ↦ volume (laguerreCell (N ω).support p')) p'.1 +
          ∫⁻ p, stabG M (homotheticWindow W n) (p'.1, p, N ω) ∂(N ω)) := by
  classical
  let Wn := homotheticWindow W n; let B := Wn ×ˢ Ioo (0 : ℝ) M; let Dn := diam Wn
  have hB := mWinIoo hW M n
  filter_upwards [hN.ae_lt_top hB (prod_Ioo_lt hd hW hWvol M n),
    ae_cellVol_lt hd hF0 hFpos hN hW hWvol M n,
    ae_stab_ne_top hd hFpos hFM hN hW hWvol n] with ω hωB hlt hae_stab
  have hωB_add : (N ω + Measure.dirac p') B < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hωB, (measure_mono (subset_univ _)).trans_lt (by simp)⟩
  have hae_fin : ∀ᵐ p ∂((N ω).restrict B), volume (laguerreCell (N ω).support p) < ∞ :=
    (ae_restrict_mem hB).mp (hae_stab.mono fun p hstab hp ↦ (measure_mono
      (laguerreCell_subset_ball_of_stabRadiusENN_ne_top hd hM.le hp.2.1.le hstab)).trans_lt
      measure_ball_lt_top)
  have hcell_le {p : E(d) × ℝ} (hfin : volume (laguerreCell (N ω).support p) < ∞) :
      cellVol (N ω + Measure.dirac p') p ≤ cellVol (N ω) p := by
    rw [cellVol_def, cellVol_def, Measure.real, Measure.real]
    exact ENNReal.toReal_mono hfin.ne (measure_mono (by
      rw [support_add_dirac]; exact Metric.laguerreCell_antitone p (subset_insert _ _)))
  have hmeas_f (μ : Measure (E(d) × ℝ)) : Measurable fun p : E(d) × ℝ ↦ cellVol μ p * p.1 j :=
    ((measurable_cellVol d).comp (measurable_const.prodMk measurable_id)).mul (mCoord j)
  have hInt_ω := int_cell_coord hW hWc M n j hlt
  have hInt_add_ω : IntegrableOn (fun p ↦ cellVol (N ω + Measure.dirac p') p * p.1 j) B (N ω) :=
    Integrable.mono hInt_ω (hmeas_f _).aestronglyMeasurable (hae_fin.mono fun p hfin ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (cellVol_nonneg _ _), abs_of_nonneg (cellVol_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (hcell_le hfin) (abs_nonneg _))
  have hInt_add_dirac : IntegrableOn (fun p ↦ cellVol (N ω + Measure.dirac p') p * p.1 j)
      B (Measure.dirac p') := by
    rw [IntegrableOn, restrict_dirac' hB]; split_ifs
    · exact integrable_dirac' (hmeas_f _).stronglyMeasurable eNorm_lt_top
    · exact integrable_zero_measure
  rw [cTrunc_eq j hωB_add (hInt_add_ω.add_measure hInt_add_dirac),
    cTrunc_eq j hωB hInt_ω, volumeReal_homotheticWindow hd hWvol n, ← mul_sub]
  have hdiff : ∫ p in B, cellVol (N ω + Measure.dirac p') p * p.1 j ∂(N ω + Measure.dirac p') -
      ∫ p in B, cellVol (N ω) p * p.1 j ∂(N ω) = (if p' ∈ B then cellVol (N ω) p' * p'.1 j else 0) +
        ∫ p in B, (cellVol (N ω + Measure.dirac p') p - cellVol (N ω) p) * p.1 j ∂(N ω) := by
    rw [Measure.restrict_add, integral_add_measure hInt_add_ω hInt_add_dirac,
      add_sub_right_comm, ← integral_sub hInt_add_ω hInt_ω]
    simp_rw [← sub_mul]; rw [add_comm, restrict_dirac' hB]; congr 1
    split_ifs <;>
      simp [cellVol_def, laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]
  rw [hdiff, eNorm_mul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_assoc, mul_add]
  refine mul_le_mul_of_nonneg_left ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) bot_le
  · by_cases hx' : p'.1 ∈ Wn
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx', hp'⟩ h), indicator_of_mem hx',
        Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (cellVol_nonneg _ _),
        ofReal_mul (cellVol_nonneg _ _), mul_comm (ofReal Dn)]
      exact mul_le_mul' (by rw [cellVol_def, Measure.real]; exact ofReal_toReal_le)
        (ofReal_le_ofReal (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p'.1 j)
          (norm_le_win hW hWc n hx')))
    · simp [show p' ∉ B from fun h ↦ hx' h.1]
  · have hstab_ind : (fun p ↦ stabG M Wn (p'.1, p, N ω)) =
        B.indicator (fun p ↦ stabG M Wn (p'.1, p, N ω)) := by
      ext p; by_cases hp : p ∈ B
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp]; dsimp only [stabG]
        split_ifs with h
        · exact absurd h.1 hp
        · rfl
    rw [hstab_ind, lintegral_indicator hB, ← lintegral_const_mul' (ofReal Dn) _ ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem hB, hae_stab, hae_fin] with p hp hstab hfin
    by_cases hdist : ‖p.1 - p'.1‖ ≤ stabRadius d M (N ω) p.1
    · rw [show stabG M Wn (p'.1, p, N ω) = volume (laguerreCell (N ω).support p) from by
          dsimp [stabG]; split_ifs with h
          · rfl
          · exact absurd ⟨hp, hdist⟩ h,
        Real.eNorm_eq_ofReal_abs, abs_mul, ofReal_mul (abs_nonneg _), mul_comm (ofReal Dn)]
      have hcv_le : |cellVol (N ω + Measure.dirac p') p - cellVol (N ω) p| ≤ cellVol (N ω) p := by
        have := cellVol_nonneg (N ω + Measure.dirac p') p
        rw [abs_of_nonpos (sub_nonpos.mpr (hcell_le hfin))]; linarith
      exact mul_le_mul' ((ofReal_le_ofReal hcv_le).trans
        (by rw [cellVol_def, Measure.real]; exact ofReal_toReal_le))
        (ofReal_le_ofReal (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1 j)
          (norm_le_win hW hWc n hp.1)))
    · rcases p with ⟨x, h⟩; rcases p' with ⟨x', h'⟩
      have hcell := laguerreCell_add_dirac_eq_of_lt hd hM.le hp.2.1.le hp.2.2.le hp'.1.le hstab
        (lt_of_not_ge hdist)
      simp [show cellVol (N ω + Measure.dirac (x', h')) (x, h) = cellVol (N ω) (x, h) by
        rw [cellVol_def, cellVol_def, hcell]]

private noncomputable def stabH (M : ℝ) (Wn : Set (E(d))) (N : Ω → Measure (E(d) × ℝ))
    (q : ((E(d) × (E(d) × ℝ)) × (E(d) × ℝ)) × Ω) : ℝ≥0∞ :=
  stabG M Wn (q.1.1.1, q.1.1.2, N q.2 + Measure.dirac q.1.1.2 + Measure.dirac q.1.2) *
    stabG M Wn (q.1.1.1, q.1.2, N q.2 + Measure.dirac q.1.1.2 + Measure.dirac q.1.2)

omit [IsFiniteMeasureOnCompacts Fmeas] in
private lemma mStabH (M : ℝ) {Wn : Set (E(d))} (hWn : MeasurableSet Wn) (hN : Measurable N) :
    Measurable (stabH M Wn N) := by
  have hG_m := mStabG M hWn
  have hadd : Measurable fun q : ((E(d) × (E(d) × ℝ)) × (E(d) × ℝ)) × Ω ↦
      N q.2 + Measure.dirac q.1.1.2 + Measure.dirac q.1.2 :=
    ((hN.comp measurable_snd).add (Measure.measurable_dirac.comp
      (measurable_snd.comp (measurable_fst.comp measurable_fst)))).add
      (Measure.measurable_dirac.comp (measurable_snd.comp measurable_fst))
  exact (hG_m.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk hadd))).mul
    (hG_m.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk hadd)))

private lemma stab_lint (hd : 1 ≤ d) (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) (x : E(d)) (m : ℕ) :
    ∫⁻ ω, ofReal (stabRadius d M (N ω) x ^ m) ∂P = ofReal (∫ ω, stabRadius d M (N ω) 0 ^ m ∂P) := by
  have hid : IdentDistrib (fun ω ↦ ofReal (stabRadius d M (N ω) x ^ m))
      (fun ω ↦ ofReal (stabRadius d M (N ω) 0 ^ m)) P P :=
    ((stabilization_identDistrib (M := M) hN x).comp (measurable_id.pow_const m :
      Measurable fun r : ℝ ↦ r ^ m)).comp ENNReal.continuous_ofReal.measurable
  rw [hid.lintegral_eq, ← ofReal_integral_eq_lintegral_ofReal
    (stabilization_moments_finite hd hFpos hFM hN 0 m)
    (.of_forall fun ω ↦ pow_nonneg (stabRadius_nonneg d M (N ω) 0) m)]

private lemma term2_diag (hd : 1 ≤ d) [NeZero d] [SigmaFinite Fmeas]
    (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1) (n : ℕ) :
    ∫⁻ x', ∫⁻ p, ∫⁻ ω, stabG M (homotheticWindow W n) (x', p, N ω + Measure.dirac p) ^ 2
        ∂P ∂((volume : Measure _).prod Fmeas) ∂volume ≤
      ofReal (Fmeas.real (Ioo 0 M) * unitBallVol d ^ 3 *
        (∫ ω, stabRadius d M (N ω) 0 ^ (3 * d) ∂P) * ((n + 1 : ℕ) : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let Wn := homotheticWindow W n; let B := Wn ×ˢ Ioo (0 : ℝ) M
  have hWn_m : MeasurableSet Wn := (isConvexBody_homotheticWindow hW n).measurableSet
  let F : (E(d) × (E(d) × ℝ)) × Ω → ℝ≥0∞ :=
    fun q ↦ stabG M Wn (q.1.1, q.1.2, N q.2 + Measure.dirac q.1.2) ^ 2
  have hF_m : Measurable F := ((mStabG M hWn_m).comp ((measurable_fst.comp
    measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk ((hN.measurable.comp
      measurable_snd).add (Measure.measurable_dirac.comp
      (measurable_snd.comp measurable_fst)))))).pow_const 2
  change ∫⁻ x', ∫⁻ p, ∫⁻ ω, F ((x', p), ω) ∂P ∂((volume : Measure _).prod Fmeas) ∂volume ≤ _
  rw [lintegral_lintegral_swap hF_m.lintegral_prod_right'.aemeasurable,
    lintegral_congr fun p ↦ lintegral_lintegral_swap (f := fun x' ω ↦ F ((x', p), ω))
      (hF_m.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable]
  let E3 := ∫ ω, stabRadius d M (N ω) 0 ^ (3 * d) ∂P
  have hE3_nn := stab_nn P N M (3 * d); have hkv := unitBallVol_pos d
  have hinner_p (p : E(d) × ℝ) : ∫⁻ ω, ∫⁻ x', F ((x', p), ω) ∂volume ∂P ≤
      B.indicator (fun _ ↦ ofReal (unitBallVol d ^ 3 * E3)) p := by
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
      have hae_ω : (fun ω ↦ ∫⁻ x', F ((x', p), ω) ∂volume) ≤ᵐ[P]
          fun ω ↦ ofReal (unitBallVol d ^ 3 * stabRadius d M (N ω) p.1 ^ (3 * d)) := by
        filter_upwards [ae_stabRadiusENN_ne_top hd hFpos hFM hN p.1] with ω hstab
        have hvol := (measure_mono (laguerreCell_subset_closedBall_of_stabRadiusENN_ne_top hd hM.le
          hp.2.1.le hstab)).trans_eq
          (volume_closedBall_eq_unitBallVol p.1 (stabRadius_nonneg d M (N ω) p.1))
        have hx'_eq : (fun x' ↦ F ((x', p), ω)) =
            (closedBall p.1 (stabRadius d M (N ω) p.1)).indicator
              (fun _ ↦ volume (laguerreCell (N ω).support p) ^ 2) := by
          ext x'; dsimp only [F, stabG]
          rw [stabRadius_add_dirac_self d M (N ω) rfl, laguerreCell_support_add_dirac,
            Metric.laguerreCell_insert_self]
          by_cases hx' : x' ∈ closedBall p.1 (stabRadius d M (N ω) p.1) <;>
            simp [B, hp, hx', show (‖p.1 - x'‖ ≤ stabRadius d M (N ω) p.1) ↔
              x' ∈ closedBall p.1 (stabRadius d M (N ω) p.1) from by
              simp [mem_closedBall, dist_eq_norm, norm_sub_rev]]
        rw [hx'_eq, lintegral_indicator isClosed_closedBall.measurableSet, lintegral_const,
          Measure.restrict_apply_univ,
          volume_closedBall_eq_unitBallVol p.1 (stabRadius_nonneg d M (N ω) p.1)]
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left' hvol 2) bot_le).trans_eq ?_
        have hr := stabRadius_nonneg d M (N ω) p.1
        rw [← ofReal_pow (by positivity), ← ofReal_mul (by positivity)]; congr 1; ring
      calc ∫⁻ ω, ∫⁻ x', F ((x', p), ω) ∂volume ∂P
          ≤ ∫⁻ ω, ofReal (unitBallVol d ^ 3 * stabRadius d M (N ω) p.1 ^ (3 * d)) ∂P :=
            lintegral_mono_ae hae_ω
        _ = ofReal (unitBallVol d ^ 3 * E3) := by
            simp_rw [ofReal_mul (pow_nonneg hkv.le 3)]
            rw [lintegral_const_mul' _ _ ofReal_ne_top, stab_lint hd hFpos hFM hN p.1 (3 * d),
              ← ofReal_mul (pow_nonneg hkv.le 3)]
    · have hp' : ¬ (p.1 ∈ Wn ∧ 0 < p.2 ∧ p.2 < M) := by simpa [B] using hp
      rw [indicator_of_notMem hp]; simp [F, stabG, hp']
  calc ∫⁻ p, ∫⁻ ω, ∫⁻ x', F ((x', p), ω) ∂volume ∂P ∂((volume : Measure _).prod Fmeas)
      ≤ ∫⁻ p, B.indicator (fun _ ↦ ofReal (unitBallVol d ^ 3 * E3)) p
          ∂((volume : Measure _).prod Fmeas) := lintegral_mono hinner_p
    _ = ofReal (Fmeas.real (Ioo 0 M) * unitBallVol d ^ 3 * E3 * ((n + 1 : ℕ) : ℝ)) := by
        rw [lintegral_indicator (mWinIoo hW M n), lintegral_const, Measure.restrict_apply_univ,
          prod_Ioo hd hW hWvol M n, ← ofReal_mul (mul_nonneg (pow_nonneg hkv.le 3) hE3_nn)]
        congr 1; ring

private lemma term2_half (hd : 1 ≤ d) [NeZero d] [SigmaFinite Fmeas]
    (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1) (n : ℕ) :
    ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
      ∫⁻ p₁ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M, stabUInt M P N p₁ p₂
        ∂((volume : Measure _).prod Fmeas) ∂((volume : Measure _).prod Fmeas) ≤
      ofReal (Fmeas.real (Ioo 0 M) ^ 2 * unitBallVol d ^ 4 * 2 ^ d *
        (∫ ω, stabRadius d M (N ω) 0 ^ (4 * d) ∂P) * ((n + 1 : ℕ) : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let B := homotheticWindow W n ×ˢ Ioo (0 : ℝ) M; have hB := mWinIoo hW M n
  let E4 := ∫ ω, stabRadius d M (N ω) 0 ^ (4 * d) ∂P; let FM := Fmeas.real (Ioo 0 M)
  have hE4_nn := stab_nn P N M (4 * d); have hFM_nn : 0 ≤ FM := measureReal_nonneg
  have hkv := unitBallVol_pos d
  have hinner (p₂ : E(d) × ℝ) : ∫⁻ p₁ in B, stabUInt M P N p₁ p₂
      ∂((volume : Measure _).prod Fmeas) ≤ ofReal (FM * unitBallVol d ^ 4 * 2 ^ d * E4) := by
    have hK_m : Measurable fun q : (E(d) × ℝ) × Ω ↦ stabU M ((q.1, p₂), N q.2) :=
      (mStabU M).comp ((measurable_fst.prodMk measurable_const).prodMk
        (hN.measurable.comp measurable_snd))
    have hle_ω (ω : Ω) : ∫⁻ p₁ in B, stabU M ((p₁, p₂), N ω) ∂((volume : Measure _).prod Fmeas) ≤
        ofReal (FM * unitBallVol d ^ 4 * 2 ^ d * stabRadius d M (N ω) p₂.1 ^ (4 * d)) := by
      let R₂ := stabRadius d M (N ω) p₂.1; let C := ofReal (unitBallVol d ^ 3 * R₂ ^ (3 * d))
      calc ∫⁻ p₁ in B, stabU M ((p₁, p₂), N ω) ∂((volume : Measure _).prod Fmeas)
          ≤ ∫⁻ p₁ in univ ×ˢ Ioo (0 : ℝ) M, stabU M ((p₁, p₂), N ω)
              ∂((volume : Measure _).prod Fmeas) :=
            lintegral_mono_set (prod_mono_left (subset_univ _))
        _ = ∫⁻ x₁, ∫⁻ h₁ in Ioo (0 : ℝ) M, stabU M (((x₁, h₁), p₂), N ω) ∂Fmeas ∂volume := by
            rw [← Measure.prod_restrict, Measure.restrict_univ]
            exact lintegral_prod _ (hK_m.comp (measurable_id.prodMk measurable_const)).aemeasurable
        _ = ∫⁻ x₁, ofReal FM * (closedBall p₂.1 (2 * R₂)).indicator (fun _ ↦ C) x₁ ∂volume :=
            lintegral_congr fun x₁ ↦ by
              by_cases hx₁ : x₁ ∈ closedBall p₂.1 (2 * R₂)
              · rw [indicator_of_mem hx₁, setLIntegral_congr_fun (g := fun _ ↦ C) measurableSet_Ioo
                  (fun _ _ ↦ by dsimp [stabU]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx₁ h)]),
                  setLIntegral_const, meas_Ioo Fmeas M, mul_comm]
              · rw [indicator_of_notMem hx₁, mul_zero,
                  setLIntegral_congr_fun (g := fun _ ↦ (0 : ℝ≥0∞)) measurableSet_Ioo
                    (fun _ _ ↦ by dsimp [stabU]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx₁)]),
                  lintegral_zero]
        _ = ofReal (FM * unitBallVol d ^ 4 * 2 ^ d * R₂ ^ (4 * d)) := by
            have hr := stabRadius_nonneg d M (N ω) p₂.1
            rw [lintegral_const_mul' _ _ ofReal_ne_top,
              lintegral_indicator isClosed_closedBall.measurableSet, lintegral_const,
              Measure.restrict_apply_univ, mul_comm C _,
              volume_closedBall_eq_unitBallVol p₂.1 (by positivity), ← ofReal_mul (by positivity),
              ← ofReal_mul hFM_nn]
            congr 1; rw [mul_pow, show (4 : ℕ) * d = d + 3 * d by omega, pow_add]; ring
    calc ∫⁻ p₁ in B, stabUInt M P N p₁ p₂ ∂((volume : Measure _).prod Fmeas)
        = ∫⁻ ω, ∫⁻ p₁ in B, stabU M ((p₁, p₂), N ω) ∂((volume : Measure _).prod Fmeas) ∂P :=
          lintegral_lintegral_swap hK_m.aemeasurable
      _ ≤ ∫⁻ ω, ofReal (FM * unitBallVol d ^ 4 * 2 ^ d * stabRadius d M (N ω) p₂.1 ^ (4 * d)) ∂P :=
          lintegral_mono hle_ω
      _ = ofReal (FM * unitBallVol d ^ 4 * 2 ^ d * E4) := by
          have hC1 : 0 ≤ FM * unitBallVol d ^ 4 * 2 ^ d := by positivity
          simp_rw [ofReal_mul hC1]
          rw [lintegral_const_mul' _ _ ofReal_ne_top, stab_lint hd hFpos hFM hN p₂.1 (4 * d),
            ← ofReal_mul hC1]
  calc ∫⁻ p₂ in B, ∫⁻ p₁ in B, stabUInt M P N p₁ p₂ ∂((volume : Measure _).prod Fmeas)
        ∂((volume : Measure _).prod Fmeas)
      ≤ ∫⁻ _p₂ in B, ofReal (FM * unitBallVol d ^ 4 * 2 ^ d * E4)
          ∂((volume : Measure _).prod Fmeas) := setLIntegral_mono' hB fun p₂ _ ↦ hinner p₂
    _ = ofReal (FM ^ 2 * unitBallVol d ^ 4 * 2 ^ d * E4 * ((n + 1 : ℕ) : ℝ)) := by
        rw [setLIntegral_const, prod_Ioo hd hW hWvol M n, ← ofReal_mul (by positivity)]
        congr 1; ring

private lemma term2_pair (hd : 1 ≤ d) [NeZero d] {M : ℝ} (hM : 0 < M) {Wn : Set (E(d))}
    {μ : Measure (E(d) × ℝ)} {p₁ p₂ : E(d) × ℝ} (hp₁ : p₁ ∈ Wn ×ˢ Ioo 0 M)
    (hp₂ : p₂ ∈ Wn ×ˢ Ioo 0 M) (hstab₁ : stabRadiusENN d M μ p₁.1 ≠ ⊤)
    (hstab₂ : stabRadiusENN d M μ p₂.1 ≠ ⊤) :
    ∫⁻ x', stabG M Wn (x', p₁, μ + Measure.dirac p₁ + Measure.dirac p₂) *
        stabG M Wn (x', p₂, μ + Measure.dirac p₁ + Measure.dirac p₂) ∂volume ≤
      stabU M ((p₁, p₂), μ) + stabU M ((p₂, p₁), μ) := by
  classical
  let μ₁₂ := μ + Measure.dirac p₁ + Measure.dirac p₂
  let R₁ := stabRadius d M μ p₁.1; let R₂ := stabRadius d M μ p₂.1
  have hR₁_nn := stabRadius_nonneg d M μ p₁.1; have hR₂_nn := stabRadius_nonneg d M μ p₂.1
  have hrad₁ : stabRadius d M μ₁₂ p₁.1 ≤ R₁ := by
    rw [show μ₁₂ = (μ + Measure.dirac p₂) + Measure.dirac p₁ from add_right_comm _ _ _,
      stabRadius_add_dirac_self d M (μ + Measure.dirac p₂) rfl]
    exact stabRadius_add_dirac_le_of_ne_top p₂ hstab₁
  have hrad₂ : stabRadius d M μ₁₂ p₂.1 ≤ R₂ := by
    rw [stabRadius_add_dirac_self d M (μ + Measure.dirac p₁) rfl]
    exact stabRadius_add_dirac_le_of_ne_top p₁ hstab₂
  have hsub₁ : laguerreCell μ₁₂.support p₁ ⊆ laguerreCell μ.support p₁ := by
    rw [show μ₁₂ = (μ + Measure.dirac p₂) + Measure.dirac p₁ from add_right_comm _ _ _,
      laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self, support_add_dirac]
    exact Metric.laguerreCell_antitone p₁ (subset_insert _ _)
  have hsub₂ : laguerreCell μ₁₂.support p₂ ⊆ laguerreCell μ.support p₂ := by
    rw [laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self, support_add_dirac]
    exact Metric.laguerreCell_antitone p₂ (subset_insert _ _)
  have hvol₁ : volume (laguerreCell μ₁₂.support p₁) ≤ ofReal (unitBallVol d * R₁ ^ d) :=
    (measure_mono (hsub₁.trans (laguerreCell_subset_closedBall_of_stabRadiusENN_ne_top hd hM.le
      hp₁.2.1.le hstab₁))).trans_eq (volume_closedBall_eq_unitBallVol p₁.1 hR₁_nn)
  have hvol₂ : volume (laguerreCell μ₁₂.support p₂) ≤ ofReal (unitBallVol d * R₂ ^ d) :=
    (measure_mono (hsub₂.trans (laguerreCell_subset_closedBall_of_stabRadiusENN_ne_top hd hM.le
      hp₂.2.1.le hstab₂))).trans_eq (volume_closedBall_eq_unitBallVol p₂.1 hR₂_nn)
  let S := closedBall p₁.1 R₁ ∩ closedBall p₂.1 R₂
  have hpt (x' : E(d)) : stabG M Wn (x', p₁, μ₁₂) * stabG M Wn (x', p₂, μ₁₂) ≤
      S.indicator (fun _ ↦ ofReal (unitBallVol d ^ 2 * R₁ ^ d * R₂ ^ d)) x' := by
    by_cases hx' : x' ∈ S
    · rw [indicator_of_mem hx']; dsimp only [stabG]
      refine (mul_le_mul' (by split_ifs; exacts [hvol₁, bot_le])
        (by split_ifs; exacts [hvol₂, bot_le])).trans_eq ?_
      rw [← ofReal_mul (mul_nonneg (unitBallVol_pos d).le (pow_nonneg hR₁_nn d))]; congr 1; ring
    · have hnot : ¬ (‖p₁.1 - x'‖ ≤ stabRadius d M μ₁₂ p₁.1 ∧
          ‖p₂.1 - x'‖ ≤ stabRadius d M μ₁₂ p₂.1) := fun ⟨h1, h2⟩ ↦ hx'
        ⟨by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using h1.trans hrad₁,
         by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using h2.trans hrad₂⟩
      rw [indicator_of_notMem hx']; dsimp only [stabG]
      split_ifs with h1 h2
      · exact False.elim (hnot ⟨h1.2, h2.2⟩)
      all_goals simp
  refine ((lintegral_mono hpt).trans_eq (by rw [lintegral_indicator
      (isClosed_closedBall.measurableSet.inter isClosed_closedBall.measurableSet),
      lintegral_const, Measure.restrict_apply_univ, mul_comm])).trans ?_
  dsimp only [stabU]
  rcases le_total R₁ R₂ with hR | hR
  · exact (ball_inter_le hR₁_nn hR₂_nn hR).trans le_self_add
  · refine le_trans ?_ le_add_self
    rw [inter_comm (closedBall p₁.1 R₁) (closedBall p₂.1 R₂),
      show unitBallVol d ^ 2 * R₁ ^ d * R₂ ^ d = unitBallVol d ^ 2 * R₂ ^ d * R₁ ^ d by ring]
    exact ball_inter_le hR₂_nn hR₁_nn hR

omit [IsFiniteMeasureOnCompacts Fmeas] in
private lemma term2_swap [SigmaFinite Fmeas] {M : ℝ}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (n : ℕ) :
    ∫⁻ x', ∫⁻ p₁, ∫⁻ p₂, ∫⁻ ω, stabH M (homotheticWindow W n) N (((x', p₁), p₂), ω)
        ∂P ∂((volume : Measure _).prod Fmeas) ∂((volume : Measure _).prod Fmeas) ∂volume =
      ∫⁻ p₁ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
        ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
          ∫⁻ ω, ∫⁻ x', stabH M (homotheticWindow W n) N (((x', p₁), p₂), ω) ∂volume ∂P
            ∂((volume : Measure _).prod Fmeas) ∂((volume : Measure _).prod Fmeas) := by
  classical
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let Wn := homotheticWindow W n; let B := Wn ×ˢ Ioo (0 : ℝ) M
  have hWn_m := (isConvexBody_homotheticWindow hW n).measurableSet; have hB := mWinIoo hW M n
  have hH_m := mStabH M hWn_m hN.measurable; have hm_ω := hH_m.lintegral_prod_right' (ν := P)
  have hm_p₂ := hm_ω.lintegral_prod_right' (ν := (volume : Measure _).prod Fmeas)
  rw [lintegral_lintegral_swap hm_p₂.aemeasurable,
    lintegral_congr fun p₁ ↦ lintegral_lintegral_swap
      (f := fun x' p₂ ↦ ∫⁻ ω, stabH M Wn N (((x', p₁), p₂), ω) ∂P)
      (hm_ω.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable,
    lintegral_congr fun p₁ ↦ lintegral_congr fun p₂ ↦ lintegral_lintegral_swap
      (f := fun x' ω ↦ stabH M Wn N (((x', p₁), p₂), ω))
      (hH_m.comp (((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk
        measurable_snd)).aemeasurable, ← lintegral_indicator hB]
  refine lintegral_congr fun p₁ ↦ ?_
  by_cases hp₁ : p₁ ∈ B
  · rw [indicator_of_mem hp₁, ← lintegral_indicator hB]; refine lintegral_congr fun p₂ ↦ ?_
    by_cases hp₂ : p₂ ∈ B
    · rw [indicator_of_mem hp₂]
    · have hp₂' : ¬ (p₂.1 ∈ Wn ∧ 0 < p₂.2 ∧ p₂.2 < M) := by simpa [B] using hp₂
      rw [indicator_of_notMem hp₂]; simp only [stabH, stabG, mem_prod, mem_Ioo, hp₂', false_and,
        ↓reduceIte, mul_zero, lintegral_const, zero_mul]
  · have hp₁' : ¬ (p₁.1 ∈ Wn ∧ 0 < p₁.2 ∧ p₁.2 < M) := by simpa [B] using hp₁
    rw [indicator_of_notMem hp₁]; simp only [stabH, stabG, mem_prod, mem_Ioo, hp₁', false_and,
      ↓reduceIte, zero_mul, lintegral_const]

private lemma term2_off_pair (hd : 1 ≤ d) [NeZero d]
    (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) {Wn : Set (E(d))}
    {p₁ p₂ : E(d) × ℝ} (hp₁ : p₁ ∈ Wn ×ˢ Ioo 0 M) (hp₂ : p₂ ∈ Wn ×ˢ Ioo 0 M) :
    ∫⁻ ω, ∫⁻ x', stabH M Wn N (((x', p₁), p₂), ω) ∂volume ∂P ≤
      stabUInt M P N p₁ p₂ + stabUInt M P N p₂ p₁ := by
  refine (lintegral_mono_ae ?_).trans_eq
    (lintegral_add_left ((mStabU M).comp (measurable_const.prodMk hN.measurable)) _)
  filter_upwards [ae_stabRadiusENN_ne_top hd hFpos hFM hN p₁.1,
    ae_stabRadiusENN_ne_top hd hFpos hFM hN p₂.1] with ω h₁ h₂
  dsimp only [stabH]; exact term2_pair hd hM hp₁ hp₂ h₁ h₂

attribute [irreducible] stabH stabUInt

private lemma term2_half_swap (hd : 1 ≤ d) [NeZero d] [SigmaFinite Fmeas]
    (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure (E(d))).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1) (n : ℕ) :
    ∫⁻ p₁ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
      ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M, stabUInt M P N p₁ p₂
        ∂((volume : Measure (E(d))).prod Fmeas) ∂((volume : Measure (E(d))).prod Fmeas) ≤
      ofReal (Fmeas.real (Ioo 0 M) ^ 2 * unitBallVol d ^ 4 * 2 ^ d *
        (∫ ω, stabRadius d M (N ω) 0 ^ (4 * d) ∂P) * ((n + 1 : ℕ) : ℝ)) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hU_m := mStabUInt (P := P) M hN.measurable inferInstance
  rw [lintegral_lintegral_swap (f := fun p₁ p₂ ↦ stabUInt M P N p₁ p₂) hU_m.aemeasurable]
  exact term2_half hd hFpos hFM hN hW hWvol n

private lemma term2_off_pair_inner (hd : 1 ≤ d) [NeZero d]
    (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure (E(d))).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (n : ℕ)
    {p₁ : E(d) × ℝ} (hp₁ : p₁ ∈ homotheticWindow W n ×ˢ Ioo (0 : ℝ) M) :
    ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
      ∫⁻ ω, ∫⁻ x', stabH M (homotheticWindow W n) N (((x', p₁), p₂), ω) ∂volume ∂P
        ∂((volume : Measure (E(d))).prod Fmeas) ≤
    (∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M, stabUInt M P N p₁ p₂
      ∂((volume : Measure (E(d))).prod Fmeas)) +
    (∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M, stabUInt M P N p₂ p₁
      ∂((volume : Measure (E(d))).prod Fmeas)) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hB := mWinIoo hW M n
  have hU_m := mStabUInt (P := P) M hN.measurable inferInstance
  let ν := ((volume : Measure (E(d))).prod Fmeas).restrict (homotheticWindow W n ×ˢ Ioo (0 : ℝ) M)
  let f₁ : E(d) × ℝ → ℝ≥0∞ := fun p₂ ↦ stabUInt M P N p₁ p₂
  let f₂ : E(d) × ℝ → ℝ≥0∞ := fun p₂ ↦ stabUInt M P N p₂ p₁
  have hm2 : Measurable f₁ := hU_m.comp (measurable_const.prodMk measurable_id)
  have hmono :
      ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
        ∫⁻ ω, ∫⁻ x', stabH M (homotheticWindow W n) N (((x', p₁), p₂), ω) ∂volume ∂P
          ∂((volume : Measure (E(d))).prod Fmeas) ≤
      ∫⁻ p₂, (f₁ p₂ + f₂ p₂) ∂ν :=
    setLIntegral_mono' hB fun p₂ hp₂ ↦
      term2_off_pair (Wn := homotheticWindow W n) hd hFpos hM hFM hN hp₁ hp₂
  exact hmono.trans_eq (lintegral_add_left hm2 f₂)

private lemma term2_off_pair_int (hd : 1 ≤ d) [NeZero d] [SigmaFinite Fmeas]
    (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure (E(d))).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (n : ℕ) :
    ∫⁻ p₁ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
      ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
        ∫⁻ ω, ∫⁻ x', stabH M (homotheticWindow W n) N (((x', p₁), p₂), ω) ∂volume ∂P
          ∂((volume : Measure (E(d))).prod Fmeas) ∂((volume : Measure (E(d))).prod Fmeas) ≤
      (∫⁻ p₁ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
        ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M, stabUInt M P N p₁ p₂
          ∂((volume : Measure (E(d))).prod Fmeas) ∂((volume : Measure (E(d))).prod Fmeas)) +
      (∫⁻ p₁ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
        ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M, stabUInt M P N p₂ p₁
          ∂((volume : Measure (E(d))).prod Fmeas) ∂((volume : Measure (E(d))).prod Fmeas)) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hB := mWinIoo hW M n
  have hU_m := mStabUInt (P := P) M hN.measurable inferInstance
  have hm1 : Measurable fun p₁ ↦
      ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M, stabUInt M P N p₁ p₂
        ∂((volume : Measure (E(d))).prod Fmeas) :=
    hU_m.lintegral_prod_right'
      (ν := ((volume : Measure (E(d))).prod Fmeas).restrict (homotheticWindow W n ×ˢ Ioo (0 : ℝ) M))
  have hmono :
      ∫⁻ p₁ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
        ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
          ∫⁻ ω, ∫⁻ x', stabH M (homotheticWindow W n) N (((x', p₁), p₂), ω) ∂volume ∂P
            ∂((volume : Measure (E(d))).prod Fmeas) ∂((volume : Measure (E(d))).prod Fmeas) ≤
      ∫⁻ p₁ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M,
        ((∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M, stabUInt M P N p₁ p₂
          ∂((volume : Measure (E(d))).prod Fmeas)) +
         (∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M, stabUInt M P N p₂ p₁
          ∂((volume : Measure (E(d))).prod Fmeas)))
        ∂((volume : Measure (E(d))).prod Fmeas) :=
    setLIntegral_mono' hB fun p₁ hp₁ ↦ term2_off_pair_inner hd hFpos hM hFM hN hW n hp₁
  exact hmono.trans_eq (lintegral_add_left
    (μ := ((volume : Measure (E(d))).prod Fmeas).restrict (homotheticWindow W n ×ˢ Ioo (0 : ℝ) M))
    hm1 (fun p₁ ↦ ∫⁻ p₂ in homotheticWindow W n ×ˢ Ioo (0 : ℝ) M, stabUInt M P N p₂ p₁
      ∂((volume : Measure (E(d))).prod Fmeas)))

private lemma term2_off_le (hd : 1 ≤ d) [NeZero d] [SigmaFinite Fmeas]
    (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1) (n : ℕ) :
    ∫⁻ x', ∫⁻ p₁, ∫⁻ p₂, ∫⁻ ω, stabH M (homotheticWindow W n) N (((x', p₁), p₂), ω)
        ∂P ∂((volume : Measure _).prod Fmeas) ∂((volume : Measure _).prod Fmeas) ∂volume ≤
      ofReal (Fmeas.real (Ioo 0 M) ^ 2 * unitBallVol d ^ 4 * 2 ^ (d + 1) *
        (∫ ω, stabRadius d M (N ω) 0 ^ (4 * d) ∂P) * ((n + 1 : ℕ) : ℝ)) := by
  have hhalf1 := term2_half_swap hd hFpos hFM hN hW hWvol n
  have hhalf2 := term2_half hd hFpos hFM hN hW hWvol n
  have hpair := term2_off_pair_int hd hFpos hM hFM hN hW n
  rw [term2_swap hN hW n]
  refine hpair.trans ((add_le_add hhalf1 hhalf2).trans_eq ?_)
  have hE4_nn := stab_nn P N M (4 * d)
  have hFM_nn : 0 ≤ Fmeas.real (Ioo 0 M) := measureReal_nonneg
  have hkv := unitBallVol_pos d
  rw [← ofReal_add (by positivity) (by positivity)]
  congr 1; rw [show (2 : ℝ) ^ (d + 1) = 2 ^ d * 2 from pow_succ 2 d]; ring

private lemma term2_le (hd : 1 ≤ d) [NeZero d] [SigmaFinite Fmeas]
    (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) {W : Set (E(d))}
    (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1) (n : ℕ) :
    ∫⁻ p' in univ ×ˢ Ioo (0 : ℝ) M,
      ∫⁻ ω, (∫⁻ p, stabG M (homotheticWindow W n) (p'.1, p, N ω) ∂(N ω)) ^ 2 ∂P
        ∂((volume : Measure _).prod Fmeas) ≤
      ofReal ((Fmeas.real (Ioo 0 M) ^ 2 * unitBallVol d ^ 3 *
          (∫ ω, stabRadius d M (N ω) 0 ^ (3 * d) ∂P) + Fmeas.real (Ioo 0 M) ^ 3 *
          unitBallVol d ^ 4 * 2 ^ (d + 1) * (∫ ω, stabRadius d M (N ω) 0 ^ (4 * d) ∂P)) *
        ((n + 1 : ℕ) : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let Wn := homotheticWindow W n
  have hWn_m := (isConvexBody_homotheticWindow hW n).measurableSet; have hG_m := mStabG M hWn_m
  let F : (E(d) × (E(d) × ℝ)) × Ω → ℝ≥0∞ :=
    fun q ↦ stabG M Wn (q.1.1, q.1.2, N q.2 + Measure.dirac q.1.2) ^ 2
  have hF_m : Measurable F := ((hG_m.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk ((hN.measurable.comp measurable_snd).add
      (Measure.measurable_dirac.comp (measurable_snd.comp measurable_fst)))))).pow_const 2)
  let Ψ : E(d) → ℝ≥0∞ := fun x' ↦ ∫⁻ ω, (∫⁻ p, stabG M Wn (x', p, N ω) ∂N ω) ^ 2 ∂P
  have hΨ_eq (x' : E(d)) :
      Ψ x' = (∫⁻ p₁, ∫⁻ p₂, ∫⁻ ω, stabH M Wn N (((x', p₁), p₂), ω) ∂P
          ∂((volume : Measure _).prod Fmeas) ∂((volume : Measure _).prod Fmeas)) +
        ∫⁻ p, ∫⁻ ω, F ((x', p), ω) ∂P ∂((volume : Measure _).prod Fmeas) := by
    let f : (E(d) × ℝ) × Measure (E(d) × ℝ) → ℝ≥0∞ := fun t ↦ stabG M Wn (x', t.1, t.2)
    have hf_m : Measurable f := hG_m.comp (measurable_const.prodMk measurable_id)
    let h : (E(d) × ℝ) × (E(d) × ℝ) × Measure (E(d) × ℝ) → ℝ≥0∞ :=
      fun q ↦ f (q.1, q.2.2) * f (q.2.1, q.2.2)
    have hh_m : Measurable h :=
      (hf_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
      (hf_m.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
    have hsq (ω : Ω) : (∫⁻ p, f (p, N ω) ∂N ω) ^ 2 = ∫⁻ p, ∫⁻ q, h (p, q, N ω) ∂N ω ∂N ω := by
      have hfp : Measurable fun p ↦ f (p, N ω) := hf_m.comp (measurable_id.prodMk measurable_const)
      dsimp only [h]; simp_rw [lintegral_const_mul _ hfp]; rw [lintegral_mul_const _ hfp, sq]
    rw [show Ψ x' = ∫⁻ ω, ∫⁻ p, ∫⁻ q, h (p, q, N ω) ∂N ω ∂N ω ∂P from lintegral_congr hsq,
      hN.lintegral_lintegral_mecke hh_m]
    simp only [stabH, F, h, f, sq]
  have hm_off := (((mStabH M hWn_m hN.measurable).lintegral_prod_right' (ν :=
    P)).lintegral_prod_right' (ν := (volume : Measure _).prod Fmeas)).lintegral_prod_right'
    (ν := (volume : Measure _).prod Fmeas)
  have hΨ_m : Measurable Ψ := by
    rw [show Ψ = fun x' ↦ _ + _ from funext hΨ_eq]
    exact hm_off.add ((hF_m.lintegral_prod_right' (ν := P)).lintegral_prod_right'
      (ν := (volume : Measure _).prod Fmeas))
  have hprod : ∫⁻ p' in univ ×ˢ Ioo (0 : ℝ) M, Ψ p'.1 ∂((volume : Measure _).prod Fmeas) =
      ofReal (Fmeas.real (Ioo 0 M)) * ∫⁻ x', Ψ x' ∂volume := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod (fun p' : E(d) × ℝ ↦ Ψ p'.1) (hΨ_m.comp measurable_fst).aemeasurable,
      ← lintegral_const_mul' _ _ ofReal_ne_top]
    exact lintegral_congr fun x' ↦ by
      dsimp only; rw [setLIntegral_const, meas_Ioo Fmeas M, mul_comm]
  change ∫⁻ p' in univ ×ˢ Ioo (0 : ℝ) M, Ψ p'.1 ∂((volume : Measure _).prod Fmeas) ≤ _
  rw [hprod, show ∫⁻ x', Ψ x' ∂volume = (∫⁻ x', _ ∂volume) + ∫⁻ x', _ ∂volume from by
    rw [show Ψ = fun x' ↦ _ + _ from funext hΨ_eq]; exact lintegral_add_left hm_off _]
  have hE3_nn := stab_nn P N M (3 * d); have hE4_nn := stab_nn P N M (4 * d)
  have hFM_nn : 0 ≤ Fmeas.real (Ioo 0 M) := measureReal_nonneg; have hkv := unitBallVol_pos d
  refine (mul_le_mul_of_nonneg_left (add_le_add (term2_off_le hd hFpos hM hFM hN hW hWvol n)
    (term2_diag hd hFpos hM hFM hN hW hWvol n)) bot_le).trans_eq ?_
  rw [← ofReal_add (by positivity) (by positivity), ← ofReal_mul measureReal_nonneg]
  congr 1; ring

private lemma var_trunc_le (hd : 1 ≤ d) [NeZero d] [SigmaFinite Fmeas]
    (hF0 : Fmeas (Iic 0) = 0) (hFpos : Fmeas (Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M)
    (hFM : Fmeas (Ici M) = 0) (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (E(d))} (hW : Convex.IsConvexBody W) (hWvol : volume.real W = 1)
    (hWc : Convex.centroid W = 0) {β₂ : ℝ} (hβ₂_pos : 0 < β₂)
    (hβ₂ : ∀ x : E(d), ∫⁻ h in Ioi (0 : ℝ), ∫⁻ ω, volume (laguerreCell (N ω).support (x, h)) ^ 2 ∂P
      ∂Fmeas ≤ ofReal β₂)
    (n : ℕ) (hint_norm_sq : Integrable (fun ω ↦ ‖An (homotheticWindow W n) (N ω)‖ ^ 2) P)
    (j : Fin d) :
    Var[fun ω ↦ cTrunc (homotheticWindow W n) M j (N ω); P] ≤
      2 * diam W ^ 2 * (β₂ + Fmeas.real (Ioo 0 M) ^ 2 * unitBallVol d ^ 3 *
        (∫ ω, stabRadius d M (N ω) 0 ^ (3 * d) ∂P) + Fmeas.real (Ioo 0 M) ^ 3 *
        unitBallVol d ^ 4 * 2 ^ (d + 1) * (∫ ω, stabRadius d M (N ω) 0 ^ (4 * d) ∂P)) /
        ((n + 1 : ℕ) : ℝ) ^ (1 - 2 / (d : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let Wn := homotheticWindow W n; have hWn_body := isConvexBody_homotheticWindow hW n
  have hWn_m := hWn_body.measurableSet; let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
  let FM := Fmeas.real (Ioo 0 M); have hFM_nn : 0 ≤ FM := measureReal_nonneg
  have hkv := unitBallVol_pos d
  let E3 := ∫ ω, stabRadius d M (N ω) 0 ^ (3 * d) ∂P
  let E4 := ∫ ω, stabRadius d M (N ω) 0 ^ (4 * d) ∂P
  have hE3_nn := stab_nn P N M (3 * d); have hE4_nn := stab_nn P N M (4 * d)
  let C₀ := 2 * diam W ^ 2 *
    (β₂ + FM ^ 2 * unitBallVol d ^ 3 * E3 + FM ^ 3 * unitBallVol d ^ 4 * 2 ^ (d + 1) * E4)
  have hcoord_sq : Integrable (fun ω ↦ cTrunc Wn M j (N ω) ^ 2) P := by
    refine Integrable.mono hint_norm_sq
      ((((mCTrunc hWn_m M j).comp hN.measurable).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [ae_cTrunc_eq hd hF0 hFpos hFM hN hW hWvol hWc n j] with ω hω
    rw [hω, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
      ← sq_abs (An Wn (N ω) j)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (An Wn (N ω)) j) 2
  refine poincare_inequality_le_of_lintegral_le hN (mCTrunc hWn_m M j) hcoord_sq (by positivity) ?_
  have hae_univ :
      (univ ×ˢ Ioo (0 : ℝ) M : Set (E(d) × ℝ)) =ᵐ[(volume : Measure _).prod Fmeas] univ := by
    have hsub : (Ioo (0 : ℝ) M)ᶜ ⊆ Iic 0 ∪ Ici M := fun t ht ↦ by
      by_contra hnot; simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at hnot; exact ht hnot
    rw [MeasureTheory.ae_eq_set, sdiff_univ,
      show univ \ (univ ×ˢ Ioo (0 : ℝ) M) = univ ×ˢ (Ioo (0 : ℝ) M)ᶜ by ext ⟨x, h⟩; simp,
      Measure.prod_prod, measure_mono_null hsub (measure_union_null hF0 hFM), mul_zero]
    simp
  rw [← setLIntegral_univ, Measure.restrict_congr_set hae_univ.symm]
  have hpt_bound (p' : E(d) × ℝ) (hp' : p' ∈ univ ×ˢ Ioo (0 : ℝ) M) :
      ∫⁻ ω, ofReal ((cTrunc Wn M j (N ω + Measure.dirac p') - cTrunc Wn M j (N ω)) ^ 2) ∂P ≤
        2 * ofReal ((m⁻¹ * diam Wn) ^ 2) *
          ((∫⁻ ω, (Wn.indicator (fun _ ↦ volume (laguerreCell (N ω).support p')) p'.1) ^ 2 ∂P) +
            ∫⁻ ω, (∫⁻ p, stabG M Wn (p'.1, p, N ω) ∂(N ω)) ^ 2 ∂P) := by
    have hm1 : Measurable fun ω ↦
        (Wn.indicator (fun _ ↦ volume (laguerreCell (N ω).support p')) p'.1) ^ 2 := by
      by_cases hx' : p'.1 ∈ Wn
      · simp only [hx', indicator_of_mem]
        exact ((measurable_volume_laguerreCell_support d).comp
          (hN.measurable.prodMk measurable_const)).pow_const 2
      · simp [hx']
    rw [← lintegral_add_left hm1 _,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ofReal_ne_top)]
    refine lintegral_mono_ae ?_
    filter_upwards [cTrunc_diff_le hd hF0 hFpos hM hFM hN hW hWvol hWc n j hp'.2] with ω hω
    rw [show ofReal ((cTrunc Wn M j (N ω + Measure.dirac p') - cTrunc Wn M j (N ω)) ^ 2) =
        ‖cTrunc Wn M j (N ω + Measure.dirac p') - cTrunc Wn M j (N ω)‖ₑ ^ 2 by
      rw [Real.eNorm_eq_ofReal_abs, ← ofReal_pow (abs_nonneg _), sq_abs]]
    have hpow := pow_le_pow_left' hω 2
    rw [mul_pow, ← ofReal_pow (mul_nonneg (inv_nonneg.mpr hm_pos.le) Metric.diam_nonneg)] at hpow
    calc _ ≤ ofReal ((m⁻¹ * diam Wn) ^ 2) * (_ + _) ^ 2 := hpow
      _ ≤ ofReal ((m⁻¹ * diam Wn) ^ 2) * (2 * (_ ^ 2 + _ ^ 2)) :=
          mul_le_mul_of_nonneg_left (enn_add_sq _ _) bot_le
      _ = 2 * ofReal ((m⁻¹ * diam Wn) ^ 2) * (_ ^ 2 + _ ^ 2) := by ring
  let f1 : E(d) × ℝ → ℝ≥0∞ :=
    fun p' ↦ ∫⁻ ω, (Wn.indicator (fun _ ↦ volume (laguerreCell (N ω).support p')) p'.1) ^ 2 ∂P
  have hmA : Measurable f1 := by
    simp only [f1, indicator_apply]
    exact ((Measurable.ite (hWn_m.preimage (measurable_fst.comp measurable_fst))
      (mCellFst hN.measurable) measurable_const).pow_const 2).lintegral_prod_right'
  have hterm1 : ∫⁻ p' in univ ×ˢ Ioo (0 : ℝ) M, f1 p' ∂((volume : Measure _).prod Fmeas) ≤
      ofReal (β₂ * m) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hmA.aemeasurable]
    simp_rw [show ∀ x', (∫⁻ h' in Ioo (0 : ℝ) M, f1 (x', h') ∂Fmeas) = Wn.indicator (fun x' ↦
        ∫⁻ h' in Ioo (0 : ℝ) M, ∫⁻ ω, volume (laguerreCell (N ω).support (x', h')) ^ 2 ∂P ∂Fmeas)
        x' from fun x' ↦ by by_cases hx' : x' ∈ Wn <;> simp [f1, hx']]
    rw [lintegral_indicator hWn_m]
    calc ∫⁻ x' in Wn, ∫⁻ h' in Ioo (0 : ℝ) M, ∫⁻ ω, volume (laguerreCell (N ω).support (x', h')) ^ 2
          ∂P ∂Fmeas ∂volume
        ≤ ∫⁻ _x' in Wn, ofReal β₂ ∂volume :=
          setLIntegral_mono' hWn_m fun x' _ ↦
            (lintegral_mono_set Ioo_subset_Ioi_self).trans (hβ₂ x')
      _ = ofReal (β₂ * m) := by
          dsimp only [m]; rw [setLIntegral_const, show volume Wn = ofReal ((n + 1 : ℕ) : ℝ) by
            rw [← volumeReal_homotheticWindow hd hWvol n, Measure.real,
              ofReal_toReal hWn_body.volume_ne_top], ← ofReal_mul hβ₂_pos.le]
  have halg : (m⁻¹ * (m ^ (1 / (d : ℝ)))) ^ 2 * m = (m ^ (1 - 2 / (d : ℝ)))⁻¹ := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (m ^ (1 / (d : ℝ))) ^ 2 = m ^ (2 / (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; congr 1; ring
    rw [mul_pow, h1, Real.rpow_sub hm_pos, Real.rpow_one, inv_pow, inv_div]
    field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos _).ne']
  calc ∫⁻ p' in univ ×ˢ Ioo (0 : ℝ) M, ∫⁻ ω, ofReal
          ((cTrunc Wn M j (N ω + Measure.dirac p') - cTrunc Wn M j (N ω)) ^ 2) ∂P
          ∂((volume : Measure _).prod Fmeas)
      ≤ ∫⁻ p' in univ ×ˢ Ioo (0 : ℝ) M, 2 * ofReal ((m⁻¹ * diam Wn) ^ 2) * _
          ∂((volume : Measure _).prod Fmeas) :=
        setLIntegral_mono' (MeasurableSet.univ.prod measurableSet_Ioo) hpt_bound
    _ = 2 * ofReal ((m⁻¹ * diam Wn) ^ 2) * (_ + _) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ofReal_ne_top),
          lintegral_add_left hmA]
    _ ≤ 2 * ofReal ((m⁻¹ * diam Wn) ^ 2) * (ofReal (β₂ * m) + ofReal
            ((FM ^ 2 * unitBallVol d ^ 3 * E3 +
              FM ^ 3 * unitBallVol d ^ 4 * 2 ^ (d + 1) * E4) * m)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hterm1 (term2_le hd hFpos hM hFM hN hW hWvol n)) bot_le
    _ = ofReal (C₀ / m ^ (1 - 2 / (d : ℝ))) := by
        rw [← ofReal_add (by positivity) (by positivity),
          show (2 : ℝ≥0∞) * ofReal ((m⁻¹ * diam Wn) ^ 2) = ofReal (2 * (m⁻¹ * diam Wn) ^ 2) by
            rw [ofReal_mul zero_le_two]; norm_num, ← ofReal_mul (by positivity)]
        congr 1; rw [diam_homotheticWindow W n, ← mul_assoc, mul_pow,
          show 2 * ((m⁻¹ * m ^ (1 / (d : ℝ))) ^ 2 * diam W ^ 2) * (β₂ * m +
            (FM ^ 2 * unitBallVol d ^ 3 * E3 + FM ^ 3 * unitBallVol d ^ 4 * 2 ^ (d + 1) * E4) * m) =
            C₀ * ((m⁻¹ * m ^ (1 / (d : ℝ))) ^ 2 * m) by dsimp only [C₀]; ring,
          halg, ← div_eq_mul_inv]

end MainProof

/-- **Theorem 7** (`\label{thm_an_L2_bound}`, `main.tex:774–778`, proof at
`main.tex:1268–1370`): quantitative `O(n^{-(1 - 2/d)})` `L²` bound on `A_n` under bounded
weights `(0, M)`, `L²`-convergence to `0` for `d ≥ 3`, and uniform tightness for `d ≥ 2`. -/
theorem thm_an_L2_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Set.Ici M) = 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsConvexBody W)
    (hWvol : volume.real W = 1) (hWc : Convex.centroid W = 0) :
    (∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ,
      ∫ ω, ‖An (homotheticWindow W n) (N ω)‖ ^ 2 ∂P ≤
        γ / ((n + 1 : ℕ) : ℝ) ^ (1 - 2 / (d : ℝ))) ∧
    (3 ≤ d →
      Tendsto (fun n ↦ ∫ ω, ‖An (homotheticWindow W n) (N ω)‖ ^ 2 ∂P) atTop (𝓝 0)) ∧
    (2 ≤ d →
      IsUniformlyTight P (fun n ω ↦ An (homotheticWindow W n) (N ω))) := by
  have : NeZero d := ⟨by omega⟩
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  obtain ⟨β₂, hβ₂_pos, hβ₂⟩ := thm_integrated_second_moment hF0 hFpos hN (p := 2) (by norm_num)
  obtain ⟨_, _, hAn⟩ := an_simple_l2_bound hd hF0 hFpos hN hW hWvol hWc
  let FM := Fmeas.real (Ioo 0 M); have hFM_nn : 0 ≤ FM := measureReal_nonneg
  let E3 := ∫ ω, stabRadius d M (N ω) 0 ^ (3 * d) ∂P
  let E4 := ∫ ω, stabRadius d M (N ω) 0 ^ (4 * d) ∂P
  have hE3_nn := stab_nn P N M (3 * d); have hE4_nn := stab_nn P N M (4 * d)
  have hkv := unitBallVol_pos d
  let C₀ := 2 * diam W ^ 2 *
    (β₂ + FM ^ 2 * unitBallVol d ^ 3 * E3 + FM ^ 3 * unitBallVol d ^ 4 * 2 ^ (d + 1) * E4)
  let γ := (d : ℝ) * C₀
  have hdiam_pos : 0 < diam W := by
    refine lt_of_le_of_ne Metric.diam_nonneg (fun h0 ↦ ?_)
    obtain ⟨x, hx⟩ := hW.nonempty_interior
    have hle : volume W ≤ volume ({x} : Set (EuclideanSpace ℝ (Fin d))) := measure_mono
      fun y hy ↦ dist_eq_zero.mp (le_antisymm (h0 ▸
        Metric.dist_le_diam_of_mem hW.isBounded hy (interior_subset hx)) dist_nonneg)
    rw [measure_singleton, nonpos_iff_eq_zero] at hle
    have : volume.real W = 0 := by simp [Measure.real, hle]
    linarith
  have hγ_pos : 0 < γ :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hdiam_pos))
      (by positivity))
  have hbound (n : ℕ) : ∫ ω, ‖An (homotheticWindow W n) (N ω)‖ ^ 2 ∂P ≤
      γ / ((n + 1 : ℕ) : ℝ) ^ (1 - 2 / (d : ℝ)) := by
    let Wn := homotheticWindow W n; have hWn := isConvexBody_homotheticWindow hW n
    have hint_norm_sq := (hAn n).1.integrable_norm_pow two_ne_zero
    have hint_An := integrable_An hF0 hFpos hN hWn.measurableSet hWn.isBounded
    have hmean0 : ∫ ω, An Wn (N ω) ∂P = 0 := by
      rw [integral_An_eq_centroid hF0 hFpos hN hWn.measurableSet hWn.isBounded,
        centroid_homotheticWindow hWc n]
    have hint_coord (j : Fin d) : Integrable (fun ω ↦ An Wn (N ω) j ^ 2) P :=
      Integrable.mono hint_norm_sq (((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
        hint_An.aestronglyMeasurable).pow 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
          ← sq_abs (An Wn (N ω) j)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (An Wn (N ω)) j) 2)
    have hvar (j : Fin d) : Var[fun ω ↦ cTrunc Wn M j (N ω); P] = ∫ ω, An Wn (N ω) j ^ 2 ∂P := by
      have hae := ae_cTrunc_eq hd hF0 hFpos hFM hN hW hWvol hWc n j
      have hmean_j : ∫ ω, cTrunc Wn M j (N ω) ∂P = 0 := by
        rw [integral_congr_ae hae]; change ∫ ω, (EuclideanSpace.proj j) (An Wn (N ω)) ∂P = 0
        rw [(EuclideanSpace.proj j).integral_comp_comm hint_An, hmean0, map_zero]
      rw [variance_eq_integral (X := fun ω ↦ cTrunc Wn M j (N ω))
          ((mCTrunc hWn.measurableSet M j).comp hN.measurable).aemeasurable, hmean_j]
      simp only [sub_zero]; exact integral_congr_ae (hae.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [show (fun ω ↦ ‖An Wn (N ω)‖ ^ 2) = fun ω ↦ ∑ j : Fin d, An Wn (N ω) j ^ 2 from by
        ext ω; rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs],
      integral_finsetSum Finset.univ fun j _ ↦ hint_coord j]
    calc ∑ j : Fin d, ∫ ω, An Wn (N ω) j ^ 2 ∂P
        = ∑ j : Fin d, Var[fun ω ↦ cTrunc Wn M j (N ω); P] :=
          Finset.sum_congr rfl fun j _ ↦ (hvar j).symm
      _ ≤ ∑ _j : Fin d, C₀ / ((n + 1 : ℕ) : ℝ) ^ (1 - 2 / (d : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ var_trunc_le hd hF0 hFpos hM hFM hN hW
            hWvol hWc hβ₂_pos (fun x ↦ (hβ₂ x).1) n hint_norm_sq j
      _ = γ / ((n + 1 : ℕ) : ℝ) ^ (1 - 2 / (d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [γ]
          ring
  refine ⟨⟨γ, hγ_pos, hbound⟩, fun hd3 ↦ ?_, fun hd2 ↦ ?_⟩
  · have hexp_pos : 0 < 1 - 2 / (d : ℝ) := by
      have : 2 / (d : ℝ) ≤ 2 / 3 :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) (by exact_mod_cast hd3)
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hexp_pos).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
      (fun n ↦ integral_nonneg fun ω ↦ sq_nonneg _) hbound
  · have hexp_nn : 0 ≤ 1 - 2 / (d : ℝ) := by
      have : 2 / (d : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hd2); linarith
    refine isUniformlyTight_of_uniform_l2_bound
      (fun n ↦ (hAn n).1.integrable_norm_pow two_ne_zero) ⟨γ, hγ_pos.le, fun n ↦ ?_⟩
    exact (hbound n).trans
      (div_le_self hγ_pos.le (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) hexp_nn))

end Papers.arxiv_2606_02065
end
