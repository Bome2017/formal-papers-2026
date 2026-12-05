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

public import Papers.arxiv_2606_02065.CellPairBounds
public import Papers.arxiv_2606_02065.Stabilization
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance

import Mathlib.MeasureTheory.Integral.Prod

/-! # Uniform Tightness, Homothetic Windows, Mean, and General `L²` Bound for `A_n`

Formalization of Section 5 (`main.tex:634–636, 721–748`) of `arXiv:2606.02065v1` on uniform
tightness, homothetic averaging windows, and the mean and general bivariate-Mecke second-moment
bound for the volume-weighted average generator vector `A_n`, proved under standard Lean
axioms (see `Papers.«arxiv-2606.02065».AnConsistencyBound` for Theorem 7):

## Main declarations
- `IsUniformlyTight`, `isUniformlyTight_def`, `isUniformlyTight_iff`,
  `isUniformlyTight_of_uniform_l2_bound`: uniform tightness criterion and `L²` sufficient condition.
- `homotheticWindow`, `homotheticWindow_def`, `isConvexBody_homotheticWindow`,
  `volumeReal_homotheticWindow`, `centroid_homotheticWindow`, `diam_homotheticWindow`,
  `zero_mem_of_isConvexBody_centroid_eq_zero`, `isAveragingSeq_homotheticWindow`:
  homothetic convex averaging windows `W_n = (n + 1)^{1/d} W` centered at the origin.
- `integrable_An`, `integral_An_eq_centroid`: `A_n` is `P`-integrable with mean `c(W)`.
- `an_simple_l2_bound`: general bivariate-Mecke `L²` bound `(28)`–`(36)` on `E[‖A_n‖²]`.

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 5
(`lines 634–636, 721–748`, `\label{an_simple_l2_bound}`). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal NNReal Topology ProbabilityTheory
open Filter MeasureTheory Set ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2606_02065

section UniformTightnessAndHomotheticWindow

/-- Uniform tightness of a sequence of random variables `X : ℕ → Ω → E` under `P`. -/
def IsUniformlyTight {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, P.real {ω | R < ‖X n ω‖} ≤ ε

/-- Definitional equality for `IsUniformlyTight`. -/
lemma isUniformlyTight_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℕ → Ω → E) :
    IsUniformlyTight P X =
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, P.real {ω | R < ‖X n ω‖} ≤ ε) := by rfl

/-- Characterization of `IsUniformlyTight`. -/
@[simp] lemma isUniformlyTight_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {X : ℕ → Ω → E} :
    IsUniformlyTight P X ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, P.real {ω | R < ‖X n ω‖} ≤ ε := Iff.rfl

/-- Uniform `L²`-boundedness implies uniform tightness via Markov's inequality. -/
theorem isUniformlyTight_of_uniform_l2_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {X : ℕ → Ω → E}
    (hint : ∀ n : ℕ, Integrable (fun ω ↦ ‖X n ω‖ ^ 2) P)
    (hbd : ∃ C ≥ 0, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ C) :
    IsUniformlyTight P X := by
  rw [isUniformlyTight_iff]
  obtain ⟨C, hC0, hC⟩ := hbd
  intro ε hε
  let R : ℝ := Real.sqrt ((C + 1) / ε)
  have hR2_pos : 0 < (C + 1) / ε := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hR2_eq : R ^ 2 = (C + 1) / ε := Real.sq_sqrt hR2_pos.le
  refine ⟨R, hR_pos, fun n ↦ ?_⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ sq_nonneg ‖X n ω‖) (hint n) (R ^ 2)
  have hsub : {ω | R < ‖X n ω‖} ⊆ {ω | R ^ 2 ≤ ‖X n ω‖ ^ 2} :=
    fun ω hω ↦ pow_le_pow_left₀ hR_pos.le (le_of_lt hω) 2
  have hfin : P {ω | R ^ 2 ≤ ‖X n ω‖ ^ 2} ≠ ∞ := by
    have heq : {ω | R ^ 2 ≤ ‖X n ω‖ ^ 2} = {ω | ENNReal.ofReal (R ^ 2) ≤ ‖‖X n ω‖ ^ 2‖ₑ} := by
      ext ω
      simp only [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg ‖X n ω‖),
        ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖X n ω‖)]
    rw [heq]
    have hdiv := meas_ge_le_lintegral_div (hint n).aestronglyMeasurable.eNorm
      (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hR_pos)) ENNReal.ofReal_ne_top
    exact (hdiv.trans_lt (ENNReal.div_lt_top (hint n).2.ne
      (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hR_pos)))).ne
  have hmul : R ^ 2 * P.real {ω | R < ‖X n ω‖} ≤ C :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) (sq_nonneg R)).trans
      (hmarkov.trans (hC n))
  have hlt : R ^ 2 * P.real {ω | R < ‖X n ω‖} ≤ R ^ 2 * ε := by
    calc R ^ 2 * P.real {ω | R < ‖X n ω‖} ≤ C := hmul
      _ ≤ C + 1 := le_add_of_nonneg_right zero_le_one
      _ = R ^ 2 * ε := by rw [hR2_eq]; field_simp [hε.ne']
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hR_pos)).mp hlt

/-- Homothetic convex window `W_n = (n + 1)^{1/d} • W` (`0`-indexed for `n ≥ 1` in `main.tex`).
-/
def homotheticWindow {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (((n + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ))) • W

/-- Definitional equality for `homotheticWindow`. -/
lemma homotheticWindow_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    homotheticWindow W n = (((n + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ))) • W := by rfl

/-- Each `homotheticWindow W n` is a full-dimensional convex body whenever `W` is. -/
lemma isConvexBody_homotheticWindow {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : Convex.IsConvexBody W) (n : ℕ) :
    Convex.IsConvexBody (homotheticWindow W n) := by
  rw [homotheticWindow_def]
  exact hW.smul (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _).ne'

/-- Real Lebesgue volume of `homotheticWindow W n` equals `n + 1` when `volume.real W = 1` and
`1 ≤ d`. -/
lemma volumeReal_homotheticWindow {d : ℕ} (hd : 1 ≤ d) {W : Set (EuclideanSpace ℝ (Fin d))}
    (hvol : volume.real W = 1) (n : ℕ) :
    volume.real (homotheticWindow W n) = ((n + 1 : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hr : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_nonneg hn0.le _
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [homotheticWindow_def, Convex.volumeReal_smul_nonneg hr, finrank_euclideanSpace_fin,
    hvol, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, one_div_mul_cancel hd0,
    Real.rpow_one]

private lemma centroid_smul_of_pos {d : ℕ} {r : ℝ} (hr : 0 < r)
    (W : Set (EuclideanSpace ℝ (Fin d))) :
    Convex.centroid (r • W) = r • Convex.centroid W := by
  let E := EuclideanSpace ℝ (Fin d)
  let h : E ≃ₜ E := Homeomorph.smulOfNeZero r hr.ne'
  have hh : (h : E → E) = fun x ↦ r • x := rfl
  have hvol_eq : volume (r • W) = ENNReal.ofReal (r ^ d) * volume W := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le W, finrank_euclideanSpace_fin]
  have hmp : MeasurePreserving h (ENNReal.ofReal (r ^ d) • (volume : Measure E)) volume := by
    refine ⟨h.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply h.continuous.measurable hs, smul_apply, smul_eq_mul]
    have hpre : (h : E → E) ⁻¹' s = r⁻¹ • s := by
      ext x
      simp only [mem_preimage, hh]
      exact ⟨fun hx ↦ ⟨r • x, hx, by simp [smul_smul, hr.ne']⟩, by
        rintro ⟨y, hy, hyx⟩
        rwa [show r • x = y by rw [← hyx, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]]⟩
    rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_pos.mpr hr).le s,
      finrank_euclideanSpace_fin, inv_pow, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le d),
      mul_inv_cancel₀ (pow_ne_zero d hr.ne'), ENNReal.ofReal_one, one_mul]
  have hint_smul : ∫ y in r • W, y ∂volume = (r ^ d * r) • ∫ x in W, x ∂volume := by
    rw [show r • W = h '' W by ext x; simp [hh, Set.mem_smul_set],
      hmp.setIntegral_image_emb h.measurableEmbedding (fun y ↦ y) W,
      Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
    simp only [hh]
    rw [integral_smul, smul_smul]
  rw [Convex.centroid_def, Convex.centroid_def, Measure.real, hvol_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d), ← Measure.real, hint_smul, smul_smul, smul_smul]
  congr 1; field_simp [pow_ne_zero d hr.ne']

/-- The centroid of `homotheticWindow W n` vanishes whenever `Convex.centroid W = 0`. -/
lemma centroid_homotheticWindow {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hc0 : Convex.centroid W = 0) (n : ℕ) :
    Convex.centroid (homotheticWindow W n) = 0 := by
  rw [homotheticWindow_def,
    centroid_smul_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _) W,
    hc0, smul_zero]

/-- Diameter scaling identity for `homotheticWindow W n`. -/
lemma diam_homotheticWindow {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Metric.diam (homotheticWindow W n) =
      (((n + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ))) * Metric.diam W := by
  rw [homotheticWindow_def, diam_smul₀,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- A convex body with centroid `0` contains `0`. -/
lemma zero_mem_of_isConvexBody_centroid_eq_zero {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : Convex.IsConvexBody W) (hc0 : Convex.centroid W = 0) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ W :=
  interior_subset (hc0 ▸ Convex.centroid_mem_interior hW.convex hW.isCompact hW.nonempty_interior)

private lemma norm_le_diam_of_mem_homotheticWindow {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsConvexBody W)
    (hc0 : Convex.centroid W = 0) (n : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ homotheticWindow W n) :
    ‖x‖ ≤ Metric.diam (homotheticWindow W n) := by
  have h0Wn : (0 : EuclideanSpace ℝ (Fin d)) ∈ homotheticWindow W n := by
    rw [homotheticWindow_def]
    exact ⟨0, zero_mem_of_isConvexBody_centroid_eq_zero hW hc0, smul_zero _⟩
  simpa [dist_zero_right] using
    Metric.dist_le_diam_of_mem (isConvexBody_homotheticWindow hW n).isBounded hx h0Wn

/-- For `1 ≤ d`, a convex body `W` with `Convex.centroid W = 0` generates a convex averaging
sequence `homotheticWindow W`. -/
theorem isAveragingSeq_homotheticWindow {d : ℕ} (hd : 1 ≤ d)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsConvexBody W)
    (hc0 : Convex.centroid W = 0) :
    Convex.IsAveragingSeq (homotheticWindow W) := by
  rw [Convex.isAveragingSeq_iff]
  have h0W := zero_mem_of_isConvexBody_centroid_eq_zero hW hc0
  refine ⟨fun n ↦ (isConvexBody_homotheticWindow hW n).convex,
    fun n ↦ (isConvexBody_homotheticWindow hW n).isCompact, ?_, ?_⟩
  · intro m n hmn x hx
    rw [homotheticWindow_def, Set.mem_smul_set] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    let sm : ℝ := ((m + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ))
    let sn : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ))
    have hsn_pos : 0 < sn := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _
    have hsm_le_sn : sm ≤ sn := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.add_le_add_right hmn 1) (by positivity)
    have hratio_nn : 0 ≤ sm / sn := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hsn_pos.le
    refine ⟨(sm / sn) • y + (1 - sm / sn) • 0,
      hW.convex hy h0W hratio_nn (sub_nonneg.mpr ((div_le_one hsn_pos).mpr hsm_le_sn))
        (add_sub_cancel _ _), ?_⟩
    rw [smul_zero, add_zero, smul_smul]
    dsimp only [sm, sn]
    rw [mul_div_cancel₀ _ hsn_pos.ne']
  · intro R
    obtain ⟨x₀, hx₀⟩ := hW.nonempty_interior
    obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have htend : Tendsto (fun n : ℕ ↦ r * ((n + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop hr ((tendsto_rpow_atTop (by positivity)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp htend (max R 0)).exists
    let sn : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ))
    have hsn_pos : 0 < sn := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _
    refine ⟨n, sn • x₀, fun y hy ↦ ?_⟩
    rw [homotheticWindow_def, Set.mem_smul_set]
    refine ⟨sn⁻¹ • y, interior_subset (hrball ?_),
      by rw [smul_smul, mul_inv_cancel₀ hsn_pos.ne', one_smul]⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hsub : sn⁻¹ • y - x₀ = sn⁻¹ • (y - sn • x₀) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hsn_pos.ne', one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hsn_pos).le, inv_mul_lt_iff₀ hsn_pos]
    dsimp only [sn] at hn ⊢
    exact hy.trans_le ((le_max_left R 0).trans (by linarith))

end UniformTightnessAndHomotheticWindow

section AnMean

private lemma ae_prod_univ_eq_prod {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {S : Set ℝ} (hS : ν (Set.univ ×ˢ Sᶜ) = 0) (W : Set (EuclideanSpace ℝ (Fin d))) :
    (W ×ˢ (Set.univ : Set ℝ) : Set _) =ᵐ[ν] (W ×ˢ S) := by
  rw [MeasureTheory.ae_eq_set]
  have h1 : (W ×ˢ (Set.univ : Set ℝ)) \ (W ×ˢ S) ⊆ Set.univ ×ˢ Sᶜ := by
    rintro ⟨x, h⟩ ⟨hx, hn⟩; exact ⟨trivial, fun hs ↦ hn ⟨hx.1, hs⟩⟩
  have h2 : (W ×ˢ S) \ (W ×ˢ (Set.univ : Set ℝ)) = ∅ :=
    Set.sdiff_eq_empty.mpr (Set.prod_mono Subset.rfl (Set.subset_univ S))
  exact ⟨measure_mono_null h1 hS, by rw [h2, measure_empty]⟩

private lemma measurable_cellVol_mul_coord {d : ℕ} (j : Fin d) :
    Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      cellVol q.2 q.1 * q.1.1 j :=
  ((measurable_cellVol d).comp measurable_swap).mul
    (((EuclideanSpace.proj j).continuous.measurable.comp measurable_fst).comp measurable_fst)

private lemma lintegral_set_cellVol_eq_volume {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W) :
    ∫⁻ ω, ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
        volume (Metric.laguerreCell (N ω).support p) ∂N ω ∂P = volume W := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let B := W ×ˢ Set.Ioi (0 : ℝ)
  have hB : MeasurableSet B := hWm.prod measurableSet_Ioi
  let g : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
    (B ×ˢ (univ : Set (Measure (EuclideanSpace ℝ (Fin d) × ℝ)))).indicator
      (fun t ↦ volume (Metric.laguerreCell t.2.support t.1))
  have hg : Measurable g :=
    ((measurable_volume_laguerreCell_support d).comp measurable_swap).indicator
      (hB.prod MeasurableSet.univ)
  have hrew : (∫⁻ ω, ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
        volume (Metric.laguerreCell (N ω).support p) ∂N ω ∂P) =
      ∫⁻ ω, ∫⁻ p, g (p, N ω) ∂N ω ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_indicator hB]
    exact lintegral_congr fun p ↦ by by_cases hp : p ∈ B <;> simp [g, B, hp]
  rw [hrew, hN.lintegral_mecke hg]
  have hinner (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      ∫⁻ ω, g (p, N ω + Measure.dirac p) ∂P =
        B.indicator (fun q ↦ ∫⁻ ω, volume (Metric.laguerreCell (N ω).support q) ∂P) p := by
    by_cases hp : p ∈ B
    · simp only [g, indicator_of_mem (mk_mem_prod hp (mem_univ _)), indicator_of_mem hp]
      refine lintegral_congr fun ω ↦ ?_
      rw [laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]
    · simp [g, hp]
  simp_rw [hinner]
  have hm_cell : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫⁻ ω, volume (Metric.laguerreCell (N ω).support p) ∂P :=
    ((measurable_volume_laguerreCell_support d).comp
      ((hN.measurable.comp measurable_snd).prodMk measurable_fst)).lintegral_prod_right'
  rw [lintegral_indicator hB, ← Measure.prod_restrict, lintegral_prod _ hm_cell.aemeasurable]
  refine (setLIntegral_congr_fun hWm fun x _ ↦ (mean_cell_volume1 hF0 hFpos hN x).1).trans ?_
  rw [setLIntegral_const, one_mul]

private lemma ae_integrableOn_An_integrand {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) :
    ∀ᵐ ω ∂P, N ω (Set.univ ×ˢ Set.Iic (0 : ℝ)) = 0 ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p • p.1) (W ×ˢ Set.univ) (N ω) := by
  obtain ⟨R₀, hR₀⟩ := hWb.subset_closedBall 0
  let R := max R₀ 0
  have hW_sub : W ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hW_lt : volume W < ∞ :=
    (measure_mono hW_sub).trans_lt (isCompact_closedBall 0 R).measure_lt_top
  have hm_aem : AEMeasurable (fun ω ↦ ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
      volume (Metric.laguerreCell (N ω).support p) ∂N ω) P := by
    let Λ := (volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas
    let g : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
      ((W ×ˢ Set.Ioi (0 : ℝ)) ×ˢ (univ : Set _)).indicator
        (fun t ↦ volume (Metric.laguerreCell t.2.support t.1))
    have hg : Measurable g :=
      ((measurable_volume_laguerreCell_support d).comp measurable_swap).indicator
        ((hWm.prod measurableSet_Ioi).prod MeasurableSet.univ)
    have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
    let B := disjointed (spanningSets Λ)
    have hB : ∀ n, MeasurableSet (B n) := MeasurableSet.disjointed (measurableSet_spanningSets Λ)
    let Ψ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ := fun ν ↦ ∑' n,
      {ν : Measure _ | ν (B n) < ∞}.indicator (fun ν ↦ ∫⁻ p in B n, g (p, ν) ∂ν) ν
    have hΨ : Measurable Ψ := Measurable.tsum fun n ↦
      Measure.measurable_indicator_lt_top_setLIntegral (hB n) hg
    have hae : ∀ᵐ ω ∂P, ∀ n, N ω (B n) < ∞ := ae_all_iff.mpr fun n ↦ hN.ae_lt_top (hB n)
      ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top Λ n))
    refine (hΨ.comp hN.measurable).aemeasurable.congr (hae.mono fun ω hω ↦ ?_)
    dsimp only [Ψ, Function.comp_apply]
    have hind (n : ℕ) : {ν : Measure _ | ν (B n) < ∞}.indicator
        (fun ν ↦ ∫⁻ p in B n, g (p, ν) ∂ν) (N ω) = ∫⁻ p in B n, g (p, N ω) ∂N ω :=
      indicator_of_mem (hω n) _
    simp_rw [hind]
    rw [← lintegral_sum_measure, ← Measure.restrict_iUnion (disjoint_disjointed _) hB,
      iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ,
      ← lintegral_indicator (hWm.prod measurableSet_Ioi)]
    exact lintegral_congr fun p ↦ by
      by_cases hp : p ∈ W ×ˢ Set.Ioi (0 : ℝ) <;> simp [g, hp]
  have hfin := ae_lt_top' hm_aem
    (lintegral_set_cellVol_eq_volume hF0 hFpos hN hWm ▸ hW_lt).ne
  filter_upwards [ae_measure_upperHalf_compl_eq_zero hF0 hN, hfin] with ω hU hlt
  refine ⟨hU, ?_⟩
  have hmeas_f : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ cellVol (N ω) p • p.1 :=
    ((measurable_cellVol d).comp (measurable_const.prodMk measurable_id)).smul measurable_fst
  refine (IntegrableOn.congr_set_ae ?_
    (ae_prod_univ_eq_prod (S := Set.Ioi (0 : ℝ)) (Set.compl_Ioi (a := (0 : ℝ)) ▸ hU) W))
  refine ⟨hmeas_f.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hle : ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ), ‖cellVol (N ω) p • p.1‖ₑ ∂N ω ≤
      ENNReal.ofReal R * ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
        volume (Metric.laguerreCell (N ω).support p) ∂N ω := by
    rw [← lintegral_const_mul' (ENNReal.ofReal R) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hWm.prod measurableSet_Ioi) fun p hp ↦ ?_
    have hpR : ‖p.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hp.1
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (cellVol_nonneg (N ω) p),
      ← ofReal_norm, mul_comm (ENNReal.ofReal R)]
    refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal hpR)
    rw [cellVol_def, Measure.real]
    exact ENNReal.ofReal_toReal_le
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)

private lemma eq_sum_smul_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ j : Fin d, (v j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  have h := map_sum (EuclideanSpace.proj i)
    (fun j : Fin d ↦ (v j) • EuclideanSpace.single j (1 : ℝ)) Finset.univ
  change v i = (EuclideanSpace.proj i) _
  rw [h]; simp

private lemma An_coord_mecke {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) (j : Fin d) :
    Integrable (fun ω ↦ An W (N ω) j) P ∧
      ∫ ω, An W (N ω) j ∂P = Convex.centroid W j := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let B := W ×ˢ Set.Ioi (0 : ℝ)
  have hB : MeasurableSet B := hWm.prod measurableSet_Ioi
  let u : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    (B ×ˢ (univ : Set _)).indicator (fun q ↦ cellVol q.2 q.1 * q.1.1 j)
  have hu : Measurable u := (measurable_cellVol_mul_coord j).indicator (hB.prod MeasurableSet.univ)
  obtain ⟨R₀, hR₀⟩ := hWb.subset_closedBall 0
  let R := max R₀ 0
  have hW_sub : W ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hW_lt : volume W < ∞ :=
    (measure_mono hW_sub).trans_lt (isCompact_closedBall 0 R).measure_lt_top
  have hint_mecke : Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × Ω ↦ u (q.1, N q.2 + Measure.dirac q.1))
      (((volume : Measure _).prod Fmeas).prod P) := by
    have hm : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × Ω ↦
        u (q.1, N q.2 + Measure.dirac q.1) :=
      hu.comp (measurable_fst.prodMk
        ((hN.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)))
    refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    let bound : (EuclideanSpace ℝ (Fin d) × ℝ) × Ω → ℝ≥0∞ :=
      (B ×ˢ (univ : Set Ω)).indicator
        (fun q ↦ ENNReal.ofReal R * volume (Metric.laguerreCell (N q.2).support q.1))
    have hbd_m : Measurable bound :=
      (measurable_const.mul ((measurable_volume_laguerreCell_support d).comp
        ((hN.measurable.comp measurable_snd).prodMk measurable_fst))).indicator
        (hB.prod MeasurableSet.univ)
    have hle : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × Ω,
        ‖u (q.1, N q.2 + Measure.dirac q.1)‖ₑ ≤ bound q := by
      rintro ⟨p, ω⟩
      by_cases hp : p ∈ B
      · simp only [u, bound, indicator_of_mem (mk_mem_prod hp (mem_univ _)),
          Real.eNorm_eq_ofReal_abs, abs_mul]
        have hpR : |p.1 j| ≤ R :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1 j : |p.1 j| ≤ ‖p.1‖).trans
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hp.1)
        have hcv : cellVol (N ω + Measure.dirac p) p = cellVol (N ω) p := by
          rw [cellVol_def, cellVol_def, laguerreCell_support_add_dirac,
            Metric.laguerreCell_insert_self]
        rw [abs_of_nonneg (cellVol_nonneg _ _), hcv,
          ENNReal.ofReal_mul (cellVol_nonneg _ _), mul_comm (ENNReal.ofReal R)]
        refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal hpR)
        rw [cellVol_def, Measure.real]; exact ENNReal.ofReal_toReal_le
      · simp [u, bound, hp]
    have hlt_bd : ∫⁻ q, bound q ∂(((volume : Measure _).prod Fmeas).prod P) < ∞ := by
      rw [lintegral_prod _ hbd_m.aemeasurable]
      have hinner (p : EuclideanSpace ℝ (Fin d) × ℝ) : ∫⁻ ω, bound (p, ω) ∂P =
          B.indicator (fun q ↦ ENNReal.ofReal R *
            ∫⁻ ω, volume (Metric.laguerreCell (N ω).support q) ∂P) p := by
        by_cases hp : p ∈ B
        · simp only [bound, indicator_of_mem (mk_mem_prod hp (mem_univ _)), indicator_of_mem hp]
          exact lintegral_const_mul' (ENNReal.ofReal R) _ ENNReal.ofReal_ne_top
        · simp [bound, hp]
      simp_rw [hinner]
      have hm_cell : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          ENNReal.ofReal R * ∫⁻ ω, volume (Metric.laguerreCell (N ω).support p) ∂P :=
        measurable_const.mul (((measurable_volume_laguerreCell_support d).comp
          ((hN.measurable.comp measurable_snd).prodMk measurable_fst)).lintegral_prod_right')
      rw [lintegral_indicator hB, ← Measure.prod_restrict, lintegral_prod _ hm_cell.aemeasurable]
      have hrow (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ W) :
          ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal R *
            ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ∂P ∂Fmeas =
          ENNReal.ofReal R := by
        rw [lintegral_const_mul' (ENNReal.ofReal R) _ ENNReal.ofReal_ne_top,
          (mean_cell_volume1 hF0 hFpos hN x).1, mul_one]
      rw [setLIntegral_congr_fun hWm hrow, setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_lt
    exact (lintegral_mono hle).trans_lt hlt_bd
  have hmecke := hN.integral_mecke hu hint_mecke
  have hae_coord : (fun ω ↦ An W (N ω) j) =ᵐ[P]
      fun ω ↦ (volume.real W)⁻¹ * ∫ p, u (p, N ω) ∂N ω := by
    filter_upwards [ae_integrableOn_An_integrand hF0 hFpos hN hWm hWb] with ω ⟨hU, hInt⟩
    have hproj := (EuclideanSpace.proj j).integral_comp_comm hInt
    rw [An_def, PiLp.smul_apply, smul_eq_mul]
    congr 1
    change (EuclideanSpace.proj j) (∫ p in W ×ˢ Set.univ, cellVol (N ω) p • p.1 ∂N ω) = _
    rw [← hproj,
      setIntegral_congr_set (ae_prod_univ_eq_prod (Set.compl_Ioi (a := (0 : ℝ)) ▸ hU) W)]
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_indicator hB]
    exact integral_congr_ae (.of_forall fun p ↦ by by_cases hp : p ∈ B <;> simp [u, hp])
  refine ⟨(hmecke.2.1.const_mul (volume.real W)⁻¹).congr hae_coord.symm, ?_⟩
  rw [integral_congr_ae hae_coord, integral_const_mul, hmecke.2.2]
  have hcell (p : EuclideanSpace ℝ (Fin d) × ℝ) (ω : Ω) :
      cellVol (N ω + Measure.dirac p) p = cellVol (N ω) p := by
    rw [cellVol_def, cellVol_def, laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]
  have heq_in (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      ∫ ω, u (p, N ω + Measure.dirac p) ∂P =
        B.indicator (fun p ↦ (∫ ω, cellVol (N ω) p ∂P) * p.1 j) p := by
    by_cases hp : p ∈ B
    · simp only [u, indicator_of_mem (mk_mem_prod hp (mem_univ _)), indicator_of_mem hp, hcell]
      exact integral_mul_const _ _
    · simp [u, hp]
  have hrhs1 : (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ∫ ω, u (p, N ω + Measure.dirac p) ∂P
        ∂((volume : Measure _).prod Fmeas)) =
      ∫ p in B, (∫ ω, cellVol (N ω) p ∂P) * p.1 j ∂((volume : Measure _).prod Fmeas) := by
    simp_rw [heq_in]; exact integral_indicator hB
  have hint_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (∫ ω, cellVol (N ω) p ∂P) * p.1 j) B ((volume : Measure _).prod Fmeas) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (∫ ω, cellVol (N ω) p ∂P) * p.1 j) =ᵐ[((volume : Measure _).prod Fmeas).restrict B]
        fun p ↦ ∫ ω, u (p, N ω + Measure.dirac p) ∂P := by
      filter_upwards [ae_restrict_mem hB] with p hp; rw [heq_in p, indicator_of_mem hp]
    exact (hint_mecke.integral_prod_left.integrableOn).congr_fun_ae heq.symm
  rw [hrhs1]
  have hfub : ∫ p in B, (∫ ω, cellVol (N ω) p ∂P) * p.1 j
        ∂((volume : Measure _).prod Fmeas) =
      ∫ x in W, ∫ h in Set.Ioi (0 : ℝ), (∫ ω, cellVol (N ω) (x, h) ∂P) * x j ∂Fmeas ∂volume := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
    rw [← Measure.prod_restrict]; exact integral_prod _ hint_prod
  rw [hfub]
  have hrow (x : EuclideanSpace ℝ (Fin d)) :
      ∫ h in Set.Ioi (0 : ℝ), (∫ ω, cellVol (N ω) (x, h) ∂P) * x j ∂Fmeas = x j := by
    rw [integral_mul_const, (mean_cell_volume1 hF0 hFpos hN x).2.2, one_mul]
  simp_rw [hrow]
  have hint_W : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x) W volume :=
    (continuousOn_id.integrableOn_compact hWb.isCompact_closure).mono_set subset_closure
  have hproj := (EuclideanSpace.proj j).integral_comp_comm hint_W
  rw [Convex.centroid_def, PiLp.smul_apply, smul_eq_mul]
  exact congrArg ((volume.real W)⁻¹ * ·) hproj

/-- `An W (N ω)` is `P`-integrable whenever `W` is bounded and Borel measurable (`1 ≤ d`). -/
theorem integrable_An {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) :
    Integrable (fun ω ↦ An W (N ω)) P := by
  have hsum : Integrable
      (fun ω ↦ ∑ j : Fin d, (An W (N ω) j) • EuclideanSpace.single j (1 : ℝ)) P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
      (An_coord_mecke hF0 hFpos hN hWm hWb j).1.smul_const _
  exact hsum.congr (.of_forall fun ω ↦ (eq_sum_smul_single (An W (N ω))).symm)

/-- The expectation of `An W (N ω)` equals the window centroid `Convex.centroid W`
(`main.tex:634–636`). -/
theorem integral_An_eq_centroid {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) :
    ∫ ω, An W (N ω) ∂P = Convex.centroid W := by
  have hint := integrable_An hF0 hFpos hN hWm hWb
  ext j
  have hproj := (EuclideanSpace.proj j).integral_comp_comm hint
  change (EuclideanSpace.proj j) (∫ ω, An W (N ω) ∂P) = Convex.centroid W j
  rw [← hproj]
  exact (An_coord_mecke hF0 hFpos hN hWm hWb j).2

end AnMean

section AnSimpleL2Bound

private lemma rpow_div_sub_algebra {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 0 < m) :
    (m⁻¹ * (m ^ (1 / (d : ℝ)))) ^ 2 * m = (m ^ (1 - 2 / (d : ℝ)))⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (m ^ (1 / (d : ℝ))) ^ 2 = m ^ (2 / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; congr 1; ring
  have h2 : m ^ (1 - 2 / (d : ℝ)) = m / m ^ (2 / (d : ℝ)) := by
    rw [Real.rpow_sub hm, Real.rpow_one]
  rw [mul_pow, h1, h2, inv_pow, inv_div]
  field_simp [hm.ne', (Real.rpow_pos_of_pos hm _).ne']

private lemma rpow_div_sq_algebra {m : ℝ} (hm : 0 < m) (d : ℕ) :
    (m⁻¹ * (m ^ (1 / (d : ℝ)))) ^ 2 * m ^ 2 = m ^ (2 / (d : ℝ)) := by
  have h1 : (m ^ (1 / (d : ℝ))) ^ 2 = m ^ (2 / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; congr 1; ring
  rw [mul_pow, h1, inv_pow]; field_simp [hm.ne']

/-- General `L²` upper bound `(28)`–`(36)` (`main.tex:721–748`) via bivariate Mecke,
Theorem 5 (`thm_integrated_second_moment`), and Lemma 9
(`ennreal_lemma_bound_product_cell_volumes`). -/
theorem an_simple_l2_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex.IsConvexBody W)
    (hvol : volume.real W = 1) (hc0 : Convex.centroid W = 0) :
    ∃ β₂ : ℝ, 0 < β₂ ∧ ∀ n : ℕ,
      MemLp (fun ω ↦ An (homotheticWindow W n) (N ω)) 2 P ∧
        ∫ ω, ‖An (homotheticWindow W n) (N ω)‖ ^ 2 ∂P ≤
          β₂ * Metric.diam W ^ 2 / ((n + 1 : ℝ) ^ (1 - 2 / (d : ℝ))) +
            4 * Metric.diam W ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  obtain ⟨β₂, hβ₂_pos, hβ₂⟩ := thm_integrated_second_moment hF0 hFpos hN (p := 2) (by norm_num)
  refine ⟨β₂, hβ₂_pos, fun n ↦ ?_⟩
  let Wn := homotheticWindow W n
  have hWn_body := isConvexBody_homotheticWindow hW n
  have hWn_m : MeasurableSet Wn := hWn_body.measurableSet
  have hWn_b : Bornology.IsBounded Wn := hWn_body.isBounded
  have hWn_vol : volume.real Wn = (n + 1 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using volumeReal_homotheticWindow hd hvol n
  have hWn_vol_enn : volume Wn = ENNReal.ofReal (n + 1 : ℝ) := by
    rw [← hWn_vol, Measure.real, ENNReal.ofReal_toReal hWn_body.volume_ne_top]
  let m : ℝ := (n + 1 : ℝ)
  have hm_pos : 0 < m := by positivity
  let Dn : ℝ := Metric.diam Wn
  have hDn_nn : 0 ≤ Dn := Metric.diam_nonneg
  have hDn_eq : Dn = m ^ (1 / (d : ℝ)) * Metric.diam W := by
    simpa [Dn, Wn, m, Nat.cast_add, Nat.cast_one] using diam_homotheticWindow W n
  let B := Wn ×ˢ Set.Ioi (0 : ℝ)
  have hB : MeasurableSet B := hWn_m.prod measurableSet_Ioi
  let f : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
    (B ×ˢ (univ : Set _)).indicator (fun t ↦ volume (Metric.laguerreCell t.2.support t.1))
  have hf_m : Measurable f :=
    ((measurable_volume_laguerreCell_support d).comp measurable_swap).indicator
      (hB.prod MeasurableSet.univ)
  let h : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
    fun q ↦ f (q.1, q.2.2) * f (q.2.1, q.2.2)
  have hh_m : Measurable h :=
    (hf_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
      (hf_m.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd)))
  have hmecke := hN.lintegral_lintegral_mecke hh_m
  have hlhs_sq (ω : Ω) : (∫⁻ p, ∫⁻ q, h (p, q, N ω) ∂N ω ∂N ω) =
      (∫⁻ p, f (p, N ω) ∂N ω) ^ 2 := by
    have hfp : Measurable fun p ↦ f (p, N ω) := hf_m.comp (measurable_id.prodMk measurable_const)
    dsimp only [h]; simp_rw [lintegral_const_mul _ hfp]; rw [lintegral_mul_const _ hfp, sq]
  simp_rw [hlhs_sq] at hmecke
  have hdiag : ∫⁻ p, ∫⁻ ω, h (p, p, N ω + Measure.dirac p) ∂P ∂((volume : Measure _).prod Fmeas) ≤
      ENNReal.ofReal (β₂ * m) := by
    have hinner (p : EuclideanSpace ℝ (Fin d) × ℝ) :
        ∫⁻ ω, h (p, p, N ω + Measure.dirac p) ∂P =
          B.indicator (fun q ↦ ∫⁻ ω, volume (Metric.laguerreCell (N ω).support q) ^ 2 ∂P) p := by
      by_cases hp : p ∈ B
      · simp only [h, f, indicator_of_mem (mk_mem_prod hp (mem_univ _)), indicator_of_mem hp]
        refine lintegral_congr fun ω ↦ ?_
        rw [laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self, sq]
      · simp [h, f, hp]
    simp_rw [hinner]
    have hm_sq : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∫⁻ ω, volume (Metric.laguerreCell (N ω).support p) ^ 2 ∂P :=
      (((measurable_volume_laguerreCell_support d).comp
        ((hN.measurable.comp measurable_snd).prodMk measurable_fst)).pow_const
          2).lintegral_prod_right'
    rw [lintegral_indicator hB, ← Measure.prod_restrict, lintegral_prod _ hm_sq.aemeasurable]
    calc ∫⁻ x in Wn, ∫⁻ h in Set.Ioi (0 : ℝ),
          ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ^ 2 ∂P ∂Fmeas ∂volume
        ≤ ∫⁻ _ in Wn, ENNReal.ofReal β₂ ∂volume :=
          setLIntegral_mono' hWn_m fun x _ ↦ (hβ₂ x).1
      _ = ENNReal.ofReal (β₂ * m) := by
          rw [setLIntegral_const, hWn_vol_enn, ← ENNReal.ofReal_mul hβ₂_pos.le]
  have hoff : ∫⁻ p₁, ∫⁻ p₂, ∫⁻ ω, h (p₁, p₂, N ω + Measure.dirac p₁ + Measure.dirac p₂) ∂P
        ∂((volume : Measure _).prod Fmeas) ∂((volume : Measure _).prod Fmeas) ≤
      ENNReal.ofReal (4 * m ^ 2) := by
    let G : (EuclideanSpace ℝ (Fin d) × ℝ) → (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
      fun p₁ p₂ ↦ ∫⁻ ω, volume (Metric.laguerreCell (N ω + Measure.dirac p₂).support p₁) *
        volume (Metric.laguerreCell (N ω + Measure.dirac p₁).support p₂) ∂P
    have hG_m : Measurable (Function.uncurry G) := by
      have hadd1 : Measurable fun q : ((EuclideanSpace ℝ (Fin d) × ℝ) ×
          (EuclideanSpace ℝ (Fin d) × ℝ)) × Ω ↦ N q.2 + Measure.dirac q.1.2 :=
        (hN.measurable.comp measurable_snd).add
          (Measure.measurable_dirac.comp (measurable_snd.comp measurable_fst))
      have hadd2 : Measurable fun q : ((EuclideanSpace ℝ (Fin d) × ℝ) ×
          (EuclideanSpace ℝ (Fin d) × ℝ)) × Ω ↦ N q.2 + Measure.dirac q.1.1 :=
        (hN.measurable.comp measurable_snd).add
          (Measure.measurable_dirac.comp (measurable_fst.comp measurable_fst))
      exact (((measurable_volume_laguerreCell_support d).comp
          (hadd1.prodMk (measurable_fst.comp measurable_fst))).mul
        ((measurable_volume_laguerreCell_support d).comp
          (hadd2.prodMk (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
    have hinner (p₁ p₂ : EuclideanSpace ℝ (Fin d) × ℝ) :
        ∫⁻ ω, h (p₁, p₂, N ω + Measure.dirac p₁ + Measure.dirac p₂) ∂P =
          B.indicator (fun q₁ ↦ B.indicator (fun q₂ ↦ G q₁ q₂) p₂) p₁ := by
      by_cases hp₁ : p₁ ∈ B <;> by_cases hp₂ : p₂ ∈ B
      · simp only [h, f, indicator_of_mem (mk_mem_prod hp₁ (mem_univ _)),
          indicator_of_mem (mk_mem_prod hp₂ (mem_univ _)),
          indicator_of_mem hp₁, indicator_of_mem hp₂]
        refine lintegral_congr fun ω ↦ ?_
        have h1 : Metric.laguerreCell (N ω + Measure.dirac p₁ + Measure.dirac p₂).support p₁ =
            Metric.laguerreCell (N ω + Measure.dirac p₂).support p₁ := by
          rw [add_right_comm (N ω) (Measure.dirac p₁) (Measure.dirac p₂),
            laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]
        have h2 : Metric.laguerreCell (N ω + Measure.dirac p₁ + Measure.dirac p₂).support p₂ =
            Metric.laguerreCell (N ω + Measure.dirac p₁).support p₂ := by
          rw [laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]
        rw [h1, h2]
      · simp [h, f, hp₁, hp₂]
      · simp [h, f, hp₁, hp₂]
      · simp [h, f, hp₁, hp₂]
    simp_rw [hinner]
    have hind_eq : ∫⁻ p₁, ∫⁻ p₂, B.indicator (fun q₁ ↦ B.indicator (fun q₂ ↦ G q₁ q₂) p₂) p₁
          ∂((volume : Measure _).prod Fmeas) ∂((volume : Measure _).prod Fmeas) =
        ∫⁻ p₁ in B, ∫⁻ p₂ in B, G p₁ p₂ ∂((volume : Measure _).prod Fmeas)
          ∂((volume : Measure _).prod Fmeas) := by
      have h_in (p₁ : EuclideanSpace ℝ (Fin d) × ℝ) :
          ∫⁻ p₂, B.indicator (fun q₁ ↦ B.indicator (fun q₂ ↦ G q₁ q₂) p₂) p₁
            ∂((volume : Measure _).prod Fmeas) =
            B.indicator (fun q₁ ↦ ∫⁻ p₂ in B, G q₁ p₂ ∂((volume : Measure _).prod Fmeas)) p₁ := by
        by_cases hp₁ : p₁ ∈ B
        · simp only [indicator_of_mem hp₁]; exact lintegral_indicator hB _
        · simp [hp₁]
      simp_rw [h_in]; exact lintegral_indicator hB _
    rw [hind_eq]
    have hprod_G : ∫⁻ p₁ in B, ∫⁻ p₂ in B, G p₁ p₂ ∂((volume : Measure _).prod Fmeas)
          ∂((volume : Measure _).prod Fmeas) =
        ∫⁻ x₁ in Wn, ∫⁻ x₂ in Wn, ∫⁻ h₁ in Set.Ioi (0 : ℝ), ∫⁻ h₂ in Set.Ioi (0 : ℝ),
          G (x₁, h₁) (x₂, h₂) ∂Fmeas ∂Fmeas ∂volume ∂volume := by
      have hm_outer : Measurable fun p₁ : EuclideanSpace ℝ (Fin d) × ℝ ↦
          ∫⁻ p₂ in B, G p₁ p₂ ∂((volume : Measure _).prod Fmeas) :=
        hG_m.lintegral_prod_right'
      rw [show ∫⁻ p₁ in B, ∫⁻ p₂ in B, G p₁ p₂ ∂((volume : Measure _).prod Fmeas)
            ∂((volume : Measure _).prod Fmeas) =
          ∫⁻ p₁, (∫⁻ p₂ in B, G p₁ p₂ ∂((volume : Measure _).prod Fmeas))
            ∂((volume.restrict Wn).prod (Fmeas.restrict (Set.Ioi 0))) from by
          rw [Measure.prod_restrict],
        lintegral_prod _ hm_outer.aemeasurable]
      have hrow_fub (x₁ : EuclideanSpace ℝ (Fin d)) (h₁ : ℝ) :
          ∫⁻ p₂ in B, G (x₁, h₁) p₂ ∂((volume : Measure _).prod Fmeas) =
            ∫⁻ x₂ in Wn, ∫⁻ h₂ in Set.Ioi (0 : ℝ), G (x₁, h₁) (x₂, h₂) ∂Fmeas ∂volume := by
        rw [← Measure.prod_restrict]
        exact lintegral_prod _ (hG_m.comp (measurable_const.prodMk measurable_id)).aemeasurable
      have hswap_x2 (x₁ : EuclideanSpace ℝ (Fin d)) :
          ∫⁻ h₁ in Set.Ioi (0 : ℝ), ∫⁻ x₂ in Wn, ∫⁻ h₂ in Set.Ioi (0 : ℝ),
            G (x₁, h₁) (x₂, h₂) ∂Fmeas ∂volume ∂Fmeas =
          ∫⁻ x₂ in Wn, ∫⁻ h₁ in Set.Ioi (0 : ℝ), ∫⁻ h₂ in Set.Ioi (0 : ℝ),
            G (x₁, h₁) (x₂, h₂) ∂Fmeas ∂Fmeas ∂volume := by
        have hm2 : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            ∫⁻ h₂ in Set.Ioi (0 : ℝ), G (x₁, q.1) (q.2, h₂) ∂Fmeas :=
          (hG_m.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
        exact lintegral_lintegral_swap hm2.aemeasurable
      refine (setLIntegral_congr_fun hWn_m fun x₁ _ ↦ ?_).trans
        (setLIntegral_congr_fun hWn_m fun x₁ _ ↦ hswap_x2 x₁)
      exact setLIntegral_congr_fun measurableSet_Ioi fun h₁ _ ↦ hrow_fub x₁ h₁
    rw [hprod_G]
    calc ∫⁻ x₁ in Wn, ∫⁻ x₂ in Wn, ∫⁻ h₁ in Set.Ioi (0 : ℝ), ∫⁻ h₂ in Set.Ioi (0 : ℝ),
          G (x₁, h₁) (x₂, h₂) ∂Fmeas ∂Fmeas ∂volume ∂volume
        ≤ ∫⁻ x₁ in Wn, ∫⁻ _x₂ in Wn, (4 : ℝ≥0∞) ∂volume ∂volume :=
          setLIntegral_mono' hWn_m fun x₁ _ ↦ setLIntegral_mono' hWn_m fun x₂ _ ↦
            ennreal_lemma_bound_product_cell_volumes hF0 hN x₁ x₂
      _ = ENNReal.ofReal (4 * m ^ 2) := by
          simp_rw [setLIntegral_const, hWn_vol_enn]
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hnorm_ae : ∀ᵐ ω ∂P, ‖An Wn (N ω)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((m⁻¹ * Dn) ^ 2) * (∫⁻ p, f (p, N ω) ∂N ω) ^ 2 := by
    filter_upwards [ae_measure_upperHalf_compl_eq_zero hF0 hN] with ω hU
    have hAn_enorm : ‖An Wn (N ω)‖ₑ ≤ ENNReal.ofReal (m⁻¹ * Dn) * ∫⁻ p, f (p, N ω) ∂N ω := by
      rw [An_def, hWn_vol, eNorm_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (inv_nonneg.mpr hm_pos.le),
        setIntegral_congr_set (ae_prod_univ_eq_prod (Set.compl_Ioi (a := (0 : ℝ)) ▸ hU) Wn),
        ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_const_mul' (ENNReal.ofReal Dn) _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator hB]
      refine lintegral_mono fun p ↦ ?_
      by_cases hp : p ∈ B
      · rw [indicator_of_mem hp]
        dsimp only [f]
        rw [indicator_of_mem (mk_mem_prod hp (mem_univ _)), eNorm_smul, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (cellVol_nonneg _ _), ← ofReal_norm, mul_comm (ENNReal.ofReal Dn)]
        refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal
          (norm_le_diam_of_mem_homotheticWindow hW hc0 n hp.1))
        rw [cellVol_def, Measure.real]; exact ENNReal.ofReal_toReal_le
      · simp [f, hp]
    calc ‖An Wn (N ω)‖ₑ ^ 2
        ≤ (ENNReal.ofReal (m⁻¹ * Dn) * ∫⁻ p, f (p, N ω) ∂N ω) ^ 2 := pow_le_pow_left' hAn_enorm 2
      _ = ENNReal.ofReal ((m⁻¹ * Dn) ^ 2) * (∫⁻ p, f (p, N ω) ∂N ω) ^ 2 := by
          rw [mul_pow, ← ENNReal.ofReal_pow (mul_nonneg (inv_nonneg.mpr hm_pos.le) hDn_nn)]
  let C : ℝ := β₂ * Metric.diam W ^ 2 / m ^ (1 - 2 / (d : ℝ)) +
    4 * Metric.diam W ^ 2 * m ^ (2 / (d : ℝ))
  have hC_nn : 0 ≤ C := by positivity
  have hlint_le : ∫⁻ ω, ‖An Wn (N ω)‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C := by
    calc ∫⁻ ω, ‖An Wn (N ω)‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal ((m⁻¹ * Dn) ^ 2) * (∫⁻ p, f (p, N ω) ∂N ω) ^ 2 ∂P :=
          lintegral_mono_ae hnorm_ae
      _ = ENNReal.ofReal ((m⁻¹ * Dn) ^ 2) *
          (∫⁻ p₁, ∫⁻ p₂, ∫⁻ ω, h (p₁, p₂, N ω + Measure.dirac p₁ + Measure.dirac p₂) ∂P
            ∂((volume : Measure _).prod Fmeas) ∂((volume : Measure _).prod Fmeas) +
            ∫⁻ p, ∫⁻ ω, h (p, p, N ω + Measure.dirac p) ∂P
            ∂((volume : Measure _).prod Fmeas)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmecke]
      _ ≤ ENNReal.ofReal ((m⁻¹ * Dn) ^ 2) *
          (ENNReal.ofReal (4 * m ^ 2) + ENNReal.ofReal (β₂ * m)) :=
          mul_le_mul_of_nonneg_left (add_le_add hoff hdiag) bot_le
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          rw [hDn_eq, ← mul_assoc, mul_pow, mul_add,
            show ((m⁻¹ * m ^ (1 / (d : ℝ))) ^ 2 * Metric.diam W ^ 2) * (4 * m ^ 2) =
              4 * Metric.diam W ^ 2 * ((m⁻¹ * m ^ (1 / (d : ℝ))) ^ 2 * m ^ 2) by ring,
            show ((m⁻¹ * m ^ (1 / (d : ℝ))) ^ 2 * Metric.diam W ^ 2) * (β₂ * m) =
              β₂ * Metric.diam W ^ 2 * ((m⁻¹ * m ^ (1 / (d : ℝ))) ^ 2 * m) by ring,
            rpow_div_sq_algebra hm_pos d, rpow_div_sub_algebra hd hm_pos]
          dsimp only [C]; ring
  have hmem : MemLp (fun ω ↦ An Wn (N ω)) 2 P := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (integrable_An hF0 hFpos hN hWn_m hWn_b).aestronglyMeasurable).mpr ?_
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  have hint_sq : Integrable (fun ω ↦ ‖An Wn (N ω)‖ ^ 2) P := hmem.integrable_norm_pow two_ne_zero
  rw [← ENNReal.ofReal_le_ofReal_iff hC_nn,
    ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
  have heq_enorm (ω : Ω) : ENNReal.ofReal (‖An Wn (N ω)‖ ^ 2) = ‖An Wn (N ω)‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simpa only [heq_enorm] using hlint_le

end AnSimpleL2Bound

end Papers.arxiv_2606_02065
end
