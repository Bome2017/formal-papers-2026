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

public import Papers.arxiv_2606_02065.CellVolumeBounds
public import TauCeti.Probability.PointProcess.Poisson.Independence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod

/-! # Moments of `p_F` and Pairwise Cell-Volume Product Bounds

Formalization of Lemma 2, first-moment symmetry of `p_F`, and Lemma 9 in `arXiv:2606.02065v1`:
- `pFENN_le_div_of_ne_zero`, `pF_le_div_of_ne_zero`: decay `p_F(y) ≤ (κ_d ‖y‖^d)⁻¹` for `y ≠ 0`.
- `lintegral_norm_pow_pFENN_lt_top`, `pF_moments_lemma`: Lemma 2, all polynomial moments of `p_F`.
- `integrable_smul_pF`, `integral_smul_pF_eq_zero`: first-moment integrability and symmetry.
- `ennreal_lemma_bound_product_cell_volumes`, `lemma_bound_product_cell_volumes`: unconditional
  Lemma 9 (`≤ 4`) for all `x₁, x₂ ∈ ℝ^d` and locally finite `Fmeas` on `(0, ∞)`.

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), §§3, 5, Appendix A
(lines 354–356, 381, 716–719, 993–1013, 1212–1266). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_02065

private lemma indicator_one_congr {α β : Type*} {s : Set α} {t : Set β} {a : α} {b : β}
    (h : a ∈ s ↔ b ∈ t) : s.indicator (fun _ ↦ (1 : ℝ≥0∞)) a = t.indicator (fun _ ↦ 1) b := by
  by_cases hb : b ∈ t
  · rw [indicator_of_mem (h.mpr hb), indicator_of_mem hb]
  · rw [indicator_of_notMem (mt h.mp hb), indicator_of_notMem hb]

section LemmaTwoMoments

private lemma lintegral_neg_log_Ioc :
    ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (-Real.log t) = 1 := by
  have hint : IntegrableOn (fun t : ℝ ↦ -Real.log t) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'.neg
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ -Real.log t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ neg_nonneg.mpr (Real.log_nonpos h.1.le h.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_neg,
    integral_log_from_zero]; norm_num

/-- Extended-nonnegative pointwise upper bound `pFENN d Fmeas y ≤ (κ_d ‖y‖^d)⁻¹` for `y ≠ 0`,
valid for any locally finite weight measure `Fmeas` (including atomic measures). -/
theorem pFENN_le_div_of_ne_zero {d : ℕ} (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    pFENN d Fmeas y ≤ (ENNReal.ofReal (unitBallVol d * ‖y‖ ^ d))⁻¹ := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let c : ℝ := unitBallVol d * ‖y‖ ^ d
  have hc : 0 < c := mul_pos (unitBallVol_pos d) (pow_pos hy_pos d)
  have hphi (h : ℝ) : radialPhi d Fmeas h ‖y‖ ≤
      ENNReal.ofReal (Real.exp (-c * cdfOfMeasure Fmeas h)) := by
    have h1 := radialPhi_le_exp_of_le (d := d) Fmeas (h := h) (r := ‖y‖) (z := h) (by simp)
    rw [add_sub_cancel_right, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy_pos.le,
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast] at h1
    refine h1.trans_eq ?_; congr 2; dsimp only [c]; ring
  let S : Set (ℝ × ℝ) := {q | q.2 ≤ Real.exp (-c * cdfOfMeasure Fmeas q.1)}
  let ind : ℝ → ℝ → ℝ≥0∞ := fun h t ↦ S.indicator (fun _ ↦ 1) (h, t)
  have hSm : MeasurableSet S := measurableSet_le measurable_snd
    ((measurable_const.mul (measurable_cdfOfMeasure Fmeas)).comp measurable_fst).exp
  have hlayer (h : ℝ) : ENNReal.ofReal (Real.exp (-c * cdfOfMeasure Fmeas h)) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ind h t := by
    have hexp_le : Real.exp (-c * cdfOfMeasure Fmeas h) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (cdfOfMeasure_nonneg Fmeas h))
    let T := {t : ℝ | t ≤ Real.exp (-c * cdfOfMeasure Fmeas h)}
    have hTm : MeasurableSet T := measurableSet_le measurable_id measurable_const
    simp_rw [show ∀ t, ind h t = T.indicator (fun _ ↦ 1) t from fun _ ↦ indicator_one_congr Iff.rfl]
    rw [lintegral_indicator hTm, setLIntegral_const, one_mul, Measure.restrict_apply hTm,
      show T ∩ Set.Ioc 0 1 = Set.Ioc 0 (Real.exp (-c * cdfOfMeasure Fmeas h)) by
        ext t; simp only [T, mem_inter_iff, mem_ofPred_eq, mem_Ioc]
        exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans hexp_le⟩⟩,
      Real.volume_Ioc, sub_zero]
  calc pFENN d Fmeas y
      = ∫⁻ h in Set.Ioi (0 : ℝ), radialPhi d Fmeas h ‖y‖ ∂Fmeas := pFENN_eq_lintegral_radialPhi ..
    _ ≤ ∫⁻ h in Set.Ioi (0 : ℝ), (∫⁻ t in Set.Ioc (0 : ℝ) 1, ind h t) ∂Fmeas :=
        setLIntegral_mono' measurableSet_Ioi fun h _ ↦ (hphi h).trans_eq (hlayer h)
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, (∫⁻ h in Set.Ioi (0 : ℝ), ind h t ∂Fmeas) :=
        lintegral_lintegral_swap (f := ind) (measurable_const.indicator hSm).aemeasurable
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (-Real.log t / c) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        let U := {h : ℝ | cdfOfMeasure Fmeas h ≤ -Real.log t / c}
        have hUm : MeasurableSet U :=
          measurableSet_le (measurable_cdfOfMeasure Fmeas) measurable_const
        simp_rw [show ∀ h, ind h t = U.indicator (fun _ ↦ 1) h from fun _ ↦
          indicator_one_congr <| by
            simp only [S, U, mem_ofPred_eq]; rw [← Real.log_le_iff_le_exp ht.1, le_div_iff₀ hc]
            constructor <;> intro h' <;> linarith]
        rw [lintegral_indicator hUm, setLIntegral_const, one_mul, Measure.restrict_apply hUm,
          Set.inter_comm]
        exact measure_cdfOfMeasure_le_le Fmeas (-Real.log t / c)
    _ = (ENNReal.ofReal c)⁻¹ := by
        rw [setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
            rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)],
          lintegral_const_mul _ (by fun_prop), lintegral_neg_log_Ioc, mul_one,
          ENNReal.ofReal_inv_of_pos hc]

/-- Real-valued pointwise upper bound `pF d Fmeas y ≤ (κ_d ‖y‖^d)⁻¹` for `y ≠ 0`
(`main.tex:355`, Lemma 2 part 1). -/
theorem pF_le_div_of_ne_zero {d : ℕ} (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    pF d Fmeas y ≤ (unitBallVol d * ‖y‖ ^ d)⁻¹ := by
  have hc : 0 < unitBallVol d * ‖y‖ ^ d :=
    mul_pos (unitBallVol_pos d) (pow_pos (norm_pos_iff.mpr hy) d)
  rw [pF_def, ← ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), ENNReal.ofReal_inv_of_pos hc]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hc))
    (pFENN_le_div_of_ne_zero Fmeas hy)

/-- Finiteness of arbitrary natural-number radial moments `∫⁻ y, ‖y‖^q * pFENN d Fmeas y < ∞`. -/
theorem lintegral_norm_pow_pFENN_lt_top {d : ℕ} [NeZero d] {Fmeas : Measure ℝ}
    [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0) (q : ℕ) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖y‖ ^ q) * pFENN d Fmeas y < ∞ := by
  by_cases hFpos : Fmeas (Set.Ioi 0) = 0
  · simp [pFENN_eq_lintegral_radialPhi, Measure.restrict_eq_zero.mpr hFpos]
  · let p : ℕ := q + 2
    have hq_le : q ≤ (p - 1) * d :=
      (Nat.le_succ q).trans (by simpa [p] using Nat.mul_le_mul_left (q + 1) (NeZero.pos d))
    have hpt (y : EuclideanSpace ℝ (Fin d)) : ENNReal.ofReal (‖y‖ ^ q) * pFENN d Fmeas y ≤
        pFENN d Fmeas y + ENNReal.ofReal (‖y‖ ^ ((p - 1) * d)) * pFENN d Fmeas y := by
      have hreal : ‖y‖ ^ q ≤ 1 + ‖y‖ ^ ((p - 1) * d) := by
        rcases le_total ‖y‖ 1 with hle | hge
        · linarith [pow_le_one₀ (norm_nonneg y) hle (n := q),
            pow_nonneg (norm_nonneg y) ((p - 1) * d)]
        · linarith [pow_le_pow_right₀ hge hq_le]
      refine (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hreal) zero_le).trans_eq ?_
      rw [ENNReal.ofReal_add zero_le_one (pow_nonneg (norm_nonneg y) _),
        ENNReal.ofReal_one, add_mul, one_mul]
    exact (lintegral_mono hpt).trans_lt <| by
      rw [lintegral_add_left (measurable_pFENN d Fmeas), integral_pFENN_eq_one Fmeas hF0 hFpos]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.one_lt_top, lintegral_norm_pow_mul_pFENN_lt_top hF0 hFpos (by omega)⟩

/-- Lemma 2 (`main.tex:354–356`): pointwise decay of `p_F` away from `0` and finiteness of all
polynomial moments `∫ ‖y‖^q p_F(y) dy` (`q : ℕ`). -/
theorem pF_moments_lemma {d : ℕ} [NeZero d] {Fmeas : Measure ℝ}
    [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0) :
    (∀ y : EuclideanSpace ℝ (Fin d), y ≠ 0 → pF d Fmeas y ≤ (unitBallVol d * ‖y‖ ^ d)⁻¹) ∧
    (∀ q : ℕ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ q * pF d Fmeas y) volume) := by
  refine ⟨fun _ hy ↦ pF_le_div_of_ne_zero Fmeas hy, fun q ↦ ?_⟩
  obtain ⟨_, hint, _⟩ := ae_integrable_toReal_of_lintegral_lt_top
    ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖y‖ ^ q)).mul (measurable_pFENN d Fmeas))
    (lintegral_norm_pow_pFENN_lt_top hF0 q)
  exact hint.congr (.of_forall fun y ↦ by
    simp only [Pi.mul_apply, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg y) q), pF_def])

/-- Integrability of the first-moment vector integrand `y ↦ p_F(y) • y`. -/
theorem integrable_smul_pF {d : ℕ} [NeZero d] {Fmeas : Measure ℝ}
    [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ pF d Fmeas y • y) volume :=
  ((pF_moments_lemma (d := d) hF0).2 1).mono'
    ((measurable_pF d Fmeas).smul measurable_id).aestronglyMeasurable <| .of_forall fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pF_nonneg d Fmeas y), pow_one, mul_comm]

/-- First-moment symmetry `∫ y, p_F(y) • y = 0` (`main.tex:381`). -/
theorem integral_smul_pF_eq_zero {d : ℕ} (Fmeas : Measure ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin d), pF d Fmeas y • y = 0 := by
  have hneg : ∫ y : EuclideanSpace ℝ (Fin d), pF d Fmeas y • y =
      -(∫ y : EuclideanSpace ℝ (Fin d), pF d Fmeas y • y) :=
    (integral_neg_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦ pF d Fmeas y • y) volume).symm.trans
      ((integral_congr_ae (.of_forall fun y ↦ by rw [pF_neg, smul_neg])).trans (integral_neg _))
  have h2 : (2 : ℝ) • ∫ y : EuclideanSpace ℝ (Fin d), pF d Fmeas y • y = 0 := by
    rw [two_smul, ← add_neg_cancel (∫ y, pF d Fmeas y • y)]; exact congrArg (_ + ·) hneg
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end LemmaTwoMoments

section LemmaNineProductBounds

private lemma isFiniteMeasureOnCompacts_smul_half (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] : IsFiniteMeasureOnCompacts ((2⁻¹ : ℝ≥0∞) • Fmeas) :=
  ⟨fun _ hK ↦ by
    simp only [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by norm_num) hK.measure_lt_top⟩

private lemma smul_two_half_eq (Fmeas : Measure ℝ) :
    Fmeas = (2 : ℝ≥0∞) • ((2⁻¹ : ℝ≥0∞) • Fmeas) := by
  ext s _; simp only [smul_apply, smul_eq_mul, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel two_ne_zero (by norm_num), one_mul]

private lemma measurable_measure_restrict {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable fun μ : Measure X ↦ μ.restrict s :=
  Measure.measurable_of_measurable_coe _ fun t ht ↦ by
    simp_rw [Measure.restrict_apply ht]; exact Measure.measurable_coe (ht.inter hs)

private lemma support_restrict_subset {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : Set X) : (μ.restrict s).support ⊆ μ.support :=
  fun _ hx ↦ hx.mono fun u hu ↦ lt_of_lt_of_le hu (Measure.restrict_apply_le s u)

private lemma laguerreCell_empty_of_lt {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)} {h₁ h₂ : ℝ}
    (hmem : (x, h₂) ∈ S) (hlt : h₂ < h₁) : Metric.laguerreCell S (x, h₁) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro y hy
  have hle := Metric.mem_laguerreCell_iff.mp hy (x, h₂) hmem
  simp only [Metric.laguerreWeightPower_apply] at hle; linarith

private lemma volume_hyperplane_eq_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (c : ℝ) : volume {z : EuclideanSpace ℝ (Fin d) | 2 * ⟪z, v⟫ = c} = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hK_ne : K ≠ ⊤ := fun htop ↦
    hv (by simpa [K] using (htop.symm ▸ Submodule.mem_top : v ∈ K))
  let z₀ : EuclideanSpace ℝ (Fin d) := (c / (2 * ‖v‖ ^ 2)) • v
  have hz₀ : 2 * ⟪z₀, v⟫ = c := by
    dsimp only [z₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv; field_simp [hv_ne]
  rw [show {z : EuclideanSpace ℝ (Fin d) | 2 * ⟪z, v⟫ = c} = (fun z ↦ z - z₀) ⁻¹' (K : Set _) by
      ext z; simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, K, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      rw [inner_sub_right, real_inner_comm v z, real_inner_comm z₀ v]
      constructor <;> intro h <;> linarith,
    (measurePreserving_sub_right volume z₀).measure_preimage
      K.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet,
    Measure.addHaar_submodule volume K hK_ne]

private lemma volume_ball_le_two_mul_inter_openLaguerreHalfSpace {d : ℕ}
    {x₁ x₂ y : EuclideanSpace ℝ (Fin d)} (hne : x₁ ≠ x₂) {h₁ h₂ ρ : ℝ}
    (hy : y ∈ Metric.laguerreHalfSpace (x₁, h₁) (x₂, h₂)) :
    volume (Metric.ball y ρ) ≤
      2 * volume (Metric.openLaguerreHalfSpace (x₁, h₁) (x₂, h₂) ∩ Metric.ball y ρ) := by
  let H₁' := Metric.openLaguerreHalfSpace (x₁, h₁) (x₂, h₂)
  let c : ℝ := ‖x₂‖ ^ 2 - ‖x₁‖ ^ 2 + h₂ - h₁
  let σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ (2 : ℝ) • y - z
  have hσ_mp : MeasurePreserving σ volume volume := by
    rw [show σ = (fun z ↦ (2 : ℝ) • y + z) ∘ (fun z ↦ -z) by ext z; simp [σ, sub_eq_add_neg]]
    exact (measurePreserving_add_left volume ((2 : ℝ) • y)).comp (Measure.measurePreserving_neg _)
  have hsub : Metric.ball y ρ ⊆
      (H₁' ∩ Metric.ball y ρ) ∪ {z | 2 * ⟪z, x₂ - x₁⟫ = c} ∪ σ ⁻¹' (H₁' ∩ Metric.ball y ρ) := by
    intro z hz
    rcases lt_trichotomy (2 * ⟪z, x₂ - x₁⟫) c with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨by simpa [H₁', Metric.mem_openLaguerreHalfSpace_iff, c] using hlt, hz⟩)
    · exact Or.inl (Or.inr heq)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [Metric.mem_openLaguerreHalfSpace_iff]
        have hy' : 2 * ⟪y, x₂ - x₁⟫ ≤ c := by simpa [Metric.mem_laguerreHalfSpace_iff, c] using hy
        dsimp only [σ]; rw [inner_sub_left, real_inner_smul_left]; linarith
      · rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        rw [show σ z - y = -(z - y) by dsimp only [σ]; rw [two_smul]; abel, norm_neg]; exact hz
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans <|
    (add_le_add (measure_union_le _ _) le_rfl).trans_eq <| by
      rw [volume_hyperplane_eq_zero (sub_ne_zero.mpr hne.symm) c, add_zero,
        hσ_mp.measure_preimage
          ((Metric.isOpen_openLaguerreHalfSpace _ _).measurableSet.inter
            measurableSet_ball).nullMeasurableSet, two_mul]

private lemma volume_laguerreHalfSpace_eq_top {d : ℕ} [NeZero d]
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hne : x₁ ≠ x₂) (h₁ h₂ : ℝ) :
    volume (Metric.laguerreHalfSpace (x₁, h₁) (x₂, h₂)) = ∞ := by
  have hv_ne : ‖x₂ - x₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  let y : EuclideanSpace ℝ (Fin d) :=
    ((‖x₂‖ ^ 2 - ‖x₁‖ ^ 2 + h₂ - h₁) / (2 * ‖x₂ - x₁‖ ^ 2)) • (x₂ - x₁)
  have hy : y ∈ Metric.laguerreHalfSpace (x₁, h₁) (x₂, h₂) := by
    rw [Metric.mem_laguerreHalfSpace_iff]; dsimp only [y]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; exact le_of_eq (by field_simp [hv_ne])
  by_contra hlt
  have hfin : 2 * volume (Metric.laguerreHalfSpace (x₁, h₁) (x₂, h₂)) < ∞ :=
    ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr hlt)
  let M : ℝ := (2 * volume (Metric.laguerreHalfSpace (x₁, h₁) (x₂, h₂))).toReal
  let R : ℝ := max 1 ((M + 1) / unitBallVol d)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hto := ENNReal.toReal_mono hfin.ne <|
    (volume_ball_eq_unitBallVol y (by linarith)).symm.le.trans <|
      (volume_ball_le_two_mul_inter_openLaguerreHalfSpace hne hy).trans <|
      mul_le_mul_of_nonneg_left (measure_mono fun _ hz ↦
        Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
          (Metric.laguerreWeightPower_lt_laguerreWeightPower_iff_mem_openLaguerreHalfSpace.mpr
            hz.1).le) zero_le
  rw [ENNReal.toReal_ofReal (mul_nonneg (unitBallVol_pos d).le (pow_nonneg (by linarith) d))] at hto
  have h1 := (div_le_iff₀ (unitBallVol_pos d)).mp (le_max_right 1 ((M + 1) / unitBallVol d))
  have h2 : unitBallVol d * R ≤ unitBallVol d * R ^ d := mul_le_mul_of_nonneg_left
    ((pow_one R).symm.le.trans (pow_le_pow_right₀ hR1 (NeZero.pos d))) (unitBallVol_pos d).le
  linarith

private lemma kernInt_smul (d : ℕ) (Fmeas : Measure ℝ) (a : ℝ≥0∞) (h r : ℝ) :
    kernInt d (a • Fmeas) h r = a * kernInt d Fmeas h r := by
  simp only [kernInt_def, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_radialPhi_half_eq_two {d : ℕ} [NeZero d] {Fmeas : Measure ℝ}
    [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) :
    ∫⁻ h in Set.Ioi (0 : ℝ),
        (∫⁻ u : EuclideanSpace ℝ (Fin d), radialPhi d ((2⁻¹ : ℝ≥0∞) • Fmeas) h ‖u‖) ∂Fmeas = 2 := by
  let Ftilde : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Fmeas
  have := isFiniteMeasureOnCompacts_smul_half Fmeas
  have hFtpos : Ftilde (Set.Ioi 0) ≠ 0 := by
    simp only [Ftilde, smul_apply, smul_eq_mul, mul_ne_zero_iff]; exact ⟨by norm_num, hFpos⟩
  have hrest : Fmeas.restrict (Set.Ioi (0 : ℝ)) =
      (2 : ℝ≥0∞) • Ftilde.restrict (Set.Ioi (0 : ℝ)) := by
    conv_lhs => rw [smul_two_half_eq Fmeas, Measure.restrict_smul]
  rw [hrest, lintegral_smul_measure, smul_eq_mul,
    lintegral_lintegral_swap (measurable_radialPhi_of d Ftilde measurable_fst
      (measurable_norm.comp measurable_snd)).aemeasurable,
    show (∫⁻ u : EuclideanSpace ℝ (Fin d),
        ∫⁻ h in Set.Ioi (0 : ℝ), radialPhi d Ftilde h ‖u‖ ∂Ftilde) =
      ∫⁻ u : EuclideanSpace ℝ (Fin d), pFENN d Ftilde u from
      lintegral_congr fun u ↦ (pFENN_eq_lintegral_radialPhi d Ftilde u).symm,
    integral_pFENN_eq_one Ftilde (by simp [Ftilde, hF0]) hFtpos, mul_one]

private lemma measurable_volume_laguerreCell_inter {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × ℝ) (H : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      volume (Metric.laguerreCell μ.support p ∩ H) := by
  let S := {q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
    q.2 ∈ Metric.laguerreCell q.1.support p}
  rw [show (fun μ ↦ volume (Metric.laguerreCell μ.support p ∩ H)) =
      fun μ ↦ ∫⁻ y in H, S.indicator (fun _ ↦ 1) (μ, y) by
    ext μ; simp_rw [show ∀ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ, y) =
      (Metric.laguerreCell μ.support p).indicator (fun _ ↦ 1) y from
      fun _ ↦ indicator_one_congr Iff.rfl]
    rw [lintegral_indicator (Metric.measurableSet_laguerreCell _ _), setLIntegral_const, one_mul,
      Measure.restrict_apply (Metric.measurableSet_laguerreCell _ _)]]
  exact (measurable_const.indicator
    (measurableSet_mem_laguerreCell_support_pair p)).lintegral_prod_right'

private lemma laguerreCell_add_dirac_subset_inter_halfSpace {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (p q : EuclideanSpace ℝ (Fin d) × ℝ)
    (Hhat : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Metric.laguerreCell (μ + Measure.dirac q).support p ⊆
      Metric.laguerreCell (μ.restrict Hhat).support p ∩ Metric.laguerreHalfSpace p q := by
  intro y hy; rw [laguerreCell_support_add_dirac] at hy
  exact ⟨Metric.laguerreCell_antitone p
      ((support_restrict_subset μ Hhat).trans (Set.subset_insert _ _)) hy,
    Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
      (Metric.mem_laguerreCell_iff.mp hy q (Set.mem_insert _ _))⟩

private lemma lintegral_cell_inter_halfSpace_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hne : x₁ ≠ x₂) (h₁ h₂ : ℝ) :
    ∫⁻ ω, volume (Metric.laguerreCell
        ((N ω).restrict (Metric.openLaguerreHalfSpace (x₁, h₁) (x₂, h₂) ×ˢ Set.Ioi (0 : ℝ))).support
        (x₁, h₁) ∩ Metric.laguerreHalfSpace (x₁, h₁) (x₂, h₂)) ∂P ≤
      ∫⁻ u : EuclideanSpace ℝ (Fin d), radialPhi d ((2⁻¹ : ℝ≥0∞) • Fmeas) h₁ ‖u‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let H₁ := Metric.laguerreHalfSpace (x₁, h₁) (x₂, h₂)
  let H₁' := Metric.openLaguerreHalfSpace (x₁, h₁) (x₂, h₂)
  let Hhat₁ : Set (E × ℝ) := H₁' ×ˢ Set.Ioi (0 : ℝ)
  have hH₁m : MeasurableSet H₁ := (Metric.isClosed_laguerreHalfSpace _ _).measurableSet
  have hHhat₁m : MeasurableSet Hhat₁ :=
    (Metric.isOpen_openLaguerreHalfSpace _ _).measurableSet.prod measurableSet_Ioi
  have hN₁m : Measurable fun ω ↦ (N ω).restrict Hhat₁ :=
    (measurable_measure_restrict hHhat₁m).comp hN.measurable
  let S : Set (Ω × E) := {q | q.2 ∈ Metric.laguerreCell ((N q.1).restrict Hhat₁).support (x₁, h₁)}
  have hSm : MeasurableSet S := (measurableSet_mem_laguerreCell_support_pair (x₁, h₁)).preimage
    ((hN₁m.comp measurable_fst).prodMk measurable_snd)
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hton : ∫⁻ ω, volume (Metric.laguerreCell ((N ω).restrict Hhat₁).support (x₁, h₁) ∩ H₁) ∂P =
      ∫⁻ y in H₁, P {ω | y ∈ Metric.laguerreCell ((N ω).restrict Hhat₁).support (x₁, h₁)} := by
    rw [show (fun ω ↦ volume (Metric.laguerreCell ((N ω).restrict Hhat₁).support (x₁, h₁) ∩ H₁)) =
        fun ω ↦ ∫⁻ y in H₁, S.indicator (fun _ ↦ 1) (ω, y) by
      ext ω; simp_rw [show ∀ y : E, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, y) =
        (Metric.laguerreCell ((N ω).restrict Hhat₁).support (x₁, h₁)).indicator (fun _ ↦ 1) y from
        fun _ ↦ indicator_one_congr Iff.rfl]
      rw [lintegral_indicator (Metric.measurableSet_laguerreCell _ _), setLIntegral_const, one_mul,
        Measure.restrict_apply (Metric.measurableSet_laguerreCell _ _)],
      lintegral_lintegral_swap (f := fun ω y ↦ S.indicator (fun _ ↦ 1) (ω, y))
        (measurable_const.indicator hSm).aemeasurable]
    refine setLIntegral_congr_fun hH₁m fun y _ ↦ ?_
    let W := {ω | y ∈ Metric.laguerreCell ((N ω).restrict Hhat₁).support (x₁, h₁)}
    have hWm : MeasurableSet W :=
      (measurableSet_mem_laguerreCell_support_pair (x₁, h₁)).preimage (hN₁m.prodMk measurable_const)
    simp_rw [show ∀ ω, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, y) = W.indicator (fun _ ↦ 1) ω from
      fun _ ↦ indicator_one_congr Iff.rfl]
    rw [lintegral_indicator hWm, setLIntegral_const, one_mul]
  have hpt (y : E) (hy : y ∈ H₁) :
      P {ω | y ∈ Metric.laguerreCell ((N ω).restrict Hhat₁).support (x₁, h₁)} ≤
        radialPhi d ((2⁻¹ : ℝ≥0∞) • Fmeas) h₁ ‖y - x₁‖ := by
    let Ay : Set (E × ℝ) :=
      {q | Metric.laguerreWeightPower y q < Metric.laguerreWeightPower y (x₁, h₁)}
    have hAy_open : IsOpen Ay := isOpen_lt
      (((continuous_const.sub continuous_fst).norm.pow 2).add continuous_snd) continuous_const
    have hEym : MeasurableSet (Ay ∩ Hhat₁) := hAy_open.measurableSet.inter hHhat₁m
    rw [show {ω | y ∈ Metric.laguerreCell ((N ω).restrict Hhat₁).support (x₁, h₁)} =
        {ω | N ω (Ay ∩ Hhat₁) = 0} by
        ext ω
        change y ∈ Metric.laguerreCell ((N ω).restrict Hhat₁).support (x₁, h₁) ↔
          N ω (Ay ∩ Hhat₁) = 0
        rw [mem_laguerreCell_support_iff_measure_zero,
          Measure.restrict_apply hAy_open.measurableSet],
      ← Measure.voidProb_def, hN.voidProb_eq hEym, radialPhi_def, kernInt_smul]
    refine ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg ?_)
    rw [Measure.prod_apply_symm hEym, ← mul_assoc, mul_comm (ENNReal.ofReal (unitBallVol d)),
      mul_assoc, kernInt_def, ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioc 0 (‖y - x₁‖ ^ 2 + h₁)
    · rw [indicator_of_mem ht]
      rcases lt_or_eq_of_le ht.2 with hlt | heq
      · let ρ : ℝ := Real.sqrt (‖y - x₁‖ ^ 2 + h₁ - t)
        rw [show (fun z : E ↦ (z, t)) ⁻¹' (Ay ∩ Hhat₁) = H₁' ∩ Metric.ball y ρ by
          ext z; simp only [mem_preimage, mem_inter_iff, Ay, Hhat₁, mem_ofPred_eq, mem_prod,
            Metric.laguerreWeightPower_apply, Metric.mem_ball, dist_eq_norm, ρ]
          rw [norm_sub_rev z y, Real.lt_sqrt (norm_nonneg _)]
          exact ⟨fun ⟨_, hz, _⟩ ↦ ⟨hz, by linarith⟩, fun ⟨hz, _⟩ ↦ ⟨by linarith, hz, ht.1⟩⟩]
        have hmul := mul_le_mul_of_nonneg_left
          (volume_ball_le_two_mul_inter_openLaguerreHalfSpace (h₁ := h₁) (h₂ := h₂) (ρ := ρ) hne hy)
          (zero_le (a := (2⁻¹ : ℝ≥0∞)))
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_mul] at hmul
        refine le_trans ?_ hmul
        rw [volume_ball_eq_unitBallVol y (Real.sqrt_nonneg _), show ρ ^ d =
            (‖y - x₁‖ ^ 2 + h₁ - t) ^ ((d : ℝ) / 2) by
          dsimp only [ρ]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hlt).le]
          congr 1; ring, ENNReal.ofReal_mul (unitBallVol_pos d).le]
      · have : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
        rw [heq, sub_self, Real.zero_rpow (by positivity), ENNReal.ofReal_zero, mul_zero, mul_zero]
        exact zero_le
    · rw [indicator_of_notMem ht]; exact zero_le
  exact hton.le.trans <| (setLIntegral_mono' hH₁m hpt).trans <|
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq <|
      (measurePreserving_sub_right (volume : Measure E) x₁).lintegral_comp_emb
        (MeasurableEquiv.subRight x₁).measurableEmbedding
        (fun u : E ↦ radialPhi d ((2⁻¹ : ℝ≥0∞) • Fmeas) h₁ ‖u‖)

private lemma ennreal_bound_product_ne {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hne : x₁ ≠ x₂) :
    ∫⁻ h₁ in Set.Ioi (0 : ℝ), ∫⁻ h₂ in Set.Ioi (0 : ℝ),
      ∫⁻ ω, volume (Metric.laguerreCell (N ω + Measure.dirac (x₂, h₂)).support (x₁, h₁)) *
        volume (Metric.laguerreCell (N ω + Measure.dirac (x₁, h₁)).support (x₂, h₂))
        ∂P ∂Fmeas ∂Fmeas ≤ 4 := by
  have := isFiniteMeasureOnCompacts_smul_half Fmeas
  let G (h : ℝ) : ℝ≥0∞ :=
    ∫⁻ u : EuclideanSpace ℝ (Fin d), radialPhi d ((2⁻¹ : ℝ≥0∞) • Fmeas) h ‖u‖
  have hGm : Measurable G := (measurable_radialPhi_of d ((2⁻¹ : ℝ≥0∞) • Fmeas) measurable_fst
    (measurable_norm.comp measurable_snd)).lintegral_prod_right'
  have hinner (h₁ h₂ : ℝ) :
      ∫⁻ ω, volume (Metric.laguerreCell (N ω + Measure.dirac (x₂, h₂)).support (x₁, h₁)) *
        volume (Metric.laguerreCell (N ω + Measure.dirac (x₁, h₁)).support (x₂, h₂)) ∂P ≤
        G h₁ * G h₂ := by
    let Hhat₁ := Metric.openLaguerreHalfSpace (x₁, h₁) (x₂, h₂) ×ˢ Set.Ioi (0 : ℝ)
    let Hhat₂ := Metric.openLaguerreHalfSpace (x₂, h₂) (x₁, h₁) ×ˢ Set.Ioi (0 : ℝ)
    have hH₁m : MeasurableSet Hhat₁ :=
      (Metric.isOpen_openLaguerreHalfSpace _ _).measurableSet.prod measurableSet_Ioi
    have hH₂m : MeasurableSet Hhat₂ :=
      (Metric.isOpen_openLaguerreHalfSpace _ _).measurableSet.prod measurableSet_Ioi
    have hdisj : Disjoint Hhat₁ Hhat₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm
      (Metric.laguerreWeightPower_lt_laguerreWeightPower_iff_mem_openLaguerreHalfSpace.mpr h1.1)
      (Metric.laguerreWeightPower_lt_laguerreWeightPower_iff_mem_openLaguerreHalfSpace.mpr h2.1)
    have hf₁m := measurable_volume_laguerreCell_inter (x₁, h₁)
      (Metric.laguerreHalfSpace (x₁, h₁) (x₂, h₂))
    have hf₂m := measurable_volume_laguerreCell_inter (x₂, h₂)
      (Metric.laguerreHalfSpace (x₂, h₂) (x₁, h₁))
    refine (lintegral_mono fun ω ↦ mul_le_mul'
        (measure_mono (laguerreCell_add_dirac_subset_inter_halfSpace (N ω) _ _ Hhat₁))
        (measure_mono (laguerreCell_add_dirac_subset_inter_halfSpace (N ω) _ _ Hhat₂))).trans ?_
    exact (ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (hf₁m.comp ((measurable_measure_restrict hH₁m).comp hN.measurable)).aemeasurable
      (hf₂m.comp ((measurable_measure_restrict hH₂m).comp hN.measurable)).aemeasurable
      ((hN.indepFun_restrict hH₁m hH₂m hdisj).comp hf₁m hf₂m)).le.trans <|
      mul_le_mul' (lintegral_cell_inter_halfSpace_le hN hne h₁ h₂)
        (lintegral_cell_inter_halfSpace_le hN hne.symm h₂ h₁)
  exact (setLIntegral_mono' measurableSet_Ioi fun h₁ _ ↦
      setLIntegral_mono' measurableSet_Ioi fun h₂ _ ↦ hinner h₁ h₂).trans_eq <| by
    simp_rw [lintegral_const_mul _ hGm, lintegral_mul_const _ hGm]
    rw [lintegral_radialPhi_half_eq_two hF0 hFpos]; norm_num

private lemma mul_expNeg_le_expNeg_half (x : ℝ≥0∞) :
    x * (ENNReal.expNeg x : ℝ≥0∞) ≤ (ENNReal.expNeg (2⁻¹ * x) : ℝ≥0∞) := by
  induction x using ENNReal.recTopCoe with
  | top => simp only [ENNReal.expNeg_top, ENNReal.coe_zero, mul_zero, zero_le]
  | coe a =>
    have h2u : (a : ℝ) ≤ Real.exp ((a : ℝ) / 2) := by
      have h2 := mul_le_mul Real.exp_one_gt_two.le
        (show (a : ℝ) / 2 ≤ Real.exp ((a : ℝ) / 2 - 1) by
          linarith [Real.add_one_le_exp ((a : ℝ) / 2 - 1)]) (by positivity) (Real.exp_pos _).le
      rw [← Real.exp_add, show (1 : ℝ) + ((a : ℝ) / 2 - 1) = (a : ℝ) / 2 by ring] at h2; linarith
    rw [show (2⁻¹ : ℝ≥0∞) * (a : ℝ≥0∞) = ENNReal.ofReal ((a : ℝ) / 2) by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal],
      ofReal_exp_neg (by positivity), ← ENNReal.ofReal_coe_nnreal (p := a),
      ofReal_exp_neg a.coe_nonneg, ← ENNReal.ofReal_mul a.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_right h2u (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)

private lemma ennreal_bound_product_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ h₁ in Set.Ioi (0 : ℝ), ∫⁻ h₂ in Set.Ioi (0 : ℝ),
      ∫⁻ ω, volume (Metric.laguerreCell (N ω + Measure.dirac (x, h₂)).support (x, h₁)) *
        volume (Metric.laguerreCell (N ω + Measure.dirac (x, h₁)).support (x, h₂))
        ∂P ∂Fmeas ∂Fmeas ≤ 4 := by
  let Ftilde : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Fmeas
  have := isFiniteMeasureOnCompacts_smul_half Fmeas
  have hFt0 : Ftilde (Set.Iic 0) = 0 := by simp [Ftilde, hF0]
  have hdiag (h₁ : ℝ) (hh₁ : h₁ ∈ Set.Ioi (0 : ℝ)) :
      ∫⁻ h₂ in Set.Ioi (0 : ℝ),
        ∫⁻ ω, volume (Metric.laguerreCell (N ω + Measure.dirac (x, h₂)).support (x, h₁)) *
          volume (Metric.laguerreCell (N ω + Measure.dirac (x, h₁)).support (x, h₂)) ∂P ∂Fmeas =
        Fmeas {h₁} * ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h₁)) ^ 2 ∂P := by
    rw [show (fun h₂ : ℝ ↦
        ∫⁻ ω, volume (Metric.laguerreCell (N ω + Measure.dirac (x, h₂)).support (x, h₁)) *
          volume (Metric.laguerreCell (N ω + Measure.dirac (x, h₁)).support (x, h₂)) ∂P) =
        ({h₁} : Set ℝ).indicator
          (fun _ ↦ ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h₁)) ^ 2 ∂P) by
      ext h₂; by_cases heq : h₂ = h₁
      · subst heq; rw [indicator_of_mem (Set.mem_singleton h₂)]
        exact lintegral_congr fun ω ↦ by
          rw [laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self, sq]
      · rw [indicator_of_notMem (Set.mem_singleton_iff.not.mpr heq), lintegral_congr fun ω ↦ by
          rcases lt_or_gt_of_ne heq with hlt | hgt
          · rw [laguerreCell_support_add_dirac, laguerreCell_empty_of_lt (Set.mem_insert _ _) hlt,
              measure_empty, zero_mul]
          · rw [laguerreCell_support_add_dirac (p := (x, h₁)),
              laguerreCell_empty_of_lt (Set.mem_insert _ _) hgt, measure_empty, mul_zero],
          lintegral_zero],
      lintegral_indicator (measurableSet_singleton h₁), setLIntegral_const,
      Measure.restrict_apply (measurableSet_singleton h₁), Set.singleton_inter_of_mem hh₁, mul_comm]
  have hstep (h : ℝ) (hh : h ∈ Set.Ioi (0 : ℝ)) :
      Fmeas {h} * ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ^ 2 ∂P ≤
        2 * ((d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d) *
          ∫⁻ r in Set.Ioi (0 : ℝ), radialPhi d Ftilde h r * ENNReal.ofReal (r ^ (d - 1))) := by
    have hprop := (ennreal_prop_second_moment_bound hF0 hN x h (p := 2) (by norm_num)).2.1
    simp only [← radialPhi_def, ← kernInt_def, Nat.cast_ofNat] at hprop
    refine (mul_le_mul_of_nonneg_left hprop zero_le).trans ?_
    have hm1 : Measurable fun r : ℝ ↦ radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (2 * d - 1)) :=
      (measurable_radialPhi_of d Fmeas measurable_const measurable_id).mul (by fun_prop)
    have hm2 : Measurable fun r : ℝ ↦ radialPhi d Ftilde h r * ENNReal.ofReal (r ^ (d - 1)) :=
      (measurable_radialPhi_of d Ftilde measurable_const measurable_id).mul (by fun_prop)
    rw [← mul_assoc (Fmeas {h}), ← lintegral_const_mul _ hm1,
      ← mul_assoc (2 : ℝ≥0∞), ← lintegral_const_mul _ hm2]
    refine setLIntegral_mono' (measurableSet_Ioi (a := (0 : ℝ))) fun r (hr0 : 0 < r) ↦ ?_
    have hatom : Fmeas {h} * ENNReal.ofReal (r ^ d) ≤ kernInt d Fmeas h r := by
      rw [kernInt_def]; refine le_trans ?_
        (lintegral_mono_set (Set.singleton_subset_iff.mpr ⟨hh, by linarith [sq_nonneg r]⟩))
      rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        add_sub_cancel_right, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le,
        show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
    let X : ℝ≥0∞ := ENNReal.ofReal (unitBallVol d) * kernInt d Fmeas h r
    have hX_le : Fmeas {h} * ENNReal.ofReal (unitBallVol d) * ENNReal.ofReal (r ^ d) ≤ X := by
      dsimp only [X]; rw [mul_right_comm, mul_comm (Fmeas {h} * ENNReal.ofReal (r ^ d))]
      exact mul_le_mul_of_nonneg_left hatom zero_le
    rw [show Fmeas {h} * (2 * (d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d) ^ 2) *
        (radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (2 * d - 1))) =
        2 * (d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d) * ENNReal.ofReal (r ^ (d - 1)) *
          ((Fmeas {h} * ENNReal.ofReal (unitBallVol d) * ENNReal.ofReal (r ^ d)) *
            (ENNReal.expNeg X : ℝ≥0∞)) by
        have := NeZero.pos d
        rw [show ENNReal.ofReal (r ^ (2 * d - 1)) = ENNReal.ofReal (r ^ d) *
          ENNReal.ofReal (r ^ (d - 1)) by rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le d),
            ← pow_add, show d + (d - 1) = 2 * d - 1 by omega], radialPhi_def, sq]; dsimp [X]; ring,
      show 2 * ((d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d)) *
        (radialPhi d Ftilde h r * ENNReal.ofReal (r ^ (d - 1))) =
        2 * (d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d) * ENNReal.ofReal (r ^ (d - 1)) *
          (ENNReal.expNeg (2⁻¹ * X) : ℝ≥0∞) by
        rw [show (ENNReal.expNeg (2⁻¹ * X) : ℝ≥0∞) = radialPhi d Ftilde h r by
          rw [radialPhi_def, kernInt_smul]; dsimp [X]; congr 2; ring]; ring]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hX_le zero_le).trans (mul_expNeg_le_expNeg_half X)) zero_le
  rw [setLIntegral_congr_fun measurableSet_Ioi hdiag]
  refine (setLIntegral_mono' measurableSet_Ioi hstep).trans_eq ?_
  have hrew : ∀ h ∈ Set.Ioi (0 : ℝ),
      2 * ((d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d) *
        ∫⁻ r in Set.Ioi (0 : ℝ), radialPhi d Ftilde h r * ENNReal.ofReal (r ^ (d - 1))) =
      2 * ∫⁻ u : EuclideanSpace ℝ (Fin d), radialPhi d Ftilde h ‖u‖ := fun h _ ↦
    congrArg (2 * ·) <| by
      have hN₀ := isPoissonRandomMeasure_volume_prod_poissonLaw d Ftilde
      have h1 := (ennreal_prop_second_moment_bound hFt0 hN₀ 0 h (p := 1) le_rfl).1 rfl
      rw [lintegral_laguerreCell_eq_lintegral_radialPhi hFt0 hN₀ 0 h] at h1
      simpa only [radialPhi_def, kernInt_def] using h1.symm
  rw [setLIntegral_congr_fun measurableSet_Ioi hrew, lintegral_const_mul' _ _ (by norm_num),
    lintegral_radialPhi_half_eq_two hF0 hFpos]; norm_num

/-- Extended-nonnegative Lemma 9 (`main.tex:716–719`): unconditional bound `≤ 4` for all
`x₁, x₂ ∈ ℝ^d` and all locally finite weight measures `Fmeas` on `(0, ∞)`. -/
theorem ennreal_lemma_bound_product_cell_volumes {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ h₁ in Set.Ioi (0 : ℝ), ∫⁻ h₂ in Set.Ioi (0 : ℝ),
      ∫⁻ ω, volume (Metric.laguerreCell (N ω + Measure.dirac (x₂, h₂)).support (x₁, h₁)) *
        volume (Metric.laguerreCell (N ω + Measure.dirac (x₁, h₁)).support (x₂, h₂))
        ∂P ∂Fmeas ∂Fmeas ≤ 4 := by
  by_cases hFpos : Fmeas (Set.Ioi 0) = 0
  · rw [Measure.restrict_eq_zero.mpr hFpos, lintegral_zero_measure]; exact zero_le
  · by_cases hne : x₁ = x₂
    · subst hne; exact ennreal_bound_product_eq hF0 hFpos hN x₁
    · exact ennreal_bound_product_ne hF0 hFpos hN hne

private lemma integrable_cellVol_mul_of_Fmeas_zero {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} (hFzero : Fmeas = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (h₁ h₂ : ℝ) :
    Integrable (fun ω ↦ cellVol (N ω + Measure.dirac (x₂, h₂)) (x₁, h₁) *
      cellVol (N ω + Measure.dirac (x₁, h₁)) (x₂, h₂)) P := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hcompl : P {ω | N ω Set.univ = 0}ᶜ = 0 := by
    have h1 := measure_add_measure_compl (μ := P) (s := {ω | N ω Set.univ = 0}) <|
      measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hN.measurable)
        measurable_const
    rw [measure_univ, ← Measure.voidProb_def, hN.voidProb_eq MeasurableSet.univ, hFzero] at h1
    simp only [Measure.prod_zero, FunLike.coe_zero, Pi.zero_apply, ENNReal.expNeg_zero,
      ENNReal.coe_one] at h1
    exact (ENNReal.add_right_inj (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).mp (by simpa [add_zero] using h1)
  have hN0 : ∀ᵐ ω ∂P, N ω = 0 := ae_iff.mpr <| measure_mono_null (t := {ω | N ω Set.univ = 0}ᶜ)
    (fun ω hω h0 ↦ hω (Measure.measure_univ_eq_zero.mp h0)) hcompl
  refine (integrable_zero _ _ _).congr <| hN0.mono fun ω hω ↦ Eq.symm ?_
  dsimp only [Pi.zero_apply]; rw [hω, zero_add, zero_add, cellVol_def, cellVol_def]
  simp only [Measure.support_dirac, closure_singleton]
  by_cases hne : x₁ = x₂
  · subst hne; rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
    · simp [laguerreCell_empty_of_lt (Set.mem_singleton _) hlt]
    · have he1 : (0 : EuclideanSpace ℝ (Fin d)) ≠ EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1 :=
        fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h
      have huniv : (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ = ∞ := top_le_iff.mp <|
        (volume_laguerreHalfSpace_eq_top he1 0 0).symm.le.trans (measure_mono (Set.subset_univ _))
      simp [Metric.laguerreCell_singleton_self, Measure.real, huniv]
    · simp [laguerreCell_empty_of_lt (Set.mem_singleton _) hgt]
  · rw [show Metric.laguerreCell {(x₂, h₂)} (x₁, h₁) = Metric.laguerreHalfSpace (x₁, h₁) (x₂, h₂) by
        ext y; simp only [Metric.mem_laguerreCell_iff, Set.mem_singleton_iff, forall_eq,
          Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace],
      Measure.real, volume_laguerreHalfSpace_eq_top hne h₁ h₂, ENNReal.toReal_top, zero_mul]

private lemma measurable_prod_cellVol_joint {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hNm : Measurable N)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun t : (ℝ × ℝ) × Ω ↦
      volume (Metric.laguerreCell (N t.2 + Measure.dirac (x₂, t.1.2)).support (x₁, t.1.1)) *
        volume (Metric.laguerreCell (N t.2 + Measure.dirac (x₁, t.1.1)).support (x₂, t.1.2)) := by
  have hadd (x : EuclideanSpace ℝ (Fin d)) (proj : (ℝ × ℝ) × Ω → ℝ) (hpm : Measurable proj) :
      Measurable fun t : (ℝ × ℝ) × Ω ↦ N t.2 + Measure.dirac (x, proj t) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simp_rw [add_apply, Measure.dirac_apply' _ hs]
      exact ((Measure.measurable_coe hs).comp (hNm.comp measurable_snd)).add
        ((measurable_const.indicator hs).comp (measurable_const.prodMk hpm))
  exact ((measurable_volume_laguerreCell_support d).comp
      ((hadd x₂ _ (measurable_snd.comp measurable_fst)).prodMk
        (measurable_const.prodMk (measurable_fst.comp measurable_fst)))).mul
    ((measurable_volume_laguerreCell_support d).comp
      ((hadd x₁ _ (measurable_fst.comp measurable_fst)).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_fst))))

/-- Lemma 9 (`main.tex:716–719`): integrability and unconditional bound `≤ 4` on the integrated
expected product of two interacting cell volumes, for all `x₁, x₂ ∈ ℝ^d` and all locally finite
weight measures `Fmeas` on `(0, ∞)`. -/
theorem lemma_bound_product_cell_volumes {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    (∀ h₁ h₂ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ →
      Integrable (fun ω ↦ cellVol (N ω + Measure.dirac (x₂, h₂)) (x₁, h₁) *
        cellVol (N ω + Measure.dirac (x₁, h₁)) (x₂, h₂)) P) ∧
    IntegrableOn (fun q : ℝ × ℝ ↦
      ∫ ω, cellVol (N ω + Measure.dirac (x₂, q.2)) (x₁, q.1) *
        cellVol (N ω + Measure.dirac (x₁, q.1)) (x₂, q.2) ∂P)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (Fmeas.prod Fmeas) ∧
    ∫ h₁ in Set.Ioi (0 : ℝ), ∫ h₂ in Set.Ioi (0 : ℝ),
      ∫ ω, cellVol (N ω + Measure.dirac (x₂, h₂)) (x₁, h₁) *
        cellVol (N ω + Measure.dirac (x₁, h₁)) (x₂, h₂) ∂P ∂Fmeas ∂Fmeas ≤ 4 := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  by_cases hFpos : Fmeas (Set.Ioi 0) = 0
  · have hFzero : Fmeas = 0 := by
      rw [← Measure.restrict_add_restrict_compl (μ := Fmeas) measurableSet_Ioi,
        Measure.restrict_eq_zero.mpr hFpos, zero_add, Set.compl_Ioi,
        Measure.restrict_eq_zero.mpr hF0]
    exact ⟨fun h₁ h₂ _ _ ↦ integrable_cellVol_mul_of_Fmeas_zero hFzero hN x₁ x₂ h₁ h₂,
      by rw [IntegrableOn, hFzero, Measure.prod_zero, Measure.restrict_zero]
         exact integrable_zero_measure,
      by rw [hFzero, Measure.restrict_zero, integral_zero_measure]; norm_num⟩
  · let g (q : ℝ × ℝ) (ω : Ω) : ℝ≥0∞ :=
      volume (Metric.laguerreCell (N ω + Measure.dirac (x₂, q.2)).support (x₁, q.1)) *
        volume (Metric.laguerreCell (N ω + Measure.dirac (x₁, q.1)).support (x₂, q.2))
    let f (q : ℝ × ℝ) (ω : Ω) : ℝ :=
      cellVol (N ω + Measure.dirac (x₂, q.2)) (x₁, q.1) *
        cellVol (N ω + Measure.dirac (x₁, q.1)) (x₂, q.2)
    have hg_joint : Measurable fun t : (ℝ × ℝ) × Ω ↦ g t.1 t.2 :=
      measurable_prod_cellVol_joint hN.measurable x₁ x₂
    let G (q : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ ω, g q ω ∂P
    have hGm : Measurable G := hg_joint.lintegral_prod_right'
    obtain ⟨α, _, hα⟩ := lemma_individual_second_moment_finite (d := d) hF0 hFpos hN 2
    have hint_ω (h₁ h₂ : ℝ) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
        Integrable (f (h₁, h₂)) P ∧ ∫ ω, f (h₁, h₂) ω ∂P = (G (h₁, h₂)).toReal := by
      have hfin : G (h₁, h₂) < ∞ := by
        have hle_ω (ω : Ω) : g (h₁, h₂) ω ≤
            volume (Metric.laguerreCell (N ω).support (x₁, h₁)) ^ 2 +
              volume (Metric.laguerreCell (N ω).support (x₂, h₂)) ^ 2 := by
          have hmono (p q : EuclideanSpace ℝ (Fin d) × ℝ) :
              volume (Metric.laguerreCell (N ω + Measure.dirac q).support p) ≤
                volume (Metric.laguerreCell (N ω).support p) := measure_mono <| by
            rw [laguerreCell_support_add_dirac]
            exact Metric.laguerreCell_antitone _ (Set.subset_insert _ _)
          refine (mul_le_mul' (hmono _ _) (hmono _ _)).trans ?_
          rcases le_total (volume (Metric.laguerreCell (N ω).support (x₁, h₁)))
              (volume (Metric.laguerreCell (N ω).support (x₂, h₂))) with hab | hba
          · exact ((mul_le_mul_of_nonneg_right hab zero_le).trans_eq (sq _).symm).trans le_add_self
          · exact ((mul_le_mul_of_nonneg_left hba zero_le).trans_eq (sq _).symm).trans le_self_add
        exact (lintegral_mono hle_ω).trans_lt <| by
          rw [lintegral_add_left
            (f := fun ω ↦ volume (Metric.laguerreCell (N ω).support (x₁, h₁)) ^ 2)
            (((measurable_volume_laguerreCell_support d).comp
              (hN.measurable.prodMk measurable_const)).pow_const 2)]
          exact ENNReal.add_lt_top.mpr ⟨(hα x₁ h₁ hh₁).2.1.trans ENNReal.ofReal_lt_top,
            (hα x₂ h₂ hh₂).2.1.trans ENNReal.ofReal_lt_top⟩
      obtain ⟨_, hint, hid⟩ := ae_integrable_toReal_of_lintegral_lt_top
        (hg_joint.comp (measurable_prodMk_left (x := (h₁, h₂)))) hfin
      have hfun_eq : (fun ω ↦ (g (h₁, h₂) ω).toReal) = f (h₁, h₂) :=
        funext fun _ ↦ by simp only [f, g, cellVol_def, Measure.real, ENNReal.toReal_mul]
      exact ⟨hfun_eq ▸ hint, hfun_eq ▸ hid⟩
    have hprod_bound : ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), G q ∂(Fmeas.prod Fmeas) ≤ 4 := by
      rw [← Measure.prod_restrict, lintegral_prod _ hGm.aemeasurable]
      exact ennreal_lemma_bound_product_cell_volumes hF0 hN x₁ x₂
    obtain ⟨_, hintG, hidG⟩ :=
      ae_integrable_toReal_of_lintegral_lt_top hGm (hprod_bound.trans_lt (by norm_num))
    let F_int : ℝ × ℝ → ℝ := fun q ↦ ∫ ω, f q ω ∂P
    have hae_eq : F_int =ᵐ[(Fmeas.prod Fmeas).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))]
        fun q ↦ (G q).toReal :=
      (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun q hq ↦
        (hint_ω q.1 q.2 hq.1.le hq.2.le).2
    have hint_prod : IntegrableOn F_int (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (Fmeas.prod Fmeas) :=
      hintG.congr hae_eq.symm
    refine ⟨fun h₁ h₂ hh₁ hh₂ ↦ (hint_ω h₁ h₂ hh₁ hh₂).1, hint_prod, ?_⟩
    change ∫ h₁ in Set.Ioi (0 : ℝ), ∫ h₂ in Set.Ioi (0 : ℝ), F_int (h₁, h₂) ∂Fmeas ∂Fmeas ≤ 4
    rw [show ∫ h₁ in Set.Ioi (0 : ℝ), ∫ h₂ in Set.Ioi (0 : ℝ), F_int (h₁, h₂) ∂Fmeas ∂Fmeas =
        ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), F_int q ∂(Fmeas.prod Fmeas) by
      rw [← Measure.prod_restrict]
      exact (integral_prod F_int
        (by rwa [IntegrableOn, ← Measure.prod_restrict] at hint_prod)).symm,
      integral_congr_ae hae_eq, hidG]
    exact (ENNReal.toReal_mono (by norm_num) hprod_bound).trans_eq (by norm_num)

end LemmaNineProductBounds

end Papers.arxiv_2606_02065
end
