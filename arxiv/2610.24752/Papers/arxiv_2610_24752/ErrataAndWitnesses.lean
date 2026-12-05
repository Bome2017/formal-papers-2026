module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, "Sharp Capacity Estimates
   and Volume Growth for Fractional Sobolev Spaces", arXiv:2610.24752,
   https://arxiv.org/abs/2610.24752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24752.Defs
public import Papers.arxiv_2610_24752.Prelims
public import Papers.arxiv_2610_24752.EuclideanMeasure
public import Papers.arxiv_2610_24752.FatAnnuliLower
public import Papers.arxiv_2610_24752.FatAnnuliUpper
public import Papers.arxiv_2610_24752.FatAnnuliMain
public import Papers.arxiv_2610_24752.ThinAnnuli
public import Papers.arxiv_2610_24752.IndicatorEnergy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Joint Non-Vacuity Witnesses and Statement-Discrepancy Counterexamples

This module provides verification theorems and counterexamples for `arxiv-2610.24752` under
standard Lean axioms:

1. **Joint non-vacuity witnesses on intended-domain carriers**:
   * `Papers.arxiv_2610_24752.joint_hypotheses_witness_euclidean_two` (`p > 1`, `ℝ²`)
   * `Papers.arxiv_2610_24752.joint_hypotheses_witness_euclidean_one` (`p ≤ 1`, `ℝ¹`)
   showing that all metric-measure, doubling, reverse-doubling, length-space, upper and reverse
   annular decay, dyadic tail `(D2)`, unbounded-diameter, subcriticality `s * p < η`, positive
   finite fat/thin capacity, and finite indicator-energy assumptions hold simultaneously.

2. **Concrete statement-discrepancy and remark counterexamples**:
   * `Papers.arxiv_2610_24752.remark_4_2_connected_counterexample`: connected, unbounded,
     doubling, and reverse-doubling metric measure space witnessing the failure of the
     `Remark 4.2` / `Lemma 4.1` ball-in-intersection assumption (`main.tex:1677`).
   * `Papers.arxiv_2610_24752.erratum_median_sub_median_literal_false`: literal statement of
     `Lemma 2.2(iii)` with an extraneous kernel denominator fails on `(ℝ, volume)`.
   * `Papers.arxiv_2610_24752.erratum_dyadicTail_top_coeff_one_false`: literal `(D2)` clause
     setting `C_DT^(1/∞) = 1` at `q = ∞` fails on `(ℝ, volume)`.
   * `Papers.arxiv_2610_24752.erratum_reverseAnnularDecay_full_unit_false_euclidean_two`:
     reverse `1`-annular decay on the full range `0 ≤ δ₁ ≤ δ₂ ≤ 1` fails on `(ℝ², volume)`.
   * `Papers.arxiv_2610_24752.erratum_cor13_iii_unconditional_p_false`: `Corollary 1.3(iii)`
     fails across `p ≠ p'` (`p = 2, p' = 3`) on `(ℝ, volume)`.
   * `Papers.arxiv_2610_24752.erratum_thin_cor_missing_d2_false`: the thin-annuli equivalence
     corollary (and `Corollary 1.3(iii)`) fails without `(D2)` at `q' = ∞` on `(ℝ¹, volume)`.
   * `Papers.arxiv_2610_24752.erratum_cor48_supercritical_false`: `Corollary 4.8` fails at the
     critical/supercritical threshold `s * p ≥ η` on `(ℝ¹, volume)`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

/-! ### 1. Shared Geometric and Measure Helpers -/

section Helpers

private lemma ediam_univ_real_eq_top : ediam (univ : Set ℝ) = ⊤ := by
  by_contra htop
  set d : ℝ := (ediam (univ : Set ℝ)).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdist : dist (0 : ℝ) (d + 1) = d + 1 := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hle : ENNReal.ofReal (d + 1) ≤ ediam (univ : Set ℝ) := by
    rw [← hdist, ← edist_dist]
    exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
  have hle' := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hle'
  linarith

private lemma median_eq_const_local {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {E : Set X} (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞) (c : ℝ)
    (hu : ∀ x ∈ E, u x = c) : median μ u E = c := by
  rw [median_def]
  have hc_mem : c ∈ {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2} := by
    have hempty : E ∩ {x | c < u x} = ∅ := by
      ext x
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_and, not_lt]
      exact fun hx ↦ (hu x hx).le
    change μ (E ∩ {x | c < u x}) < μ E / 2
    rw [hempty, measure_empty]
    exact ENNReal.div_pos hE_pos.ne' ENNReal.ofNat_ne_top
  have hc_lb : ∀ M ∈ {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2}, c ≤ M := by
    intro M hM
    by_contra! hlt
    have heq : E ∩ {x | M < u x} = E := by
      ext x
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by change M < u x; rw [hu x hx]; exact hlt⟩⟩
    change μ (E ∩ {x | M < u x}) < μ E / 2 at hM
    rw [heq] at hM
    exact (not_lt_of_ge (ENNReal.half_lt_self hE_pos.ne' hE_fin).le) hM
  exact le_antisymm (csInf_le ⟨c, hc_lb⟩ hc_mem) (le_csInf ⟨c, hc_mem⟩ hc_lb)

private lemma unitBallVol_one_eq_two :
    Real.sqrt Real.pi / Real.Gamma ((1 : ℝ) / 2 + 1) = 2 := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

private lemma volume_ball_euclidean_one (x : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (2 * r) := by
  have h := EuclideanSpace.volume_ball (Fin 1) x r
  simp only [Fintype.card_fin, pow_one, Nat.cast_one] at h
  rw [h, unitBallVol_one_eq_two, ← ENNReal.ofReal_mul hr, mul_comm]

private lemma volume_ball_euclidean_two_eq (r : ℝ) (hr : 0 ≤ r) :
    volume (ball (0 : EuclideanSpace ℝ (Fin 2)) r) =
      ENNReal.ofReal (r ^ 2) * volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have h0 := EuclideanSpace.volume_ball (Fin 2) (0 : EuclideanSpace ℝ (Fin 2)) r
  have h1 := EuclideanSpace.volume_ball (Fin 2) (0 : EuclideanSpace ℝ (Fin 2)) 1
  simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul] at h0 h1
  rw [h0, h1, ENNReal.ofReal_pow hr]

private lemma relCap_witness_bounds {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (hdiam : ediam (univ : Set X) = ⊤)
    {O : X} {η c_A : ℝ} (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : s * p < η) {C_DT : ℝ}
    (hDT : HasDyadicTail μ O s p q C_DT) :
    (0 < relCap μ s p q (ball O 1) (ball O 2) ∧
      relCap μ s p q (ball O 1) (ball O 2) < ⊤) ∧
    (0 < relCap μ s p q (ball O 1) (ball O (3 / 2)) ∧
      relCap μ s p q (ball O 1) (ball O (3 / 2)) < ⊤) ∧
    fracEnergy μ s p q ((ball O 1).indicator fun _ ↦ (1 : ℝ)) < ⊤ := by
  have hdiam8 : ENNReal.ofReal (8 * (1 : ℝ)) < ediam (univ : Set X) := by
    rw [hdiam]; exact ENNReal.ofReal_lt_top
  have hdiam4 : ENNReal.ofReal (4 * (1 : ℝ)) < ediam (univ : Set X) := by
    rw [hdiam]; exact ENNReal.ofReal_lt_top
  obtain ⟨c_fat, _, hfat_ge⟩ := relCap_ball_two_mul_ge hD hRD hs0 hs1 hp0 hq
  obtain ⟨_, _, hfat_le⟩ := relCap_ball_two_mul_le hD hs0 hs1 hp0 hq (Or.inr hDT)
  have hfat_pos : 0 < relCap μ s p q (ball O 1) (ball O 2) := by
    have hlow := hfat_ge O one_pos hdiam8
    rw [mul_one] at hlow
    have hpos : 0 < ENNReal.ofReal c_fat *
        (μ (ball O 1) / ENNReal.ofReal ((1 : ℝ) ^ (s * p))) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ‹_›).ne'
        (ENNReal.div_pos (measure_ball_pos_of_openPos μ O one_pos).ne'
          ENNReal.ofReal_ne_top).ne'
    exact lt_of_lt_of_le hpos hlow
  have hfat_lt : relCap μ s p q (ball O 1) (ball O 2) < ⊤ := by
    have hup := hfat_le one_pos
    rw [mul_one] at hup
    exact hup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top
      measure_ball_ne_top_of_bounded (ENNReal.ofReal_pos.mpr (by positivity)).ne'))
  obtain ⟨_, _, _, _, hthin⟩ :=
    relCap_thin_annulus_pos_and_lt_top_of_subcritical hD hRD hA hs0 hs1 hp0 hq (Or.inr hDT) hη
  have hthin' := hthin one_pos hdiam4 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 + (1 / 2 : ℝ) * 1 : ℝ) = 3 / 2 by norm_num] at hthin'
  have henergy : fracEnergy μ s p q ((ball O 1).indicator fun _ ↦ (1 : ℝ)) < ⊤ :=
    (inWspq_iff.mp (inWspq_indicator_ball hD hA hs0 hs1 hp0 hq hη (Or.inr hDT) one_pos)).2
  exact ⟨⟨hfat_pos, hfat_lt⟩, ⟨hthin'.2.2.1, hthin'.2.2.2⟩, henergy⟩

private lemma tsum_const_pos_eq_top {c : ℝ≥0∞} (hc : 0 < c) : ∑' _ : ℕ, c = ⊤ := by
  by_contra htop
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact htop (top_unique (le_tsum (f := fun _ : ℕ ↦ (⊤ : ℝ≥0∞)) 0))
  · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc_top
    obtain ⟨N, hN⟩ := exists_nat_gt ((∑' _ : ℕ, c).toReal / c.toReal)
    have hsum : (N : ℝ≥0∞) * c ≤ ∑' _ : ℕ, c := by
      calc (N : ℝ≥0∞) * c = ∑ _ ∈ Finset.range N, c := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑' _ : ℕ, c := sum_le_tsum _
    have hreal := ENNReal.toReal_mono htop hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    have hlt := (div_lt_iff₀ hc_pos).mp hN
    linarith

private lemma dist_euclidean_one (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |WithLp.ofLp x 0 - WithLp.ofLp y 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs]
  exact Real.sqrt_sq_eq_abs _

private lemma dist_zero_euclidean_one (x : EuclideanSpace ℝ (Fin 1)) :
    dist x 0 = |WithLp.ofLp x 0| := by
  simpa using dist_euclidean_one x 0

private lemma setLIntegral_const_le_local {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) {c : ℝ≥0∞} {g : X → ℝ≥0∞} (hpt : ∀ x ∈ S, c ≤ g x) :
    c * μ S ≤ ∫⁻ x in S, g x ∂μ := by
  rw [← setLIntegral_const S c, ← lintegral_indicator hS, ← lintegral_indicator hS]
  exact lintegral_mono fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hpt]

private lemma relCap_thin_euclidean_one_half_lt_top :
    relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 (ENNReal.ofReal 2)
      (ball 0 1) (ball 0 (1 + (1 / 2) * 1)) < ⊤ := by
  obtain ⟨C, _, hub⟩ := relCap_thin_annulus_le (isDoublingMeasureWith_volume_euclidean 1)
    (by simpa using hasUpperAnnularDecay_volume_euclidean 1 0)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 2)
    (ENNReal.ofReal_pos.mpr (by norm_num)) (C_DT := 1) (Or.inl le_rfl)
  exact ((hub (r := 1) (ε := 1 / 2) one_pos (by norm_num) (by norm_num)).1
    (by norm_num)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top
    measure_ball_ne_top_of_bounded (ENNReal.ofReal_pos.mpr (by positivity)).ne'))

end Helpers

/-! ### 2. Part 1: Joint Non-Vacuity Witnesses on Intended-Domain Carriers -/

section JointWitnesses

/-- Joint non-vacuity witness for `p > 1` on `(EuclideanSpace ℝ (Fin 2), volume)` at `O = 0`,
`s = 3 / 8`, `p = 2`, `q = ENNReal.ofReal 3`, `η = 1`, `c_A_up = 2`, `c_A_rev = 2`: every
standing metric-measure, length-space, annular-decay, dyadic-tail `(D2)`, unbounded-diameter,
subcriticality `s * p < η`, positive finite fat/thin capacity, and finite indicator-energy
condition holds simultaneously. -/
theorem joint_hypotheses_witness_euclidean_two :
    IsDoublingMeasureWith ((2 : ℝ≥0) ^ 2) (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
    IsReverseDoublingMeasureWith ((2⁻¹ : ℝ≥0) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
    TauCeti.IsLengthSpace (EuclideanSpace ℝ (Fin 2)) ∧
    HasUpperAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 1 2 ∧
    HasReverseAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 1 2 ∧
    (∃ C_DT : ℝ, HasDyadicTail (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      0 (3 / 8) 2 (ENNReal.ofReal 3) C_DT) ∧
    ediam (univ : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ ∧
    ((3 / 8 : ℝ) * 2 < 1) ∧
    (0 < relCap (volume : Measure (EuclideanSpace ℝ (Fin 2))) (3 / 8) 2 (ENNReal.ofReal 3)
        (ball 0 1) (ball 0 2) ∧
      relCap (volume : Measure (EuclideanSpace ℝ (Fin 2))) (3 / 8) 2 (ENNReal.ofReal 3)
        (ball 0 1) (ball 0 2) < ⊤) ∧
    (0 < relCap (volume : Measure (EuclideanSpace ℝ (Fin 2))) (3 / 8) 2 (ENNReal.ofReal 3)
        (ball 0 1) (ball 0 (3 / 2)) ∧
      relCap (volume : Measure (EuclideanSpace ℝ (Fin 2))) (3 / 8) 2 (ENNReal.ofReal 3)
        (ball 0 1) (ball 0 (3 / 2)) < ⊤) ∧
    fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin 2))) (3 / 8) 2 (ENNReal.ofReal 3)
      ((ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator fun _ ↦ (1 : ℝ)) < ⊤ := by
  have hD : IsDoublingMeasureWith ((2 : ℝ≥0) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    isDoublingMeasureWith_volume_euclidean 2
  have hRD : IsReverseDoublingMeasureWith ((2⁻¹ : ℝ≥0) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    isReverseDoublingMeasureWith_volume_euclidean 2
  have hLen : TauCeti.IsLengthSpace (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have hA_up : HasUpperAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 1 2 := by
    simpa using hasUpperAnnularDecay_volume_euclidean 2 0
  have hA_rev : HasReverseAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 1 2 := by
    simpa using hasReverseAnnularDecay_volume_euclidean 2 0
  have hdiam : ediam (univ : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ :=
    ediam_univ_euclidean_eq_top 2
  have hex_DT : ∃ C_DT : ℝ, HasDyadicTail (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      0 (3 / 8) 2 (ENNReal.ofReal 3) C_DT := by
    refine hasDyadicTail_volume_euclidean 2 0 (by norm_num)
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num)) ?_
    rw [divQ_of_ne_top ENNReal.ofReal_ne_top, divQ_of_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  obtain ⟨C_DT, hDT⟩ := hex_DT
  have hbounds := relCap_witness_bounds hD hRD hdiam hA_up (by norm_num) (by norm_num)
    (by norm_num) (ENNReal.ofReal_pos.mpr (by norm_num)) (by norm_num) hDT
  exact ⟨hD, hRD, hLen, hA_up, hA_rev, ⟨C_DT, hDT⟩, hdiam, by norm_num,
    hbounds.1, hbounds.2.1, hbounds.2.2⟩

/-- Joint non-vacuity witness for `p ≤ 1` on `(EuclideanSpace ℝ (Fin 1), volume)` at `O = 0`,
`s = 3 / 4`, `p = 1`, `q = ENNReal.ofReal 2`, `η = 1`, `c_A_up = 1`, `c_A_rev = 1`: every
standing metric-measure, length-space, annular-decay, dyadic-tail `(D2)`, unbounded-diameter,
subcriticality `s * p < η`, positive finite fat/thin capacity, and finite indicator-energy
condition holds simultaneously. -/
theorem joint_hypotheses_witness_euclidean_one :
    IsDoublingMeasureWith ((2 : ℝ≥0) ^ 1) (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
    IsReverseDoublingMeasureWith ((2⁻¹ : ℝ≥0) ^ 1)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
    TauCeti.IsLengthSpace (EuclideanSpace ℝ (Fin 1)) ∧
    HasUpperAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 1 1 ∧
    HasReverseAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 1 1 ∧
    (∃ C_DT : ℝ, HasDyadicTail (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      0 (3 / 4) 1 (ENNReal.ofReal 2) C_DT) ∧
    ediam (univ : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ ∧
    ((3 / 4 : ℝ) * 1 < 1) ∧
    (0 < relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (3 / 4) 1 (ENNReal.ofReal 2)
        (ball 0 1) (ball 0 2) ∧
      relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (3 / 4) 1 (ENNReal.ofReal 2)
        (ball 0 1) (ball 0 2) < ⊤) ∧
    (0 < relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (3 / 4) 1 (ENNReal.ofReal 2)
        (ball 0 1) (ball 0 (3 / 2)) ∧
      relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (3 / 4) 1 (ENNReal.ofReal 2)
        (ball 0 1) (ball 0 (3 / 2)) < ⊤) ∧
    fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin 1))) (3 / 4) 1 (ENNReal.ofReal 2)
      ((ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator fun _ ↦ (1 : ℝ)) < ⊤ := by
  have hD : IsDoublingMeasureWith ((2 : ℝ≥0) ^ 1)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    isDoublingMeasureWith_volume_euclidean 1
  have hRD : IsReverseDoublingMeasureWith ((2⁻¹ : ℝ≥0) ^ 1)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    isReverseDoublingMeasureWith_volume_euclidean 1
  have hLen : TauCeti.IsLengthSpace (EuclideanSpace ℝ (Fin 1)) := inferInstance
  have hA_up : HasUpperAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 1 1 := by
    simpa using hasUpperAnnularDecay_volume_euclidean 1 0
  have hA_rev : HasReverseAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 1 1 := by
    simpa using hasReverseAnnularDecay_volume_euclidean 1 0
  have hdiam : ediam (univ : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ :=
    ediam_univ_euclidean_eq_top 1
  have hex_DT : ∃ C_DT : ℝ, HasDyadicTail (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      0 (3 / 4) 1 (ENNReal.ofReal 2) C_DT := by
    refine hasDyadicTail_volume_euclidean 1 0 one_pos
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)) ?_
    rw [divQ_of_ne_top ENNReal.ofReal_ne_top, divQ_of_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  obtain ⟨C_DT, hDT⟩ := hex_DT
  have hbounds := relCap_witness_bounds hD hRD hdiam hA_up (by norm_num) (by norm_num)
    one_pos (ENNReal.ofReal_pos.mpr (by norm_num)) (by norm_num) hDT
  exact ⟨hD, hRD, hLen, hA_up, hA_rev, ⟨C_DT, hDT⟩, hdiam, by norm_num,
    hbounds.1, hbounds.2.1, hbounds.2.2⟩

end JointWitnesses

/-! ### 3. Part 2: Statement-Discrepancy Counterexample Theorems -/

section Errata

/-- **Erratum 1** (`Lemma 2.2(iii)`): the literal printed inequality retaining the kernel
denominator `d(x, y)^(s*q) * μ(B(x, d(x, y)))` fails on `(ℝ, volume)` for `E = Ioo 0 1`,
`F = Ioo 10 11`, `u = 1_E`, `s = 1 / 2`, `p = 2`, `q = 2`. -/
theorem erratum_median_sub_median_literal_false :
    IsDoublingMeasureWith 2 (volume : Measure ℝ) ∧
    IsReverseDoublingMeasureWith (1 / 2 : ℝ≥0) (volume : Measure ℝ) ∧
    MeasurableSet (Ioo (0 : ℝ) 1) ∧
    0 < (volume : Measure ℝ) (Ioo 0 1) ∧
    (volume : Measure ℝ) (Ioo 0 1) ≠ ⊤ ∧
    MeasurableSet (Ioo (10 : ℝ) 11) ∧
    0 < (volume : Measure ℝ) (Ioo 10 11) ∧
    (volume : Measure ℝ) (Ioo 10 11) ≠ ⊤ ∧
    Measurable ((Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) ∧
    ¬ (ENNReal.ofReal
        (|median (volume : Measure ℝ) ((Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) (Ioo 0 1) -
          median (volume : Measure ℝ) ((Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
            (Ioo 10 11)| ^ (2 : ℝ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + (2 : ℝ) / 2)) *
        ⨍⁻ x in Ioo (0 : ℝ) 1,
          (⨍⁻ y in Ioo (10 : ℝ) 11,
            fracKernel volume (1 / 2) 2 ((Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) x y
              ∂volume) ^ ((2 : ℝ) / 2) ∂volume) := by
  let E : Set ℝ := Ioo 0 1
  let F : Set ℝ := Ioo 10 11
  let u : ℝ → ℝ := E.indicator fun _ ↦ (1 : ℝ)
  have hE_meas : MeasurableSet E := measurableSet_Ioo
  have hF_meas : MeasurableSet F := measurableSet_Ioo
  have hE_vol : (volume : Measure ℝ) E = 1 := by simp [E]
  have hF_vol : (volume : Measure ℝ) F = 1 := by simp [F]; norm_num
  have hE_pos : 0 < (volume : Measure ℝ) E := by rw [hE_vol]; exact one_pos
  have hE_fin : (volume : Measure ℝ) E ≠ ⊤ := by rw [hE_vol]; exact ENNReal.one_ne_top
  have hF_pos : 0 < (volume : Measure ℝ) F := by rw [hF_vol]; exact one_pos
  have hF_fin : (volume : Measure ℝ) F ≠ ⊤ := by rw [hF_vol]; exact ENNReal.one_ne_top
  have hu_meas : Measurable u := measurable_const.indicator hE_meas
  refine ⟨isDoublingMeasureWith_two_volume_real, isReverseDoublingMeasureWith_half_volume_real,
    hE_meas, hE_pos, hE_fin, hF_meas, hF_pos, hF_fin, hu_meas, fun hle ↦ ?_⟩
  have hmE : median (volume : Measure ℝ) u E = 1 :=
    median_eq_const_local hE_pos hE_fin 1 fun x hx ↦ indicator_of_mem hx _
  have hmF : median (volume : Measure ℝ) u F = 0 :=
    median_eq_const_local hF_pos hF_fin 0 fun y hy ↦
      indicator_of_notMem (fun hyE ↦ by linarith [hyE.2, hy.1]) _
  have hLHS : ENNReal.ofReal (|median (volume : Measure ℝ) u E - median volume u F| ^ (2 : ℝ)) =
      1 := by rw [hmE, hmF]; norm_num
  have hker_le : ∀ x ∈ E, ∀ y ∈ F, fracKernel (volume : Measure ℝ) (1 / 2) 2 u x y ≤
      ENNReal.ofReal (1 / 162 : ℝ) := fun x hx y hy ↦ by
    have hdist_gt : 9 < dist x y := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hx.2, hy.1])]; linarith [hx.2, hy.1]
    have hdist_pos : 0 < dist x y := by linarith
    rw [fracKernel_of_dist_pos two_pos hdist_pos]
    have hux : u x = 1 := indicator_of_mem hx _
    have huy : u y = 0 := indicator_of_notMem (fun hyE ↦ by linarith [hyE.2, hy.1]) _
    have hnum : ENNReal.ofReal (|u x - u y| ^ (2 : ℝ)) = 1 := by rw [hux, huy]; norm_num
    have hden_ge : ENNReal.ofReal 162 ≤ ENNReal.ofReal (dist x y ^ ((1 / 2 : ℝ) * 2)) *
        (volume : Measure ℝ) (ball x (dist x y)) := by
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, Real.volume_ball,
        ← ENNReal.ofReal_mul hdist_pos.le]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    rw [hnum, one_div]
    calc (ENNReal.ofReal (dist x y ^ ((1 / 2 : ℝ) * 2)) * volume (ball x (dist x y)))⁻¹
      _ ≤ (ENNReal.ofReal 162)⁻¹ := ENNReal.inv_le_inv.mpr hden_ge
      _ = ENNReal.ofReal (1 / 162 : ℝ) := by
        rw [← ENNReal.ofReal_inv_of_pos (by norm_num), one_div]
  have hinner : ∀ x ∈ E,
      (⨍⁻ y in F, fracKernel (volume : Measure ℝ) (1 / 2) 2 u x y ∂volume) ^ ((2 : ℝ) / 2) ≤
        ENNReal.ofReal (1 / 162 : ℝ) := fun x hx ↦ by
    rw [div_self two_ne_zero, ENNReal.rpow_one, setLAverage_eq, hF_vol, div_one]
    exact ((setLIntegral_mono_ae measurable_const.aemeasurable
      (ae_of_all _ (hker_le x hx))).trans_eq (setLIntegral_const F _)).trans_eq
      (by rw [hF_vol, mul_one])
  have houter :
      ⨍⁻ x in E, (⨍⁻ y in F, fracKernel (volume : Measure ℝ) (1 / 2) 2 u x y ∂volume) ^
          ((2 : ℝ) / 2) ∂volume ≤
        ENNReal.ofReal (1 / 162 : ℝ) := by
    rw [setLAverage_eq, hE_vol, div_one]
    exact ((setLIntegral_mono_ae measurable_const.aemeasurable
      (ae_of_all _ hinner)).trans_eq (setLIntegral_const E _)).trans_eq
      (by rw [hE_vol, mul_one])
  have hRHS_lt : ENNReal.ofReal ((2 : ℝ) ^ (1 + (2 : ℝ) / 2)) *
      ⨍⁻ x in E, (⨍⁻ y in F, fracKernel (volume : Measure ℝ) (1 / 2) 2 u x y ∂volume) ^
        ((2 : ℝ) / 2) ∂volume < 1 := by
    have hcoeff : ENNReal.ofReal ((2 : ℝ) ^ (1 + (2 : ℝ) / 2)) = 4 := by norm_num
    refine (mul_le_mul_right houter _).trans_lt ?_
    rw [hcoeff, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by norm_num)
  rw [hLHS] at hle
  exact (not_le_of_gt hRHS_lt) hle

/-- **Erratum 2** (Condition `(D2)` at `q = ∞`): setting `C_DT^(1/∞) = 1` in `(D2)` makes the
tail bound fail on `(ℝ, volume)` for `O = 0`, `s = 3 / 4`, `p = 2`, `r = 1`, `j₀ = 1`, even though
both `(D1)` (`dyadicSum < ⊤`) and repaired `(D2)` (`HasDyadicTail`) hold. -/
theorem erratum_dyadicTail_top_coeff_one_false :
    IsDoublingMeasureWith 2 (volume : Measure ℝ) ∧
    IsReverseDoublingMeasureWith (1 / 2 : ℝ≥0) (volume : Measure ℝ) ∧
    ediam (univ : Set ℝ) = ⊤ ∧
    dyadicSum (volume : Measure ℝ) 0 (3 / 4) 2 ⊤ < ⊤ ∧
    (∃ C_DT : ℝ, HasDyadicTail (volume : Measure ℝ) 0 (3 / 4) 2 ⊤ C_DT) ∧
    ¬ (∑' j : {j : ℕ // (1 : ℕ) ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * 1) ≤ ediam (univ : Set ℝ)},
        ENNReal.ofReal ((2 : ℝ) ^ j.1 * 1) ^ (-((3 / 4 : ℝ) * 2)) *
          ((volume : Measure ℝ) (ball (0 : ℝ) ((2 : ℝ) ^ j.1 * 1))) ^ (oneSubDivQ 2 ⊤) ≤
      1 * (ENNReal.ofReal ((2 : ℝ) ^ (1 : ℕ) * 1) ^ (-((3 / 4 : ℝ) * 2)) *
        ((volume : Measure ℝ) (ball (0 : ℝ) ((2 : ℝ) ^ (1 : ℕ) * 1))) ^ (oneSubDivQ 2 ⊤))) := by
  have hdiam : ediam (univ : Set ℝ) = ⊤ := ediam_univ_real_eq_top
  have hterm_eq : ∀ R : ℝ, 0 < R →
      ENNReal.ofReal R ^ (-((3 / 4 : ℝ) * 2)) *
        ((volume : Measure ℝ) (ball (0 : ℝ) R)) ^ (oneSubDivQ 2 ⊤) =
      ENNReal.ofReal (2 * R ^ (-1 / 2 : ℝ)) := fun R hR ↦ by
    rw [oneSubDivQ_top, ENNReal.rpow_one, Real.volume_ball, ENNReal.ofReal_rpow_of_pos hR,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    congr 1
    calc R ^ (-((3 / 4 : ℝ) * 2)) * (2 * R)
      _ = 2 * (R ^ (-((3 / 4 : ℝ) * 2)) * R ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2 * R ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hR]; congr 2; norm_num
  let ρ : ℝ := (2 : ℝ) ^ (-1 / 2 : ℝ)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (ρ ^ k) = ENNReal.ofReal (1 - ρ)⁻¹ := by
    have hs := hasSum_geometric_of_lt_one hρ_pos.le hρ_lt
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hρ_pos.le k) hs.summable, hs.tsum_eq]
  have hD1 : dyadicSum (volume : Measure ℝ) 0 (3 / 4) 2 ⊤ < ⊤ := by
    rw [dyadicSum_def]
    have heq : (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-((3 / 4 : ℝ) * 2)) *
          ((volume : Measure ℝ) (ball (0 : ℝ) ((2 : ℝ) ^ (j + 1)))) ^ (oneSubDivQ 2 ⊤)) =
        fun j : ℕ ↦ ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (ρ ^ j) := by
      ext j
      rw [hterm_eq _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ρ j]
      dsimp [ρ]
      rw [← Real.rpow_mul zero_le_two, mul_assoc 2, ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    rw [heq, ENNReal.tsum_mul_left, hgeom]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hDT : ∃ C_DT : ℝ, HasDyadicTail (volume : Measure ℝ) 0 (3 / 4) 2 ⊤ C_DT := by
    let C_DT : ℝ := (1 - ρ)⁻¹
    refine ⟨C_DT, hasDyadicTail_iff.mpr ⟨(one_le_inv₀ (sub_pos.mpr hρ_lt)).mpr
      (sub_le_self 1 hρ_pos.le), fun {r j₀} hr _ ↦ ?_⟩⟩
    let S := {j : ℕ // j₀ ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set ℝ)}
    let base : ℝ≥0∞ := ENNReal.ofReal (2 * ((2 : ℝ) ^ j₀ * r) ^ (-1 / 2 : ℝ))
    have hbase : ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ^ (-((3 / 4 : ℝ) * 2)) *
        ((volume : Measure ℝ) (ball (0 : ℝ) ((2 : ℝ) ^ j₀ * r))) ^ (oneSubDivQ 2 ⊤) = base :=
      hterm_eq _ (by positivity)
    have hterm : ∀ j : S,
        ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-((3 / 4 : ℝ) * 2)) *
          ((volume : Measure ℝ) (ball (0 : ℝ) ((2 : ℝ) ^ j.1 * r))) ^ (oneSubDivQ 2 ⊤) =
        ENNReal.ofReal (ρ ^ (j.1 - j₀)) * base := fun j ↦ by
      rw [hterm_eq _ (by positivity), ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le _)]
      congr 1
      have hsub : (2 : ℝ) ^ j.1 * r = (2 : ℝ) ^ (j.1 - j₀) * ((2 : ℝ) ^ j₀ * r) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel j.2.1]
      rw [hsub, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) (j.1 - j₀), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ρ (j.1 - j₀)]
      dsimp [ρ]
      rw [← Real.rpow_mul zero_le_two,
        show ((j.1 - j₀ : ℕ) : ℝ) * (-1 / 2) = (-1 / 2) * ((j.1 - j₀ : ℕ) : ℝ) by ring]
      ring
    rw [hbase]
    calc ∑' j : S, ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-((3 / 4 : ℝ) * 2)) *
            ((volume : Measure ℝ) (ball (0 : ℝ) ((2 : ℝ) ^ j.1 * r))) ^ (oneSubDivQ 2 ⊤)
      _ = (∑' j : S, ENNReal.ofReal (ρ ^ (j.1 - j₀))) * base := by
        rw [← ENNReal.tsum_mul_right]; exact tsum_congr hterm
      _ ≤ (∑' k : ℕ, ENNReal.ofReal (ρ ^ k)) * base :=
        mul_le_mul_left (tsum_comp_le_tsum_of_injective (fun a b hab ↦ by
          ext1; have := a.2.1; have := b.2.1; omega) (fun k ↦ ENNReal.ofReal (ρ ^ k))) base
      _ = ENNReal.ofReal C_DT * base := by rw [hgeom]
  refine ⟨isDoublingMeasureWith_two_volume_real, isReverseDoublingMeasureWith_half_volume_real,
    hdiam, hD1, hDT, fun hle ↦ ?_⟩
  let S := {j : ℕ // (1 : ℕ) ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * 1) ≤ ediam (univ : Set ℝ)}
  let f : S → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ j.1 * 1) ^ (-((3 / 4 : ℝ) * 2)) *
    ((volume : Measure ℝ) (ball (0 : ℝ) ((2 : ℝ) ^ j.1 * 1))) ^ (oneSubDivQ 2 ⊤)
  let j₁ : S := ⟨1, le_rfl, by rw [hdiam]; exact le_top⟩
  let j₂ : S := ⟨2, by omega, by rw [hdiam]; exact le_top⟩
  have hjne : j₁ ≠ j₂ := fun h ↦ by simpa [j₁, j₂] using congrArg Subtype.val h
  have hf1_lt : f j₁ < ⊤ := by
    dsimp [f, j₁]; rw [hterm_eq _ (by norm_num)]; exact ENNReal.ofReal_lt_top
  have hf2_pos : 0 < f j₂ := by
    dsimp [f, j₂]; rw [hterm_eq _ (by norm_num)]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hsum_ge : f j₁ + f j₂ ≤ ∑' j : S, f j := by
    have hfin := sum_le_tsum ({j₁, j₂} : Finset S) (f := f)
    rwa [Finset.sum_pair hjne] at hfin
  rw [one_mul] at hle
  have hlt : f j₁ < f j₁ + f j₂ := ENNReal.lt_add_right hf1_lt.ne hf2_pos.ne'
  exact (not_le_of_gt (hlt.trans_le hsum_ge)) hle

/-- **Erratum 3** (Reverse `η`-annular decay on full `[0, 1]`): on
`(EuclideanSpace ℝ (Fin 2), volume)`, the reverse `1`-annular decay inequality fails for every
constant `c_A ≥ 1` if `δ₁ ≤ δ₂` is allowed to reach `1` (`r = 1`, `δ₂ = 1`,
`δ₁ = 1 - (2 * c_A)⁻¹`). -/
theorem erratum_reverseAnnularDecay_full_unit_false_euclidean_two :
    ∀ c_A : ℝ, 1 ≤ c_A → ¬ (∀ {r δ₁ δ₂ : ℝ}, 0 < r → 0 ≤ δ₁ → δ₁ ≤ δ₂ → δ₂ ≤ 1 →
      ENNReal.ofReal (c_A⁻¹ * (δ₂ - δ₁) ^ (1 : ℝ)) *
          (volume : Measure (EuclideanSpace ℝ (Fin 2))) (ball 0 r) ≤
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          (ball 0 (r - δ₁ * r) \ ball 0 (r - δ₂ * r))) := by
  intro c_A hcA hrev
  have hcA_pos : 0 < c_A := zero_lt_one.trans_le hcA
  let δ₁ : ℝ := 1 - (2 * c_A)⁻¹
  have h2cA_ge : 2 ≤ 2 * c_A := by linarith
  have hinv_pos : 0 < (2 * c_A)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_le : (2 * c_A)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact (inv_le_inv₀ (by positivity) two_pos).mpr h2cA_ge
  have hδ₁0 : 0 ≤ δ₁ := by dsimp [δ₁]; linarith
  have hδ₁₂ : δ₁ ≤ 1 := by dsimp [δ₁]; linarith
  have hbound := hrev (r := 1) (δ₁ := δ₁) (δ₂ := 1) one_pos hδ₁0 hδ₁₂ le_rfl
  have hsub1 : (1 : ℝ) - δ₁ * 1 = (2 * c_A)⁻¹ := by dsimp [δ₁]; ring
  have hsub2 : (1 : ℝ) - (1 : ℝ) * 1 = 0 := by ring
  rw [hsub1, hsub2, ball_zero, sdiff_empty, Real.rpow_one,
    show 1 - δ₁ = (2 * c_A)⁻¹ by dsimp [δ₁]; ring,
    volume_ball_euclidean_two_eq _ hinv_pos.le] at hbound
  have hvol1_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))) (ball 0 1) :=
    measure_ball_pos_of_openPos volume 0 one_pos
  have hvol1_ne : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (ball 0 1) ≠ ⊤ :=
    measure_ball_ne_top_of_bounded
  have hcoef_le := (ENNReal.mul_le_mul_iff_left hvol1_pos.ne' hvol1_ne).mp hbound
  have hcoef_real : c_A⁻¹ * (2 * c_A)⁻¹ ≤ ((2 * c_A)⁻¹) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcoef_le
  have hlt : ((2 * c_A)⁻¹) ^ 2 < c_A⁻¹ * (2 * c_A)⁻¹ := by
    rw [sq]
    exact mul_lt_mul_of_pos_right (by
      rw [inv_lt_inv₀ (by positivity) hcA_pos]; linarith) hinv_pos
  linarith

/-- **Erratum 4a** (`Corollary 1.3(iii)` across `p ≠ p'`): on `(ℝ, volume)`, even when `s * p =
s' * p' = 1` and `q ≤ p`, `q' ≤ p'` (so `(D2)` holds for both), `relCap volume (1 / 2) 2
(ENNReal.ofReal 2) (ball 0 r) (ball 0 R)` and `relCap volume (1 / 3) 3 (ENNReal.ofReal 3)
(ball 0 r) (ball 0 R)` are not uniformly comparable across `0 < 2 * r ≤ R`. -/
theorem erratum_cor13_iii_unconditional_p_false :
    IsDoublingMeasureWith 2 (volume : Measure ℝ) ∧
    IsReverseDoublingMeasureWith (1 / 2 : ℝ≥0) (volume : Measure ℝ) ∧
    ediam (univ : Set ℝ) = ⊤ ∧
    ¬ (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r R : ℝ}, 0 < r → 2 * r ≤ R →
      ENNReal.ofReal (4 * R) < ediam (univ : Set ℝ) →
      ENNReal.ofReal c * relCap (volume : Measure ℝ) (1 / 3) 3 (ENNReal.ofReal 3)
          (ball 0 r) (ball 0 R) ≤
        relCap (volume : Measure ℝ) (1 / 2) 2 (ENNReal.ofReal 2) (ball 0 r) (ball 0 R) ∧
      relCap (volume : Measure ℝ) (1 / 2) 2 (ENNReal.ofReal 2) (ball 0 r) (ball 0 R) ≤
        ENNReal.ofReal C * relCap (volume : Measure ℝ) (1 / 3) 3 (ENNReal.ofReal 3)
          (ball 0 r) (ball 0 R)) := by
  have hD : IsDoublingMeasureWith 2 (volume : Measure ℝ) :=
    isDoublingMeasureWith_two_volume_real
  have hRD : IsReverseDoublingMeasureWith (1 / 2 : ℝ≥0) (volume : Measure ℝ) :=
    isReverseDoublingMeasureWith_half_volume_real
  have hdiam : ediam (univ : Set ℝ) = ⊤ := ediam_univ_real_eq_top
  refine ⟨hD, hRD, hdiam, ?_⟩
  rintro ⟨c, C, _, hC, hcomp⟩
  obtain ⟨c₂, _, hc₂, _, htwo₂⟩ := relCap_fat_annulus_two_sided_of_le hD hRD (0 : ℝ)
    (s := 1 / 2) (p := 2) (q := ENNReal.ofReal 2) (by norm_num) (by norm_num)
    (by norm_num) (ENNReal.ofReal_pos.mpr (by norm_num)) le_rfl
  obtain ⟨_, C₃, _, hC₃, htwo₃⟩ := relCap_fat_annulus_two_sided_of_le hD hRD (0 : ℝ)
    (s := 1 / 3) (p := 3) (q := ENNReal.ofReal 3) (by norm_num) (by norm_num)
    (by norm_num) (ENNReal.ofReal_pos.mpr (by norm_num)) le_rfl
  let N : ℝ := max 2 (C * C₃ / c₂ + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN_pos : 0 < N := by linarith
  let r : ℝ := Real.exp (-N)
  have hr_pos : 0 < r := Real.exp_pos (-N)
  have h2r_le : 2 * r ≤ 1 := by
    have hexp : 2 ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
    calc 2 * r = 2 * (Real.exp N)⁻¹ := by simp [r, Real.exp_neg]
      _ ≤ Real.exp N * (Real.exp N)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos N).ne'
  have hr1 : r ≤ 1 := by linarith
  have hint_eq : ∀ lam : ℝ,
      ∫ r' in r..1, (r' ^ (1 : ℝ) / (volume : Measure ℝ).real (ball 0 r')) ^ lam / r' =
        (1 / 2 : ℝ) ^ lam * N := fun lam ↦ by
    have hcongr : ∀ r' ∈ uIcc r 1,
        (r' ^ (1 : ℝ) / (volume : Measure ℝ).real (ball 0 r')) ^ lam / r' =
          (1 / 2 : ℝ) ^ lam * r'⁻¹ := fun r' hr' ↦ by
      rw [uIcc_of_le hr1] at hr'
      have hr'_pos : 0 < r' := hr_pos.trans_le hr'.1
      have hvol : (volume : Measure ℝ).real (ball 0 r') = 2 * r' := by
        rw [Measure.real, Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
      rw [hvol, Real.rpow_one, show r' / (2 * r') = 1 / 2 by field_simp [hr'_pos.ne'],
        div_eq_mul_inv]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hr_pos one_pos, Real.log_div one_ne_zero hr_pos.ne', Real.log_one,
      zero_sub, show r = Real.exp (-N) from rfl, Real.log_exp]
    ring
  have hdiam4 : ENNReal.ofReal (4 * (1 : ℝ)) < ediam (univ : Set ℝ) := by
    rw [hdiam]; exact ENNReal.ofReal_lt_top
  have hlow₂ := ((htwo₂ hr_pos h2r_le hdiam4).1 (by norm_num)).1
  have hup₃ := ((htwo₃ hr_pos h2r_le hdiam4).1 (by norm_num)).2
  have hcmp := (hcomp hr_pos h2r_le hdiam4).2
  have hval₂ : (∫ r' in r..1,
      (r' ^ ((1 / 2 : ℝ) * 2) / (volume : Measure ℝ).real (ball 0 r')) ^
        (1 / ((2 : ℝ) - 1)) / r') ^ (1 - (2 : ℝ)) = 2 / N := by
    rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num,
      show (1 - (2 : ℝ)) = -1 by norm_num, hint_eq 1, Real.rpow_one,
      Real.rpow_neg (by positivity), Real.rpow_one]
    field_simp [hN_pos.ne']
  have hval₃ : (∫ r' in r..1,
      (r' ^ ((1 / 3 : ℝ) * 3) / (volume : Measure ℝ).real (ball 0 r')) ^
        (1 / ((3 : ℝ) - 1)) / r') ^ (1 - (3 : ℝ)) = 2 / N ^ 2 := by
    rw [show (1 / 3 : ℝ) * 3 = 1 by norm_num, show (1 : ℝ) / ((3 : ℝ) - 1) = 1 / 2 by norm_num,
      show (1 - (3 : ℝ)) = -2 by norm_num, hint_eq (1 / 2),
      Real.mul_rpow (by positivity) hN_pos.le,
      ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_one, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num,
      Real.rpow_neg hN_pos.le, show N ^ (2 : ℝ) = N ^ (2 : ℕ) by norm_cast,
      ← div_eq_mul_inv]
  rw [hval₂] at hlow₂
  rw [hval₃] at hup₃
  have hchain : ENNReal.ofReal (c₂ * (2 / N)) ≤ ENNReal.ofReal (C * (C₃ * (2 / N ^ 2))) := by
    calc ENNReal.ofReal (c₂ * (2 / N))
      _ ≤ relCap (volume : Measure ℝ) (1 / 2) 2 (ENNReal.ofReal 2) (ball 0 r) (ball 0 1) :=
        hlow₂
      _ ≤ ENNReal.ofReal C * relCap (volume : Measure ℝ) (1 / 3) 3 (ENNReal.ofReal 3)
            (ball 0 r) (ball 0 1) := hcmp
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (C₃ * (2 / N ^ 2)) := mul_le_mul_right hup₃ _
      _ = ENNReal.ofReal (C * (C₃ * (2 / N ^ 2))) := (ENNReal.ofReal_mul hC.le).symm
  have hreal : c₂ * (2 / N) ≤ C * (C₃ * (2 / N ^ 2)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hmul : c₂ * N ≤ C * C₃ := by
    have hmul' := mul_le_mul_of_nonneg_right hreal (show 0 ≤ N ^ 2 / 2 by positivity)
    have : c₂ * (2 / N) * (N ^ 2 / 2) = c₂ * N := by field_simp [hN_pos.ne']
    have : C * (C₃ * (2 / N ^ 2)) * (N ^ 2 / 2) = C * C₃ := by field_simp [hN_pos.ne']
    linarith
  have hgt : C * C₃ < c₂ * N :=
    (div_lt_iff₀' hc₂).mp (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  linarith

/-- **Erratum 4b** (`Corollary` of thin annuli and `Corollary 1.3(iii)` without `(D2)`): on
`(EuclideanSpace ℝ (Fin 1), volume)`, all `Theorem 4.4` hypotheses hold for `s = 1 / 2`, `p = 2`,
`q = ENNReal.ofReal 2`, and `s' * p' = 1 = s * p` for `s' = 1 / 2, p' = 2, q' = ⊤`, yet the
`q' = ⊤` capacity blows up to `⊤` on both thin and fat annuli while the `q = 2` capacity is
finite. -/
theorem erratum_thin_cor_missing_d2_false :
    IsDoublingMeasureWith ((2 : ℝ≥0) ^ 1) (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
    IsReverseDoublingMeasureWith ((2⁻¹ : ℝ≥0) ^ 1)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
    TauCeti.IsLengthSpace (EuclideanSpace ℝ (Fin 1)) ∧
    HasUpperAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 1 1 ∧
    HasReverseAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 1 1 ∧
    ediam (univ : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ ∧
    relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 (ENNReal.ofReal 2)
      (ball 0 1) (ball 0 (1 + (1 / 2) * 1)) < ⊤ ∧
    relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 ⊤
      (ball 0 1) (ball 0 (1 + (1 / 2) * 1)) = ⊤ ∧
    relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 (ENNReal.ofReal 2)
      (ball 0 1) (ball 0 2) < ⊤ ∧
    relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 ⊤
      (ball 0 1) (ball 0 2) = ⊤ ∧
    ¬ (∃ C : ℝ, 0 < C ∧
      relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 ⊤
        (ball 0 1) (ball 0 (1 + (1 / 2) * 1)) ≤
        ENNReal.ofReal C * relCap (volume : Measure (EuclideanSpace ℝ (Fin 1)))
          (1 / 2) 2 (ENNReal.ofReal 2) (ball 0 1) (ball 0 (1 + (1 / 2) * 1))) ∧
    ¬ (∃ C : ℝ, 0 < C ∧
      relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 ⊤
        (ball 0 1) (ball 0 2) ≤
        ENNReal.ofReal C * relCap (volume : Measure (EuclideanSpace ℝ (Fin 1)))
          (1 / 2) 2 (ENNReal.ofReal 2) (ball 0 1) (ball 0 2)) := by
  have hD : IsDoublingMeasureWith ((2 : ℝ≥0) ^ 1)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    isDoublingMeasureWith_volume_euclidean 1
  have hRD : IsReverseDoublingMeasureWith ((2⁻¹ : ℝ≥0) ^ 1)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    isReverseDoublingMeasureWith_volume_euclidean 1
  have hA_up : HasUpperAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 1 1 := by
    simpa using hasUpperAnnularDecay_volume_euclidean 1 0
  have hA_rev : HasReverseAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 1 1 := by
    simpa using hasReverseAnnularDecay_volume_euclidean 1 0
  have hdiam : ediam (univ : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ :=
    ediam_univ_euclidean_eq_top 1
  have hthin_fin := relCap_thin_euclidean_one_half_lt_top
  have hfat_fin : relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2
      (ENNReal.ofReal 2) (ball 0 1) (ball 0 2) < ⊤ := by
    obtain ⟨C, _, hub⟩ := relCap_ball_two_mul_le hD (O := (0 : EuclideanSpace ℝ (Fin 1)))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 2)
      (ENNReal.ofReal_pos.mpr (by norm_num)) (C_DT := 1) (Or.inl le_rfl)
    have hbd := hub (r := 1) one_pos
    rw [mul_one] at hbd
    exact hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top
      measure_ball_ne_top_of_bounded (ENNReal.ofReal_pos.mpr (by positivity)).ne'))
  have hD1 : dyadicSum (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 (1 / 2) 2 ⊤ = ⊤ := by
    refine dyadicSum_volume_euclidean_eq_top 1 0 (by norm_num)
      (ENNReal.ofReal_lt_top (r := (2 : ℝ))) ?_
    rw [divQ_top, sub_zero, Nat.cast_one]
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball 0 1) :=
    measure_ball_pos_of_openPos volume 0 one_pos
  have hthin_top : relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 ⊤
      (ball 0 1) (ball 0 (1 + (1 / 2) * 1)) = ⊤ :=
    relCap_eq_top_of_dyadicSum_eq_top hD hRD hdiam (by norm_num) (by norm_num)
      ENNReal.ofReal_lt_top hD1 isBounded_ball hball_pos
  have hfat_top : relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 ⊤
      (ball 0 1) (ball 0 2) = ⊤ :=
    relCap_eq_top_of_dyadicSum_eq_top hD hRD hdiam (by norm_num) (by norm_num)
      ENNReal.ofReal_lt_top hD1 isBounded_ball hball_pos
  refine ⟨hD, hRD, inferInstance, hA_up, hA_rev, hdiam, hthin_fin, hthin_top, hfat_fin, hfat_top,
    fun ⟨C, _, hle⟩ ↦ ?_, fun ⟨C, _, hle⟩ ↦ ?_⟩
  · rw [hthin_top] at hle
    exact (not_le_of_gt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hthin_fin)) hle
  · rw [hfat_top] at hle
    exact (not_le_of_gt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfat_fin)) hle

/-- **Erratum 5** (`Corollary 4.8` without `s * p < η`): on `(EuclideanSpace ℝ (Fin 1), volume)` at
`O = 0`, `η = 1`, `c_A = 1`, `r = 1`, `ε = 1 / 2`, `s = 1 / 2`, `p = 2`, `q = ENNReal.ofReal 2`,
every assumption of `Theorem 4.4` holds (`s * p = 1 ≥ η = 1`), the thin-annulus capacity is
finite, yet `fracEnergy` of `1_{ball 0 1}` is `⊤`. -/
theorem erratum_cor48_supercritical_false :
    IsDoublingMeasureWith ((2 : ℝ≥0) ^ 1) (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
    IsReverseDoublingMeasureWith ((2⁻¹ : ℝ≥0) ^ 1)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
    TauCeti.IsLengthSpace (EuclideanSpace ℝ (Fin 1)) ∧
    HasUpperAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 1 1 ∧
    HasReverseAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 1 1 ∧
    ediam (univ : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ ∧
    relCap (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 (ENNReal.ofReal 2)
      (ball 0 1) (ball 0 (1 + (1 / 2) * 1)) < ⊤ ∧
    fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 (ENNReal.ofReal 2)
      ((ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator fun _ ↦ (1 : ℝ)) = ⊤ ∧
    ¬ (∃ C : ℝ, 0 < C ∧
      fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 (ENNReal.ofReal 2)
        ((ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator fun _ ↦ (1 : ℝ)) ≤
        ENNReal.ofReal C * relCap (volume : Measure (EuclideanSpace ℝ (Fin 1)))
          (1 / 2) 2 (ENNReal.ofReal 2) (ball 0 1) (ball 0 (1 + (1 / 2) * 1))) := by
  have hcap_fin := relCap_thin_euclidean_one_half_lt_top
  let u : EuclideanSpace ℝ (Fin 1) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator fun _ ↦ (1 : ℝ)
  let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  let δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun k ↦ ball (pt (1 - 3 * δ k)) (δ k)
  let F : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun k ↦ ball (pt (1 + 3 * δ k)) (δ k)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_le : ∀ k, δ k ≤ 1 / 8 := fun k ↦ by
    dsimp [δ]; rw [pow_add, show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    exact mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hS_coord : ∀ {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)}, x ∈ S k →
      1 - 4 * δ k < WithLp.ofLp x 0 ∧ WithLp.ofLp x 0 < 1 - 2 * δ k := fun {k x} hx ↦ by
    have hdx : |WithLp.ofLp x 0 - (1 - 3 * δ k)| < δ k := by
      simpa [S, pt, mem_ball, dist_euclidean_one] using hx
    exact ⟨by linarith [(abs_lt.mp hdx).1], by linarith [(abs_lt.mp hdx).2]⟩
  have hF_coord : ∀ {k : ℕ} {y : EuclideanSpace ℝ (Fin 1)}, y ∈ F k →
      1 + 2 * δ k < WithLp.ofLp y 0 ∧ WithLp.ofLp y 0 < 1 + 4 * δ k := fun {k y} hy ↦ by
    have hdy : |WithLp.ofLp y 0 - (1 + 3 * δ k)| < δ k := by
      simpa [F, pt, mem_ball, dist_euclidean_one] using hy
    exact ⟨by linarith [(abs_lt.mp hdy).1], by linarith [(abs_lt.mp hdy).2]⟩
  have hS_sub : ∀ {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)}, x ∈ S k → x ∈ ball 0 1 :=
    fun {k x} hx ↦ by
      obtain ⟨hx1, hx2⟩ := hS_coord hx; have h8 := hδ_le k; have hpos := hδ_pos k
      rw [mem_ball, dist_zero_euclidean_one]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hF_compl : ∀ {k : ℕ} {y : EuclideanSpace ℝ (Fin 1)}, y ∈ F k → y ∉ ball 0 1 :=
    fun {k y} hy hyB ↦ by
      obtain ⟨hy1, _⟩ := hF_coord hy; have hpos := hδ_pos k
      rw [mem_ball, dist_zero_euclidean_one] at hyB; linarith [(abs_lt.mp hyB).2]
  have hS_disj : Pairwise fun a b ↦ Disjoint (S a) (S b) := by
    have hlt : ∀ {a b : ℕ}, a < b → Disjoint (S a) (S b) := fun {a b} hab ↦ by
      rw [disjoint_left]; intro x hxa hxb
      obtain ⟨_, hxa2⟩ := hS_coord hxa; obtain ⟨hxb1, _⟩ := hS_coord hxb
      have hδ_ab : 2 * δ b ≤ δ a := by
        have hle : (1 / 2 : ℝ) ^ (b + 3) ≤ (1 / 2 : ℝ) ^ (a + 4) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        dsimp [δ]
        calc 2 * (1 / 2 : ℝ) ^ (b + 3) ≤ 2 * (1 / 2 : ℝ) ^ (a + 4) := by linarith
          _ = (1 / 2 : ℝ) ^ (a + 3) := by rw [pow_succ']; ring
      linarith
    exact fun a b hab ↦ (lt_or_gt_of_ne hab).elim (fun h ↦ hlt h) fun h ↦ (hlt h).symm
  have hpiece : ∀ k : ℕ,
      ENNReal.ofReal (1 / 32 : ℝ) ≤
        ∫⁻ x in S k, (fracInner volume (1 / 2) (ENNReal.ofReal 2) u x) ^ (2 : ℝ) ∂volume :=
    fun k ↦ by
      have hpt_x : ∀ x ∈ S k, ENNReal.ofReal ((64 * δ k)⁻¹) ≤
          (fracInner volume (1 / 2) (ENNReal.ofReal 2) u x) ^ (2 : ℝ) := fun x hx ↦ by
        obtain ⟨hx1, hx2⟩ := hS_coord hx
        have hux : u x = 1 := indicator_of_mem (hS_sub hx) _
        have hker : ∀ y ∈ F k, ENNReal.ofReal ((128 * (δ k) ^ 2)⁻¹) ≤
            fracKernel (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 u x y :=
          fun y hy ↦ by
            obtain ⟨hy1, hy2⟩ := hF_coord hy
            have huy : u y = 0 := indicator_of_notMem (hF_compl hy) _
            have hdist_eq : dist x y = WithLp.ofLp y 0 - WithLp.ofLp x 0 := by
              rw [dist_euclidean_one, abs_of_neg (by linarith [hδ_pos k])]; ring
            have hdist_pos : 0 < dist x y := by linarith [hδ_pos k]
            have hdist_lt : dist x y < 8 * δ k := by linarith
            rw [fracKernel_of_dist_pos two_pos hdist_pos, hux, huy]
            have hnum : ENNReal.ofReal (|(1 : ℝ) - 0| ^ (2 : ℝ)) = 1 := by norm_num
            have hden_le : ENNReal.ofReal (dist x y ^ ((1 / 2 : ℝ) * 2)) *
                (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball x (dist x y)) ≤
                ENNReal.ofReal (128 * (δ k) ^ 2) := by
              rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
                volume_ball_euclidean_one x hdist_pos.le, ← ENNReal.ofReal_mul hdist_pos.le]
              exact ENNReal.ofReal_le_ofReal (by nlinarith [hδ_pos k])
            rw [hnum, one_div]
            calc ENNReal.ofReal ((128 * (δ k) ^ 2)⁻¹)
              _ = (ENNReal.ofReal (128 * (δ k) ^ 2))⁻¹ :=
                ENNReal.ofReal_inv_of_pos (by positivity)
              _ ≤ (ENNReal.ofReal (dist x y ^ ((1 / 2 : ℝ) * 2)) *
                    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball x (dist x y)))⁻¹ :=
                ENNReal.inv_le_inv.mpr hden_le
        have hF_vol : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (F k) =
            ENNReal.ofReal (2 * δ k) := volume_ball_euclidean_one _ (hδ_pos k).le
        have hint_y : ENNReal.ofReal ((64 * δ k)⁻¹) ≤
            ∫⁻ y, fracKernel (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2 u x y
              ∂volume := by
          have hset : ENNReal.ofReal ((128 * (δ k) ^ 2)⁻¹) *
              (volume : Measure (EuclideanSpace ℝ (Fin 1))) (F k) ≤
              ∫⁻ y in F k, fracKernel volume (1 / 2) 2 u x y ∂volume :=
            setLIntegral_const_le_local measurableSet_ball hker
          have hprod : ENNReal.ofReal ((128 * (δ k) ^ 2)⁻¹) * ENNReal.ofReal (2 * δ k) =
              ENNReal.ofReal ((64 * δ k)⁻¹) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; have hdk : δ k ≠ 0 := (hδ_pos k).ne'; field_simp [hdk]; ring
          rw [hF_vol, hprod] at hset
          exact hset.trans (setLIntegral_le_lintegral _ _)
        have hq2 : (ENNReal.ofReal 2).toReal = 2 := ENNReal.toReal_ofReal (by norm_num)
        rw [fracInner_of_ne_top _ _ ENNReal.ofReal_ne_top, hq2, ← ENNReal.rpow_mul,
          one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
        exact hint_y
      have hS_vol : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (S k) =
          ENNReal.ofReal (2 * δ k) := volume_ball_euclidean_one _ (hδ_pos k).le
      have hset : ENNReal.ofReal ((64 * δ k)⁻¹) *
          (volume : Measure (EuclideanSpace ℝ (Fin 1))) (S k) ≤
          ∫⁻ x in S k, (fracInner volume (1 / 2) (ENNReal.ofReal 2) u x) ^ (2 : ℝ) ∂volume :=
        setLIntegral_const_le_local measurableSet_ball hpt_x
      have hprod : ENNReal.ofReal ((64 * δ k)⁻¹) * ENNReal.ofReal (2 * δ k) =
          ENNReal.ofReal (1 / 32 : ℝ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; have hdk : δ k ≠ 0 := (hδ_pos k).ne'; field_simp [hdk]; ring
      rwa [hS_vol, hprod] at hset
  have henergy_top : fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 / 2) 2
      (ENNReal.ofReal 2) u = ⊤ := by
    rw [fracEnergy_def]
    refine le_antisymm le_top ?_
    calc (⊤ : ℝ≥0∞)
      _ = ∑' _ : ℕ, ENNReal.ofReal (1 / 32 : ℝ) :=
        (tsum_const_pos_eq_top (ENNReal.ofReal_pos.mpr (by norm_num))).symm
      _ ≤ ∑' k : ℕ, ∫⁻ x in S k,
            (fracInner volume (1 / 2) (ENNReal.ofReal 2) u x) ^ (2 : ℝ) ∂volume :=
        tsum_le_tsum hpiece
      _ = ∫⁻ x in ⋃ k : ℕ, S k,
            (fracInner volume (1 / 2) (ENNReal.ofReal 2) u x) ^ (2 : ℝ) ∂volume :=
        (lintegral_iUnion (fun _ ↦ measurableSet_ball) hS_disj _).symm
      _ ≤ ∫⁻ x, (fracInner volume (1 / 2) (ENNReal.ofReal 2) u x) ^ (2 : ℝ) ∂volume :=
        setLIntegral_le_lintegral _ _
  exact ⟨isDoublingMeasureWith_volume_euclidean 1,
    isReverseDoublingMeasureWith_volume_euclidean 1, inferInstance,
    by simpa using hasUpperAnnularDecay_volume_euclidean 1 0,
    by simpa using hasReverseAnnularDecay_volume_euclidean 1 0,
    ediam_univ_euclidean_eq_top 1, hcap_fin, henergy_top, fun ⟨C, _, hle⟩ ↦ by
      rw [henergy_top] at hle
      exact (not_le_of_gt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcap_fin)) hle⟩

end Errata

end Papers.arxiv_2610_24752

end
