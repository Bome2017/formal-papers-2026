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

public import Papers.arxiv_2606_02065.Defs

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Almost-Sure Regularity, General Position, and Cell Boundedness

Almost-sure structural properties of a Poisson point process `N` on `ℝ^d × ℝ` with intensity
`(volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas`, where `Fmeas` is locally finite and
supported on `(0, ∞)`:

- `nullSingletonClass_volume_prod`: atomlessness of `volume.prod Fmeas` (`1 ≤ d`).
- `ae_simple_support_and_fst_injective`: simplicity (`N ω {p} ≤ 1`), local finiteness,
  integer-valuedness, and spatial-coordinate injectivity on `(N ω).support`.
- `ae_locallyFinite_power_support`: local finiteness of Laguerre power sublevel sets.
- `ae_convexHull_fst_support_eq_univ`: convex hull of generator locations fills `ℝ^d`.
- `ae_no_affine_dependent_support`: general position Condition 1 (`2 ≤ d`).
- `ae_no_equal_power_support`: general position Condition 2 (`1 ≤ d`).
- `ae_ae_unique_laguerre_minimizer`: almost every `y ∈ ℝ^d` lies in a unique Laguerre cell.
- `ae_bounded_laguerreCell`, `ae_integrable_cell`, `cellCentroid_markedShift_of_ae`: almost-sure
  boundedness and Lebesgue integrability of all Laguerre cells and shift equivariance of
  centroids.

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 2 (lines 210–242). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal NNReal Topology Matrix
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_02065

section IntensityPreliminaries

/-- For `1 ≤ d` (`[NeZero d]`), the product intensity `volume.prod Fmeas` has no singletons of
positive measure, even when `Fmeas` has atoms. -/
lemma nullSingletonClass_volume_prod {d : ℕ} [NeZero d] (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] :
    NullSingletonClass ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas) := by
  refine ⟨fun ⟨x, h⟩ ↦ ?_⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, measure_singleton, zero_mul]

/-- The product intensity `volume.prod Fmeas` is finite on compact sets. -/
lemma isFiniteMeasureOnCompacts_volume_prod {d : ℕ} (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] :
    IsFiniteMeasureOnCompacts
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas) := by
  refine ⟨fun K hK ↦ ?_⟩
  have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) :=
    fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top
    (hK.image continuous_snd).measure_lt_top

end IntensityPreliminaries

section SimplicityAndLocalFiniteness

private lemma ae_eventually_notMem_of_le_mul_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Set Ω} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hE : ∀ k : ℕ, P (E k) ≤ ENNReal.ofReal (C * r ^ k)) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in Filter.atTop, ω ∉ E k := by
  have hsum : ENNReal.ofReal C * ∑' k : ℕ, ENNReal.ofReal r ^ k ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr hr1)).ne
  refine ae_eventually_notMem (ne_top_of_le_ne_top hsum ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ (hE k).trans ?_
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow hr0]

private lemma one_le_measure_singleton_of_mem_support {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ξ : Measure X) [IsLocallyFiniteMeasure ξ]
    (hInt : ξ.IsIntegerValued) {p : X} (hp : p ∈ ξ.support) : (1 : ℝ≥0∞) ≤ ξ {p} := by
  have hp_ne : ξ {p} ≠ 0 := by
    rwa [support_eq_atoms_of_isLocallyFinite_isIntegerValued ξ hInt] at hp
  obtain ⟨n, hn⟩ :=
    hInt.exists_eq_natCast (measurableSet_singleton p) isCompact_singleton.measure_lt_top
  rw [hn] at hp_ne ⊢
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hp_ne (by simp [h0]))

private lemma finite_support_inter_of_measure_lt_top {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ξ : Measure X) [IsLocallyFiniteMeasure ξ]
    (hInt : ξ.IsIntegerValued) {K : Set X} (hK : ξ K < ∞) :
    (ξ.support ∩ K).Finite := by
  by_contra hinf
  obtain ⟨S, hSK, hS_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (⌊(ξ K).toReal⌋₊ + 1)
  have h2 : ((S.card : ℕ) : ℝ≥0∞) ≤ ∑ p ∈ S, ξ {p} := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum
      fun p hp ↦ one_le_measure_singleton_of_mem_support ξ hInt (hSK hp).1
  have h3 : ∑ p ∈ S, ξ {p} = ξ (S : Set X) := by
    rw [← MeasureTheory.measure_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
    congr 1; ext x; simp
  have hsum_le : ((S.card : ℕ) : ℝ≥0∞) ≤ ξ K :=
    h2.trans (h3.symm ▸ measure_mono fun p hp ↦ (hSK hp).2)
  rw [hS_card] at hsum_le
  have hlt_real : (ξ K).toReal < ((⌊(ξ K).toReal⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one (ξ K).toReal
  have hlt : ξ K < ((⌊(ξ K).toReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
    calc ξ K = ENNReal.ofReal (ξ K).toReal := (ENNReal.ofReal_toReal hK.ne).symm
      _ < ENNReal.ofReal ((⌊(ξ K).toReal⌋₊ + 1 : ℕ) : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real
      _ = ((⌊(ξ K).toReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
  exact not_lt_of_ge hsum_le hlt

private lemma poissonMeasure_two_le_le (r : ℝ≥0) :
    ProbabilityTheory.poissonMeasure r {k : ℕ | 2 ≤ k} ≤
      ENNReal.ofReal ((r : ℝ) ^ 2) := by
  have hsum := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 2
  have hle : ∀ k : ℕ, ({k : ℕ | 2 ≤ k}.indicator (fun _ ↦ (2 : ℝ≥0∞)) k) ≤
      ENNReal.ofReal (k.descFactorial 2 : ℝ) := by
    intro k
    by_cases hk : 2 ≤ k
    · simp only [mem_ofPred_eq, hk, indicator_of_mem]
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      have hmul : 1 * 2 ≤ (k - 1) * k := Nat.mul_le_mul (by omega) hk
      exact_mod_cast le_trans (by norm_num) hmul
    · simp [hk]
  have hint :
      ∫⁻ k : ℕ, ({k : ℕ | 2 ≤ k}.indicator (fun _ ↦ (2 : ℝ≥0∞)) k)
        ∂ProbabilityTheory.poissonMeasure r ≤
      ∫⁻ k : ℕ, ENNReal.ofReal (k.descFactorial 2 : ℝ)
        ∂ProbabilityTheory.poissonMeasure r := lintegral_mono hle
  rw [lintegral_indicator_const (MeasurableSet.of_discrete) (2 : ℝ≥0∞),
    TauCeti.Probability.lintegral_ofReal_poissonMeasure
      (fun _ ↦ Nat.cast_nonneg _) r hsum] at hint
  exact (le_mul_of_one_le_left' (by norm_num) :
    ProbabilityTheory.poissonMeasure r {k : ℕ | 2 ≤ k} ≤ 2 * _).trans hint

private def dyadicBox {d : ℕ} (R m : ℕ) (k : Fin d → Fin (2 ^ m)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ico (-(R : ℝ) + (k i : ℝ) * (2 * (R : ℝ) / (2 : ℝ) ^ m))
    (-(R : ℝ) + ((k i : ℝ) + 1) * (2 * (R : ℝ) / (2 : ℝ) ^ m))}

private lemma measurableSet_dyadicBox {d : ℕ} (R m : ℕ) (k : Fin d → Fin (2 ^ m)) :
    MeasurableSet (dyadicBox R m k) := by
  let δ : ℝ := 2 * (R : ℝ) / (2 : ℝ) ^ m
  rw [show dyadicBox R m k = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Set.Ico (-(R : ℝ) + (k i : ℝ) * δ) (-(R : ℝ) + ((k i : ℝ) + 1) * δ) by
    ext; simp [dyadicBox, δ]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma mem_iUnion_dyadicBox_of_norm_lt {d : ℕ} {R : ℕ} (hR : 1 ≤ R) (m : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < R) :
    x ∈ ⋃ k : Fin d → Fin (2 ^ m), dyadicBox R m k := by
  have hR_pos : (0 : ℝ) < R := by positivity
  have hδ : (0 : ℝ) < 2 * (R : ℝ) / (2 : ℝ) ^ m := by positivity
  have hk : ∀ i : Fin d, ∃ ki : Fin (2 ^ m),
      x i ∈ Set.Ico (-(R : ℝ) + (ki : ℝ) * (2 * (R : ℝ) / (2 : ℝ) ^ m))
        (-(R : ℝ) + ((ki : ℝ) + 1) * (2 * (R : ℝ) / (2 : ℝ) ^ m)) := by
    intro i
    have hxi := abs_lt.mp ((PiLp.norm_apply_le x i).trans_lt hx)
    let s : ℝ := (x i + (R : ℝ)) / (2 * (R : ℝ) / (2 : ℝ) ^ m)
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hxi.1]) hδ.le
    have hs_lt : s < (2 ^ m : ℕ) := by
      rw [div_lt_iff₀ hδ]
      have hmul : ((2 ^ m : ℕ) : ℝ) * (2 * (R : ℝ) / (2 : ℝ) ^ m) = 2 * (R : ℝ) := by
        push_cast; field_simp
      linarith [hxi.2]
    have hn_lt : ⌊s⌋₊ < 2 ^ m := by
      by_contra! hge
      have : ((2 ^ m : ℕ) : ℝ) ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast hge
      linarith [Nat.floor_le hs0]
    refine ⟨⟨⌊s⌋₊, hn_lt⟩, ?_, ?_⟩
    · have h1 : (⌊s⌋₊ : ℝ) * (2 * (R : ℝ) / (2 : ℝ) ^ m) ≤ x i + (R : ℝ) :=
        (le_div_iff₀ hδ).mp (Nat.floor_le hs0)
      linarith
    · have h1 : x i + (R : ℝ) < ((⌊s⌋₊ : ℝ) + 1) * (2 * (R : ℝ) / (2 : ℝ) ^ m) :=
        (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one s)
      linarith
  choose k hk using hk
  exact mem_iUnion.mpr ⟨k, hk⟩

private lemma volume_dyadicBox {d : ℕ} (R m : ℕ) (k : Fin d → Fin (2 ^ m)) :
    volume (dyadicBox R m k) = ENNReal.ofReal ((2 * (R : ℝ) / (2 : ℝ) ^ m) ^ d) := by
  let δ : ℝ := 2 * (R : ℝ) / (2 : ℝ) ^ m
  have hpre : dyadicBox R m k =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
        (Set.univ.pi fun i ↦ Set.Ico (-(R : ℝ) + (k i : ℝ) * δ)
          (-(R : ℝ) + ((k i : ℝ) + 1) * δ)) := by
    ext x; simp [dyadicBox, δ]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  have hterm (i : Fin d) :
      volume (Set.Ico (-(R : ℝ) + (k i : ℝ) * δ) (-(R : ℝ) + ((k i : ℝ) + 1) * δ)) =
        ENNReal.ofReal δ := by rw [Real.volume_Ico]; congr 1; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- Almost surely a Poisson random measure `N` with intensity `volume.prod Fmeas` (`1 ≤ d`,
`Fmeas (Iic 0) = 0`) is integer-valued, locally finite, supported in `ℝ^d × (0, ∞)`, simple
(`N ω {p} ≤ 1`), and has injective spatial projection `Prod.fst` on `(N ω).support`. -/
theorem ae_simple_support_and_fst_injective {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P,
      (N ω).IsIntegerValued ∧
      IsLocallyFiniteMeasure (N ω) ∧
      N ω (Set.univ ×ˢ Set.Iic (0 : ℝ)) = 0 ∧
      (∀ p : EuclideanSpace ℝ (Fin d) × ℝ, N ω {p} ≤ 1) ∧
      (∀ p ∈ (N ω).support, ∀ q ∈ (N ω).support, p.1 = q.1 → p = q) := by
  let := isFiniteMeasureOnCompacts_volume_prod (d := d) Fmeas
  let Λ := ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas)
  have hbox_ae (R : ℕ) : ∀ᵐ ω ∂P, ∃ m : ℕ, ∀ k : Fin d → Fin (2 ^ m),
      N ω (dyadicBox R m k ×ˢ Set.Ioc (0 : ℝ) R) < 2 := by
    let A (m : ℕ) (k : Fin d → Fin (2 ^ m)) := dyadicBox R m k ×ˢ Set.Ioc (0 : ℝ) R
    have hA_meas (m k) : MeasurableSet (A m k) :=
      (measurableSet_dyadicBox R m k).prod measurableSet_Ioc
    have hA_lt (m k) : Λ (A m k) < ∞ := by
      dsimp only [Λ]; rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (by rw [volume_dyadicBox]; exact ENNReal.ofReal_lt_top)
        ((Fmeas.mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)
    let M : ℝ := Fmeas.real (Set.Ioc 0 R)
    let E (m : ℕ) : Set Ω := ⋃ k : Fin d → Fin (2 ^ m), {ω | 2 ≤ N ω (A m k)}
    have hE_le (m : ℕ) : P (E m) ≤ ENNReal.ofReal
        (((2 * (R : ℝ)) ^ (2 * d) * M ^ 2) * ((2 : ℝ)⁻¹ ^ d) ^ m) := by
      have hP_le (k : Fin d → Fin (2 ^ m)) : P {ω | 2 ≤ N ω (A m k)} ≤
          ENNReal.ofReal (((2 * (R : ℝ)) ^ (2 * d) * M ^ 2) * ((2 : ℝ)⁻¹ ^ (2 * d)) ^ m) := by
        have hfloor := hN.ae_natCast_natFloor_eq (hA_meas m k) (hA_lt m k)
        have hle_P : P {ω | 2 ≤ N ω (A m k)} ≤ P {ω | 2 ≤ ⌊(N ω (A m k)).toNNReal⌋₊} :=
          measure_mono_ae (by
            filter_upwards [hfloor] with ω hω h
            change 2 ≤ N ω (A m k) at h
            rw [← hω] at h; exact_mod_cast h)
        have hm_nat : P {ω | 2 ≤ ⌊(N ω (A m k)).toNNReal⌋₊} =
            ProbabilityTheory.poissonMeasure (Λ (A m k)).toNNReal {j : ℕ | 2 ≤ j} :=
          (hN.hasLaw_natFloor (hA_meas m k) (hA_lt m k)).measure_eq MeasurableSet.of_discrete
        have hΛ_val : ((Λ (A m k)).toNNReal : ℝ) = (2 * (R : ℝ) / (2 : ℝ) ^ m) ^ d * M := by
          rw [show ((Λ (A m k)).toNNReal : ℝ) = ((Λ (A m k)).toNNReal : ℝ≥0∞).toReal from rfl,
            ENNReal.coe_toNNReal (hA_lt m k).ne]
          dsimp only [Λ]
          rw [Measure.prod_prod, ENNReal.toReal_mul, volume_dyadicBox,
            ENNReal.toReal_ofReal (by positivity)]
          rfl
        refine (hle_P.trans (hm_nat ▸ poissonMeasure_two_le_le _)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have halg : ((2 * (R : ℝ) / (2 : ℝ) ^ m) ^ d * M) ^ 2 =
            ((2 * (R : ℝ)) ^ (2 * d) * M ^ 2) * ((2 : ℝ)⁻¹ ^ (2 * d)) ^ m := by
          rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            ← inv_pow, ← pow_mul, mul_comm d 2, mul_comm m (2 * d)]
          ring
        rw [hΛ_val, halg]
      calc P (E m) ≤ ∑ k : Fin d → Fin (2 ^ m), P {ω | 2 ≤ N ω (A m k)} :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _k : Fin d → Fin (2 ^ m),
              ENNReal.ofReal (((2 * (R : ℝ)) ^ (2 * d) * M ^ 2) * ((2 : ℝ)⁻¹ ^ (2 * d)) ^ m) :=
            Finset.sum_le_sum fun k _ ↦ hP_le k
        _ = ((2 ^ m) ^ d : ℕ) • ENNReal.ofReal
              (((2 * (R : ℝ)) ^ (2 * d) * M ^ 2) * ((2 : ℝ)⁻¹ ^ (2 * d)) ^ m) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        _ = ENNReal.ofReal (((2 * (R : ℝ)) ^ (2 * d) * M ^ 2) * ((2 : ℝ)⁻¹ ^ d) ^ m) := by
            rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; push_cast
            have h1 : ((2 : ℝ) ^ m) ^ d * ((2 : ℝ)⁻¹ ^ (2 * d)) ^ m = ((2 : ℝ)⁻¹ ^ d) ^ m := by
              rw [← pow_mul, ← pow_mul, show 2 * d * m = m * d + m * d by ring,
                pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul,
                mul_comm m d, pow_mul]
            rw [← mul_assoc, mul_comm (((2 : ℝ) ^ m) ^ d), mul_assoc, h1]
    have hae := ae_eventually_notMem_of_le_mul_pow (C := (2 * (R : ℝ)) ^ (2 * d) * M ^ 2)
      (r := (2 : ℝ)⁻¹ ^ d) (by positivity) (by positivity)
      (pow_lt_one₀ (by positivity) (by norm_num) (NeZero.ne d)) hE_le
    filter_upwards [hae] with ω hω
    obtain ⟨m, hm⟩ := eventually_atTop.mp hω
    refine ⟨m, fun k ↦ ?_⟩
    have hnot := hm m le_rfl
    simp only [E, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
    exact hnot k
  filter_upwards [hN.ae_isIntegerValued, hN.ae_isLocallyFiniteMeasure,
    ae_measure_upperHalf_compl_eq_zero hF0 hN, ae_all_iff.mpr hbox_ae]
    with ω hInt hLF hU hBox
  have hpos_snd : ∀ p ∈ (N ω).support, 0 < p.2 := by
    intro p hp
    rw [support_eq_atoms_of_isLocallyFinite_isIntegerValued (N ω) hInt] at hp
    by_contra! hle
    exact hp (measure_mono_null
      (Set.singleton_subset_iff.mpr (⟨mem_univ _, hle⟩ : p ∈ Set.univ ×ˢ Set.Iic 0)) hU)
  refine ⟨hInt, hLF, hU, ?_, ?_⟩
  · intro p
    by_contra! hgt
    have hp_supp : p ∈ (N ω).support := by
      rw [support_eq_atoms_of_isLocallyFinite_isIntegerValued (N ω) hInt]
      exact ne_of_gt (lt_trans zero_lt_one hgt)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max ‖p.1‖ p.2)
    let R := max N₁ 1
    obtain ⟨m, hm⟩ := hBox R
    have hR_norm : ‖p.1‖ < R :=
      (le_max_left _ _).trans_lt (hN₁.trans_le (by exact_mod_cast le_max_left N₁ 1))
    have hR2 : p.2 ≤ R :=
      (le_max_right _ _).trans (hN₁.le.trans (by exact_mod_cast le_max_left N₁ 1))
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iUnion_dyadicBox_of_norm_lt (le_max_right _ _) m hR_norm)
    have hle : N ω {p} ≤ N ω (dyadicBox R m k ×ˢ Set.Ioc (0 : ℝ) R) :=
      measure_mono (Set.singleton_subset_iff.mpr ⟨hk, hpos_snd p hp_supp, hR2⟩)
    obtain ⟨n, hn⟩ :=
      hInt.exists_eq_natCast (measurableSet_singleton p) isCompact_singleton.measure_lt_top
    have h2 : (2 : ℝ≥0∞) ≤ N ω {p} := by
      rw [hn] at hgt ⊢
      have : 1 < n := by exact_mod_cast hgt
      exact_mod_cast (by omega : 2 ≤ n)
    exact not_lt_of_ge (h2.trans hle) (hm k)
  · intro p hp q hq hpq
    by_contra hne
    have h1p := one_le_measure_singleton_of_mem_support (N ω) hInt hp
    have h1q := one_le_measure_singleton_of_mem_support (N ω) hInt hq
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max ‖p.1‖ (max p.2 q.2))
    let R := max N₁ 1
    obtain ⟨m, hm⟩ := hBox R
    have hR_norm : ‖p.1‖ < R :=
      (le_max_left _ _).trans_lt (hN₁.trans_le (by exact_mod_cast le_max_left N₁ 1))
    have hRp2 : p.2 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans
      (hN₁.le.trans (by exact_mod_cast le_max_left N₁ 1))
    have hRq2 : q.2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans
      (hN₁.le.trans (by exact_mod_cast le_max_left N₁ 1))
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iUnion_dyadicBox_of_norm_lt (le_max_right _ _) m hR_norm)
    have hsum : (2 : ℝ≥0∞) ≤ N ω (dyadicBox R m k ×ˢ Set.Ioc (0 : ℝ) R) := by
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ ≤ N ω {p} + N ω {q} := add_le_add h1p h1q
        _ = N ω ({p} ∪ {q}) :=
            (measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton q)).symm
        _ ≤ N ω (dyadicBox R m k ×ˢ Set.Ioc (0 : ℝ) R) :=
            measure_mono (Set.union_subset
              (Set.singleton_subset_iff.mpr ⟨hk, hpos_snd p hp, hRp2⟩)
              (Set.singleton_subset_iff.mpr ⟨hpq ▸ hk, hpos_snd q hq, hRq2⟩))
    exact not_lt_of_ge hsum (hm k)

/-- Almost surely every Laguerre power sublevel set
`{p ∈ (N ω).support | ‖y - p.1‖² + p.2 ≤ t}` is finite for all `y ∈ ℝ^d` and `t ∈ ℝ`. -/
theorem ae_locallyFinite_power_support {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      {p ∈ (N ω).support | Metric.laguerreWeightPower y p ≤ t}.Finite := by
  let := isFiniteMeasureOnCompacts_volume_prod (d := d) Fmeas
  filter_upwards [hN.ae_isIntegerValued, hN.ae_isLocallyFiniteMeasure,
    ae_measure_upperHalf_compl_eq_zero hF0 hN] with ω hInt hLF hU y t
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    Metric.closedBall y (Real.sqrt (max t 0)) ×ˢ Set.Icc 0 (max t 0)
  have hK_lt : N ω K < ∞ := ((isCompact_closedBall y _).prod isCompact_Icc).measure_lt_top
  refine (finite_support_inter_of_measure_lt_top (N ω) hInt hK_lt).subset ?_
  intro p ⟨hp_supp, hp_le⟩
  have hp2 : 0 < p.2 := by
    by_contra! hle
    rw [support_eq_atoms_of_isLocallyFinite_isIntegerValued (N ω) hInt] at hp_supp
    exact hp_supp (measure_mono_null
      (Set.singleton_subset_iff.mpr (⟨mem_univ _, hle⟩ : p ∈ Set.univ ×ˢ Set.Iic 0)) hU)
  rw [Metric.laguerreWeightPower_apply] at hp_le
  have hnorm_sq : ‖p.1 - y‖ ^ 2 ≤ max t 0 := by rw [norm_sub_rev]; linarith [le_max_left t 0]
  exact ⟨hp_supp,
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact Real.le_sqrt_of_sq_le hnorm_sq),
    hp2.le, by linarith [sq_nonneg ‖y - p.1‖, le_max_left t 0]⟩

end SimplicityAndLocalFiniteness

section ConvexHullUniv

private lemma hypercube_subset_convex_of_orthant_points {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) {M : ℝ} (hM : 0 ≤ M)
    (hpts : ∀ σ : Fin d → Bool, ∃ x ∈ C,
      ∀ i : Fin d, if σ i then M ≤ x i else x i ≤ -M) :
    {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |y i| ≤ M} ⊆ C := by
  intro y hy
  have hstep : ∀ (m : ℕ) (hm : m ≤ d) (τ : {i : Fin d // m ≤ i.1} → Bool),
      ∃ u ∈ C, (∀ i : Fin d, i.1 < m → u i = y i) ∧
        (∀ i : Fin d, (hi : m ≤ i.1) →
          if τ ⟨i, hi⟩ then M ≤ u i else u i ≤ -M) := by
    intro m
    induction m with
    | zero =>
      intro _ τ
      obtain ⟨x, hxC, hx⟩ := hpts fun i ↦ τ ⟨i, Nat.zero_le _⟩
      exact ⟨x, hxC, fun i hi ↦ False.elim (Nat.not_lt_zero _ hi), fun i _ ↦ hx i⟩
    | succ m ih =>
      intro hm τ
      let i₀ : Fin d := ⟨m, hm⟩
      let τPos : {i : Fin d // m ≤ i.1} → Bool :=
        fun ⟨i, hi⟩ ↦ if hgt : m + 1 ≤ i.1 then τ ⟨i, hgt⟩ else true
      let τNeg : {i : Fin d // m ≤ i.1} → Bool :=
        fun ⟨i, hi⟩ ↦ if hgt : m + 1 ≤ i.1 then τ ⟨i, hgt⟩ else false
      obtain ⟨uPos, huPosC, huPos_eq, huPos_bd⟩ := ih (Nat.le_of_succ_le hm) τPos
      obtain ⟨uNeg, huNegC, huNeg_eq, huNeg_bd⟩ := ih (Nat.le_of_succ_le hm) τNeg
      have hPos_i0 : M ≤ uPos i₀ := by simpa [τPos, i₀] using huPos_bd i₀ le_rfl
      have hNeg_i0 : uNeg i₀ ≤ -M := by simpa [τNeg, i₀] using huNeg_bd i₀ le_rfl
      have hy0 := abs_le.mp (hy i₀)
      by_cases heq : uPos i₀ = uNeg i₀
      · have h0 : uNeg i₀ = y i₀ := by linarith
        refine ⟨uNeg, huNegC, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heqi
          · exact huNeg_eq i hlt
          · have : i = i₀ := Fin.ext heqi
            simpa [this] using h0
        · have hbd := huNeg_bd i (Nat.le_of_succ_le hi)
          dsimp only [τNeg] at hbd; simp only [hi, ↓reduceDIte] at hbd; exact hbd
      · have hlt : uNeg i₀ < uPos i₀ := lt_of_le_of_ne (by linarith) (Ne.symm heq)
        let t : ℝ := (y i₀ - uNeg i₀) / (uPos i₀ - uNeg i₀)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (sub_pos.mpr hlt).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
        refine ⟨(1 - t) • uNeg + t • uPos, hC huNegC huPosC (sub_nonneg.mpr ht1) ht0 (by ring),
          fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heqi
          · rw [huNeg_eq i hlt', huPos_eq i hlt']; ring
          · have hi0 : i = i₀ := Fin.ext heqi
            rw [hi0]
            have hne : uPos i₀ - uNeg i₀ ≠ 0 := (sub_pos.mpr hlt).ne'
            dsimp [t]; field_simp [hne]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hP := huPos_bd i (Nat.le_of_succ_le hi)
          have hN := huNeg_bd i (Nat.le_of_succ_le hi)
          dsimp only [τPos, τNeg] at hP hN
          simp only [hi, ↓reduceDIte] at hP hN
          cases hτ : τ ⟨i, hi⟩ <;> simp only [hτ] at hP hN ⊢
          · simp only [Bool.false_eq_true, ↓reduceIte] at hP hN ⊢; nlinarith
          · simp only [↓reduceIte] at hP hN ⊢; nlinarith
  obtain ⟨u, huC, hu_eq, _⟩ :=
    hstep d le_rfl (fun i ↦ False.elim (Nat.not_le_of_gt i.1.isLt i.2))
  exact (by ext i; exact hu_eq i i.isLt : u = y) ▸ huC

private def orthantBox {d : ℕ} (σ : Fin d → Bool) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d,
    if σ i then x i ∈ Set.Icc ((k : ℝ) + 1) (2 * ((k : ℝ) + 1))
    else x i ∈ Set.Icc (-2 * ((k : ℝ) + 1)) (-((k : ℝ) + 1))}

private lemma measurableSet_orthantBox {d : ℕ} (σ : Fin d → Bool) (k : ℕ) :
    MeasurableSet (orthantBox σ k) := by
  let I : Fin d → Set ℝ := fun i ↦
    if σ i then Set.Icc ((k : ℝ) + 1) (2 * ((k : ℝ) + 1))
    else Set.Icc (-2 * ((k : ℝ) + 1)) (-((k : ℝ) + 1))
  have hpre : orthantBox σ k = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' I i := by
    ext x; simp only [orthantBox, mem_ofPred_eq, mem_iInter, mem_preimage]
    exact forall_congr' fun i ↦ by cases hσ : σ i <;> simp [I, hσ]
  rw [hpre]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.preimage ?_
    (PiLp.continuous_apply 2 _ i).measurable
  cases hσ : σ i <;> simp [I, hσ, measurableSet_Icc]

private lemma volume_orthantBox {d : ℕ} (σ : Fin d → Bool) (k : ℕ) :
    volume (orthantBox σ k) = ENNReal.ofReal (((k : ℝ) + 1) ^ d) := by
  let I : Fin d → Set ℝ := fun i ↦
    if σ i then Set.Icc ((k : ℝ) + 1) (2 * ((k : ℝ) + 1))
    else Set.Icc (-2 * ((k : ℝ) + 1)) (-((k : ℝ) + 1))
  have hpre : orthantBox σ k =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹' (Set.univ.pi I) := by
    ext x; simp only [orthantBox, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    exact forall_congr' fun i ↦ by cases hσ : σ i <;> simp [I, hσ]
  have hI_meas : ∀ i : Fin d, MeasurableSet (I i) := fun i ↦ by
    cases hσ : σ i <;> simp [I, hσ, measurableSet_Icc]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi hI_meas).nullMeasurableSet, volume_pi, Measure.pi_pi]
  have hterm (i : Fin d) : volume (I i) = ENNReal.ofReal ((k : ℝ) + 1) := by
    cases hσ : σ i <;> simp [I, hσ, Real.volume_Icc] <;> congr 1 <;> ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) d).symm

/-- Almost surely the convex hull of the spatial coordinates `Prod.fst '' (N ω).support` equals
all of `ℝ^d` (`1 ≤ d`, `Fmeas (Ioi 0) ≠ 0`). -/
theorem ae_convexHull_fst_support_eq_univ {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, convexHull ℝ (Prod.fst '' (N ω).support) = Set.univ := by
  obtain ⟨z, _, hcz⟩ := exists_cdfOfMeasure_pos hFpos
  let c : ℝ := cdfOfMeasure Fmeas z
  let Λ := ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas)
  have horth (σ : Fin d → Bool) :
      ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in Filter.atTop,
        N ω (orthantBox σ k ×ˢ Set.Ioc (0 : ℝ) z) ≠ 0 := by
    let S (k : ℕ) := orthantBox σ k ×ˢ Set.Ioc (0 : ℝ) z
    have hvoid (k : ℕ) :
        P {ω | N ω (S k) = 0} ≤ ENNReal.ofReal (1 * (Real.exp (-c)) ^ k) := by
      rw [← Measure.voidProb_def, hN.voidProb_eq ((measurableSet_orthantBox σ k).prod
        measurableSet_Ioc)]
      have hΛ : Λ (S k) = ENNReal.ofReal (c * ((k : ℝ) + 1) ^ d) := by
        dsimp only [Λ]
        rw [Measure.prod_prod, volume_orthantBox, ← ennreal_ofReal_cdfOfMeasure Fmeas z,
          ENNReal.ofReal_mul (by positivity), mul_comm]
      rw [hΛ]
      have hge : c * ((k : ℝ) + 1) ≤ c * ((k : ℝ) + 1) ^ d :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (NeZero.ne d)) hcz.le
      have hanti : (ENNReal.expNeg (ENNReal.ofReal (c * ((k : ℝ) + 1) ^ d)) : ℝ≥0∞) ≤
          (ENNReal.expNeg (ENNReal.ofReal (c * ((k : ℝ) + 1))) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg (ENNReal.ofReal_le_ofReal hge))
      refine hanti.trans (le_trans (le_of_eq (show
          (ENNReal.expNeg (ENNReal.ofReal (c * ((k : ℝ) + 1))) : ℝ≥0∞) =
            ENNReal.ofReal ((Real.exp (-c)) ^ (k + 1)) from ?_))
        (ENNReal.ofReal_le_ofReal ?_))
      · rw [show ENNReal.ofReal (c * ((k : ℝ) + 1)) =
            (Real.toNNReal (c * ((k : ℝ) + 1)) : ℝ≥0∞) from rfl,
          ENNReal.expNeg_coe, ENNReal.coe_nnreal_eq,
          Real.coe_toNNReal _ (Real.exp_nonneg _),
          Real.coe_toNNReal _ (mul_nonneg hcz.le (by positivity)), ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      · rw [one_mul]
        exact pow_le_pow_of_le_one (Real.exp_nonneg _)
          (Real.exp_le_one_iff.mpr (by linarith)) (Nat.le_succ k)
    exact ae_eventually_notMem_of_le_mul_pow zero_le_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith)) hvoid
  filter_upwards [ae_all_iff.mpr horth] with ω hω
  rw [eq_univ_iff_forall]
  intro y
  obtain ⟨K₀, hK₀⟩ := (Filter.eventually_all.mpr hω).exists_forall_of_atTop
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖y‖
  let k := max K₀ N₀
  have hk_bd := hypercube_subset_convex_of_orthant_points
    (convex_convexHull ℝ (Prod.fst '' (N ω).support))
    (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (fun σ ↦ ?_)
  · refine hk_bd fun i ↦ ?_
    have hkN : (N₀ : ℝ) ≤ (k : ℝ) + 1 :=
      by exact_mod_cast (le_max_right K₀ N₀).trans (Nat.le_succ _)
    exact (PiLp.norm_apply_le y i).trans (hN₀.le.trans hkN)
  · have hpos : N ω (orthantBox σ k ×ˢ Set.Ioc (0 : ℝ) z) ≠ 0 :=
      hK₀ k (le_max_left K₀ N₀) σ
    have hne : ((orthantBox σ k ×ˢ Set.Ioc (0 : ℝ) z) ∩ (N ω).support).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hpos (measure_mono_null (show orthantBox σ k ×ˢ Set.Ioc (0 : ℝ) z ⊆ (N ω).supportᶜ
        from fun p hp hp_supp ↦ Set.eq_empty_iff_forall_notMem.mp hempty p ⟨hp, hp_supp⟩)
        (N ω).measure_compl_support)
    obtain ⟨p, hp_box, hp_supp⟩ := hne
    refine ⟨p.1, subset_convexHull ℝ _ ⟨p, hp_supp, rfl⟩, fun i ↦ ?_⟩
    have hi := hp_box.1 i
    cases hσ : σ i <;> simp only [hσ, ↓reduceIte, mem_Icc] at hi ⊢
    · exact hi.2
    · exact hi.1

end ConvexHullUniv

section GeneralPosition

private lemma sum_dirac_le_of_subset_support {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ξ : Measure X) [IsLocallyFiniteMeasure ξ] (hInt : ξ.IsIntegerValued)
    (S : Finset X) (hS : (S : Set X) ⊆ ξ.support) :
    (∑ p ∈ S, Measure.dirac p) ≤ ξ := by
  classical
  refine Measure.le_iff'.mpr fun A ↦ ?_
  have hsum : (∑ p ∈ S, Measure.dirac p) A = ∑ p ∈ S, Measure.dirac p A := by
    clear hS; induction S using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]
  rw [hsum]
  have hle : ∑ p ∈ S, Measure.dirac p A ≤ ∑ p ∈ S.filter (· ∈ A), ξ {p} := by
    calc ∑ p ∈ S, Measure.dirac p A
        = ∑ p ∈ S, (if p ∈ A then (1 : ℝ≥0∞) else 0) :=
          Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ A <;> simp [hp, Measure.dirac_apply]
      _ = ∑ p ∈ S.filter (· ∈ A), (1 : ℝ≥0∞) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ p ∈ S.filter (· ∈ A), ξ {p} := Finset.sum_le_sum fun p hp ↦
          one_le_measure_singleton_of_mem_support ξ hInt (hS (Finset.mem_filter.mp hp).1)
  have hdisj : (S.filter (· ∈ A) : Set X).PairwiseDisjoint (fun p ↦ ({p} : Set X)) :=
    fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
  have hun : (⋃ p ∈ S.filter (· ∈ A), ({p} : Set X)) ⊆ A := by
    intro x hx
    simp only [mem_iUnion, mem_singleton_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx; exact (Finset.mem_filter.mp hp).2
  exact hle.trans (((MeasureTheory.measure_biUnion_finset hdisj
    fun _ _ ↦ measurableSet_singleton _).symm ▸ measure_mono hun))

private lemma factorialLIntegral_zero_fun {X : Type*} [MeasurableSpace X] :
    ∀ (q : ℕ) (ξ : Measure X), factorialLIntegral q ξ (fun _ ↦ 0) = 0
  | 0, _ => rfl
  | q + 1, ξ => by rw [factorialLIntegral_succ]; simp [factorialLIntegral_zero_fun q]

private lemma factorialLIntegral_mono {X : Type*} [MeasurableSpace X] :
    ∀ {q : ℕ} {ξ : Measure X} {f g : (Fin q → X) → ℝ≥0∞},
      (∀ y, f y ≤ g y) → factorialLIntegral q ξ f ≤ factorialLIntegral q ξ g
  | 0, _, _, _, hfg => hfg Fin.elim0
  | _ + 1, _, _, _, hfg => lintegral_mono fun x ↦ factorialLIntegral_mono fun y ↦ hfg (Fin.cons x y)

private lemma factorialLIntegral_mono_measure {X : Type*} [MeasurableSpace X] :
    ∀ (q : ℕ) {ξ₁ ξ₂ : Measure X}, ξ₁ ≤ ξ₂ → ∀ f : (Fin q → X) → ℝ≥0∞,
      factorialLIntegral q ξ₁ f ≤ factorialLIntegral q ξ₂ f
  | 0, _, _, _, _ => le_rfl
  | q + 1, ξ₁, ξ₂, hle, f => by
    rw [factorialLIntegral_succ, factorialLIntegral_succ]
    exact (lintegral_mono fun x ↦ factorialLIntegral_mono_measure q
      (Measure.restrict_mono le_rfl hle) _).trans (lintegral_mono' hle le_rfl)

private lemma notMem_of_factorialLIntegral_indicator_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {ξ : Measure X} [IsLocallyFiniteMeasure ξ]
    (hInt : ξ.IsIntegerValued) {q : ℕ} {S : Set (Fin q → X)}
    (h0 : factorialLIntegral q ξ (S.indicator 1) = 0)
    {z : Fin q → X} (hinj : Function.Injective z) (hsupp : ∀ i, z i ∈ ξ.support) :
    z ∉ S := by
  classical
  let T : Finset X := Finset.univ.image z
  have hT : (T : Set X) ⊆ ξ.support := fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp); exact hsupp i
  have hzero : factorialLIntegral q (∑ p ∈ T, Measure.dirac p) (S.indicator 1) = 0 :=
    nonpos_iff_eq_zero.mp ((factorialLIntegral_mono_measure q
      (sum_dirac_le_of_subset_support ξ hInt T hT) (S.indicator 1)).trans_eq h0)
  let e : Fin q ↪ {p : X // p ∈ T} :=
    ⟨fun i ↦ ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩,
      fun i j hij ↦ hinj (congrArg Subtype.val hij)⟩
  rw [factorialLIntegral_finsetSum_dirac q (fun _ _ _ _ h ↦ h)] at hzero
  have hterm : S.indicator (1 : (Fin q → X) → ℝ≥0∞) z = 0 :=
    nonpos_iff_eq_zero.mp ((Finset.single_le_sum (fun _ _ ↦ bot_le)
      (Finset.mem_univ e)).trans_eq hzero)
  intro hzS
  rw [indicator_of_mem hzS] at hterm; simp at hterm

private lemma factorialLIntegral_pi_indicator_le_pow {X : Type*} [MeasurableSpace X] :
    ∀ (q : ℕ) (ξ : Measure X) {K : Set X}, MeasurableSet K →
      factorialLIntegral q ξ ((Set.univ.pi fun _ : Fin q ↦ K).indicator 1) ≤ (ξ K) ^ q
  | 0, _, K, _ => by
    rw [factorialLIntegral_zero, pow_zero]
    by_cases h : (Fin.elim0 : Fin 0 → X) ∈ Set.univ.pi fun _ : Fin 0 ↦ K <;> simp [h]
  | q + 1, ξ, K, hKm => by
    rw [factorialLIntegral_succ, pow_succ]
    have hpt : ∀ x : X,
        factorialLIntegral q (ξ.restrict {x}ᶜ)
          (fun y ↦ (Set.univ.pi fun _ : Fin (q + 1) ↦ K).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (Fin.cons x y)) ≤
        K.indicator (fun _ ↦ (ξ K) ^ q) x := by
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        have hmono : ∀ y : Fin q → X,
            (Set.univ.pi fun _ : Fin (q + 1) ↦ K).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (Fin.cons x y) ≤
            (Set.univ.pi fun _ : Fin q ↦ K).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
          by_cases hy : (Fin.cons x y) ∈ Set.univ.pi fun _ : Fin (q + 1) ↦ K
          · rw [indicator_of_mem hy,
              indicator_of_mem (fun j _ ↦ by simpa using hy j.succ (mem_univ _))]
          · rw [indicator_of_notMem hy]; exact bot_le
        exact (factorialLIntegral_mono hmono).trans
          ((factorialLIntegral_mono_measure q Measure.restrict_le_self _).trans
            (factorialLIntegral_pi_indicator_le_pow q ξ hKm))
      · rw [indicator_of_notMem hx]
        have h0 : (fun y : Fin q → X ↦
            (Set.univ.pi fun _ : Fin (q + 1) ↦ K).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (Fin.cons (α := fun _ ↦ X) x y)) = (fun _ : Fin q → X ↦ (0 : ℝ≥0∞)) := by
          ext y; rw [indicator_of_notMem]; intro hy
          rw [Set.mem_univ_pi] at hy; exact hx (by simpa using hy 0)
        rw [h0, factorialLIntegral_zero_fun]
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_indicator_const hKm, mul_comm]

private lemma ae_forall_injective_notMem_of_measure_pi_null {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {Fmeas : Measure ℝ}
    [IsFiniteMeasureOnCompacts Fmeas]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {q : ℕ} {B : Set (Fin q → EuclideanSpace ℝ (Fin d) × ℝ)} (hBm : MeasurableSet B)
    (hB0 : (Measure.pi (fun _ : Fin q ↦ (volume : Measure _).prod Fmeas)) B = 0) :
    ∀ᵐ ω ∂P, ∀ z : Fin q → EuclideanSpace ℝ (Fin d) × ℝ,
      Function.Injective z → (∀ i, z i ∈ (N ω).support) → z ∉ B := by
  let E := EuclideanSpace ℝ (Fin d)
  let Λ : Measure (E × ℝ) := (volume : Measure E).prod Fmeas
  let := nullSingletonClass_volume_prod (d := d) Fmeas
  let := isFiniteMeasureOnCompacts_volume_prod (d := d) Fmeas
  let μπ : Measure (Fin q → E × ℝ) := Measure.pi fun _ : Fin q ↦ Λ
  have hR_ae (R : ℕ) :
      ∀ᵐ ω ∂P, factorialLIntegral q (N ω)
        ((B ∩ (Set.univ.pi fun _ : Fin q ↦
          Metric.closedBall (0 : E) R ×ˢ Set.Icc (-(R : ℝ)) R)).indicator 1) = 0 := by
    let K : Set (E × ℝ) := Metric.closedBall (0 : E) R ×ˢ Set.Icc (-(R : ℝ)) R
    have hK_cpt : IsCompact K := (isCompact_closedBall 0 (R : ℝ)).prod isCompact_Icc
    have hKm : MeasurableSet K := hK_cpt.measurableSet
    let BR : Set (Fin q → E × ℝ) := B ∩ (Set.univ.pi fun _ : Fin q ↦ K)
    have hBRm : MeasurableSet BR := hBm.inter (MeasurableSet.univ_pi fun _ ↦ hKm)
    let fR : (Fin q → E × ℝ) → ℝ := BR.indicator (fun _ ↦ 1)
    have hfR_m : Measurable fR := measurable_const.indicator hBRm
    have hfR_ae : fR =ᵐ[μπ] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null Set.inter_subset_left hB0)]
        with z hz
      exact indicator_of_notMem hz _
    have hfR_int : Integrable fR μπ := (integrable_zero _ _ _).congr hfR_ae.symm
    have hP_zero : ∫ ω, factorialIntegral q (N ω) fR ∂P = 0 := by
      rw [hN.integral_factorialIntegral q hfR_m hfR_int, integral_congr_ae hfR_ae]
      exact integral_zero _ _
    have hae_real : ∀ᵐ ω ∂P, factorialIntegral q (N ω) fR = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ by
        rw [factorialIntegral_eq_toReal_of_nonneg q (N ω)
          (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)]
        exact ENNReal.toReal_nonneg) (hN.integrable_factorialIntegral q hfR_m hfR_int)).mp hP_zero
    filter_upwards [hae_real, hN.ae_isLocallyFiniteMeasure] with ω hω hLF
    have hofReal : (fun z ↦ ENNReal.ofReal (fR z)) = BR.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext z; by_cases hz : z ∈ BR <;> simp [fR, hz]
    rw [factorialIntegral_eq_toReal_of_nonneg q (N ω) (fun z ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z), hofReal] at hω
    have hlt : factorialLIntegral q (N ω) (BR.indicator 1) < ∞ := by
      refine (factorialLIntegral_mono (fun z ↦ ?_)).trans_lt
        ((factorialLIntegral_pi_indicator_le_pow q (N ω) hKm).trans_lt
          (ENNReal.pow_lt_top hK_cpt.measure_lt_top))
      by_cases hz : z ∈ BR
      · rw [indicator_of_mem hz, indicator_of_mem hz.2]
      · rw [indicator_of_notMem hz]; exact bot_le
    exact ((ENNReal.toReal_eq_zero_iff _).mp hω).resolve_right hlt.ne
  filter_upwards [ae_all_iff.mpr hR_ae, hN.ae_isIntegerValued, hN.ae_isLocallyFiniteMeasure]
    with ω h0 hInt hLF z hinj hsupp hzB
  obtain ⟨R, hR_gt⟩ := exists_nat_gt (∑ i : Fin q, (‖(z i).1‖ + |(z i).2|))
  have hmem : z ∈ B ∩ (Set.univ.pi fun _ : Fin q ↦
      Metric.closedBall (0 : E) R ×ˢ Set.Icc (-(R : ℝ)) R) := by
    refine ⟨hzB, fun i _ ↦ ?_⟩
    have hi : ‖(z i).1‖ + |(z i).2| ≤ (R : ℝ) :=
      (Finset.single_le_sum (fun j _ ↦ by positivity) (Finset.mem_univ i)).trans hR_gt.le
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith [abs_nonneg (z i).2],
      abs_le.mp (by linarith [norm_nonneg (z i).1])⟩
  exact notMem_of_factorialLIntegral_indicator_eq_zero hInt (h0 R) hinj hsupp hmem

private lemma measure_pi_prod_fst_null {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} [SigmaFinite μ] [SigmaFinite ν] :
    ∀ {q : ℕ} {A : Set (Fin q → E)}, MeasurableSet A →
      (Measure.pi (fun _ : Fin q ↦ μ)) A = 0 →
      (Measure.pi (fun _ : Fin q ↦ μ.prod ν)) {z : Fin q → E × F | (fun i ↦ (z i).1) ∈ A} = 0
  | 0, A, _, hA => by
    by_cases he : (Fin.elim0 : Fin 0 → E) ∈ A
    · have hA1 : A = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun v ↦ by rwa [Subsingleton.elim v Fin.elim0]
      rw [hA1, Measure.pi_of_empty (fun _ : Fin 0 ↦ μ) Fin.elim0] at hA; simp at hA
    · have hpre : {z : Fin 0 → E × F | (fun i ↦ (z i).1) ∈ A} = ∅ := by
        ext z; simp [Subsingleton.elim (fun i ↦ (z i).1) Fin.elim0, he]
      simp [hpre]
  | q + 1, A, hAm, hA => by
    let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ E) 0).symm
    let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ E × F) 0).symm
    have hmp₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ μ) 0).symm
    have hmp₂ := (measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ μ.prod ν) 0).symm
    let S₁ : Set (E × (Fin q → E)) := e₁ ⁻¹' A
    have hS₁m : MeasurableSet S₁ := hAm.preimage e₁.measurable
    have hS₁_eq (x₀ : E) : Prod.mk x₀ ⁻¹' S₁ = {v : Fin q → E | Fin.cons x₀ v ∈ A} := by
      ext v; simp [S₁, e₁, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hA_int :
        ∫⁻ x₀ : E, (Measure.pi (fun _ : Fin q ↦ μ)) {v : Fin q → E | Fin.cons x₀ v ∈ A} ∂μ =
          0 := by
      have h1 : ((μ.prod (Measure.pi fun _ : Fin q ↦ μ))) S₁ = 0 := by
        rw [hmp₁.measure_preimage hAm.nullMeasurableSet]; exact hA
      rw [Measure.prod_apply hS₁m] at h1
      simpa only [hS₁_eq] using h1
    have hgae : ∀ᵐ x₀ ∂μ,
        (Measure.pi (fun _ : Fin q ↦ μ)) {v : Fin q → E | Fin.cons x₀ v ∈ A} = 0 :=
      (lintegral_eq_zero_iff (by simpa only [hS₁_eq] using
        measurable_measure_prodMk_left hS₁m)).mp hA_int
    let B : Set (Fin (q + 1) → E × F) := {z | (fun i ↦ (z i).1) ∈ A}
    have hBm : MeasurableSet B := hAm.preimage
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    let S₂ : Set ((E × F) × (Fin q → E × F)) := e₂ ⁻¹' B
    have hS₂m : MeasurableSet S₂ := hBm.preimage e₂.measurable
    have hS₂_eq (p : E × F) : Prod.mk p ⁻¹' S₂ =
        {w : Fin q → E × F | (fun i ↦ (w i).1) ∈ {v : Fin q → E | Fin.cons p.1 v ∈ A}} := by
      ext w
      have hfun : (fun i : Fin (q + 1) ↦ (Fin.cons (α := fun _ ↦ E × F) p w i).1) =
          Fin.cons (α := fun _ ↦ E) p.1 (fun i ↦ (w i).1) := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      simp [S₂, B, e₂, MeasurableEquiv.piFinSuccAbove_symm_apply, hfun]
    rw [← hmp₂.measure_preimage hBm.nullMeasurableSet]
    change ((μ.prod ν).prod (Measure.pi fun _ : Fin q ↦ μ.prod ν)) S₂ = 0
    rw [Measure.prod_apply hS₂m]
    let g₂ : E × F → ℝ≥0∞ := fun p ↦ (Measure.pi fun _ : Fin q ↦ μ.prod ν) (Prod.mk p ⁻¹' S₂)
    rw [show (∫⁻ p : E × F, (Measure.pi fun _ : Fin q ↦ μ.prod ν) (Prod.mk p ⁻¹' S₂)
        ∂(μ.prod ν)) = ∫⁻ x₀ : E, ∫⁻ y₀ : F, g₂ (x₀, y₀) ∂ν ∂μ from
      lintegral_prod g₂ (measurable_measure_prodMk_left hS₂m).aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hgae] with x₀ hx₀
    have hzero (y₀ : F) : g₂ (x₀, y₀) = 0 := by
      dsimp [g₂]; rw [hS₂_eq]
      exact measure_pi_prod_fst_null (hAm.preimage (measurable_pi_iff.mpr fun i ↦
        Fin.cases measurable_const (fun k ↦ measurable_pi_apply k) i)) hx₀
    simp [hzero]

private def gramMatrix {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪u i, u j⟫

private lemma gramMatrix_det_eq_zero_iff {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    (gramMatrix u).det = 0 ↔ ¬ LinearIndependent ℝ u := by
  constructor
  · intro hdet hli
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hnorm : ‖∑ i : Fin m, c i • u i‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left, inner_sum]
      have hi := congrFun hc_mul i
      simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply, Pi.zero_apply] at hi
      have hsum : (∑ j : Fin m, ⟪u i, c j • u j⟫) = 0 := by
        simpa only [inner_smul_right, mul_comm] using hi
      rw [hsum, mul_zero]
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))))
  · intro hnli
    rw [Fintype.linearIndependent_iff, not_forall] at hnli
    push Not at hnli
    obtain ⟨c, hc_sum, ⟨i₀, hi₀⟩⟩ := hnli
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h0 ↦ hi₀ (congrFun h0 i₀), ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply, Pi.zero_apply]
    calc (∑ j : Fin m, ⟪u i, u j⟫ * c j)
        = ⟪u i, ∑ j : Fin m, c j • u j⟫ := by
          rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]
      _ = 0 := by rw [hc_sum, inner_zero_right]

private lemma measurableSet_gramMatrix_det_zero (d m : ℕ) :
    MeasurableSet {u : Fin m → EuclideanSpace ℝ (Fin d) | (gramMatrix u).det = 0} := by
  have hcont : Continuous fun u : Fin m → EuclideanSpace ℝ (Fin d) ↦ (gramMatrix u).det :=
    Continuous.matrix_det (continuous_matrix fun i j ↦ by
      change Continuous fun u : Fin m → EuclideanSpace ℝ (Fin d) ↦ ⟪u i, u j⟫; fun_prop)
  exact (isClosed_singleton.preimage hcont).measurableSet

private lemma mem_span_of_gramMatrix_cons_det_zero {d m : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv_li : LinearIndependent ℝ v)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hdet0 : (gramMatrix (Fin.cons x₀ v)).det = 0) :
    x₀ ∈ Submodule.span ℝ (Set.range v) := by
  have hnli : ¬ LinearIndependent ℝ (Fin.cons x₀ v) := (gramMatrix_det_eq_zero_iff _).mp hdet0
  rw [Fintype.linearIndependent_iff, not_forall] at hnli
  push Not at hnli
  obtain ⟨c, hc_sum, ⟨i₀, hi₀⟩⟩ := hnli
  rw [Fin.sum_univ_succ] at hc_sum
  simp only [Fin.cons_zero, Fin.cons_succ] at hc_sum
  have hc0 : c 0 ≠ 0 := fun h0 ↦ hi₀ (Fin.cases h0
    (Fintype.linearIndependent_iff.mp hv_li (fun j ↦ c j.succ) (by simpa [h0] using hc_sum)) i₀)
  have h1 : c 0 • x₀ = -∑ j : Fin m, c j.succ • v j := eq_neg_of_add_eq_zero_left hc_sum
  have hx_eq : x₀ = ∑ j : Fin m, (-(c 0)⁻¹ * c j.succ) • v j := by
    calc x₀ = (c 0)⁻¹ • (c 0 • x₀) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = (c 0)⁻¹ • (-∑ j : Fin m, c j.succ • v j) := by rw [h1]
      _ = ∑ j : Fin m, (-(c 0)⁻¹ * c j.succ) • v j := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, neg_mul, neg_smul]
  rw [hx_eq]
  exact Submodule.sum_smul_mem _ _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩

private lemma measure_pi_gramMatrix_det_zero {d : ℕ} :
    ∀ (m : ℕ), m ≤ d →
      (Measure.pi (fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))))
        {u : Fin m → EuclideanSpace ℝ (Fin d) | (gramMatrix u).det = 0} = 0
  | 0, _ => by
    have hempty : {u : Fin 0 → EuclideanSpace ℝ (Fin d) | (gramMatrix u).det = 0} = ∅ := by
      ext u; simp
    rw [hempty, measure_empty]
  | m + 1, hm => by
    let E := EuclideanSpace ℝ (Fin d)
    let μ' := Measure.pi (fun _ : Fin m ↦ (volume : Measure E))
    let S : Set (Fin (m + 1) → E) := {u | (gramMatrix u).det = 0}
    have hSm : MeasurableSet S := measurableSet_gramMatrix_det_zero d (m + 1)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (volume : Measure E)) 0).symm
    rw [← hmp.measure_preimage hSm.nullMeasurableSet]
    change ((volume : Measure E).prod μ') (e ⁻¹' S) = 0
    rw [Measure.prod_apply_symm (hSm.preimage e.measurable)]
    have hbad : μ' {v : Fin m → E | (gramMatrix v).det = 0} = 0 :=
      measure_pi_gramMatrix_det_zero m (Nat.le_of_succ_le hm)
    have hbad_ae : ∀ᵐ v ∂μ', (gramMatrix v).det ≠ 0 := by
      simpa only [ae_iff, not_ne_iff] using hbad
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hbad_ae] with v hv
    have hv_li : LinearIndependent ℝ v := not_not.mp ((gramMatrix_det_eq_zero_iff v).not.mp hv)
    let V : Submodule ℝ E := Submodule.span ℝ (Set.range v)
    have hV_ne : V ≠ ⊤ := by
      intro htop
      have hfin1 : Module.finrank ℝ V ≤ m := (finrank_span_le_card (Set.range v)).trans (by
        rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq (Fintype.card_fin m))
      have hfin2 : Module.finrank ℝ V = d := by rw [htop, finrank_top, finrank_euclideanSpace_fin]
      omega
    have hsub : {x₀ : E | (x₀, v) ∈ e ⁻¹' S} ⊆ (V : Set E) := fun x₀ hx₀ ↦
      mem_span_of_gramMatrix_cons_det_zero hv_li
        (by simpa [S, e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hx₀)
    exact measure_mono_null hsub (Measure.addHaar_submodule volume V hV_ne)

private lemma measure_pi_affine_det_zero {d k : ℕ} (hk : k ≤ d) :
    (Measure.pi (fun _ : Fin (k + 1) ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))))
      {x : Fin (k + 1) → EuclideanSpace ℝ (Fin d) |
        (gramMatrix (fun i : Fin k ↦ x i.succ - x 0)).det = 0} = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (Fin (k + 1) → E) := {x | (gramMatrix (fun i : Fin k ↦ x i.succ - x 0)).det = 0}
  have hSm : MeasurableSet S := (measurableSet_gramMatrix_det_zero d k).preimage
    (continuous_pi fun i ↦ (continuous_apply i.succ).sub (continuous_apply 0)).measurable
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E) 0).symm
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ (volume : Measure E)) 0).symm
  rw [← hmp.measure_preimage hSm.nullMeasurableSet]
  change ((volume : Measure E).prod (Measure.pi fun _ : Fin k ↦ (volume : Measure E)))
    (e ⁻¹' S) = 0
  rw [Measure.prod_apply (hSm.preimage e.measurable)]
  have hzero (x₀ : E) :
      (Measure.pi (fun _ : Fin k ↦ (volume : Measure E))) (Prod.mk x₀ ⁻¹' (e ⁻¹' S)) = 0 := by
    let T : (Fin k → E) → (Fin k → E) := fun v i ↦ v i - x₀
    have hmpT : MeasurePreserving T (Measure.pi fun _ : Fin k ↦ (volume : Measure E))
        (Measure.pi fun _ : Fin k ↦ (volume : Measure E)) :=
      measurePreserving_pi _ _ fun _ ↦ measurePreserving_sub_right (volume : Measure E) x₀
    have hpre : Prod.mk x₀ ⁻¹' (e ⁻¹' S) = T ⁻¹' {u : Fin k → E | (gramMatrix u).det = 0} := by
      ext v; simp [S, T, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hpre, hmpT.measure_preimage (measurableSet_gramMatrix_det_zero d k).nullMeasurableSet]
    exact measure_pi_gramMatrix_det_zero k hk
  simp [hzero]

/-- General position Condition 1 (`main.tex` line 217): for `2 ≤ d`, almost surely any
`(k - 1)`-dimensional affine subspace (`k ∈ [2, d]`) contains at most `k` spatial generator
locations from `(N ω).support`. -/
theorem ae_no_affine_dependent_support {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 2 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, ∀ k ∈ Set.Icc 2 d,
      ∀ V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        Module.finrank ℝ V.direction ≤ k - 1 →
        ∀ T : Finset (EuclideanSpace ℝ (Fin d) × ℝ), (T : Set _) ⊆ (N ω).support →
        (∀ p ∈ T, p.1 ∈ V) → T.card ≤ k := by
  have : NeZero d := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin d)
  have hk_ae (k : ℕ) (hk : k ∈ Set.Icc 2 d) :
      ∀ᵐ ω ∂P, ∀ V : AffineSubspace ℝ E, Module.finrank ℝ V.direction ≤ k - 1 →
        ∀ T : Finset (E × ℝ), (T : Set _) ⊆ (N ω).support →
        (∀ p ∈ T, p.1 ∈ V) → T.card ≤ k := by
    let A : Set (Fin (k + 1) → E) := {x | (gramMatrix (fun i : Fin k ↦ x i.succ - x 0)).det = 0}
    have hAm : MeasurableSet A := (measurableSet_gramMatrix_det_zero d k).preimage
      (continuous_pi fun i ↦ (continuous_apply i.succ).sub (continuous_apply 0)).measurable
    let B : Set (Fin (k + 1) → E × ℝ) := {z | (fun i ↦ (z i).1) ∈ A}
    have hBm : MeasurableSet B := hAm.preimage
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    let := isFiniteMeasureOnCompacts_volume_prod (d := d) Fmeas
    have hB0 : (Measure.pi (fun _ : Fin (k + 1) ↦ (volume : Measure E).prod Fmeas)) B = 0 :=
      measure_pi_prod_fst_null hAm (measure_pi_affine_det_zero hk.2)
    filter_upwards [ae_forall_injective_notMem_of_measure_pi_null hN hBm hB0]
      with ω hnot_B V hV T hT hTV
    by_contra! hgt
    obtain ⟨S, hST, hS_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    let e : Fin (k + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    let z : Fin (k + 1) → E × ℝ := fun i ↦ (e i).1
    apply hnot_B z (Subtype.coe_injective.comp e.injective) (fun i ↦ hT (hST (e i).2))
    change (gramMatrix (fun i : Fin k ↦ (z i.succ).1 - (z 0).1)).det = 0
    rw [gramMatrix_det_eq_zero_iff]
    intro hli
    have hspan : Submodule.span ℝ (Set.range fun i : Fin k ↦ (z i.succ).1 - (z 0).1) ≤
        V.direction :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
        AffineSubspace.vsub_mem_direction (hTV _ (hST (e i.succ).2)) (hTV _ (hST (e 0).2)))
    have hfin1 : Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun i : Fin k ↦ (z i.succ).1 - (z 0).1)) = k := by
      simpa only [Fintype.card_fin] using finrank_span_eq_card hli
    have hfin2 := Submodule.finrank_mono hspan
    have hk1 : 1 ≤ k := le_trans (by decide) hk.1
    omega
  exact ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun hk ↦ hk_ae k hk

private def equalPowerMatrix {d : ℕ} (z : Fin (d + 2) → EuclideanSpace ℝ (Fin d) × ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases
    (‖(z i.castSucc).1‖ ^ 2 + (z i.castSucc).2 -
      (‖(z (Fin.last (d + 1))).1‖ ^ 2 + (z (Fin.last (d + 1))).2))
    (fun k ↦ (z i.castSucc).1 k - (z (Fin.last (d + 1))).1 k) j

private def spatialDiffMatrix {d : ℕ} (w : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k ↦ w i.castSucc k - w (Fin.last d) k

private lemma measurableSet_spatialDiffMatrix_det_zero (d : ℕ) :
    MeasurableSet
      {w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | (spatialDiffMatrix w).det = 0} := by
  have hcont : Continuous fun w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦
      (spatialDiffMatrix w).det :=
    Continuous.matrix_det (continuous_matrix fun i k ↦ by
      change Continuous fun w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦
        w i.castSucc k - w (Fin.last d) k
      fun_prop)
  exact (isClosed_singleton.preimage hcont).measurableSet

private lemma measure_pi_spatialDiffMatrix_det_zero (d : ℕ) :
    (Measure.pi (fun _ : Fin (d + 1) ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))))
      {w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | (spatialDiffMatrix w).det = 0} = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (Fin (d + 1) → E) := {w | (spatialDiffMatrix w).det = 0}
  have hSm : MeasurableSet S := measurableSet_spatialDiffMatrix_det_zero d
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ E) (Fin.last d)).symm
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) ↦ (volume : Measure E)) (Fin.last d)).symm
  rw [← hmp.measure_preimage hSm.nullMeasurableSet]
  change ((volume : Measure E).prod (Measure.pi fun _ : Fin d ↦ (volume : Measure E)))
    (e ⁻¹' S) = 0
  rw [Measure.prod_apply (hSm.preimage e.measurable)]
  have hzero (w_last : E) :
      (Measure.pi (fun _ : Fin d ↦ (volume : Measure E)))
        (Prod.mk w_last ⁻¹' (e ⁻¹' S)) = 0 := by
    let T : (Fin d → E) → (Fin d → E) := fun v i ↦ v i - w_last
    have hmpT : MeasurePreserving T (Measure.pi fun _ : Fin d ↦ (volume : Measure E))
        (Measure.pi fun _ : Fin d ↦ (volume : Measure E)) :=
      measurePreserving_pi _ _ fun _ ↦ measurePreserving_sub_right (volume : Measure E) w_last
    have hsub : Prod.mk w_last ⁻¹' (e ⁻¹' S) ⊆
        T ⁻¹' {u : Fin d → E | (gramMatrix u).det = 0} := by
      intro v hv
      have hdet0 : (spatialDiffMatrix (Fin.insertNth (Fin.last d) w_last v)).det = 0 := by
        simpa [S, e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hv
      have hmat : spatialDiffMatrix (Fin.insertNth (Fin.last d) w_last v) =
          Matrix.of fun i k ↦ (T v i) k := by
        ext i k
        dsimp [spatialDiffMatrix, T]
        have hs : i.castSucc = (Fin.last d).succAbove i := congrFun Fin.succAbove_last.symm i
        rw [hs, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]; rfl
      rw [hmat] at hdet0
      have hdetT : (Matrix.of (fun i k ↦ (T v i) k)).transpose.det = 0 := by
        rw [Matrix.det_transpose]; exact hdet0
      obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
      have hsum0 : ∑ i : Fin d, c i • T v i = 0 := by
        ext k
        have hk := congrFun hc_mul k
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Pi.zero_apply] at hk
        rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply]
        have h_eq : (∑ i : Fin d, (c i • T v i).ofLp k) = ∑ i : Fin d, (T v i).ofLp k * c i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [h_eq]; exact hk
      exact (gramMatrix_det_eq_zero_iff (T v)).mpr fun hli ↦
        hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hsum0))
    have hnull : (Measure.pi (fun _ : Fin d ↦ (volume : Measure E)))
        (T ⁻¹' {u : Fin d → E | (gramMatrix u).det = 0}) = 0 := by
      rw [hmpT.measure_preimage (measurableSet_gramMatrix_det_zero d d).nullMeasurableSet]
      exact measure_pi_gramMatrix_det_zero d le_rfl
    exact measure_mono_null hsub hnull
  simp [hzero]

private lemma equalPowerMatrix_det_eq_zero_of_eq {d : ℕ}
    {z : Fin (d + 2) → EuclideanSpace ℝ (Fin d) × ℝ} {y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (ht : ∀ j : Fin (d + 2), Metric.laguerreWeightPower y (z j) = t) :
    (equalPowerMatrix z).det = 0 := by
  let v : Fin (d + 1) → ℝ := Fin.cons (-1 : ℝ) (fun k : Fin d ↦ 2 * y k)
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨v, fun h0 ↦ by have := congrFun h0 0; simp [v] at this, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, equalPowerMatrix, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, v, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
  have h1 := ht i.castSucc
  have h2 := ht (Fin.last (d + 1))
  simp only [Metric.laguerreWeightPower_apply, norm_sub_sq_real] at h1 h2
  have hsub : 2 * ⟪y, (z i.castSucc).1 - (z (Fin.last (d + 1))).1⟫ =
      (‖(z i.castSucc).1‖ ^ 2 + (z i.castSucc).2) -
        (‖(z (Fin.last (d + 1))).1‖ ^ 2 + (z (Fin.last (d + 1))).2) := by
    rw [inner_sub_right]; linarith
  have hdot : (∑ k : Fin d, ((z i.castSucc).1 k - (z (Fin.last (d + 1))).1 k) * (2 * y k)) =
      2 * ⟪y, (z i.castSucc).1 - (z (Fin.last (d + 1))).1⟫ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]; ring
  rw [hdot, hsub]; ring

/-- General position Condition 2 (`main.tex` line 218): for `1 ≤ d`, almost surely no point and
power level `(y, t)` has more than `d + 1` points `(x, h) ∈ (N ω).support` satisfying
`‖y - x‖² + h = t`. -/
theorem ae_no_equal_power_support {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ)
      (T : Finset (EuclideanSpace ℝ (Fin d) × ℝ)), (T : Set _) ⊆ (N ω).support →
      (∀ p ∈ T, Metric.laguerreWeightPower y p = t) → T.card ≤ d + 1 := by
  let := isFiniteMeasureOnCompacts_volume_prod (d := d) Fmeas
  let E := EuclideanSpace ℝ (Fin d)
  let Λ : Measure (E × ℝ) := (volume : Measure E).prod Fmeas
  let B : Set (Fin (d + 2) → E × ℝ) := {z | (equalPowerMatrix z).det = 0}
  have hBm : MeasurableSet B := by
    have hcont : Continuous fun z : Fin (d + 2) → E × ℝ ↦ (equalPowerMatrix z).det := by
      refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · change Continuous fun z : Fin (d + 2) → E × ℝ ↦
          ‖(z i.castSucc).1‖ ^ 2 + (z i.castSucc).2 -
            (‖(z (Fin.last (d + 1))).1‖ ^ 2 + (z (Fin.last (d + 1))).2)
        fun_prop
      · exact ((PiLp.continuous_apply 2 _ k).comp
            (continuous_fst.comp (continuous_apply i.castSucc))).sub
          ((PiLp.continuous_apply 2 _ k).comp
            (continuous_fst.comp (continuous_apply (Fin.last (d + 1)))))
    exact (isClosed_singleton.preimage hcont).measurableSet
  have hB0 : (Measure.pi (fun _ : Fin (d + 2) ↦ Λ)) B = 0 := by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ E × ℝ) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 2) ↦ Λ) 0).symm
    rw [← hmp.measure_preimage hBm.nullMeasurableSet]
    change (Λ.prod (Measure.pi fun _ : Fin (d + 1) ↦ Λ)) (e ⁻¹' B) = 0
    rw [Measure.prod_apply_symm (hBm.preimage e.measurable)]
    have hBad_null : (Measure.pi fun _ : Fin (d + 1) ↦ Λ)
        {w | (fun i : Fin (d + 1) ↦ (w i).1) ∈
          {u : Fin (d + 1) → E | (spatialDiffMatrix u).det = 0}} = 0 :=
      measure_pi_prod_fst_null (measurableSet_spatialDiffMatrix_det_zero d)
        (measure_pi_spatialDiffMatrix_det_zero d)
    have hBad_ae : ∀ᵐ w ∂(Measure.pi fun _ : Fin (d + 1) ↦ Λ),
        (spatialDiffMatrix (fun i ↦ (w i).1)).det ≠ 0 := by
      simpa only [ae_iff, mem_ofPred_eq, not_ne_iff] using hBad_null
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hBad_ae] with w hw
    have hSw_eq : Λ {p : E × ℝ | (p, w) ∈ e ⁻¹' B} =
        ∫⁻ h : ℝ, volume {x : E | ((x, h), w) ∈ e ⁻¹' B} ∂Fmeas :=
      Measure.prod_apply_symm ((hBm.preimage e.measurable).preimage measurable_prodMk_right)
    change Λ {p : E × ℝ | (p, w) ∈ e ⁻¹' B} = _; rw [hSw_eq]
    have h_inner (h : ℝ) : volume {x : E | ((x, h), w) ∈ e ⁻¹' B} = 0 := by
      let a : ℝ := (spatialDiffMatrix (fun i ↦ (w i).1)).det
      let M₀ := equalPowerMatrix (Fin.cons ((0 : E), h) w)
      let b : Fin d → ℝ := fun k ↦
        (-1 : ℝ) ^ (k.succ : ℕ) * (M₀.submatrix Fin.succ k.succ.succAbove).det
      let c₀ : ℝ := (M₀.submatrix Fin.succ Fin.succ).det *
          (h - (‖(w (Fin.last d)).1‖ ^ 2 + (w (Fin.last d)).2)) +
        ∑ k : Fin d, (-1 : ℝ) ^ (k.succ : ℕ) * (-(w (Fin.last d)).1 k) *
          (M₀.submatrix Fin.succ k.succ.succAbove).det
      have hdet_eq (x : E) : (equalPowerMatrix (Fin.cons (x, h) w)).det =
          a * ‖x‖ ^ 2 + (∑ k : Fin d, b k * x k) + c₀ := by
        let M := equalPowerMatrix (Fin.cons (x, h) w)
        have hsub_eq (j : Fin (d + 1)) :
            M.submatrix Fin.succ j.succAbove = M₀.submatrix Fin.succ j.succAbove := by
          ext i k; simp [M, M₀, equalPowerMatrix, Fin.castSucc_succ]
        have hA_eq : M₀.submatrix Fin.succ Fin.succ =
            spatialDiffMatrix (fun i ↦ (w i).1) := by
          ext i k; simp [M₀, equalPowerMatrix, spatialDiffMatrix, Fin.castSucc_succ]
        rw [show (equalPowerMatrix (Fin.cons (x, h) w)).det = M.det from rfl,
          Matrix.det_succ_row_zero M, Fin.sum_univ_succ]
        have h0 : (-1 : ℝ) ^ (0 : ℕ) * M 0 0 *
              (M.submatrix Fin.succ (0 : Fin (d + 1)).succAbove).det =
            a * ‖x‖ ^ 2 + a * (h - (‖(w (Fin.last d)).1‖ ^ 2 + (w (Fin.last d)).2)) := by
          have hsub0 := hsub_eq 0
          simp only [Fin.succAbove_zero] at hsub0
          simp only [pow_zero, one_mul, Fin.succAbove_zero]; rw [hsub0, hA_eq]
          change (‖x‖ ^ 2 + h - (‖(w (Fin.last d)).1‖ ^ 2 + (w (Fin.last d)).2)) * a = _
          ring
        have hsum : (∑ k : Fin d, (-1 : ℝ) ^ (k.succ : ℕ) * M 0 k.succ *
              (M.submatrix Fin.succ k.succ.succAbove).det) =
            (∑ k : Fin d, b k * x k) +
              ∑ k : Fin d, (-1 : ℝ) ^ (k.succ : ℕ) * (-(w (Fin.last d)).1 k) *
                (M₀.submatrix Fin.succ k.succ.succAbove).det := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hsub_eq k.succ]
          have hMk : M 0 k.succ = x k - (w (Fin.last d)).1 k := by simp [M, equalPowerMatrix]
          rw [hMk]; dsimp [b]; ring
        simp only [Fin.val_zero]; rw [h0, hsum]; dsimp [c₀]; rw [hA_eq]
        change a * ‖x‖ ^ 2 + a * _ + _ = _; ring
      let u : E := (WithLp.equiv 2 (Fin d → ℝ)).symm b
      let y₀ : E := (-(2⁻¹ * a⁻¹)) • u
      let r₂ : ℝ := ‖y₀‖ ^ 2 - a⁻¹ * c₀
      have hsub_sph : {x : E | ((x, h), w) ∈ e ⁻¹' B} ⊆
          if 0 ≤ r₂ then Metric.sphere y₀ (Real.sqrt r₂) else ∅ := by
        intro x hx
        have hdet0 : (equalPowerMatrix (Fin.cons (x, h) w)).det = 0 := by
          simpa [B, e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hx
        rw [hdet_eq x] at hdet0
        have hu_inner : ⟪u, x⟫ = ∑ k : Fin d, b k * x k := by
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [u, WithLp.equiv_symm_apply, mul_comm]
        have hnorm_y0 : ‖x - y₀‖ ^ 2 = r₂ := by
          rw [norm_sub_sq_real, inner_smul_right, real_inner_comm _ _, hu_inner]
          have hdiv : ‖x‖ ^ 2 + a⁻¹ * (∑ k : Fin d, b k * x k) + a⁻¹ * c₀ = 0 := by
            calc ‖x‖ ^ 2 + a⁻¹ * (∑ k : Fin d, b k * x k) + a⁻¹ * c₀
                = (a⁻¹ * a) * ‖x‖ ^ 2 + a⁻¹ * (∑ k : Fin d, b k * x k) + a⁻¹ * c₀ := by
                  rw [inv_mul_cancel₀ hw, one_mul]
              _ = a⁻¹ * (a * ‖x‖ ^ 2 + (∑ k : Fin d, b k * x k) + c₀) := by ring
              _ = 0 := by rw [hdet0, mul_zero]
          dsimp [r₂]; linarith
        have hr2 : 0 ≤ r₂ := hnorm_y0 ▸ sq_nonneg _
        simp only [hr2, ↓reduceIte, Metric.mem_sphere, dist_eq_norm]
        exact ((Real.sqrt_eq_iff_eq_sq hr2 (norm_nonneg _)).mpr hnorm_y0.symm).symm
      by_cases hr2 : 0 ≤ r₂
      · simp only [hr2, ↓reduceIte] at hsub_sph
        have hnt : Nontrivial E := ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, fun h0 ↦ by
          have := congrFun (congrArg WithLp.ofLp h0) ⟨0, NeZero.pos d⟩; simp at this⟩⟩
        exact measure_mono_null hsub_sph (Measure.addHaar_sphere volume y₀ (Real.sqrt r₂))
      · simp only [hr2, ↓reduceIte] at hsub_sph; exact measure_mono_null hsub_sph measure_empty
    simp only [Set.mem_preimage] at h_inner; simp [h_inner]
  filter_upwards [ae_forall_injective_notMem_of_measure_pi_null hN hBm hB0]
    with ω hnot_B y t T hT hTp
  by_contra! hgt
  obtain ⟨S, hST, hS_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  let e : Fin (d + 2) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  exact hnot_B (fun i ↦ (e i).1) (Subtype.coe_injective.comp e.injective)
    (fun i ↦ hT (hST (e i).2)) (equalPowerMatrix_det_eq_zero_of_eq fun j ↦ hTp _ (hST (e j).2))

end GeneralPosition

section UniquenessAndBoundedness

private lemma countable_support_of_isIntegerValued {d : ℕ}
    (ξ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsLocallyFiniteMeasure ξ] (hInt : ξ.IsIntegerValued) :
    ξ.support.Countable := by
  let K (n : ℕ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    Metric.closedBall 0 (n + 1) ×ˢ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hcov : ξ.support ⊆ ⋃ n : ℕ, ξ.support ∩ K n := fun p hp ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖p.1‖ |p.2|)
    exact mem_iUnion.mpr ⟨n, hp,
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left ‖p.1‖ |p.2|]),
      abs_le.mp (by linarith [le_max_right ‖p.1‖ |p.2|])⟩
  refine Set.Countable.mono hcov (Set.countable_iUnion fun n ↦ Set.Finite.countable ?_)
  exact finite_support_inter_of_measure_lt_top ξ hInt
    (((isCompact_closedBall 0 _).prod isCompact_Icc).measure_lt_top)

private lemma volume_bisector_eq_zero {d : ℕ}
    {p q : EuclideanSpace ℝ (Fin d) × ℝ} (hpq : p.1 ≠ q.1) :
    volume {y : EuclideanSpace ℝ (Fin d) |
      Metric.laguerreWeightPower y p = Metric.laguerreWeightPower y q} = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := {y | Metric.laguerreWeightPower y p = Metric.laguerreWeightPower y q}
  change volume S = 0
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    let f : E →ₗ[ℝ] ℝ := (2 : ℝ) • (innerSL ℝ (q.1 - p.1)).toLinearMap
    have hf_ne : LinearMap.ker f ≠ ⊤ := fun htop ↦ by
      have hmem : q.1 - p.1 ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem; dsimp only [f] at hmem
      rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply ℝ,
        smul_eq_mul] at hmem
      have h0 : ⟪q.1 - p.1, q.1 - p.1⟫ = 0 := by linarith
      exact hpq (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
    let V : AffineSubspace ℝ E := AffineSubspace.mk' y₀ (LinearMap.ker f)
    have hV_ne : V ≠ ⊤ := fun htop ↦ by
      have hdir := congrArg AffineSubspace.direction htop
      rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at hdir
      exact hf_ne hdir
    have hbis (y : E) (hy : Metric.laguerreWeightPower y p = Metric.laguerreWeightPower y q) :
        2 * ⟪q.1 - p.1, y⟫ = ‖q.1‖ ^ 2 - ‖p.1‖ ^ 2 + q.2 - p.2 := by
      have hp1 := le_of_eq hy
      have hq1 := le_of_eq hy.symm
      rw [Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace,
        Metric.mem_laguerreHalfSpace_iff] at hp1 hq1
      rw [← neg_sub q.1 p.1, inner_neg_right] at hq1
      rw [real_inner_comm]; linarith
    have hsub : S ⊆ (V : Set E) := fun y hy ↦ by
      change y ∈ AffineSubspace.mk' y₀ (LinearMap.ker f)
      rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
      dsimp only [f]
      rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply ℝ,
        smul_eq_mul, inner_sub_right]
      linarith [hbis y hy, hbis y₀ hy₀]
    exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume V hV_ne)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- Almost surely, for Lebesgue-almost every `y ∈ ℝ^d`, there is a unique generator
`p ∈ (N ω).support` whose Laguerre cell contains `y`. -/
theorem ae_ae_unique_laguerre_minimizer {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
      ∃! p ∈ (N ω).support, y ∈ Metric.laguerreCell (N ω).support p := by
  filter_upwards [ae_simple_support_and_fst_injective hF0 hN,
    ae_locallyFinite_power_support hF0 hN, ae_convexHull_fst_support_eq_univ hFpos hN]
    with ω ⟨hInt, hLF, _, _, hfst_inj⟩ hFin hConv
  have hne_supp : (N ω).support.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 : convexHull ℝ (Prod.fst '' (N ω).support) = ∅ := by simp [hempty]
    rw [hConv] at h1; exact Set.univ_nonempty.ne_empty h1
  have hcount : (N ω).support.Countable := countable_support_of_isIntegerValued (N ω) hInt
  let Bisect : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ p ∈ (N ω).support, ⋃ q ∈ (N ω).support,
      if p = q then ∅
      else {y | Metric.laguerreWeightPower y p = Metric.laguerreWeightPower y q}
  have hBisect_null : volume Bisect = 0 := by
    rw [measure_biUnion_null_iff hcount]
    intro p hp
    rw [measure_biUnion_null_iff hcount]
    intro q hq
    by_cases hpq : p = q
    · simp [hpq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
      exact volume_bisector_eq_zero fun heq ↦ hpq (hfst_inj p hp q hq heq)
  filter_upwards [compl_mem_ae_iff.mpr hBisect_null] with y hy
  obtain ⟨p₀, hp₀⟩ := hne_supp
  let Sy := {p ∈ (N ω).support | Metric.laguerreWeightPower y p ≤ Metric.laguerreWeightPower y p₀}
  have hSy_fin : Sy.Finite := hFin y (Metric.laguerreWeightPower y p₀)
  obtain ⟨p, hp_mem, hp_min⟩ := hSy_fin.toFinset.exists_min_image (Metric.laguerreWeightPower y)
    ⟨p₀, hSy_fin.mem_toFinset.mpr ⟨hp₀, le_rfl⟩⟩
  have hp_supp : p ∈ (N ω).support := (hSy_fin.mem_toFinset.mp hp_mem).1
  have hp_cell : y ∈ Metric.laguerreCell (N ω).support p := fun q hq ↦ by
    by_cases hqp0 : Metric.laguerreWeightPower y q ≤ Metric.laguerreWeightPower y p₀
    · exact hp_min q (hSy_fin.mem_toFinset.mpr ⟨hq, hqp0⟩)
    · exact (hSy_fin.mem_toFinset.mp hp_mem).2.trans (not_le.mp hqp0).le
  refine ⟨p, ⟨hp_supp, hp_cell⟩, fun q ⟨hq_supp, hq_cell⟩ ↦ ?_⟩
  by_contra hqp
  apply hy
  refine mem_biUnion hp_supp (mem_biUnion hq_supp ?_)
  rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hqp]
  exact le_antisymm (hp_cell q hq_supp) (hq_cell p hp_supp)

/-- Almost surely every Laguerre cell `C(p, (N ω).support)` (`p ∈ (N ω).support`) is bounded. -/
theorem ae_bounded_laguerreCell {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, ∀ p ∈ (N ω).support,
      Bornology.IsBounded (Metric.laguerreCell (N ω).support p) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Λ : Measure (E × ℝ) := (volume : Measure E).prod Fmeas
  obtain ⟨z, hz_pos, hcz⟩ := exists_cdfOfMeasure_pos hFpos
  let c₀ : ℝ := unitBallVol d * cdfOfMeasure Fmeas z
  have hc₀_pos : 0 < c₀ := mul_pos (unitBallVol_pos d) hcz
  have hex_vec (j : Metric.StdConeIdx d) :
      ∃ v ∈ interior (Metric.stdConeFamily d j), ‖v‖ = 1 := by
    have hpos := Metric.volume_annulus_inter_interior_stdConeFamily_pos (NeZero.pos d) j
      (a := 0) (b := 1) le_rfl zero_lt_one
    have hne : ((Metric.ball (0 : E) 1 \ Metric.closedBall 0 0) ∩
        interior (Metric.stdConeFamily d j)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨w, ⟨_, hw0⟩, hw_int⟩ := hne
    have hw_pos : 0 < ‖w‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw0; exact hw0
    refine ⟨‖w‖⁻¹ • w, Metric.smul_mem_interior_stdConeFamily (inv_pos.mpr hw_pos) hw_int, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  choose v hv_int hv_norm using hex_vec
  have hex_eps (j : Metric.StdConeIdx d) :
      ∃ ε : ℝ, 0 < ε ∧ Metric.ball (v j) ε ⊆ interior (Metric.stdConeFamily d j) :=
    Metric.isOpen_iff.mp isOpen_interior (v j) (hv_int j)
  choose ε hε_pos hε_ball using hex_eps
  have hcone_ae (j : Metric.StdConeIdx d) :
      ∀ᵐ ω ∂P, ∀ M : ℕ, ∃ m ≥ M,
        ((Metric.ball ((3 * (m : ℝ)) • v j) 1 ×ˢ Set.Ioc 0 z) ∩
          (N ω).support).Nonempty := by
    let U (m : ℕ) : Set (E × ℝ) := Metric.ball ((3 * (m : ℝ)) • v j) 1 ×ˢ Set.Ioc 0 z
    have hU_meas (m : ℕ) : MeasurableSet (U m) := measurableSet_ball.prod measurableSet_Ioc
    have hU_disj : Pairwise (Function.onFun Disjoint U) := fun m₁ m₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro q hq₁ hq₂
      have hdist : dist ((3 * (m₁ : ℝ)) • v j) ((3 * (m₂ : ℝ)) • v j) < 2 := by
        linarith [dist_triangle_left ((3 * (m₁ : ℝ)) • v j) ((3 * (m₂ : ℝ)) • v j) q.1,
          Metric.mem_ball.mp hq₁.1, Metric.mem_ball.mp hq₂.1]
      rw [dist_eq_norm, ← sub_smul, norm_smul, hv_norm j, mul_one, Real.norm_eq_abs] at hdist
      have h1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt)), neg_sub]
          linarith [show (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) from by exact_mod_cast Nat.succ_le_of_lt hlt]
        · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
          linarith [show (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) from by exact_mod_cast Nat.succ_le_of_lt hgt]
      have hdiff : (3 : ℝ) ≤ |3 * (m₁ : ℝ) - 3 * (m₂ : ℝ)| := by
        rw [show 3 * (m₁ : ℝ) - 3 * (m₂ : ℝ) = 3 * ((m₁ : ℝ) - (m₂ : ℝ)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
      linarith
    have hU_vol (m : ℕ) : Λ (U m) = ENNReal.ofReal c₀ := by
      dsimp only [Λ]
      rw [Measure.prod_prod, volume_ball_eq_unitBallVol _ zero_le_one, one_pow, mul_one,
        ← ennreal_ofReal_cdfOfMeasure Fmeas z, ← ENNReal.ofReal_mul (unitBallVol_pos d).le]
    let C (k : ℕ) : Set (E × ℝ) := ⋃ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), U m
    have hC_vol (k : ℕ) : ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal c₀ ≤ Λ (C k) := by
      have hcard : k + 1 ≤ (k + 1) ^ 2 - k ^ 2 := by
        have : k ^ 2 + (k + 1) ≤ (k + 1) ^ 2 := by nlinarith
        omega
      have hdisj : (Finset.Ico (k ^ 2) ((k + 1) ^ 2) : Set ℕ).PairwiseDisjoint U :=
        fun a _ b _ hab ↦ hU_disj hab
      rw [show C k = ⋃ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), U m from rfl,
        MeasureTheory.measure_biUnion_finset hdisj fun m _ ↦ hU_meas m]
      simp_rw [hU_vol, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le
    have hvoid (k : ℕ) :
        P {ω | N ω (C k) = 0} ≤ ENNReal.ofReal (1 * (Real.exp (-c₀)) ^ k) := by
      rw [← Measure.voidProb_def,
        hN.voidProb_eq (Finset.measurableSet_biUnion _ fun m _ ↦ hU_meas m)]
      have hanti : (ENNReal.expNeg (Λ (C k)) : ℝ≥0∞) ≤
          (ENNReal.expNeg (((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal c₀) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg (hC_vol k))
      refine hanti.trans (le_trans (le_of_eq (show
          (ENNReal.expNeg (((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal c₀) : ℝ≥0∞) =
            ENNReal.ofReal ((Real.exp (-c₀)) ^ (k + 1)) from ?_)) (ENNReal.ofReal_le_ofReal ?_))
      · have heq : (((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal c₀) =
            (Real.toNNReal (((k : ℝ) + 1) * c₀) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; push_cast; rfl
        rw [heq, ENNReal.expNeg_coe, ENNReal.coe_nnreal_eq,
          Real.coe_toNNReal _ (Real.exp_nonneg _),
          Real.coe_toNNReal _ (mul_nonneg (by positivity) hc₀_pos.le), ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      · rw [one_mul]
        exact pow_le_pow_of_le_one (Real.exp_nonneg _)
          (Real.exp_le_one_iff.mpr (by linarith)) (Nat.le_succ k)
    filter_upwards [ae_eventually_notMem_of_le_mul_pow zero_le_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith)) hvoid] with ω hω M
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hω
    let k := max K₀ M
    have hCk_ne : N ω (C k) ≠ 0 := hK₀ k (le_max_left K₀ M)
    have hex_m : ∃ m ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), N ω (U m) ≠ 0 := by
      by_contra! hall0
      exact hCk_ne (le_antisymm ((measure_biUnion_finset_le _ _).trans_eq
        (Finset.sum_eq_zero hall0)) bot_le)
    obtain ⟨m, hm_Ico, hm_ne⟩ := hex_m
    refine ⟨m, (le_max_right K₀ M).trans ((Nat.le_self_pow two_ne_zero k).trans
      (Finset.mem_Ico.mp hm_Ico).1), ?_⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hm_ne (measure_mono_null (show U m ⊆ (N ω).supportᶜ from
      fun q hq hsupp ↦ Set.eq_empty_iff_forall_notMem.mp hempty q ⟨hq, hsupp⟩)
      (N ω).measure_compl_support)
  filter_upwards [ae_all_iff.mpr hcone_ae, ae_measure_upperHalf_compl_eq_zero hF0 hN]
    with ω hCone hU p hp
  have hp2 : 0 ≤ p.2 := by
    by_contra! hlt
    have h0 : N ω (Set.univ ×ˢ Set.Iio (0 : ℝ)) = 0 :=
      measure_mono_null (Set.prod_mono_right Set.Iio_subset_Iic_self) hU
    exact (Measure.notMem_support_iff_exists.mpr
      ⟨Set.univ ×ˢ Set.Iio (0 : ℝ), (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ _, hlt⟩,
        h0⟩) hp
  have hS_cone : ∀ j : Metric.StdConeIdx d, ∃ q ∈ (N ω).support, q.2 ≤ z ∧
      2 * Real.sqrt z < ‖q.1 - p.1‖ ∧ q.1 - p.1 ∈ Metric.stdConeFamily d j := by
    intro j
    obtain ⟨M, hM⟩ := exists_nat_gt
      (max ((1 + ‖p.1‖) / ε j) (2 * Real.sqrt z + 1 + ‖p.1‖))
    obtain ⟨m, hm_ge, ⟨q, hqU, hq_supp⟩⟩ := hCone j M
    have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hm1 : 0 < 3 * (m : ℝ) := by
      have hM_pos : (0 : ℝ) < M := lt_of_le_of_lt (le_max_of_le_right (by positivity)) hM; linarith
    have hM_bd1 : (1 + ‖p.1‖) / ε j < 3 * (m : ℝ) := by
      have h1 := (le_max_left _ _).trans_lt hM; linarith
    have hM_bd2 : 2 * Real.sqrt z + 1 + ‖p.1‖ < 3 * (m : ℝ) := by
      have h1 := (le_max_right _ _).trans_lt hM; linarith
    have hq_ball : ‖q.1 - (3 * (m : ℝ)) • v j‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hqU.1
    refine ⟨q, hq_supp, hqU.2.2, ?_, ?_⟩
    · have hnorm_smul : ‖(3 * (m : ℝ)) • v j‖ = 3 * (m : ℝ) := by
        rw [norm_smul, hv_norm j, mul_one, Real.norm_of_nonneg hm1.le]
      have htri : ‖(3 * (m : ℝ)) • v j‖ ≤
          ‖q.1 - p.1‖ + ‖q.1 - (3 * (m : ℝ)) • v j‖ + ‖p.1‖ := by
        have h := norm_add_le ((q.1 - p.1) - (q.1 - (3 * (m : ℝ)) • v j)) p.1
        rw [show (q.1 - p.1) - (q.1 - (3 * (m : ℝ)) • v j) + p.1 =
          (3 * (m : ℝ)) • v j by abel] at h
        exact h.trans (add_le_add (norm_sub_le _ _) le_rfl)
      linarith
    · have hdist : dist ((3 * (m : ℝ))⁻¹ • (q.1 - p.1)) (v j) < ε j := by
        rw [dist_eq_norm]
        have heq : (3 * (m : ℝ))⁻¹ • (q.1 - p.1) - v j =
            (3 * (m : ℝ))⁻¹ • ((q.1 - (3 * (m : ℝ)) • v j) - p.1) := by
          rw [smul_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hm1.ne', one_smul]; abel
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm1.le)]
        calc (3 * (m : ℝ))⁻¹ * ‖(q.1 - (3 * (m : ℝ)) • v j) - p.1‖
            < (3 * (m : ℝ))⁻¹ * (1 + ‖p.1‖) := mul_lt_mul_of_pos_left
              ((norm_sub_le _ _).trans_lt (add_lt_add_of_lt_of_le hq_ball le_rfl))
              (inv_pos.mpr hm1)
          _ < ε j := by rw [inv_mul_lt_iff₀ hm1]; exact (div_lt_iff₀ (hε_pos j)).mp hM_bd1
      have hscaled := Metric.smul_mem_stdConeFamily hm1.le
        (interior_subset (hε_ball j (Metric.mem_ball.mpr hdist)))
      rwa [smul_smul, mul_inv_cancel₀ hm1.ne', one_smul] at hscaled
  choose q hq_supp hq_z hq_lo hq_cone using hS_cone
  let j₀ : Metric.StdConeIdx d := ⟨⟨0, NeZero.pos d⟩, true, fun _ ↦ 0⟩
  let R : ℝ := 1 + Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ fun j ↦ ‖(q j).1 - p.1‖
  have hsub : Metric.laguerreCell (N ω).support p ⊆ Metric.ball p.1 R :=
    Metric.laguerreCell_subset_ball_of_stdConeFamily (NeZero.pos d) hz_pos.le hp2 fun j ↦
      ⟨q j, hq_supp j, hq_z j, hq_lo j, by
        have hle := Finset.le_sup' (fun j' ↦ ‖(q j').1 - p.1‖) (Finset.mem_univ j)
        linarith, hq_cone j⟩
  exact Metric.isBounded_ball.subset hsub

/-- Almost surely the identity map `y ↦ y` is integrable on every Laguerre cell
`C(p, (N ω).support)`. -/
theorem ae_integrable_cell {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, ∀ p ∈ (N ω).support,
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
        (volume.restrict (Metric.laguerreCell (N ω).support p)) := by
  filter_upwards [ae_bounded_laguerreCell hF0 hFpos hN] with ω hbd p hp
  obtain ⟨R, hR⟩ := (hbd p hp).subset_closedBall p.1
  exact (continuousOn_id.integrableOn_compact (isCompact_closedBall p.1 R)).mono_set hR

/-- Almost surely `cellCentroid ((N ω).markedShift x) (p.1 - x, p.2) = cellCentroid (N ω) p - x`
for every positive-volume cell `p ∈ (N ω).support` and every `x : ℝ^d`. -/
theorem cellCentroid_markedShift_of_ae {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, ∀ p ∈ (N ω).support, 0 < cellVol (N ω) p →
      ∀ x : EuclideanSpace ℝ (Fin d),
        cellCentroid ((N ω).markedShift x) (p.1 - x, p.2) = cellCentroid (N ω) p - x := by
  filter_upwards [ae_integrable_cell hF0 hFpos hN] with ω hint p hp hvol x
  exact cellCentroid_markedShift x (N ω) p hvol (hint p hp)

end UniquenessAndBoundedness

end Papers.arxiv_2606_02065
end
