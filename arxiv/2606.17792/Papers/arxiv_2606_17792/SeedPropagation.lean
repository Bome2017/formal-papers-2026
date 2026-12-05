module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Early, Stanislav Volkov, "The Loss of
   Tension in an Infinite Membrane with Holes of Decaying Spatial Density", arXiv:2606.17792,
   https://arxiv.org/abs/2606.17792. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17792.PropagationGeometry
public import Papers.arxiv_2606_17792.Asymptotics
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import Mathlib.Probability.BorelCantelli

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Good Seeds and Exterior Annular Propagation (`Lemmas 2.5 and 2.8`)

This module formalizes the probabilistic seed-occurrence and exterior-propagation lemmas of Early
and Volkov (`arXiv:2606.17792`, Section 2):

- `Papers.«arxiv-2606.17792».IsGoodSeed` (`Definition 2.4`) and
  `Papers.«arxiv-2606.17792».ae_frequently_isGoodSeed` (`Lemma 2.5`, `\label{lem1}`):
  almost surely infinitely many seeds `B_{R_n}(w_n)` are covered in one propagation step.
- `Papers.«arxiv-2606.17792».exteriorPropEvent`,
  `Papers.«arxiv-2606.17792».lossLimit_unitDisc_eq_univ_of_mem_exteriorPropEvent`, and
  `Papers.«arxiv-2606.17792».exists_propSequence_tendsto_zero` (`Lemma 2.8`, `\label{lem3}`):
  success of annular propagation outside `F_ν(w_n)` with probability at least `1 - γ_n`,
  `γ_n → 0`.

## Source correspondence

- `article.tex`:
  - `Definition 2.4`: `Papers.«arxiv-2606.17792».IsGoodSeed`.
  - `Lemma 2.5` (`\label{lem1}`): `Papers.«arxiv-2606.17792».ae_frequently_isGoodSeed`.
  - `Lemma 2.8` (`\label{lem3}`): `Papers.«arxiv-2606.17792».exists_propSequence_tendsto_zero`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2606_17792

/-! ### Good seeds (`Definition 2.4`) -/

/-- The `n`-th seed is good for point configuration `μ` if `B_{R_n}(w_n)` is covered in a single
propagation step by unit discs centered at points of `μ` inside `B_{R_n}(w_n)`
(`Definition 2.4`). -/
def IsGoodSeed (δ : ℝ) (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Metric.closedBall (seedCenter n) (seedRadius δ n) ⊆
    tensionStep (unitDiscInitial (μ.restrict (Metric.closedBall (seedCenter n) (seedRadius δ n))))

/-- Defining equation for `IsGoodSeed`. -/
theorem isGoodSeed_def (δ : ℝ) (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    IsGoodSeed δ n μ ↔ Metric.closedBall (seedCenter n) (seedRadius δ n) ⊆
      tensionStep
        (unitDiscInitial (μ.restrict (Metric.closedBall (seedCenter n) (seedRadius δ n)))) :=
  Iff.rfl

/-- If the `n`-th seed is good for `μ`, then `B_{R_n}(w_n) ⊆ L_1(unitDiscInitial μ)`. -/
theorem IsGoodSeed.subset_lossAt_one {δ : ℝ} {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (h : IsGoodSeed δ n μ) :
    Metric.closedBall (seedCenter n) (seedRadius δ n) ⊆ lossAt (unitDiscInitial μ) 1 := by
  rw [lossAt_succ, lossAt_zero]
  exact h.trans (tensionStep_mono (unitDiscInitial_restrict_subset μ _))

/-! ### Sector-hit events and Poisson void-complement probabilities -/

/-- The event that all `⌊13 R_n⌋₊` outer annular sectors of the `n`-th seed contain at least
one point of `N ω`. -/
def sectorHitEvent {Ω : Type*} (δ : ℝ) (n : ℕ) (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) :
    Set Ω :=
  ⋂ j : Fin ⌊13 * seedRadius δ n⌋₊, {ω | N ω (annularSector (seedCenter n)
    (seedRadius δ n - 1 / 2) (seedRadius δ n) ⌊13 * seedRadius δ n⌋₊ j) ≠ 0}

/-- Defining equation for `sectorHitEvent`. -/
theorem sectorHitEvent_def {Ω : Type*} (δ : ℝ) (n : ℕ)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) :
    sectorHitEvent δ n N = ⋂ j : Fin ⌊13 * seedRadius δ n⌋₊, {ω | N ω (annularSector
      (seedCenter n) (seedRadius δ n - 1 / 2) (seedRadius δ n) ⌊13 * seedRadius δ n⌋₊ j) ≠ 0} := by
  simp only [sectorHitEvent]

/-- `sectorHitEvent δ n N` is measurable whenever `N` is measurable. -/
theorem measurableSet_sectorHitEvent {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ) (n : ℕ)
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N) :
    MeasurableSet (sectorHitEvent δ n N) := by
  rw [sectorHitEvent_def]
  refine MeasurableSet.iInter fun j ↦ (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage ?_
  exact (Measure.measurable_coe (measurableSet_annularSector _ _ _ _ j)).comp hN

private lemma sectorHitEvent_subset_isGoodSeed {Ω : Type*} {δ : ℝ} {n : ℕ}
    (hR : 10 ≤ seedRadius δ n) (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) :
    sectorHitEvent δ n N ⊆ {ω | IsGoodSeed δ n (N ω)} := by
  intro ω hω
  rw [sectorHitEvent_def, mem_iInter] at hω
  rw [mem_ofPred_eq, isGoodSeed_def, unitDiscInitial_def]
  refine closedBall_subset_tensionStep_of_sector_hits hR fun j ↦ ?_
  set B := Metric.closedBall (seedCenter n) (seedRadius δ n)
  set S := annularSector (seedCenter n) (seedRadius δ n - 1 / 2) (seedRadius δ n)
    ⌊13 * seedRadius δ n⌋₊ j
  have hSB : S ⊆ B := fun z hz ↦ Metric.mem_closedBall.mpr
    (by simpa [dist_eq_norm] using (mem_annularSector_iff.mp hz).2.1)
  have hpos : 0 < ((N ω).restrict B) S := by
    rw [Measure.restrict_apply (measurableSet_annularSector _ _ _ _ j), inter_eq_left.mpr hSB]
    exact pos_iff_ne_zero.mpr (hω j)
  obtain ⟨z, hzS, hzsupp⟩ := Measure.nonempty_inter_support_of_pos hpos
  exact ⟨z, hzsupp, hzS⟩

private lemma le_measure_ne_zero_of_isPoissonRandomMeasure
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : IsPoissonRandomMeasure P N Λ) {S : Set X} (hS : MeasurableSet S)
    {c : ℝ} (hc : 0 ≤ c) (hΛ : ENNReal.ofReal c ≤ Λ S) :
    ENNReal.ofReal (1 - Real.exp (-c)) ≤ P {ω | N ω S ≠ 0} := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have _ := hc
  have heval : Measurable (fun ω ↦ N ω S) := (Measure.measurable_coe hS).comp hN.measurable
  have hne_meas : MeasurableSet {ω | N ω S ≠ 0} :=
    (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage heval
  by_cases hfin : Λ S < ∞
  · have hlaw := hN.hasLaw hS hfin
    have hzero_meas : MeasurableSet {ω | N ω S = 0} :=
      (measurableSet_singleton (0 : ℝ≥0∞)).preimage heval
    have hcompl : {ω | N ω S ≠ 0} = {ω | N ω S = 0}ᶜ := by ext ω; simp
    have hP0 : P {ω | N ω S = 0} = ENNReal.ofReal (Real.exp (-(Λ S).toReal)) := by
      have h1 : P {ω | N ω S ∈ ({0} : Set ℝ≥0∞)} =
          ((poissonMeasure (Λ S).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) {0} :=
        hlaw.measure_eq (measurableSet_singleton 0)
      rw [Measure.map_apply (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ≥0∞))
        (measurableSet_singleton 0)] at h1
      have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext k; simp
      rw [hpre, ProbabilityTheory.poissonMeasure_singleton] at h1
      simp only [mem_singleton_iff, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one] at h1
      exact h1
    rw [hcompl, prob_compl_eq_one_sub hzero_meas, hP0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc_le : c ≤ (Λ S).toReal := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hΛ
    linarith [Real.exp_le_exp.mpr (neg_le_neg hc_le)]
  · have htop : Λ S = ∞ := top_le_iff.mp (not_lt.mp hfin)
    have hae : ∀ᵐ ω ∂P, ω ∈ {ω | N ω S ≠ 0} := by
      filter_upwards [hN.ae_eq_top hS htop] with ω hω
      rw [hω]; exact ENNReal.coe_ne_top.symm
    have hP1 : P {ω | N ω S ≠ 0} = 1 :=
      (prob_compl_eq_zero_iff (μ := P) hne_meas).mp (ae_iff.mp hae)
    rw [hP1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-c)])

private lemma tendsto_seedRadius_atTop {δ : ℝ} (hδ₁ : δ < 1 / 2) :
    Tendsto (seedRadius δ) atTop atTop := by
  have heq : seedRadius δ = fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 - δ) :=
    funext (seedRadius_def δ)
  rw [heq]
  exact (tendsto_rpow_atTop (by linarith : 0 < 1 - δ)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma eventually_sectorHitEvent_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {δ R₀ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hlam_ge : ∀ z, R₀ ≤ ‖z‖ → destructionIntensityThreshold δ ‖z‖ ≤ lam z)
    (hN : IsPoissonRandomMeasure P N (volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))) :
    ∀ᶠ n : ℕ in atTop,
      10 ≤ seedRadius δ n ∧ ENNReal.ofReal (1 / (n : ℝ)) ≤ P (sectorHitEvent δ n N) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  set Λ := volume.withDensity (fun z ↦ ENNReal.ofReal (lam z))
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_norm : ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ Metric.closedBall (seedCenter n) (seedRadius δ n), max R₀ 2 ≤ ‖z‖ := by
    filter_upwards [eventually_ge_atTop 3, hlog.eventually_ge_atTop 2,
      eventually_ge_atTop (⌈max R₀ 2⌉₊ + 1)] with n hn3 hL2 hnR z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    have hLsq : 4 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hR_le : seedRadius δ n ≤ (n : ℝ) := by
      rw [seedRadius_def]
      calc
        (Real.log (n : ℝ)) ^ (1 - δ) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Real.log (n : ℝ) := Real.rpow_one _
        _ ≤ (n : ℝ) := Real.log_le_self (by positivity)
    have hw_norm : ‖seedCenter n‖ = (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      rw [seedCenter_def, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))]
    have htri : ‖seedCenter n‖ ≤ ‖z‖ + ‖z - seedCenter n‖ := by
      calc
        ‖seedCenter n‖ = ‖z - (z - seedCenter n)‖ := by congr 1; abel
        _ ≤ ‖z‖ + ‖z - seedCenter n‖ := norm_sub_le _ _
    have hn_ge : max R₀ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    nlinarith
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_seedRadius_atTop hδ₁).eventually_ge_atTop 10,
    hev_norm, eventually_seed_sector_prob_ge hδ₀ hδ₁] with n hn3 hR10 hnorm hprob
  refine ⟨hR10, ?_⟩
  set K := ⌊13 * seedRadius δ n⌋₊
  set S : Fin K → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ annularSector (seedCenter n) (seedRadius δ n - 1 / 2) (seedRadius δ n) K j
  have hK_ge : (129 : ℝ) ≤ (K : ℝ) :=
    (by linarith : (129 : ℝ) ≤ 13 * seedRadius δ n - 1).trans
      (Nat.sub_one_lt_floor (13 * seedRadius δ n)).le
  have hK2 : 2 ≤ K := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (K : ℝ))
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hindep := hN.iIndepFun_eval
    (fun j : Fin K ↦ measurableSet_annularSector (seedCenter n)
      (seedRadius δ n - 1 / 2) (seedRadius δ n) K j)
    (annularSector_pairwise_disjoint (seedCenter n)
      (seedRadius δ n - 1 / 2) (seedRadius δ n) K)
  have hprod_eq : P (sectorHitEvent δ n N) = ∏ j : Fin K, P {ω | N ω (S j) ≠ 0} := by
    rw [sectorHitEvent_def]
    exact hindep.meas_iInter fun j ↦ ⟨{0}ᶜ, (measurableSet_singleton 0).compl, rfl⟩
  have hu_gt1 : 1 < seedOuterRadius δ n := by
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1.le
    rw [seedOuterRadius_def]; nlinarith
  have hg_pos : 0 < destructionIntensityThreshold δ (seedOuterRadius δ n) :=
    destructionIntensityThreshold_pos hu_gt1
  have hj_bound : ∀ j : Fin K,
      ENNReal.ofReal (1 - Real.exp (-(1 / 5 : ℝ) *
        destructionIntensityThreshold δ (seedOuterRadius δ n))) ≤ P {ω | N ω (S j) ≠ 0} := by
    intro j
    have hvol : ENNReal.ofReal (1 / 5) ≤ volume (S j) := by
      rw [volume_annularSector (seedCenter n) (by linarith) (by linarith) hK2 j]
      refine ENNReal.ofReal_le_ofReal ?_
      have hK_le : (K : ℝ) ≤ 13 * seedRadius δ n := Nat.floor_le (by positivity)
      have hpi : 3.14 < Real.pi := Real.pi_gt_d2
      have hdiff : (seedRadius δ n) ^ 2 - (seedRadius δ n - 1 / 2) ^ 2 =
          seedRadius δ n - 1 / 4 := by ring
      rw [hdiff, div_mul_eq_mul_div, le_div_iff₀ hKpos]
      nlinarith
    have hΛ_ge : ENNReal.ofReal ((1 / 5 : ℝ) *
        destructionIntensityThreshold δ (seedOuterRadius δ n)) ≤ Λ (S j) := by
      rw [withDensity_apply _ (measurableSet_annularSector _ _ _ _ j)]
      have hsub_ball : S j ⊆ Metric.closedBall (seedCenter n) (seedRadius δ n) := by
        intro z hz
        rw [mem_annularSector_iff] at hz
        exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hz.2.1)
      have hpt : ∀ z ∈ S j,
          ENNReal.ofReal (destructionIntensityThreshold δ (seedOuterRadius δ n)) ≤
            ENNReal.ofReal (lam z) := by
        intro z hz
        refine ENNReal.ofReal_le_ofReal ?_
        have hzn : max R₀ 2 ≤ ‖z‖ := hnorm z (hsub_ball hz)
        have hR₀_le : R₀ ≤ ‖z‖ := (le_max_left R₀ 2).trans hzn
        have hz_gt1 : 1 < ‖z‖ := by linarith [(le_max_right R₀ 2).trans hzn]
        have hz_le_u : ‖z‖ ≤ seedOuterRadius δ n :=
          norm_le_seedOuterRadius_of_mem_closedBall (hsub_ball hz)
        exact (destructionIntensityThreshold_anti hδ₁ hz_gt1 hu_gt1 hz_le_u).trans
          (hlam_ge z hR₀_le)
      calc
        ENNReal.ofReal ((1 / 5 : ℝ) * destructionIntensityThreshold δ (seedOuterRadius δ n)) =
            ENNReal.ofReal (destructionIntensityThreshold δ (seedOuterRadius δ n)) *
              ENNReal.ofReal (1 / 5) := by rw [← ENNReal.ofReal_mul hg_pos.le]; ring_nf
        _ ≤ ENNReal.ofReal (destructionIntensityThreshold δ (seedOuterRadius δ n)) *
              volume (S j) := mul_le_mul_of_nonneg_left hvol zero_le
        _ = ∫⁻ _ in S j,
              ENNReal.ofReal (destructionIntensityThreshold δ (seedOuterRadius δ n)) := by
          rw [setLIntegral_const]
        _ ≤ ∫⁻ z in S j, ENNReal.ofReal (lam z) :=
          setLIntegral_mono' (measurableSet_annularSector _ _ _ _ j) hpt
    have h0 := le_measure_ne_zero_of_isPoissonRandomMeasure hN
      (measurableSet_annularSector _ _ _ _ j) (by positivity) hΛ_ge
    rwa [← neg_mul] at h0
  rw [hprod_eq]
  have hprod_ge : ENNReal.ofReal ((1 - Real.exp (-(1 / 5 : ℝ) *
      destructionIntensityThreshold δ (seedOuterRadius δ n))) ^ K) ≤
      ∏ j : Fin K, P {ω | N ω (S j) ≠ 0} := by
    have hnonneg : 0 ≤ 1 - Real.exp (-(1 / 5 : ℝ) *
        destructionIntensityThreshold δ (seedOuterRadius δ n)) := by
      have : Real.exp (-(1 / 5 : ℝ) * destructionIntensityThreshold δ (seedOuterRadius δ n)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    calc
      ENNReal.ofReal ((1 - Real.exp (-(1 / 5 : ℝ) *
          destructionIntensityThreshold δ (seedOuterRadius δ n))) ^ K) =
          ∏ _j : Fin K, ENNReal.ofReal (1 - Real.exp (-(1 / 5 : ℝ) *
            destructionIntensityThreshold δ (seedOuterRadius δ n))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hnonneg)]; simp
      _ ≤ ∏ j : Fin K, P {ω | N ω (S j) ≠ 0} :=
        Finset.prod_le_prod fun j _ ↦ hj_bound j
  exact (ENNReal.ofReal_le_ofReal hprob).trans hprod_ge

/-- Almost surely infinitely many shifted seeds have all outer annular sectors occupied. -/
theorem measure_limsup_sectorHitEvent_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {δ R₀ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hlam_ge : ∀ z, R₀ ≤ ‖z‖ → destructionIntensityThreshold δ ‖z‖ ≤ lam z)
    (hN : IsPoissonRandomMeasure P N (volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))) :
    ∃ N₂ : ℕ, (∀ n ≥ N₂, 100 ≤ seedRadius δ n) ∧
      (∀ n ≥ N₂, sectorHitEvent δ n N ⊆ {ω | IsGoodSeed δ n (N ω)}) ∧
      P (limsup (fun m : ℕ ↦ sectorHitEvent δ (m + N₂) N) atTop) = 1 := by
  obtain ⟨N₀, _, _, hdisj₀, _⟩ := exists_seed_disjoint_and_gap hδ₀
  have hev_all : ∀ᶠ n : ℕ in atTop,
      100 ≤ seedRadius δ n ∧ ENNReal.ofReal (1 / (n : ℝ)) ≤ P (sectorHitEvent δ n N) := by
    filter_upwards [(tendsto_seedRadius_atTop hδ₁).eventually_ge_atTop 100,
      eventually_sectorHitEvent_prob_ge hδ₀ hδ₁ hlam_ge hN] with
      n h100 ⟨_, hprob⟩ using ⟨h100, hprob⟩
  obtain ⟨N_ev, hN_ev⟩ := eventually_atTop.mp hev_all
  set N₂ := max N₀ N_ev
  refine ⟨N₂, fun n hn ↦ (hN_ev n ((le_max_right N₀ N_ev).trans hn)).1,
    fun n hn ↦ sectorHitEvent_subset_isGoodSeed
      (by linarith [(hN_ev n ((le_max_right N₀ N_ev).trans hn)).1]) N, ?_⟩
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun m ↦ Metric.closedBall (seedCenter (m + N₂)) (seedRadius δ (m + N₂))
  have hB_disj : Pairwise (Disjoint on B) := by
    intro m₁ m₂ hne
    have hshift : m₁ + (N₂ - N₀) ≠ m₂ + (N₂ - N₀) := by omega
    have h1 : m₁ + N₂ = (m₁ + (N₂ - N₀)) + N₀ := by
      have : N₀ ≤ N₂ := le_max_left N₀ N_ev; omega
    have h2 : m₂ + N₂ = (m₂ + (N₂ - N₀)) + N₀ := by
      have : N₀ ≤ N₂ := le_max_left N₀ N_ev; omega
    dsimp [Function.onFun, B] at hdisj₀ ⊢
    rw [h1, h2]; exact hdisj₀ hshift
  have hres_indep := hN.iIndepFun_restrict (fun _ ↦ measurableSet_closedBall) hB_disj
  let E : ℕ → Set Ω := fun m ↦ sectorHitEvent δ (m + N₂) N
  have hE_comap : ∀ m : ℕ,
      MeasurableSet[(inferInstance : MeasurableSpace (Measure (EuclideanSpace ℝ (Fin 2)))).comap
        (fun ω ↦ (N ω).restrict (B m))] (E m) := by
    intro m
    refine ⟨sectorHitEvent δ (m + N₂) id,
      measurableSet_sectorHitEvent δ (m + N₂) measurable_id, ?_⟩
    ext ω
    simp only [mem_preimage, id_eq, E, sectorHitEvent_def, mem_iInter, mem_ofPred_eq]
    refine forall_congr' fun j ↦ ?_
    have hSB : annularSector (seedCenter (m + N₂)) (seedRadius δ (m + N₂) - 1 / 2)
        (seedRadius δ (m + N₂)) ⌊13 * seedRadius δ (m + N₂)⌋₊ j ⊆ B m := by
      intro z hz
      rw [mem_annularSector_iff] at hz
      exact Metric.mem_closedBall.mpr (by simpa [B, dist_eq_norm] using hz.2.1)
    rw [Measure.restrict_apply (measurableSet_annularSector _ _ _ _ j), inter_eq_left.mpr hSB]
  have hE_indep : iIndepSet E P :=
    iIndep_of_iIndep_of_le hres_indep.iIndep fun m ↦
      MeasurableSpace.generateFrom_le (by rintro _ rfl; exact hE_comap m)
  have hE_sum : (∑' m : ℕ, P (E m)) = ∞ := by
    by_contra hne_top
    have hle_sum : ∀ m : ℕ, ENNReal.ofReal (1 / ((m + N₂ : ℕ) : ℝ)) ≤ P (E m) := fun m ↦
      (hN_ev (m + N₂) (by have : N_ev ≤ N₂ := le_max_right N₀ N_ev; omega)).2
    have hfin_harm : (∑' m : ℕ, ENNReal.ofReal (1 / ((m + N₂ : ℕ) : ℝ))) ≠ ∞ :=
      ne_top_of_le_ne_top hne_top (tsum_le_tsum hle_sum)
    have hsumm : Summable (fun m : ℕ ↦ 1 / ((m + N₂ : ℕ) : ℝ)) := by
      refine (ENNReal.summable_toReal hfin_harm).congr fun m ↦ ?_
      rw [ENNReal.toReal_ofReal (by positivity)]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff N₂).mp hsumm)
  exact ProbabilityTheory.measure_limsup_eq_one
    (fun m ↦ measurableSet_sectorHitEvent δ (m + N₂) hN.measurable) hE_indep hE_sum

/-! ### Lemma 2.5 (`\label{lem1}`): infinitely many good seeds -/

/-- Almost surely there are infinitely many good seeds (`Lemma 2.5`, `\label{lem1}`). -/
theorem ae_frequently_isGoodSeed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {δ R₀ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_ge : ∀ z, R₀ ≤ ‖z‖ → destructionIntensityThreshold δ ‖z‖ ≤ lam z)
    (hN : IsPoissonRandomMeasure P N (volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))) :
    P (limsup (fun n : ℕ ↦ {ω | IsGoodSeed δ n (N ω)}) atTop) = 1 := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have _ := hlam_meas; have _ := hlam_nonneg
  obtain ⟨N₂, _, hgood, hlim1⟩ :=
    measure_limsup_sectorHitEvent_eq_one hδ₀ hδ₁ hlam_ge hN
  have hsub : limsup (fun m : ℕ ↦ sectorHitEvent δ (m + N₂) N) atTop ⊆
      limsup (fun n : ℕ ↦ {ω | IsGoodSeed δ n (N ω)}) atTop := by
    intro ω hω
    simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion,
      mem_iInter, mem_iUnion] at hω ⊢
    intro K
    obtain ⟨m, hmK, hmω⟩ := hω K
    exact ⟨m + N₂, by omega, hgood (m + N₂) (by omega) hmω⟩
  exact le_antisymm prob_le_one (hlim1 ▸ measure_mono hsub)

private lemma measure_setOf_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : Ω → Prop}
    (hp : ∀ᵐ ω ∂P, p ω) : P {ω | p ω} = 1 := by
  have huniv : (Set.univ : Set Ω) = {ω | p ω} ∪ {ω | ¬p ω} := by ext ω; simp [em]
  have hle : (1 : ℝ≥0∞) ≤ P {ω | p ω} := by
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P ({ω | p ω} ∪ {ω | ¬p ω}) := by rw [huniv]
      _ ≤ P {ω | p ω} + P {ω | ¬p ω} := measure_union_le _ _
      _ = P {ω | p ω} := by rw [ae_iff.mp hp, add_zero]
  exact le_antisymm prob_le_one hle

/-- Almost-everywhere formulation of `ae_frequently_isGoodSeed`. -/
theorem ae_frequently_isGoodSeed' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {δ R₀ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_ge : ∀ z, R₀ ≤ ‖z‖ → destructionIntensityThreshold δ ‖z‖ ≤ lam z)
    (hN : IsPoissonRandomMeasure P N (volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, IsGoodSeed δ n (N ω) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have _ := hlam_meas; have _ := hlam_nonneg
  obtain ⟨N₂, _, hgood, hlim1⟩ :=
    measure_limsup_sectorHitEvent_eq_one hδ₀ hδ₁ hlam_ge hN
  have hlim_meas : MeasurableSet (limsup (fun m : ℕ ↦ sectorHitEvent δ (m + N₂) N) atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter]
    exact MeasurableSet.iInter fun K ↦ by
      rw [iSup_eq_iUnion]
      refine MeasurableSet.iUnion fun m ↦ ?_
      rw [iSup_eq_iUnion]
      exact MeasurableSet.iUnion fun _ ↦ measurableSet_sectorHitEvent δ (m + N₂) hN.measurable
  have hsub : limsup (fun m : ℕ ↦ sectorHitEvent δ (m + N₂) N) atTop ⊆
      {ω | ∃ᶠ n in atTop, IsGoodSeed δ n (N ω)} := by
    intro ω hω
    simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion,
      mem_iInter, mem_iUnion] at hω
    rw [mem_ofPred_eq, frequently_atTop]
    intro K
    obtain ⟨m, hmK, hmω⟩ := hω K
    exact ⟨m + N₂, by omega, hgood (m + N₂) (by omega) hmω⟩
  rw [ae_iff]
  exact measure_mono_null (compl_subset_compl.mpr hsub)
    ((prob_compl_eq_zero_iff (μ := P) hlim_meas).mpr hlim1)

/-! ### Exterior annular propagation (`Lemma 2.8`) -/

/-- The event that for every step `k ≥ 1`, all `⌊10 √(R_n + k)⌋₊` outer annular sectors of
`Q_{R_n + k}(w_n)` contain at least one point of `N ω` outside the forbidden cone `F_ν(w_n)`. -/
def exteriorPropEvent {Ω : Type*} (δ ν : ℝ) (n : ℕ)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) : Set Ω :=
  ⋂ k : ℕ, ⋂ j : Fin ⌊10 * Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))⌋₊,
    {ω | N ω (annularSector (seedCenter n)
      (seedRadius δ n + ((k + 1 : ℕ) : ℝ) - 1 / 2)
      (seedRadius δ n + ((k + 1 : ℕ) : ℝ))
      ⌊10 * Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))⌋₊ j \
      forbiddenCone ν (seedCenter n)) ≠ 0}

/-- Defining equation for `exteriorPropEvent`. -/
theorem exteriorPropEvent_def {Ω : Type*} (δ ν : ℝ) (n : ℕ)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) :
    exteriorPropEvent δ ν n N =
      ⋂ k : ℕ, ⋂ j : Fin ⌊10 * Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))⌋₊,
        {ω | N ω (annularSector (seedCenter n)
          (seedRadius δ n + ((k + 1 : ℕ) : ℝ) - 1 / 2)
          (seedRadius δ n + ((k + 1 : ℕ) : ℝ))
          ⌊10 * Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))⌋₊ j \
          forbiddenCone ν (seedCenter n)) ≠ 0} := by
  simp only [exteriorPropEvent]

/-- `exteriorPropEvent δ ν n N` is measurable whenever `N` is measurable. -/
theorem measurableSet_exteriorPropEvent {Ω : Type*} [MeasurableSpace Ω] (δ ν : ℝ) (n : ℕ)
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N) :
    MeasurableSet (exteriorPropEvent δ ν n N) := by
  rw [exteriorPropEvent_def]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ ?_
  have hS : MeasurableSet (annularSector (seedCenter n)
      (seedRadius δ n + ((k + 1 : ℕ) : ℝ) - 1 / 2)
      (seedRadius δ n + ((k + 1 : ℕ) : ℝ))
      ⌊10 * Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))⌋₊ j \
      forbiddenCone ν (seedCenter n)) :=
    (measurableSet_annularSector _ _ _ _ j).diff (measurableSet_forbiddenCone ν (seedCenter n))
  exact (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage ((Measure.measurable_coe hS).comp hN)

/-- When `100 ≤ seedRadius δ n`, if the `n`-th seed is good and `exteriorPropEvent δ ν n N`
occurs, then the limiting destroyed region is the entire plane (`Lemma 2.8`). -/
theorem lossLimit_unitDisc_eq_univ_of_mem_exteriorPropEvent {Ω : Type*}
    {δ ν : ℝ} {n : ℕ} (hR : 100 ≤ seedRadius δ n)
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {ω : Ω}
    (hmem : ω ∈ exteriorPropEvent δ ν n N ∩ {ω | IsGoodSeed δ n (N ω)}) :
    lossLimit (unitDiscInitial (N ω)) = Set.univ := by
  obtain ⟨hext, hgood⟩ := hmem
  rw [exteriorPropEvent_def, mem_iInter] at hext
  set A := unitDiscInitial (N ω)
  set z₀ := seedCenter n
  set R := seedRadius δ n
  have hstep : ∀ k : ℕ, Metric.closedBall z₀ (R + (k : ℝ)) ⊆ lossAt A (k + 1) := by
    intro k
    induction k with
    | zero => simpa [z₀, R, A] using IsGoodSeed.subset_lossAt_one hgood
    | succ k ih =>
      set u := R + ((k + 1 : ℕ) : ℝ)
      have hu : 100 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
      have hhit : ∀ j : Fin ⌊10 * Real.sqrt u⌋₊,
          ((N ω).support ∩ annularSector z₀ (u - 1 / 2) u ⌊10 * Real.sqrt u⌋₊ j).Nonempty := by
        intro j
        have hk_j := mem_iInter.mp (hext k) j
        rw [mem_ofPred_eq] at hk_j
        obtain ⟨z, hzDiff, hzsupp⟩ :=
          Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hk_j)
        exact ⟨z, hzsupp, hzDiff.1⟩
      have hcov := closedBall_subset_tensionStep_of_annular_sector_hits hu hhit
      have hu_sub : u - 1 = R + (k : ℝ) := by dsimp [u]; push_cast; ring
      have hunion : Metric.closedBall z₀ (u - 1) ∪
          ⋃ z ∈ (N ω).support, Metric.closedBall z 1 ⊆ lossAt A (k + 1) := by
        refine union_subset (hu_sub ▸ ih) ?_
        rw [← unitDiscInitial_def]; exact subset_lossAt A (k + 1)
      rw [lossAt_succ]; exact hcov.trans (tensionStep_mono hunion)
  refine lossLimit_eq_univ_of_exhaustion (z₀ := z₀) fun r ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (r - R)
  exact ⟨k + 1, (Metric.closedBall_subset_closedBall (by linarith)).trans (hstep k)⟩

private lemma exp_neg_two_mul_le_one_sub {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1 / 2) :
    Real.exp (-2 * y) ≤ 1 - y := by
  have hexp : 1 + 2 * y ≤ Real.exp (2 * y) := by linarith [Real.add_one_le_exp (2 * y)]
  have h1 : 1 ≤ Real.exp (2 * y) * (1 - y) := by
    nlinarith [mul_le_mul_of_nonneg_right hexp (by linarith : 0 ≤ 1 - y)]
  rw [show -2 * y = -(2 * y) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  exact h1

private lemma summable_propTailTerm_of_ge_three {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    {n : ℕ} (hn : 3 ≤ n) :
    Summable (fun k : ℕ ↦
      Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
        Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))) := by
  set α := 1 / 2 - δ
  have hα : 0 < α := by dsimp [α]; linarith
  have hR_le : seedRadius δ n ≤ (n : ℝ) := by
    rw [seedRadius_def]
    have hL_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hL_n : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self (by positivity)
    by_cases hL1 : 1 ≤ Real.log (n : ℝ)
    · exact (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : 1 - δ ≤ (1 : ℝ))).trans
        (by rw [Real.rpow_one]; exact hL_n)
    · push Not at hL1
      exact (Real.rpow_le_one hL_nn hL1.le (by linarith)).trans
        (by exact_mod_cast (by omega : 1 ≤ n))
  let M_deg := ⌈3 / δ⌉₊
  have hM_deg : 3 ≤ (M_deg : ℝ) * δ := (div_le_iff₀ hδ₀).mp (Nat.le_ceil _)
  let K₀ := max n 3
  set c := (3 / 10 : ℝ) * 5 ^ (-α)
  have hc : 0 < c := by dsimp [c]; positivity
  have hdom : Summable (fun j : ℕ ↦
      (Real.sqrt 2 * ((Nat.factorial M_deg : ℝ) / c ^ M_deg)) *
        (((j + K₀ + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((summable_nat_add_iff (K₀ + 1)).mpr
      (by simp : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹))).mul_left _
  rw [← summable_nat_add_iff K₀]
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (fun j ↦ ?_) hdom
  set m : ℝ := ((j + K₀ + 1 : ℕ) : ℝ)
  have hm_ge3 : (3 : ℝ) ≤ m := Nat.cast_le.mpr (by dsimp [K₀]; omega)
  have hm_pos : 0 < m := by linarith
  have hm_ge_n : (n : ℝ) ≤ m := Nat.cast_le.mpr (by dsimp [K₀]; omega)
  have hR_le_m : seedRadius δ n ≤ m := hR_le.trans hm_ge_n
  have hu_le_m5 : seedOuterRadius δ n + m ≤ m ^ 5 := by
    have hL_n : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self (by positivity)
    have hL_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [seedOuterRadius_def]
    have h1 : (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ m * m ^ 2 :=
      mul_le_mul hm_ge_n (sq_le_sq' (by linarith) (hL_n.trans hm_ge_n)) (sq_nonneg _) hm_pos.le
    have hsq1 : 1 ≤ m * m ^ 2 := by nlinarith [sq_nonneg m]
    calc
      (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + seedRadius δ n + m ≤ m * m ^ 2 + m + m := by linarith
      _ ≤ 3 * (m * m ^ 2) := by nlinarith
      _ ≤ m * (m * m ^ 2) := mul_le_mul_of_nonneg_right hm_ge3 (by positivity)
      _ ≤ m * (m * (m * m ^ 2)) := mul_le_mul_of_nonneg_left (by nlinarith) hm_pos.le
      _ = m ^ 5 := by ring
  have hu_gt1 : 1 < seedOuterRadius δ n + m := by
    have hR_nn : 0 ≤ seedRadius δ n := (seedRadius_pos (by omega)).le
    rw [seedOuterRadius_def]
    have hL_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    nlinarith
  have hg_ge : 5 ^ (-α) * m ^ (-α) ≤
      destructionIntensityThreshold δ (seedOuterRadius δ n + m) := by
    rw [destructionIntensityThreshold_def]
    have hlog_u : Real.log (seedOuterRadius δ n + m) ≤ 5 * m := by
      calc
        Real.log (seedOuterRadius δ n + m) ≤ Real.log (m ^ 5) :=
          Real.log_le_log (zero_lt_one.trans hu_gt1) hu_le_m5
        _ = 5 * Real.log m := by rw [Real.log_pow]; norm_num
        _ ≤ 5 * m := by linarith [Real.log_le_self hm_pos.le]
    calc
      5 ^ (-α) * m ^ (-α) = (5 * m) ^ (-α) := (Real.mul_rpow (by norm_num) hm_pos.le).symm
      _ ≤ (Real.log (seedOuterRadius δ n + m)) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (Real.log_pos hu_gt1) hlog_u (by linarith)
  have hexp_ge : 5 ^ (-α) * m ^ δ ≤ propExponent δ n (j + K₀ + 1) := by
    rw [propExponent_def]
    have hR_nn : 0 ≤ seedRadius δ n := (seedRadius_pos (by omega)).le
    have hsqrt_ge : m ^ (1 / 2 : ℝ) ≤ Real.sqrt (seedRadius δ n + m) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    have h1 : m ^ (1 / 2 : ℝ) * m ^ (-α) = m ^ δ := by
      rw [← Real.rpow_add hm_pos]; congr 1; dsimp [α]; ring
    calc
      5 ^ (-α) * m ^ δ = m ^ (1 / 2 : ℝ) * (5 ^ (-α) * m ^ (-α)) := by rw [← h1]; ring
      _ ≤ Real.sqrt (seedRadius δ n + m) *
            destructionIntensityThreshold δ (seedOuterRadius δ n + m) :=
        mul_le_mul hsqrt_ge hg_ge (by positivity) (Real.sqrt_nonneg _)
  set t := c * m ^ δ
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hexp_t : Real.exp (-t) ≤ (Nat.factorial M_deg : ℝ) / t ^ M_deg := by
    have hsum : t ^ M_deg / (Nat.factorial M_deg : ℝ) ≤ Real.exp t :=
      (Finset.single_le_sum (fun i _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self M_deg))).trans
        (Real.sum_le_exp_of_nonneg ht_pos.le (M_deg + 1))
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos t) (by positivity), inv_div]
    exact hsum
  have ht_pow : c ^ M_deg * m ^ 3 ≤ t ^ M_deg := by
    calc
      c ^ M_deg * m ^ 3 = c ^ M_deg * m ^ (3 : ℝ) := by norm_num
      _ ≤ c ^ M_deg * m ^ (δ * (M_deg : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
      _ = c ^ M_deg * (m ^ δ) ^ M_deg := by
        rw [← Real.rpow_natCast (m ^ δ), ← Real.rpow_mul hm_pos.le]
      _ = t ^ M_deg := (mul_pow c (m ^ δ) M_deg).symm
  have hsqrt_le : Real.sqrt (seedRadius δ n + m) ≤ Real.sqrt 2 * m := by
    calc
      Real.sqrt (seedRadius δ n + m) ≤ Real.sqrt (2 * m ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt 2 * m := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hm_pos.le]
  calc
    Real.exp (-(3 / 10 : ℝ) * propExponent δ n (j + K₀ + 1)) *
        Real.sqrt (seedRadius δ n + m) ≤ Real.exp (-t) * (Real.sqrt 2 * m) :=
      mul_le_mul (Real.exp_le_exp.mpr (by dsimp [t, c]; linarith)) hsqrt_le
        (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ ≤ ((Nat.factorial M_deg : ℝ) / t ^ M_deg) * (Real.sqrt 2 * m) :=
      mul_le_mul_of_nonneg_right hexp_t (by positivity)
    _ ≤ ((Nat.factorial M_deg : ℝ) / (c ^ M_deg * m ^ 3)) * (Real.sqrt 2 * m) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ht_pow) (by positivity)
    _ = (Real.sqrt 2 * ((Nat.factorial M_deg : ℝ) / c ^ M_deg)) * (m / (m * m ^ 2)) := by ring
    _ = (Real.sqrt 2 * ((Nat.factorial M_deg : ℝ) / c ^ M_deg)) * (m ^ 2)⁻¹ := by
      rw [div_mul_cancel_left₀ hm_pos.ne']

/-- There exists a sequence `γ : ℕ → ℝ` converging to `0` such that
`P (exteriorPropEvent δ ν n N) ≥ 1 - γ n` for all `n` (`Lemma 2.8`, `\label{lem3}`). -/
theorem exists_propSequence_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {δ ν R₀ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_ge : ∀ z, R₀ ≤ ‖z‖ → destructionIntensityThreshold δ ‖z‖ ≤ lam z)
    (hN : IsPoissonRandomMeasure P N (volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))) :
    ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ n : ℕ, ENNReal.ofReal (1 - γ n) ≤ P (exteriorPropEvent δ ν n N) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have _ := hlam_meas; have _ := hlam_nonneg
  set Λ := volume.withDensity (fun z ↦ ENNReal.ofReal (lam z))
  let tailSum : ℕ → ℝ := fun n ↦
    ∑' k : ℕ, Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
      Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))
  have htail_tendsto : Tendsto tailSum atTop (𝓝 0) := tendsto_propTailSeries_zero hδ₀ hδ₁
  set R_cut := max R₀ 2
  have hball_fin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) < ∞ :=
    measure_closedBall_lt_top
  set C_ball := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut)).toReal
  have hu_cone : ∀ᶠ u : ℝ in atTop,
      100 ≤ u ∧ u ^ (1 - ν) ≤ u - 3 / 4 ∧ 4 * u ^ ((1 - ν) / 2) ≤ (6 / 1000) * Real.sqrt u := by
    have ht1 : Tendsto (fun u : ℝ ↦ u ^ (-ν)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hν₀
    have ht2 : Tendsto (fun u : ℝ ↦ 4 * u ^ (-(ν / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (half_pos hν₀)).const_mul 4
    filter_upwards [eventually_ge_atTop (100 : ℝ),
      ht1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      ht2.eventually_le_const (by norm_num : (0 : ℝ) < 6 / 1000)] with u hu100 h1 h2
    have hupos : 0 < u := by linarith
    refine ⟨hu100, ?_, ?_⟩
    · have hpow : u ^ (1 - ν) = u * u ^ (-ν) := by
        conv_lhs => rw [show 1 - ν = 1 + (-ν) by ring, Real.rpow_add hupos, Real.rpow_one]
      rw [hpow]; nlinarith
    · have hpow : u ^ ((1 - ν) / 2) = Real.sqrt u * u ^ (-(ν / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hupos]; congr 1; ring
      rw [hpow]; nlinarith [Real.sqrt_nonneg u]
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hu_cone
  have hsqrtR_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (seedRadius δ n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_seedRadius_atTop hδ₁)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (Filter.Eventually.and (eventually_ge_atTop 3)
      (Filter.Eventually.and ((tendsto_seedRadius_atTop hδ₁).eventually_ge_atTop (max 100 U₀))
        (Filter.Eventually.and
          ((hsqrtR_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 6 / 1000)).eventually_ge_atTop
            C_ball)
          (htail_tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)))))
  refine ⟨fun n ↦ if n < N₃ then 1 else 20 * tailSum n, ?_, ?_⟩
  · simpa using (htail_tendsto.const_mul 20).congr'
      (by filter_upwards [eventually_ge_atTop N₃] with n hn; simp [not_lt.mpr hn])
  · intro n
    by_cases hnlt : n < N₃
    · simp [hnlt]
    · simp only [hnlt, ↓reduceIte]
      obtain ⟨hn3, hR_ge, hC_le, htail_le⟩ := hN₃ n (le_of_not_gt hnlt)
      have hsumm := summable_propTailTerm_of_ge_three hδ₀ hδ₁ hn3
      let u : ℕ → ℝ := fun k ↦ seedRadius δ n + ((k + 1 : ℕ) : ℝ)
      let M : ℕ → ℕ := fun k ↦ ⌊10 * Real.sqrt (u k)⌋₊
      let S : (Σ k : ℕ, Fin (M k)) → Set (EuclideanSpace ℝ (Fin 2)) :=
        fun p ↦ annularSector (seedCenter n) (u p.1 - 1 / 2) (u p.1) (M p.1) p.2 \
          forbiddenCone ν (seedCenter n)
      have hS_meas : ∀ p, MeasurableSet (S p) := fun p ↦
        (measurableSet_annularSector _ _ _ _ p.2).diff
          (measurableSet_forbiddenCone ν (seedCenter n))
      have hS_disj : Pairwise (Disjoint on S) := by
        rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hne
        rw [Function.onFun, Set.disjoint_left]
        intro z hz₁ hz₂
        rcases eq_or_ne k₁ k₂ with rfl | hk_ne
        · exact Set.disjoint_left.mp
            (annularSector_pairwise_disjoint (seedCenter n) (u k₁ - 1 / 2) (u k₁) (M k₁)
              (fun h ↦ hne (by subst h; rfl))) hz₁.1 hz₂.1
        · have hz1' := mem_annularSector_iff.mp hz₁.1
          have hz2' := mem_annularSector_iff.mp hz₂.1
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have hk_cast : ((k₁ + 1 : ℕ) : ℝ) + 1 ≤ ((k₂ + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_right hlt 1)
            dsimp [u] at hz1' hz2'; linarith [hz1'.2.1, hz2'.1]
          · have hk_cast : ((k₂ + 1 : ℕ) : ℝ) + 1 ≤ ((k₁ + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_right hgt 1)
            dsimp [u] at hz1' hz2'; linarith [hz2'.2.1, hz1'.1]
      have hindep_all := hN.iIndepFun_eval hS_meas hS_disj
      let B : ℕ → Set Ω := fun k ↦ ⋂ j : Fin (M k), {ω | N ω (S ⟨k, j⟩) ≠ 0}
      have hBk_meas : ∀ k, MeasurableSet (B k) := fun k ↦
        MeasurableSet.iInter fun j ↦ (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage
          ((Measure.measurable_coe (hS_meas ⟨k, j⟩)).comp hN.measurable)
      have hBk_prod : ∀ k, P (B k) = ∏ j : Fin (M k), P {ω | N ω (S ⟨k, j⟩) ≠ 0} := fun k ↦
        (hindep_all.precomp (fun j₁ j₂ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)).meas_iInter
          fun j ↦ ⟨{0}ᶜ, (measurableSet_singleton 0).compl, rfl⟩
      have hprefix_prod : ∀ K : ℕ,
          P (⋂ k ∈ Finset.range K, B k) = ∏ k ∈ Finset.range K, P (B k) := by
        intro K
        let F : Finset (Σ k : ℕ, Fin (M k)) := (Finset.range K).sigma (fun k ↦ Finset.univ)
        have hinter_eq : (⋂ k ∈ Finset.range K, B k) = ⋂ p ∈ F, {ω | N ω (S p) ≠ 0} := by
          ext ω
          simp only [B, F, mem_iInter, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ,
            and_true, mem_ofPred_eq]
          exact ⟨fun h p hp ↦ h p.1 hp p.2, fun h k hk j ↦ h ⟨k, j⟩ hk⟩
        calc
          P (⋂ k ∈ Finset.range K, B k) = P (⋂ p ∈ F, {ω | N ω (S p) ≠ 0}) := by rw [hinter_eq]
          _ = ∏ p ∈ F, P {ω | N ω (S p) ≠ 0} :=
              hindep_all.meas_biInter fun p _ ↦ ⟨{0}ᶜ, (measurableSet_singleton 0).compl, rfl⟩
          _ = ∏ k ∈ Finset.range K, ∏ j : Fin (M k), P {ω | N ω (S ⟨k, j⟩) ≠ 0} := by
              simp [F, Finset.prod_sigma]
          _ = ∏ k ∈ Finset.range K, P (B k) :=
              Finset.prod_congr rfl fun k _ ↦ (hBk_prod k).symm
      have hBk_ge : ∀ k : ℕ,
          ENNReal.ofReal (Real.exp (-20 * (Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
            Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))))) ≤ P (B k) := by
        intro k
        set x := (3 / 10 : ℝ) * propExponent δ n (k + 1)
        have huk_ge : U₀ ≤ u k := by
          have : U₀ ≤ seedRadius δ n := (le_max_right 100 U₀).trans hR_ge
          dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
        obtain ⟨hu100, hu_cone1, hu_cone2⟩ := hU₀ (u k) huk_ge
        have hMk_ge : (99 : ℝ) ≤ (M k : ℝ) := by
          have h10 : 10 ≤ Real.sqrt (u k) := by
            simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] using
              Real.sqrt_le_sqrt (by linarith : (10 : ℝ) ^ 2 ≤ u k)
          exact (by linarith : (99 : ℝ) ≤ 10 * Real.sqrt (u k) - 1).trans
            (Nat.sub_one_lt_floor (10 * Real.sqrt (u k))).le
        have hMk2 : 2 ≤ M k := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (M k : ℝ))
        have hMk_pos : (0 : ℝ) < (M k : ℝ) := by positivity
        have hMk_le : (M k : ℝ) ≤ 10 * Real.sqrt (u k) := Nat.floor_le (by positivity)
        have hsec_vol : ENNReal.ofReal ((312 / 1000) * Real.sqrt (u k)) ≤
            volume (annularSector (seedCenter n) (u k - 1 / 2) (u k) (M k) ⟨0, by omega⟩) := by
          rw [volume_annularSector (seedCenter n) (by linarith) (by linarith) hMk2]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpi : 3.14 < Real.pi := Real.pi_gt_d2
          have hdiff : (u k) ^ 2 - (u k - 1 / 2) ^ 2 = u k - 1 / 4 := by ring
          have hsq : Real.sqrt (u k) ^ 2 = u k := Real.sq_sqrt (by linarith)
          have h2 : ((312 / 1000 : ℝ) * Real.sqrt (u k)) * (M k : ℝ) ≤
              (Real.pi / (M k : ℝ) * ((u k) ^ 2 - (u k - 1 / 2) ^ 2)) * (M k : ℝ) := by
            rw [hdiff]; field_simp [hMk_pos.ne']; nlinarith [Real.sqrt_nonneg (u k)]
          exact le_of_mul_le_mul_right h2 hMk_pos
        have hcone_vol : volume (annulus (seedCenter n) (u k - 1 / 2) (u k) ∩
            forbiddenCone ν (seedCenter n)) ≤ ENNReal.ofReal ((6 / 1000) * Real.sqrt (u k)) :=
          (volume_forbiddenCone_inter_annulus_le (seedCenter n) hν₀ hν₁ (by linarith)
            hu_cone1).trans (ENNReal.ofReal_le_ofReal hu_cone2)
        have hcut_vol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) ≤
            ENNReal.ofReal ((6 / 1000) * Real.sqrt (u k)) := by
          have hsqrt_mono : Real.sqrt (seedRadius δ n) ≤ Real.sqrt (u k) :=
            Real.sqrt_le_sqrt (by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
          rw [← ENNReal.ofReal_toReal hball_fin.ne]
          exact ENNReal.ofReal_le_ofReal (by dsimp [C_ball] at hC_le; linarith)
        have hu_outer_gt1 : 1 < seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ) := by
          have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1.le
          have hR_nn : 0 ≤ seedRadius δ n := (seedRadius_pos (by omega)).le
          rw [seedOuterRadius_def]; nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
        have hg_pos : 0 < destructionIntensityThreshold δ
            (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ)) :=
          destructionIntensityThreshold_pos hu_outer_gt1
        have hx_nn : 0 ≤ x := by dsimp [x]; rw [propExponent_def]; positivity
        have hj_prob : ∀ j : Fin (M k),
            ENNReal.ofReal (1 - Real.exp (-x)) ≤ P {ω | N ω (S ⟨k, j⟩) ≠ 0} := by
          intro j
          set Sec := annularSector (seedCenter n) (u k - 1 / 2) (u k) (M k) j
          have hSec_vol : ENNReal.ofReal ((312 / 1000) * Real.sqrt (u k)) ≤ volume Sec := by
            rw [volume_annularSector (seedCenter n) (by linarith) (by linarith) hMk2 j]
            rw [volume_annularSector (seedCenter n) (by linarith) (by linarith) hMk2
              ⟨0, by omega⟩] at hsec_vol
            exact hsec_vol
          have hS_vol : ENNReal.ofReal ((3 / 10 : ℝ) * Real.sqrt (u k)) ≤
              volume (S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) := by
            have hcov_set : Sec ⊆
                (S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) ∪
                (annulus (seedCenter n) (u k - 1 / 2) (u k) ∩ forbiddenCone ν (seedCenter n)) ∪
                Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut := by
              intro z hz
              by_cases hball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut
              · exact Or.inr hball
              · by_cases hcone : z ∈ forbiddenCone ν (seedCenter n)
                · exact Or.inl (Or.inr ⟨annularSector_subset_annulus _ _ _ _ j hz, hcone⟩)
                · exact Or.inl (Or.inl ⟨⟨hz, hcone⟩, hball⟩)
            have hsum_le : ENNReal.ofReal ((312 / 1000) * Real.sqrt (u k)) ≤
                volume (S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) +
                  ENNReal.ofReal ((12 / 1000) * Real.sqrt (u k)) := by
              calc
                ENNReal.ofReal ((312 / 1000) * Real.sqrt (u k)) ≤ volume Sec := hSec_vol
                _ ≤ volume (S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) +
                      volume (annulus (seedCenter n) (u k - 1 / 2) (u k) ∩
                        forbiddenCone ν (seedCenter n)) +
                      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) :=
                  (measure_mono hcov_set).trans ((measure_union_le _ _).trans
                    (add_le_add_left (measure_union_le _ _) _))
                _ ≤ volume (S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) +
                      ENNReal.ofReal ((6 / 1000) * Real.sqrt (u k)) +
                      ENNReal.ofReal ((6 / 1000) * Real.sqrt (u k)) :=
                  add_le_add (add_le_add le_rfl hcone_vol) hcut_vol
                _ = volume (S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) +
                      ENNReal.ofReal ((12 / 1000) * Real.sqrt (u k)) := by
                  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
                  congr 2; ring
            have hsplit : ENNReal.ofReal ((312 / 1000) * Real.sqrt (u k)) =
                ENNReal.ofReal ((3 / 10 : ℝ) * Real.sqrt (u k)) +
                  ENNReal.ofReal ((12 / 1000) * Real.sqrt (u k)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
            rw [hsplit] at hsum_le
            exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_le
          have hΛ_ge : ENNReal.ofReal x ≤ Λ (S ⟨k, j⟩) := by
            have hsub_meas : MeasurableSet
                (S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) :=
              (hS_meas ⟨k, j⟩).diff measurableSet_closedBall
            have hpt : ∀ z ∈ S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut,
                ENNReal.ofReal (destructionIntensityThreshold δ
                  (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ))) ≤ ENNReal.ofReal (lam z) := by
              intro z ⟨hzS, hznotB⟩
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Metric.mem_closedBall, dist_zero_right, not_le] at hznotB
              have hR₀_le : R₀ ≤ ‖z‖ := (le_max_left R₀ 2).trans hznotB.le
              have hz_gt1 : 1 < ‖z‖ := by linarith [(le_max_right R₀ 2).trans hznotB.le]
              have hz_sec := mem_annularSector_iff.mp hzS.1
              have hw_norm : ‖seedCenter n‖ = (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
                rw [seedCenter_def, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))]
              have hz_le_u : ‖z‖ ≤ seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ) := by
                rw [seedOuterRadius_def]
                calc
                  ‖z‖ = ‖(z - seedCenter n) + seedCenter n‖ := by simp
                  _ ≤ ‖z - seedCenter n‖ + ‖seedCenter n‖ := norm_add_le _ _
                  _ ≤ u k + (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := add_le_add hz_sec.2.1 hw_norm.le
                  _ = (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + seedRadius δ n + ((k + 1 : ℕ) : ℝ) := by
                    dsimp [u]; ring
              exact (destructionIntensityThreshold_anti hδ₁ hz_gt1 hu_outer_gt1 hz_le_u).trans
                (hlam_ge z hR₀_le)
            calc
              ENNReal.ofReal x =
                  ENNReal.ofReal (destructionIntensityThreshold δ
                    (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ))) *
                  ENNReal.ofReal ((3 / 10 : ℝ) * Real.sqrt (u k)) := by
                dsimp [x, u]; rw [propExponent_def, ← ENNReal.ofReal_mul hg_pos.le]; congr 1; ring
              _ ≤ ENNReal.ofReal (destructionIntensityThreshold δ
                    (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ))) *
                  volume (S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut) :=
                mul_le_mul_of_nonneg_left hS_vol zero_le
              _ = ∫⁻ _ in S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut,
                    ENNReal.ofReal (destructionIntensityThreshold δ
                      (seedOuterRadius δ n + ((k + 1 : ℕ) : ℝ))) := by rw [setLIntegral_const]
              _ ≤ ∫⁻ z in S ⟨k, j⟩ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_cut,
                    ENNReal.ofReal (lam z) := setLIntegral_mono' hsub_meas hpt
              _ ≤ ∫⁻ z in S ⟨k, j⟩, ENNReal.ofReal (lam z) := lintegral_mono_set sdiff_subset
              _ = Λ (S ⟨k, j⟩) := (withDensity_apply _ (hS_meas ⟨k, j⟩)).symm
          exact le_measure_ne_zero_of_isPoissonRandomMeasure hN (hS_meas ⟨k, j⟩) hx_nn hΛ_ge
        have hy_le : Real.exp (-x) ≤ 1 / 2 := by
          have hR1 : 1 ≤ Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) := by
            simpa using Real.sqrt_le_sqrt
              (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] :
                (1 : ℝ) ≤ seedRadius δ n + ((k + 1 : ℕ) : ℝ))
          have hterm_le : Real.exp (-x) ≤ tailSum n := by
            dsimp [tailSum, x]
            calc
              Real.exp (-((3 / 10 : ℝ) * propExponent δ n (k + 1))) ≤
                  Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
                    Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) := by
                rw [neg_mul]; exact le_mul_of_one_le_right (Real.exp_pos _).le hR1
              _ ≤ ∑' m : ℕ, Real.exp (-(3 / 10 : ℝ) * propExponent δ n (m + 1)) *
                    Real.sqrt (seedRadius δ n + ((m + 1 : ℕ) : ℝ)) :=
                hsumm.le_tsum k fun m _ ↦ mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
          exact hterm_le.trans htail_le
        have hbase : Real.exp (-2 * Real.exp (-x)) ≤ 1 - Real.exp (-x) :=
          exp_neg_two_mul_le_one_sub (Real.exp_nonneg _) hy_le
        have hpow_ge : Real.exp (-20 * (Real.exp (-x) * Real.sqrt (u k))) ≤
            (1 - Real.exp (-x)) ^ M k := by
          calc
            Real.exp (-20 * (Real.exp (-x) * Real.sqrt (u k))) ≤
                Real.exp ((M k : ℝ) * (-2 * Real.exp (-x))) := by
              refine Real.exp_le_exp.mpr ?_
              have : -20 * (Real.exp (-x) * Real.sqrt (u k)) =
                  (10 * Real.sqrt (u k)) * (-2 * Real.exp (-x)) := by ring
              rw [this]; nlinarith [Real.exp_nonneg (-x), hMk_le]
            _ = (Real.exp (-2 * Real.exp (-x))) ^ M k := by rw [← Real.exp_nat_mul]
            _ ≤ (1 - Real.exp (-x)) ^ M k := pow_le_pow_left₀ (Real.exp_pos _).le hbase _
        rw [hBk_prod k]
        have hneg_mul : -((3 / 10 : ℝ) * propExponent δ n (k + 1)) =
            -(3 / 10 : ℝ) * propExponent δ n (k + 1) := (neg_mul _ _).symm
        calc
          ENNReal.ofReal (Real.exp (-20 *
              (Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
                Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))))) =
              ENNReal.ofReal (Real.exp (-20 * (Real.exp (-x) * Real.sqrt (u k)))) := by
            dsimp [x, u]; rw [hneg_mul]
          _ ≤ ENNReal.ofReal ((1 - Real.exp (-x)) ^ M k) := ENNReal.ofReal_le_ofReal hpow_ge
          _ = ∏ _j : Fin (M k), ENNReal.ofReal (1 - Real.exp (-x)) := by
            rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by linarith)]; simp
          _ ≤ ∏ j : Fin (M k), P {ω | N ω (S ⟨k, j⟩) ≠ 0} :=
            Finset.prod_le_prod fun j _ ↦ hj_prob j
      have hprefix_ge : ∀ K : ℕ,
          ENNReal.ofReal (Real.exp (-20 * tailSum n)) ≤ P (⋂ k ∈ Finset.range K, B k) := by
        intro K
        rw [hprefix_prod K]
        have hsum_le : ∑ k ∈ Finset.range K,
            Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
              Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)) ≤ tailSum n :=
          hsumm.sum_le_tsum (Finset.range K) fun m _ ↦
            mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
        have hexp_le : Real.exp (-20 * tailSum n) ≤
            ∏ k ∈ Finset.range K, Real.exp (-20 *
              (Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
                Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ)))) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]; exact Real.exp_le_exp.mpr (by linarith)
        calc
          ENNReal.ofReal (Real.exp (-20 * tailSum n)) ≤
              ENNReal.ofReal (∏ k ∈ Finset.range K, Real.exp (-20 *
                (Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
                  Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))))) :=
            ENNReal.ofReal_le_ofReal hexp_le
          _ = ∏ k ∈ Finset.range K, ENNReal.ofReal (Real.exp (-20 *
                (Real.exp (-(3 / 10 : ℝ) * propExponent δ n (k + 1)) *
                  Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))))) :=
            ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (Real.exp_pos _).le
          _ ≤ ∏ k ∈ Finset.range K, P (B k) :=
            Finset.prod_le_prod fun k _ ↦ hBk_ge k
      have hlim_inter : Tendsto (fun K : ℕ ↦ P (⋂ k ∈ Finset.range K, B k)) atTop
          (𝓝 (P (⋂ K : ℕ, ⋂ k ∈ Finset.range K, B k))) :=
        tendsto_measure_iInter_atTop
          (fun K ↦ (MeasurableSet.biInter (Finset.range K).countable_toSet
            fun k _ ↦ hBk_meas k).nullMeasurableSet)
          (fun K₁ K₂ hK ↦ biInter_mono (Finset.range_mono hK) fun _ _ ↦ Subset.rfl)
          ⟨0, measure_ne_top P _⟩
      have hext_eq : exteriorPropEvent δ ν n N = ⋂ K : ℕ, ⋂ k ∈ Finset.range K, B k := by
        ext ω
        simp only [exteriorPropEvent_def, B, mem_iInter, Finset.mem_range]
        exact ⟨fun h _ k _ ↦ h k, fun h k ↦ h (k + 1) k (Nat.lt_succ_self k)⟩
      rw [hext_eq]
      exact (ENNReal.ofReal_le_ofReal
        (by linarith [Real.add_one_le_exp (-20 * tailSum n)] :
          1 - 20 * tailSum n ≤ Real.exp (-20 * tailSum n))).trans
        (ge_of_tendsto' hlim_inter hprefix_ge)


end Papers.arxiv_2606_17792
