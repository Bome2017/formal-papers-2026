module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13201.Sparsistency
public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.Concentration.Hoeffding
public import Mathlib.Probability.Moments.SubGaussian

/-!
# All-Coordinate, Row-Conditioned, and Multi-Marginal Gradient Concentration (Section 5)

All-coordinate gradient concentration event `ℰ_{t_n}` (`eq:full_event`), single-marginal Hoeffding
and Bernstein tail bounds, row-conditioned Hoeffding and Binomial multiplicative Chernoff bounds,
and multi-marginal weighted concentration scale (`eq:multimarg`) for `arXiv:2608.13201v1` under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_13201

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal ENNReal

local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ

/-! ### Private Measure-Theoretic and Analytic Helpers -/

section Helpers

private theorem measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (E : ι → Set Ω) :
    P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private theorem measureReal_sum_ge_le_exp_of_subG_bound
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
    {W : ι → Ω → ℝ} {c : ι → ℝ≥0} {u D : ℝ}
    (hW_indep : iIndepFun W P)
    (hW_subG : ∀ p ∈ (Finset.univ : Finset ι), HasSubgaussianMGF (W p) (c p) P)
    (hW_deg : ∀ p : ι, c p = 0 → ∀ᵐ ω ∂P, W p ω = 0)
    (hc_le : (2 : ℝ) * ∑ p : ι, (c p : ℝ) ≤ D / 2)
    (_hD_pos : 0 < D) (hu : 0 ≤ u) :
    P.real {ω | u ≤ ∑ p : ι, W p ω} ≤ Real.exp (-2 * u ^ 2 / D) := by
  classical
  have : IsProbabilityMeasure P := hW_indep.isProbabilityMeasure
  set den : ℝ := (2 : ℝ) * ∑ p : ι, (c p : ℝ)
  have hden_nonneg : 0 ≤ den := by positivity
  rcases hden_nonneg.eq_or_lt with hden0 | hden_pos
  · rcases hu.eq_or_lt with rfl | hu_pos
    · have h1 : P.real {ω | (0 : ℝ) ≤ ∑ p : ι, W p ω} ≤ 1 := measureReal_le_one
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        Real.exp_zero]
      exact h1
    · have hall0 : ∀ p : ι, c p = 0 := fun p ↦
        NNReal.eq ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ NNReal.coe_nonneg _).mp
          ((mul_eq_zero.mp hden0.symm).resolve_left (by norm_num)) p (Finset.mem_univ p))
      have hsum0 : ∀ᵐ ω ∂P, ∑ p : ι, W p ω = 0 := by
        filter_upwards [ae_all_iff.mpr fun p ↦ hW_deg p (hall0 p)] with ω hω
        simp [hω]
      have hnull : P.real {ω | u ≤ ∑ p : ι, W p ω} = 0 := by
        rw [measureReal_eq_zero_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hsum0)
        rw [mem_ofPred_eq] at hω
        intro hz
        rw [hz] at hω
        linarith
      rw [hnull]
      positivity
  · have hb := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hW_indep (s := Finset.univ) hW_subG hu
    push_cast at hb
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg u) hden_pos hc_le
    rw [div_div_eq_mul_div] at hdiv
    have hnum : u ^ 2 * 2 = 2 * u ^ 2 := by ring
    rw [hnum] at hdiv
    linarith [show -u ^ 2 / den = -(u ^ 2 / den) by ring,
      show -2 * u ^ 2 / D = -(2 * u ^ 2 / D) by ring]


end Helpers

/-! ### 1. All-Coordinate Gradient Concentration Event `ℰ_{t_n}` (`eq:full_event`) -/

section AllCoordConcentration

/-- All-coordinate gradient concentration event
`ℰ_t = {ω | ‖gradEmp ω - gradPop‖_∞ ≤ t}`. -/
def allCoordGradEvent {Ω : Type*} {F : ℕ} (gradEmp : Ω → Fin F → ℝ)
    (gradPop : Fin F → ℝ) (t : ℝ) : Set Ω :=
  {ω | vecInftyNorm (fun k ↦ gradEmp ω k - gradPop k) ≤ t}

theorem allCoordGradEvent_def {Ω : Type*} {F : ℕ} (gradEmp : Ω → Fin F → ℝ)
    (gradPop : Fin F → ℝ) (t : ℝ) :
    allCoordGradEvent gradEmp gradPop t =
      {ω | vecInftyNorm (fun k ↦ gradEmp ω k - gradPop k) ≤ t} := by
  rfl

@[simp, grind =] theorem mem_allCoordGradEvent_iff {Ω : Type*} {F : ℕ}
    {gradEmp : Ω → Fin F → ℝ} {gradPop : Fin F → ℝ} {t : ℝ} {ω : Ω} :
    ω ∈ allCoordGradEvent gradEmp gradPop t ↔
      vecInftyNorm (fun k ↦ gradEmp ω k - gradPop k) ≤ t :=
  Iff.rfl

/-- Largest per-sample score oscillation `Δ_max = max_k (max_{i,j} s_k(i,j) - min_{i,j} s_k(i,j))`.
-/
noncomputable def maxScoreRange {F K : ℕ} (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : ℝ :=
  vecMax (fun k : Fin F ↦ scoreRange Φ a b θ ε k)

theorem maxScoreRange_def {F K : ℕ} (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) :
    maxScoreRange Φ a b θ ε = vecMax (fun k : Fin F ↦ scoreRange Φ a b θ ε k) := by
  rfl

/-- Maximum Frobenius norm `max_k ‖P_𝒯 Φ_k‖_F` of the gauge-cleaned features. -/
noncomputable def maxCleanedFeatureNorm {F K : ℕ} (Φ : Fin F → Mat K) : ℝ :=
  vecMax (fun k : Fin F ↦ frobNorm (cleanedFeature Φ k))

theorem maxCleanedFeatureNorm_def {F K : ℕ} (Φ : Fin F → Mat K) :
    maxCleanedFeatureNorm Φ = vecMax (fun k : Fin F ↦ frobNorm (cleanedFeature Φ k)) := by
  rfl

/-- Sinkhorn spectral-sandwich score-range envelope
`Δ_max ≤ 2 * (π_max / (ε * π_min)) * max_k ‖P_𝒯 Φ_k‖_F`. -/
theorem maxScoreRange_le_two_mul_envelope {F K : ℕ} (Φ : Fin F → Mat K)
    {a b : Fin K → ℝ} {ε : ℝ}
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    maxScoreRange Φ a b θ ε ≤
      2 * (planMax (sinkhornPlan (paramCost Φ θ) a b ε) /
        (ε * planMin (sinkhornPlan (paramCost Φ θ) a b ε))) * maxCleanedFeatureNorm Φ := by
  rcases Nat.eq_zero_or_pos F with rfl | hF
  · simp [maxScoreRange_def, maxCleanedFeatureNorm_def, vecMax_def]
  have : NeZero F := ⟨hF.ne'⟩
  have : NeZero K := hab.neZero_K
  let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
  have hmin := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  have hmax : 0 < planMax π_θ := lt_of_lt_of_le hmin
    ((matMin_le π_θ ⟨0, hab.pos_K⟩ ⟨0, hab.pos_K⟩).trans (le_matMax π_θ ⟨0, hab.pos_K⟩ ⟨0,
      hab.pos_K⟩))
  have hpref : 0 ≤ 2 * (planMax π_θ / (ε * planMin π_θ)) := by positivity
  rw [maxScoreRange_def, vecMax_le_iff]
  intro k
  calc scoreRange Φ a b θ ε k
      ≤ 2 * scoreEnvelope Φ a b θ ε k := scoreRange_le_two_mul_scoreEnvelope Φ hab hε θ k
    _ = (2 * (planMax π_θ / (ε * planMin π_θ))) * frobNorm (cleanedFeature Φ k) := by
          rw [scoreEnvelope_def]; ring
    _ ≤ (2 * (planMax π_θ / (ε * planMin π_θ))) * maxCleanedFeatureNorm Φ := by
          rw [maxCleanedFeatureNorm_def]
          exact mul_le_mul_of_nonneg_left
            (le_vecMax (fun j : Fin F ↦ frobNorm (cleanedFeature Φ j)) k) hpref

/-- **All-coordinate Hoeffding concentration bound**: union bound over `Fin F` and single-marginal
empirical-mean Hoeffding tail inequality give
`P.real ℰ_tᶜ ≤ 2 * F * exp (-2 * n * t^2 / Δ_max^2)`. -/
theorem allCoordGradEvent_compl_measureReal_le_hoeffding
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F n : ℕ}
    {Z : Fin F → Fin n → Ω → ℝ} {gradEmp : Ω → Fin F → ℝ} {gradPop a_k b_k : Fin F → ℝ}
    {Δ_max t : ℝ}
    (h_indep : ∀ k : Fin F, iIndepFun (Z k) P)
    (h_meas : ∀ (k : Fin F) (m : Fin n), AEMeasurable (Z k m) P)
    (h_mem : ∀ (k : Fin F) (m : Fin n), ∀ᵐ ω ∂P, Z k m ω ∈ Set.Icc (a_k k) (b_k k))
    (hab : ∀ k : Fin F, a_k k ≤ b_k k)
    (hΔ : ∀ k : Fin F, b_k k - a_k k ≤ Δ_max)
    (_hΔ_pos : 0 < Δ_max) (ht : 0 ≤ t)
    (h_emp : ∀ ω k, gradEmp ω k = (n : ℝ)⁻¹ * ∑ m : Fin n, Z k m ω)
    (h_mean : ∀ k m, ∫ ω, Z k m ω ∂P = gradPop k) :
    P.real (allCoordGradEvent gradEmp gradPop t)ᶜ ≤
      2 * (F : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2 / Δ_max ^ 2) := by
  rcases Nat.eq_zero_or_pos F with rfl | hF
  · have hemp : (allCoordGradEvent gradEmp gradPop t)ᶜ = ∅ := by
      ext ω; simp [allCoordGradEvent_def, vecInftyNorm_def, ht]
    simp [hemp]
  have : NeZero F := ⟨hF.ne'⟩
  have hP : IsProbabilityMeasure P := (h_indep ⟨0, hF⟩).isProbabilityMeasure
  have hsub : (allCoordGradEvent gradEmp gradPop t)ᶜ ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin F)), {ω | t ≤ |gradEmp ω k - gradPop k|} := by
    intro ω hω
    rw [mem_compl_iff, mem_allCoordGradEvent_iff, vecInftyNorm_le_iff, not_forall] at hω
    obtain ⟨k, hk⟩ := hω
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, le_of_lt (not_le.mp hk)⟩
  have hunion : P.real (allCoordGradEvent gradEmp gradPop t)ᶜ ≤
      ∑ k ∈ (Finset.univ : Finset (Fin F)), P.real {ω | t ≤ |gradEmp ω k - gradPop k|} :=
    (measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le Finset.univ _)
  have hcoord : ∀ k ∈ (Finset.univ : Finset (Fin F)),
      P.real {ω | t ≤ |gradEmp ω k - gradPop k|} ≤
        2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / Δ_max ^ 2) := by
    intro k _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : P.real {ω | t ≤ |gradEmp ω k - gradPop k|} ≤ 1 := measureReal_le_one
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiff_eq : ∀ ω, gradEmp ω k - gradPop k =
        (n : ℝ)⁻¹ * ∑ m : Fin n, (Z k m ω - ∫ ω', Z k m ω' ∂P) := fun ω ↦ by
      simp only [h_emp, h_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
    have hset_eq : {ω | t ≤ |gradEmp ω k - gradPop k|} =
        {ω | t ≤ |(n : ℝ)⁻¹ * ∑ m : Fin n, (Z k m ω - ∫ ω', Z k m ω' ∂P)|} := by
      ext ω; simp [hdiff_eq]
    rw [hset_eq]
    have hhoeff := hoeffding_empiricalMean_abs_ge_le (h_indep k) (h_meas k) (h_mem k) (hab k) ht
    rcases (sub_nonneg.mpr (hab k)).eq_or_lt with h0 | hpos
    · rcases ht.eq_or_lt with rfl | ht_pos
      · have h1 : P.real {ω | (0 : ℝ) ≤ |(n : ℝ)⁻¹ * ∑ m : Fin n,
            (Z k m ω - ∫ ω', Z k m ω' ∂P)|} ≤ 1 := measureReal_le_one
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
          Real.exp_zero, mul_one]
        linarith
      · have hba : b_k k = a_k k := sub_eq_zero.mp h0.symm
        have hae : ∀ᵐ ω ∂P, (n : ℝ)⁻¹ * ∑ m : Fin n, (Z k m ω - ∫ ω', Z k m ω' ∂P) = 0 := by
          have hall : ∀ᵐ ω ∂P, ∀ m : Fin n, Z k m ω = a_k k :=
            ae_all_iff.mpr fun m ↦ (h_mem k m).mono fun ω hω ↦ by
              rw [hba] at hω; exact le_antisymm hω.2 hω.1
          filter_upwards [hall] with ω hω
          have hmean_a : ∀ m : Fin n, ∫ ω', Z k m ω' ∂P = a_k k := fun m ↦ by
            have hcongr : Z k m =ᵐ[P] fun _ ↦ a_k k :=
              (h_mem k m).mono fun ω' hω' ↦ by rw [hba] at hω'; exact le_antisymm hω'.2 hω'.1
            rw [integral_congr_ae hcongr, integral_const]; simp
          simp [hω, hmean_a]
        have hnull : P.real {ω | t ≤ |(n : ℝ)⁻¹ * ∑ m : Fin n,
            (Z k m ω - ∫ ω', Z k m ω' ∂P)|} = 0 := by
          rw [measureReal_eq_zero_iff]
          refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
          rw [mem_ofPred_eq] at hω
          intro hzero; rw [hzero, abs_zero] at hω; linarith
        rw [hnull]; positivity
    · refine hhoeff.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have hsq : (b_k k - a_k k) ^ 2 ≤ Δ_max ^ 2 := pow_le_pow_left₀ hpos.le (hΔ k) 2
      have hnum : 0 ≤ 2 * (n : ℝ) * t ^ 2 := by positivity
      have hdiv := div_le_div_of_nonneg_left hnum (pow_pos hpos 2) hsq
      rw [show -2 * (n : ℝ) * t ^ 2 / (b_k k - a_k k) ^ 2 =
          -(2 * (n : ℝ) * t ^ 2 / (b_k k - a_k k) ^ 2) by ring,
        show -2 * (n : ℝ) * t ^ 2 / Δ_max ^ 2 = -(2 * (n : ℝ) * t ^ 2 / Δ_max ^ 2) by ring,
        neg_le_neg_iff]
      exact hdiv
  calc P.real (allCoordGradEvent gradEmp gradPop t)ᶜ
      ≤ ∑ k ∈ (Finset.univ : Finset (Fin F)), P.real {ω | t ≤ |gradEmp ω k - gradPop k|} := hunion
    _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin F)),
          2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / Δ_max ^ 2) := Finset.sum_le_sum hcoord
    _ = 2 * (F : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2 / Δ_max ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Sinkhorn-parameterized all-coordinate Hoeffding tail bound**: substitutes
`Δ_max ≤ 2 * (π_max / (ε * π_min)) * max_k ‖P_𝒯 Φ_k‖_F` into `eq:full_event`. -/
theorem allCoordGradEvent_compl_measureReal_le_sinkhorn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F K n : ℕ}
    (Φ : Fin F → Mat K) {a b : Fin K → ℝ} {ε : ℝ}
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (θ : ParamSpace F) {Z : Fin F → Fin n → Ω → ℝ}
    {gradEmp : Ω → Fin F → ℝ} {gradPop : Fin F → ℝ} {t : ℝ}
    (h_indep : ∀ k : Fin F, iIndepFun (Z k) P)
    (h_meas : ∀ (k : Fin F) (m : Fin n), AEMeasurable (Z k m) P)
    (h_mem : ∀ (k : Fin F) (m : Fin n), ∀ᵐ ω ∂P,
      Z k m ω ∈ Set.Icc (matMin (perSampleScore Φ a b θ ε k))
        (matMax (perSampleScore Φ a b θ ε k)))
    (h_max_pos : 0 < maxCleanedFeatureNorm Φ) (ht : 0 ≤ t)
    (h_emp : ∀ ω k, gradEmp ω k = (n : ℝ)⁻¹ * ∑ m : Fin n, Z k m ω)
    (h_mean : ∀ k m, ∫ ω, Z k m ω ∂P = gradPop k) :
    let π_θ := sinkhornPlan (paramCost Φ θ) a b ε
    let Δ_env := 2 * (planMax π_θ / (ε * planMin π_θ)) * maxCleanedFeatureNorm Φ
    P.real (allCoordGradEvent gradEmp gradPop t)ᶜ ≤
      2 * (F : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2 / Δ_env ^ 2) := by
  intro π_θ Δ_env
  have : NeZero K := hab.neZero_K
  have hmin := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  have hmax : 0 < planMax π_θ := lt_of_lt_of_le hmin
    ((matMin_le π_θ ⟨0, hab.pos_K⟩ ⟨0, hab.pos_K⟩).trans (le_matMax π_θ ⟨0, hab.pos_K⟩ ⟨0,
      hab.pos_K⟩))
  have hΔ_pos : 0 < Δ_env := by dsimp [Δ_env]; positivity
  have hab_k : ∀ k : Fin F,
      matMin (perSampleScore Φ a b θ ε k) ≤ matMax (perSampleScore Φ a b θ ε k) :=
    fun k ↦ (matMin_le _ ⟨0, hab.pos_K⟩ ⟨0, hab.pos_K⟩).trans
      (le_matMax _ ⟨0, hab.pos_K⟩ ⟨0, hab.pos_K⟩)
  have hΔ_k : ∀ k : Fin F,
      matMax (perSampleScore Φ a b θ ε k) - matMin (perSampleScore Φ a b θ ε k) ≤ Δ_env := by
    intro k
    have hF : 0 < F := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
    have : NeZero F := ⟨hF.ne'⟩
    calc matMax (perSampleScore Φ a b θ ε k) - matMin (perSampleScore Φ a b θ ε k)
        = scoreRange Φ a b θ ε k := (scoreRange_def Φ a b θ ε k).symm
      _ ≤ maxScoreRange Φ a b θ ε := le_vecMax _ k
      _ ≤ Δ_env := maxScoreRange_le_two_mul_envelope Φ hab hε θ
  exact allCoordGradEvent_compl_measureReal_le_hoeffding h_indep h_meas h_mem hab_k hΔ_k
    hΔ_pos ht h_emp h_mean

/-- **All-coordinate Bernstein refinement**: using `PaperLib.Probability.Concentration.Bennett`,
`P.real ℰ_tᶜ ≤ 2 * F * exp (-n * t^2 / (2 * σ^2 + (2 / 3) * Δ_max * t))`. -/
theorem allCoordGradEvent_compl_measureReal_le_bernstein
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F n : ℕ}
    {Z : Fin F → Fin n → Ω → ℝ} {gradEmp : Ω → Fin F → ℝ} {gradPop : Fin F → ℝ}
    {σ Δ_max t : ℝ}
    (h_indep : ∀ k : Fin F, iIndepFun (Z k) P)
    (h_meas : ∀ (k : Fin F) (m : Fin n), AEMeasurable (Z k m) P)
    (h_bdd : ∀ (k : Fin F) (m : Fin n), ∀ᵐ ω ∂P, |Z k m ω - gradPop k| ≤ Δ_max)
    (h_var : ∀ (k : Fin F) (m : Fin n), ∫ ω, (Z k m ω - gradPop k) ^ 2 ∂P ≤ σ ^ 2)
    (hΔ_pos : 0 < Δ_max) (_hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (h_emp : ∀ ω k, gradEmp ω k = (n : ℝ)⁻¹ * ∑ m : Fin n, Z k m ω)
    (h_mean : ∀ k m, ∫ ω, Z k m ω ∂P = gradPop k) :
    P.real (allCoordGradEvent gradEmp gradPop t)ᶜ ≤
      2 * (F : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + (2 / 3 : ℝ) * Δ_max * t)) := by
  rcases Nat.eq_zero_or_pos F with rfl | hF
  · have hemp : (allCoordGradEvent gradEmp gradPop t)ᶜ = ∅ := by
      ext ω; simp [allCoordGradEvent_def, vecInftyNorm_def, ht]
    simp [hemp]
  have : NeZero F := ⟨hF.ne'⟩
  have hP : IsProbabilityMeasure P := (h_indep ⟨0, hF⟩).isProbabilityMeasure
  have hsub : (allCoordGradEvent gradEmp gradPop t)ᶜ ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin F)), {ω | t ≤ |gradEmp ω k - gradPop k|} := by
    intro ω hω
    rw [mem_compl_iff, mem_allCoordGradEvent_iff, vecInftyNorm_le_iff, not_forall] at hω
    obtain ⟨k, hk⟩ := hω
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, le_of_lt (not_le.mp hk)⟩
  have hunion : P.real (allCoordGradEvent gradEmp gradPop t)ᶜ ≤
      ∑ k ∈ (Finset.univ : Finset (Fin F)), P.real {ω | t ≤ |gradEmp ω k - gradPop k|} :=
    (measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le Finset.univ _)
  have hcoord : ∀ k ∈ (Finset.univ : Finset (Fin F)),
      P.real {ω | t ≤ |gradEmp ω k - gradPop k|} ≤
        2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + (2 / 3 : ℝ) * Δ_max * t)) := by
    intro k _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : P.real {ω | t ≤ |gradEmp ω k - gradPop k|} ≤ 1 := measureReal_le_one
      simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
      linarith
    rcases ht.eq_or_lt with rfl | ht_pos
    · have h1 : P.real {ω | (0 : ℝ) ≤ |gradEmp ω k - gradPop k|} ≤ 1 := measureReal_le_one
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        Real.exp_zero, mul_one]
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let X : Fin n → Ω → ℝ := fun m ω ↦ Z k m ω - gradPop k
    have hX_indep : iIndepFun X P :=
      (h_indep k).comp (fun _ x ↦ x - gradPop k) (fun _ ↦ measurable_id.sub measurable_const)
    have hX_meas : ∀ m : Fin n, AEMeasurable (X m) P :=
      fun m ↦ (h_meas k m).sub aemeasurable_const
    have hX_L2 : ∀ m : Fin n, MemLp (X m) 2 P :=
      fun m ↦ MemLp.of_bound (hX_meas m).aestronglyMeasurable Δ_max (by simpa [X] using h_bdd k m)
    have hX_mean : ∀ m : Fin n, P[X m] = 0 := fun m ↦ by
      have hint : Integrable (Z k m) P :=
        (hX_L2 m).integrable one_le_two |>.add (integrable_const (gradPop k)) |>.congr
          (Filter.Eventually.of_forall fun ω ↦ by dsimp [X]; ring)
      change ∫ ω, (Z k m ω - gradPop k) ∂P = 0
      rw [integral_sub hint (integrable_const _), integral_const]
      simp [h_mean k m]
    have hset_eq : {ω | t ≤ |gradEmp ω k - gradPop k|} =
        {ω | (n : ℝ) * t ≤ |∑ m : Fin n, X m ω|} := by
      ext ω
      simp only [mem_ofPred_eq, h_emp, X, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hid : (n : ℝ)⁻¹ * ∑ m : Fin n, Z k m ω - gradPop k =
          (n : ℝ)⁻¹ * (∑ m : Fin n, Z k m ω - (n : ℝ) * gradPop k) := by
        rw [mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
      rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), le_inv_mul_iff₀ hn_pos, mul_comm]
    rw [hset_eq]
    set v : ℝ := ∑ m : Fin n, ∫ ω, X m ω ^ 2 ∂P
    have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun m _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
    have hv_le : v ≤ (n : ℝ) * σ ^ 2 := by
      calc v ≤ ∑ _m : Fin n, σ ^ 2 := Finset.sum_le_sum fun m _ ↦ h_var k m
        _ = (n : ℝ) * σ ^ 2 := by simp
    rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
    · have h0 : P.real {ω | (n : ℝ) * t ≤ |∑ m : Fin n, X m ω|} = 0 := by
        have hsub0 : {ω | (n : ℝ) * t ≤ |∑ m : Fin n, X m ω|} ⊆
            {ω | (n : ℝ) * t ≤ ∑ m : Fin n, X m ω} ∪
              {ω | (n : ℝ) * t ≤ ∑ m : Fin n, -X m ω} := by
          intro ω hω
          rw [mem_ofPred_eq] at hω
          rcases le_abs.mp hω with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [Finset.sum_neg_distrib] using h)
        have h1 := hX_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
          (fun m _ ↦ hX_L2 m) hv0.symm (mul_pos hn_pos ht_pos)
        have hneg_indep : iIndepFun (fun m ω ↦ -X m ω) P :=
          hX_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
        have h2 := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
          (fun m _ ↦ (hX_L2 m).neg) (by simpa [neg_sq] using hv0.symm) (mul_pos hn_pos ht_pos)
        have hm := (measureReal_mono hsub0 (measure_ne_top P _)).trans (measureReal_union_le _ _)
        linarith [measureReal_nonneg (μ := P) (s := {ω | (n : ℝ) * t ≤ |∑ m : Fin n, X m ω|})]
      rw [h0]; positivity
    · have hben := hX_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
        (s := Finset.univ) (fun m _ ↦ hX_meas m) (fun m _ ↦ hX_mean m)
        (fun m _ ↦ h_bdd k m) hΔ_pos hv_pos (mul_pos hn_pos ht_pos).le
      have hbern := exp_neg_bennettRate_le_exp_neg_bernstein hΔ_pos hv_pos
        (mul_pos hn_pos ht_pos).le
      have hden_pos : 0 < 2 * (v + Δ_max * ((n : ℝ) * t) / 3) := by positivity
      have hden_le : 2 * (v + Δ_max * ((n : ℝ) * t) / 3) ≤
          2 * ((n : ℝ) * σ ^ 2 + Δ_max * ((n : ℝ) * t) / 3) := by linarith
      have hexp_le : -((n : ℝ) * t) ^ 2 / (2 * (v + Δ_max * ((n : ℝ) * t) / 3)) ≤
          -(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + (2 / 3 : ℝ) * Δ_max * t) := by
        have hdiv := div_le_div_of_nonneg_left (sq_nonneg ((n : ℝ) * t)) hden_pos hden_le
        have hid : ((n : ℝ) * t) ^ 2 / (2 * ((n : ℝ) * σ ^ 2 + Δ_max * ((n : ℝ) * t) / 3)) =
            (n : ℝ) * t ^ 2 / (2 * σ ^ 2 + (2 / 3 : ℝ) * Δ_max * t) := by
          have hd1 : 2 * ((n : ℝ) * σ ^ 2 + Δ_max * ((n : ℝ) * t) / 3) ≠ 0 := by positivity
          have hd2 : 2 * σ ^ 2 + (2 / 3 : ℝ) * Δ_max * t ≠ 0 := by positivity
          field_simp [hn_pos.ne', hd1, hd2]
        rw [hid] at hdiv
        linarith [show -((n : ℝ) * t) ^ 2 / (2 * (v + Δ_max * ((n : ℝ) * t) / 3)) =
            -(((n : ℝ) * t) ^ 2 / (2 * (v + Δ_max * ((n : ℝ) * t) / 3))) by ring,
          show -(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + (2 / 3 : ℝ) * Δ_max * t) =
            -((n : ℝ) * t ^ 2 / (2 * σ ^ 2 + (2 / 3 : ℝ) * Δ_max * t)) by ring]
      exact hben.trans ((mul_le_mul_of_nonneg_left hbern (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)))
  calc P.real (allCoordGradEvent gradEmp gradPop t)ᶜ
      ≤ ∑ k ∈ (Finset.univ : Finset (Fin F)), P.real {ω | t ≤ |gradEmp ω k - gradPop k|} := hunion
    _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin F)),
          2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + (2 / 3 : ℝ) * Δ_max * t)) :=
        Finset.sum_le_sum hcoord
    _ = 2 * (F : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + (2 / 3 : ℝ) * Δ_max * t)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end AllCoordConcentration

/-! ### 2. Row-Conditioned Hoeffding and Binomial Chernoff Bounds (`lines 62–83`) -/

section RowConditionedConcentration

/-- **Row-conditioned Hoeffding inequality**: given source-state counts `N : Fin K → ℕ` and
independent bounded increments in row `i` with range `≤ Δ i`,
`P.real {ω | t ≤ |gradDiff ω|} ≤ 2 * exp (-2 * n^2 * t^2 / ∑ i, N i * Δ i^2)`. -/
theorem rowCond_grad_abs_ge_le_hoeffding
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K n : ℕ}
    {N : Fin K → ℕ} {Z : (Σ i : Fin K, Fin (N i)) → Ω → ℝ}
    {a_row b_row Δ : Fin K → ℝ} {t : ℝ}
    (h_indep : iIndepFun Z P)
    (h_meas : ∀ p : Σ i : Fin K, Fin (N i), AEMeasurable (Z p) P)
    (h_mem : ∀ p : Σ i : Fin K, Fin (N i), ∀ᵐ ω ∂P, Z p ω ∈ Set.Icc (a_row p.1) (b_row p.1))
    (hab : ∀ i : Fin K, a_row i ≤ b_row i)
    (hΔ : ∀ i : Fin K, b_row i - a_row i ≤ Δ i)
    (h_denom : 0 < ∑ i : Fin K, (N i : ℝ) * (Δ i) ^ 2)
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin K, ∑ m : Fin (N i),
        (Z ⟨i, m⟩ ω - ∫ ω', Z ⟨i, m⟩ ω' ∂P)|} ≤
      2 * Real.exp (-2 * (n : ℝ) ^ 2 * t ^ 2 / ∑ i : Fin K, (N i : ℝ) * (Δ i) ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : P.real {ω | t ≤ |((0 : ℕ) : ℝ)⁻¹ * ∑ i : Fin K, ∑ m : Fin (N i),
        (Z ⟨i, m⟩ ω - ∫ ω', Z ⟨i, m⟩ ω' ∂P)|} ≤ 1 := measureReal_le_one
    have h0 : -2 * ((0 : ℕ) : ℝ) ^ 2 * t ^ 2 / ∑ i : Fin K, (N i : ℝ) * (Δ i) ^ 2 = 0 := by simp
    rw [h0, Real.exp_zero, mul_one]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let c : (Σ i : Fin K, Fin (N i)) → ℝ≥0 := fun p ↦ (‖b_row p.1 - a_row p.1‖₊ / 2) ^ 2
  have hc_eq : ∀ i : Fin K, ∀ _m : Fin (N i),
      (c ⟨i, _m⟩ : ℝ) = (b_row i - a_row i) ^ 2 / 4 := fun i _m ↦ by
    have hnn : (‖b_row i - a_row i‖₊ : ℝ) = b_row i - a_row i := by
      rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr (hab i))]
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hnn]; ring
  have h_sum_c : (2 : ℝ) * ∑ p : Σ i : Fin K, Fin (N i), (c p : ℝ) ≤
      (∑ i : Fin K, (N i : ℝ) * (Δ i) ^ 2) / 2 := by
    rw [Fintype.sum_sigma]
    simp_rw [hc_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle : ∑ i : Fin K, (N i : ℝ) * ((b_row i - a_row i) ^ 2 / 4) ≤
        ∑ i : Fin K, (N i : ℝ) * ((Δ i) ^ 2 / 4) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr (hab i)) (hΔ i) 2) (by norm_num)
    calc (2 : ℝ) * ∑ i : Fin K, (N i : ℝ) * ((b_row i - a_row i) ^ 2 / 4)
        ≤ (2 : ℝ) * ∑ i : Fin K, (N i : ℝ) * ((Δ i) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = (∑ i : Fin K, (N i : ℝ) * (Δ i) ^ 2) / 2 := by
            rw [Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_deg_Z : ∀ p : Σ i : Fin K, Fin (N i), c p = 0 →
      ∀ᵐ ω ∂P, Z p ω - ∫ ω', Z p ω' ∂P = 0 := by
    intro p hcp
    have hba : b_row p.1 = a_row p.1 := by
      have hp : (c p : ℝ) = 0 := congr_arg NNReal.toReal hcp
      rw [hc_eq] at hp
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (div_eq_zero_iff.mp hp |>.resolve_right
        (by norm_num)))
    have hZa : ∀ᵐ ω ∂P, Z p ω = a_row p.1 :=
      (h_mem p).mono fun ω hω ↦ by rw [hba] at hω; exact le_antisymm hω.2 hω.1
    have hmean_a : ∫ ω', Z p ω' ∂P = a_row p.1 := by
      rw [integral_congr_ae hZa, integral_const]; simp
    filter_upwards [hZa] with ω hω
    simp [hω, hmean_a]
  have hY_indep : iIndepFun (fun p ω ↦ Z p ω - ∫ ω', Z p ω' ∂P) P :=
    h_indep.comp (fun p x ↦ x - ∫ ω', Z p ω' ∂P) (fun _ ↦ measurable_id.sub measurable_const)
  have hY_subG : ∀ p ∈ (Finset.univ : Finset (Σ i : Fin K, Fin (N i))),
      HasSubgaussianMGF (fun ω ↦ Z p ω - ∫ ω', Z p ω' ∂P) (c p) P :=
    fun p _ ↦ hasSubgaussianMGF_of_mem_Icc (h_meas p) (h_mem p)
  have h_upper := measureReal_sum_ge_le_exp_of_subG_bound
    hY_indep hY_subG h_deg_Z h_sum_c h_denom (mul_nonneg hn_pos.le ht)
  have h_neg_indep : iIndepFun (fun p ω ↦ -Z p ω) P :=
    h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hneg_Y : iIndepFun (fun p ω ↦ -Z p ω - ∫ ω', -Z p ω' ∂P) P :=
    h_neg_indep.comp (fun p x ↦ x - ∫ ω', -Z p ω' ∂P) (fun _ ↦ measurable_id.sub measurable_const)
  have hneg_subG : ∀ p ∈ (Finset.univ : Finset (Σ i : Fin K, Fin (N i))),
      HasSubgaussianMGF (fun ω ↦ -Z p ω - ∫ ω', -Z p ω' ∂P) (c p) P := by
    intro p _
    have h1 := hasSubgaussianMGF_of_mem_Icc (h_meas p).neg
      ((h_mem p).mono fun ω hω ↦ ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩)
    have hc_eq' : (‖-a_row p.1 - -b_row p.1‖₊ / 2) ^ 2 = c p := by
      dsimp only [c]
      rw [show -a_row p.1 - -b_row p.1 = b_row p.1 - a_row p.1 by ring]
    rwa [hc_eq'] at h1
  have h_lower_raw := measureReal_sum_ge_le_exp_of_subG_bound
    hneg_Y hneg_subG (fun p hcp ↦ (h_deg_Z p hcp).mono fun ω hω ↦ by
      simp only [integral_neg, sub_neg_eq_add]; linarith) h_sum_c h_denom (mul_nonneg hn_pos.le ht)
  have hset_neg : {ω | ∑ p : Σ i : Fin K, Fin (N i),
      (Z p ω - ∫ ω', Z p ω' ∂P) ≤ -((n : ℝ) * t)} =
      {ω | (n : ℝ) * t ≤ ∑ p : Σ i : Fin K, Fin (N i), (-Z p ω - ∫ ω', -Z p ω' ∂P)} := by
    ext ω
    simp only [mem_ofPred_eq, integral_neg, sub_neg_eq_add]
    have hs : ∑ p : Σ i : Fin K, Fin (N i), (-Z p ω + ∫ ω', Z p ω' ∂P) =
        -∑ p : Σ i : Fin K, Fin (N i), (Z p ω - ∫ ω', Z p ω' ∂P) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [neg_sub, sub_eq_add_neg, add_comm]
    rw [hs]
    exact le_neg
  have hnum_eq : -2 * ((n : ℝ) * t) ^ 2 = -2 * (n : ℝ) ^ 2 * t ^ 2 := by ring
  have h_lower : P.real {ω | ∑ p : Σ i : Fin K, Fin (N i),
      (Z p ω - ∫ ω', Z p ω' ∂P) ≤ -((n : ℝ) * t)} ≤
      Real.exp (-2 * (n : ℝ) ^ 2 * t ^ 2 / ∑ i : Fin K, (N i : ℝ) * (Δ i) ^ 2) := by
    rw [hset_neg, ← hnum_eq]
    exact h_lower_raw
  have hset_main : {ω | t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin K, ∑ m : Fin (N i),
      (Z ⟨i, m⟩ ω - ∫ ω', Z ⟨i, m⟩ ω' ∂P)|} ⊆
      {ω | (n : ℝ) * t ≤ ∑ p : Σ i : Fin K, Fin (N i), (Z p ω - ∫ ω', Z p ω' ∂P)} ∪
        {ω | ∑ p : Σ i : Fin K, Fin (N i), (Z p ω - ∫ ω', Z p ω' ∂P) ≤ -((n : ℝ) * t)} := by
    intro ω hω
    have hsum_eq : ∑ i : Fin K, ∑ m : Fin (N i), (Z ⟨i, m⟩ ω - ∫ ω', Z ⟨i, m⟩ ω' ∂P) =
        ∑ p : Σ i : Fin K, Fin (N i), (Z p ω - ∫ ω', Z p ω' ∂P) :=
      (Fintype.sum_sigma (f := fun p : Σ i : Fin K, Fin (N i) ↦
        Z p ω - ∫ ω', Z p ω' ∂P)).symm
    rw [mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
      le_inv_mul_iff₀ hn_pos, hsum_eq] at hω
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr (le_neg.mp h)
  have hunion := (measureReal_mono hset_main (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rw [hnum_eq] at h_upper
  linarith

/-- Abnormal source-state count event `{ω | ∃ i, N i ω ≤ (1 / 2) * n * a i}`. -/
def abnormalRowCountEvent {Ω : Type*} {K : ℕ} (N : Fin K → Ω → ℕ)
    (n : ℕ) (a : Fin K → ℝ) : Set Ω :=
  {ω | ∃ i : Fin K, (N i ω : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * a i}

theorem abnormalRowCountEvent_def {Ω : Type*} {K : ℕ} (N : Fin K → Ω → ℕ)
    (n : ℕ) (a : Fin K → ℝ) :
    abnormalRowCountEvent N n a =
      {ω | ∃ i : Fin K, (N i ω : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * a i} := by
  rfl

/-- **Binomial lower-tail multiplicative Chernoff bound for row counts**:
`P.real {ω | ∃ i, N i ω ≤ (1 / 2) * n * a i} ≤ ∑ i, exp (-n * a i / 8)`. -/
theorem binomial_rowCounts_abnormal_measureReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {K n : ℕ} {N : Fin K → Ω → ℕ} {a_prob : Fin K → unitInterval} {a : Fin K → ℝ}
    (ha_eq : ∀ i : Fin K, (a_prob i : ℝ) = a i)
    (hN : ∀ i : Fin K, HasLaw (N i) Bin(n, a_prob i) P) :
    P.real (abnormalRowCountEvent N n a) ≤
      ∑ i : Fin K, Real.exp (-(n : ℝ) * a i / 8) := by
  have hsub : abnormalRowCountEvent N n a ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin K)),
        {ω | (N i ω : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((a_prob i : ℝ) * (n : ℝ))} := by
    intro ω hω
    obtain ⟨i, hi⟩ := hω
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rw [mem_ofPred_eq, ha_eq i]
    linarith
  have hunion := (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le Finset.univ _)
  refine hunion.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hch := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial (hN i)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hch.trans_eq ?_
  rw [ha_eq i]
  congr 1
  ring

/-- **Total-probability decomposition combining row-conditioned Hoeffding and Binomial Chernoff**:
`P.real E_fail ≤ P.real (E_fail ∩ E_abnᶜ) + P.real E_abn ≤ (2 * F + K) * exp (-C_2 * n * t^2)`. -/
theorem rowCond_total_prob_failure_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {K F n : ℕ} {E_fail : Set Ω} {N : Fin K → Ω → ℕ}
    {a_prob : Fin K → unitInterval} {a : Fin K → ℝ}
    {a_min σ_row_sq t t_max : ℝ}
    (ha_eq : ∀ i : Fin K, (a_prob i : ℝ) = a i)
    (hN : ∀ i : Fin K, HasLaw (N i) Bin(n, a_prob i) P)
    (ha_min : ∀ i : Fin K, a_min ≤ a i) (ha_min_pos : 0 < a_min)
    (hσ_pos : 0 < σ_row_sq) (ht0 : 0 ≤ t) (ht_max : t ≤ t_max) (ht_max_pos : 0 < t_max)
    (h_norm : P.real (E_fail ∩ (abnormalRowCountEvent N n a)ᶜ) ≤
      2 * (F : ℝ) * Real.exp (-4 * (n : ℝ) * t ^ 2 / σ_row_sq)) :
    let C_1 := 2 * (F : ℝ) + (K : ℝ)
    let C_2 := min (4 / σ_row_sq) (a_min / (8 * t_max ^ 2))
    0 < C_2 ∧ P.real E_fail ≤ C_1 * Real.exp (-C_2 * (n : ℝ) * t ^ 2) := by
  intro C_1 C_2
  have hC2_pos : 0 < C_2 := lt_min (by positivity) (by positivity)
  refine ⟨hC2_pos, ?_⟩
  have hdecomp : P.real E_fail ≤
      P.real (E_fail ∩ (abnormalRowCountEvent N n a)ᶜ) + P.real (abnormalRowCountEvent N n a) := by
    have hsub : E_fail ⊆
        (E_fail ∩ (abnormalRowCountEvent N n a)ᶜ) ∪ abnormalRowCountEvent N n a := by
      intro ω hω
      by_cases habn : ω ∈ abnormalRowCountEvent N n a
      · exact Or.inr habn
      · exact Or.inl ⟨hω, habn⟩
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hexp1 : Real.exp (-4 * (n : ℝ) * t ^ 2 / σ_row_sq) ≤
      Real.exp (-C_2 * (n : ℝ) * t ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : C_2 ≤ 4 / σ_row_sq := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg t))
    linarith [show -4 * (n : ℝ) * t ^ 2 / σ_row_sq = -((4 / σ_row_sq) * ((n : ℝ) * t ^ 2)) by ring,
      show -C_2 * (n : ℝ) * t ^ 2 = -(C_2 * ((n : ℝ) * t ^ 2)) by ring]
  have hch : P.real (abnormalRowCountEvent N n a) ≤
      (K : ℝ) * Real.exp (-C_2 * (n : ℝ) * t ^ 2) := by
    refine (binomial_rowCounts_abnormal_measureReal_le ha_eq hN).trans ?_
    calc ∑ i ∈ (Finset.univ : Finset (Fin K)), Real.exp (-(n : ℝ) * a i / 8)
        ≤ ∑ _i ∈ (Finset.univ : Finset (Fin K)), Real.exp (-C_2 * (n : ℝ) * t ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
          have ht_sq : t ^ 2 ≤ t_max ^ 2 := pow_le_pow_left₀ ht0 ht_max 2
          have hC2_le : C_2 ≤ a_min / (8 * t_max ^ 2) := min_le_right _ _
          have h1 : C_2 * t ^ 2 ≤ a_min / 8 := by
            calc C_2 * t ^ 2 ≤ (a_min / (8 * t_max ^ 2)) * t_max ^ 2 :=
                  mul_le_mul hC2_le ht_sq (sq_nonneg t) (by positivity)
              _ = a_min / 8 := by field_simp [ht_max_pos.ne']
          have h2 : C_2 * t ^ 2 ≤ a i / 8 :=
            h1.trans (div_le_div_of_nonneg_right (ha_min i) (by norm_num))
          have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
          rw [show -(n : ℝ) * a i / 8 = -((n : ℝ) * (a i / 8)) by ring,
            show -C_2 * (n : ℝ) * t ^ 2 = -((n : ℝ) * (C_2 * t ^ 2)) by ring,
            neg_le_neg_iff]
          exact h3
      _ = (K : ℝ) * Real.exp (-C_2 * (n : ℝ) * t ^ 2) := by simp
  calc P.real E_fail
      ≤ P.real (E_fail ∩ (abnormalRowCountEvent N n a)ᶜ) +
          P.real (abnormalRowCountEvent N n a) := hdecomp
    _ ≤ 2 * (F : ℝ) * Real.exp (-4 * (n : ℝ) * t ^ 2 / σ_row_sq) +
          (K : ℝ) * Real.exp (-C_2 * (n : ℝ) * t ^ 2) := add_le_add h_norm hch
    _ ≤ 2 * (F : ℝ) * Real.exp (-C_2 * (n : ℝ) * t ^ 2) +
          (K : ℝ) * Real.exp (-C_2 * (n : ℝ) * t ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (by norm_num) (Nat.cast_nonneg F))) le_rfl
    _ = C_1 * Real.exp (-C_2 * (n : ℝ) * t ^ 2) := by dsimp [C_1]; ring

end RowConditionedConcentration

/-! ### 3. Multi-Marginal Weighted Concentration Scale (`eq:multimarg`, lines 159–171) -/

section MultiMarginalConcentration

/-- Effective multi-marginal weighted concentration scale
`∑_{l : Fin L} w_l^2 Δ_{l,k}^2 / n_l` (`eq:multimarg`). -/
noncomputable def multiMargConcScale {L : ℕ} (w Δ : Fin L → ℝ) (n : Fin L → ℕ) : ℝ :=
  ∑ l : Fin L, (w l) ^ 2 * (Δ l) ^ 2 / (n l : ℝ)

theorem multiMargConcScale_def {L : ℕ} (w Δ : Fin L → ℝ) (n : Fin L → ℕ) :
    multiMargConcScale w Δ n = ∑ l : Fin L, (w l) ^ 2 * (Δ l) ^ 2 / (n l : ℝ) := by
  rfl

theorem multiMargConcScale_nonneg {L : ℕ} (w Δ : Fin L → ℝ) (n : Fin L → ℕ) :
    0 ≤ multiMargConcScale w Δ n :=
  Finset.sum_nonneg fun l _ ↦ by positivity

/-- For a single marginal pair (`L = 1`, `w 0 = 1`), `multiMargConcScale` reduces to `Δ^2 / n`. -/
theorem multiMargConcScale_single (Δ₀ : ℝ) (n₀ : ℕ) :
    multiMargConcScale (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ Δ₀) (fun _ : Fin 1 ↦ n₀) =
      Δ₀ ^ 2 / (n₀ : ℝ) := by
  simp [multiMargConcScale_def]

/-- For equally-weighted pooling (`w l = 1 / L`, `n l = n₀`, `Δ l = Δ₀`),
`multiMargConcScale` reduces to `Δ₀^2 / (L * n₀)`. -/
theorem multiMargConcScale_uniform {L : ℕ} (hL : L ≠ 0) (Δ₀ : ℝ) (n₀ : ℕ) :
    multiMargConcScale (fun _ : Fin L ↦ (1 / (L : ℝ))) (fun _ : Fin L ↦ Δ₀)
      (fun _ : Fin L ↦ n₀) = Δ₀ ^ 2 / ((L : ℝ) * (n₀ : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
  simp only [multiMargConcScale_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hL_pos.ne']

/-- **Multi-marginal weighted block Hoeffding inequality (`eq:multimarg`)**:
`P.real {ω | t ≤ |∑ l, w l * (Z_bar l ω - E[Z l])|} ≤`
`2 * exp (-2 * t^2 / ∑ l, w l^2 * Δ l^2 / n l)`. -/
theorem multiMarg_block_abs_ge_le_hoeffding
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ}
    {n : Fin L → ℕ} {Z : (l : Fin L) → Fin (n l) → Ω → ℝ}
    {w a_l b_l Δ : Fin L → ℝ} {t : ℝ}
    (h_indep : iIndepFun (fun p : Σ l : Fin L, Fin (n l) ↦ Z p.1 p.2) P)
    (h_meas : ∀ (l : Fin L) (m : Fin (n l)), AEMeasurable (Z l m) P)
    (h_mem : ∀ (l : Fin L) (m : Fin (n l)), ∀ᵐ ω ∂P, Z l m ω ∈ Set.Icc (a_l l) (b_l l))
    (hab : ∀ l : Fin L, a_l l ≤ b_l l)
    (hΔ : ∀ l : Fin L, b_l l - a_l l ≤ Δ l)
    (hn_pos : ∀ l : Fin L, 0 < n l)
    (hscale_pos : 0 < multiMargConcScale w Δ n)
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ l : Fin L, w l * ((n l : ℝ)⁻¹ * ∑ m : Fin (n l),
        (Z l m ω - ∫ ω', Z l m ω' ∂P))|} ≤
      2 * Real.exp (-2 * t ^ 2 / multiMargConcScale w Δ n) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : (Σ l : Fin L, Fin (n l)) → Ω → ℝ :=
    fun p ω ↦ (w p.1 / (n p.1 : ℝ)) * (Z p.1 p.2 ω - ∫ ω', Z p.1 p.2 ω' ∂P)
  let c : (Σ l : Fin L, Fin (n l)) → ℝ≥0 :=
    fun p ↦ (‖(w p.1 / (n p.1 : ℝ)) * (b_l p.1 - a_l p.1)‖₊ / 2) ^ 2
  have hc_val : ∀ l : Fin L, ∀ _m : Fin (n l),
      (c ⟨l, _m⟩ : ℝ) = ((w l / (n l : ℝ)) * (b_l l - a_l l)) ^ 2 / 4 := fun l _m ↦ by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, div_pow, sq_abs]; ring
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun p x ↦ (w p.1 / (n p.1 : ℝ)) * (x - ∫ ω', Z p.1 p.2 ω' ∂P))
      (fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const))
  have hY_subG : ∀ p ∈ (Finset.univ : Finset (Σ l : Fin L, Fin (n l))),
      HasSubgaussianMGF (Y p) (c p) P := by
    intro p _
    let α : ℝ := w p.1 / (n p.1 : ℝ)
    let W : Ω → ℝ := fun ω ↦ α * Z p.1 p.2 ω
    have hW_meas : AEMeasurable W P := (h_meas p.1 p.2).const_mul α
    have hW_mem : ∀ᵐ ω ∂P, W ω ∈ Set.Icc (min (α * a_l p.1) (α * b_l p.1))
        (max (α * a_l p.1) (α * b_l p.1)) := by
      filter_upwards [h_mem p.1 p.2] with ω hω
      rcases le_total 0 α with hα | hα
      · have hle : α * a_l p.1 ≤ α * b_l p.1 := mul_le_mul_of_nonneg_left (hab p.1) hα
        rw [min_eq_left hle, max_eq_right hle]
        exact ⟨mul_le_mul_of_nonneg_left hω.1 hα, mul_le_mul_of_nonneg_left hω.2 hα⟩
      · have hle : α * b_l p.1 ≤ α * a_l p.1 := mul_le_mul_of_nonpos_left (hab p.1) hα
        rw [min_eq_right hle, max_eq_left hle]
        exact ⟨mul_le_mul_of_nonpos_left hω.2 hα, mul_le_mul_of_nonpos_left hω.1 hα⟩
    have hsubG := hasSubgaussianMGF_of_mem_Icc hW_meas hW_mem
    have hW_eq : (fun ω ↦ W ω - ∫ ω', W ω' ∂P) = Y p := by
      ext ω; dsimp [W, Y, α]; rw [integral_const_mul]; ring
    have hc_eq : (‖max (α * a_l p.1) (α * b_l p.1) - min (α * a_l p.1) (α * b_l p.1)‖₊ / 2) ^ 2 =
        c p := by
      dsimp only [c, α]
      congr 2; apply NNReal.eq
      simp only [coe_nnNorm, Real.norm_eq_abs, max_sub_min_eq_abs, abs_abs]
      congr 1; ring
    rwa [hW_eq, hc_eq] at hsubG
  have h_sum_c : (2 : ℝ) * ∑ p : Σ l : Fin L, Fin (n l), (c p : ℝ) ≤
      multiMargConcScale w Δ n / 2 := by
    rw [Fintype.sum_sigma]
    simp_rw [hc_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (2 : ℝ) * ∑ l : Fin L, (n l : ℝ) * (((w l / (n l : ℝ)) * (b_l l - a_l l)) ^ 2 / 4)
        = (∑ l : Fin L, (w l) ^ 2 * (b_l l - a_l l) ^ 2 / (n l : ℝ)) / 2 := by
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hnl : (n l : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn_pos l)).ne'
            field_simp [hnl]; ring
      _ ≤ multiMargConcScale w Δ n / 2 := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ ↦ ?_) (by norm_num)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (sub_nonneg.mpr (hab l)) (hΔ l) 2) (sq_nonneg _))
              (Nat.cast_nonneg _)
  have h_deg_Y : ∀ p : Σ l : Fin L, Fin (n l), c p = 0 → ∀ᵐ ω ∂P, Y p ω = 0 := by
    intro p hcp
    have hp0 : (w p.1 / (n p.1 : ℝ)) * (b_l p.1 - a_l p.1) = 0 := by
      have hp : (c p : ℝ) = 0 := congr_arg NNReal.toReal hcp
      rw [hc_val] at hp
      exact sq_eq_zero_iff.mp (div_eq_zero_iff.mp hp |>.resolve_right (by norm_num))
    rcases mul_eq_zero.mp hp0 with hw0 | hba0
    · filter_upwards with ω; simp [Y, hw0]
    · have hba : b_l p.1 = a_l p.1 := sub_eq_zero.mp hba0
      have hZa : ∀ᵐ ω ∂P, Z p.1 p.2 ω = a_l p.1 :=
        (h_mem p.1 p.2).mono fun ω hω ↦ by rw [hba] at hω; exact le_antisymm hω.2 hω.1
      have hmean_a : ∫ ω', Z p.1 p.2 ω' ∂P = a_l p.1 := by
        rw [integral_congr_ae hZa, integral_const]; simp
      filter_upwards [hZa] with ω hω
      simp [Y, hω, hmean_a]
  have h_upper := measureReal_sum_ge_le_exp_of_subG_bound
    hY_indep hY_subG h_deg_Y h_sum_c hscale_pos ht
  have hneg_indep : iIndepFun (fun p ω ↦ -Y p ω) P :=
    hY_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have h_lower_raw := measureReal_sum_ge_le_exp_of_subG_bound
    hneg_indep (fun p hp ↦ (hY_subG p hp).neg)
    (fun p hcp ↦ (h_deg_Y p hcp).mono fun ω hω ↦ by simp [hω]) h_sum_c hscale_pos ht
  have hset_neg : {ω | ∑ p : Σ l : Fin L, Fin (n l), Y p ω ≤ -t} =
      {ω | t ≤ ∑ p : Σ l : Fin L, Fin (n l), -Y p ω} := by
    ext ω; simp [Finset.sum_neg_distrib, le_neg]
  have h_lower : P.real {ω | ∑ p : Σ l : Fin L, Fin (n l), Y p ω ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / multiMargConcScale w Δ n) := by
    rwa [hset_neg]
  have h_block_eq : ∀ ω, ∑ l : Fin L, w l * ((n l : ℝ)⁻¹ * ∑ m : Fin (n l),
      (Z l m ω - ∫ ω', Z l m ω' ∂P)) = ∑ p : Σ l : Fin L, Fin (n l), Y p ω := by
    intro ω
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [Y]
    ring
  have hsub : {ω | t ≤ |∑ p, Y p ω|} ⊆ {ω | t ≤ ∑ p, Y p ω} ∪ {ω | ∑ p, Y p ω ≤ -t} := by
    intro ω hω
    rcases le_abs.mp (mem_ofPred_eq.mp hω) with h | h
    · exact Or.inl h
    · exact Or.inr (le_neg.mp h)
  simp_rw [h_block_eq]
  have hunion := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  linarith

end MultiMarginalConcentration

end Papers.arxiv_2608_13201
