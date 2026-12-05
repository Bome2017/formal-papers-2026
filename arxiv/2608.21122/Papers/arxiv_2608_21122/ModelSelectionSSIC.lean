module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21122.Consistency
public import Papers.arxiv_2608_21122.GridConsistency
public import Papers.arxiv_2608_21122.ModelSelectionCore
public import Papers.arxiv_2608_21122.ModelSelectionMedian
public import Papers.arxiv_2608_21122.ModelSelectionTree
public import Papers.arxiv_2608_21122.NonVacuity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strengthened SIC Model-Selection Consistency for LABS and Size-Indexed Paths

Formalizes Supplement Theorems S5.1 (`\ref{thm:ssic}`) and S5.2 (`\ref{thm:ssicK}`) of
Fryzlewicz (2026) for arbitrary deterministic segmentation procedures satisfying a uniform
threshold-band localization property, specializes them to `labs` and `labsGrid` (Section 5 /
`\ref{sec:mms}`), connects the MAD second-difference noise estimator `hatSigmaMAD` via
`tendsto_hatSigmaMAD_gaussian`, and verifies joint intended-domain non-vacuity on the two-kink
trap signal under i.i.d. Gaussian noise.

## Main declarations

- `sSIC_consistency`, `sSIC_consistency_null`: Supplement Theorem S5.1 (`\ref{thm:ssic}`) for
  grid-based sSIC selection under `SsicNoiseAssump`, `SsicGridAssump`/`SsicGridAssumpNull`, and
  `SsicPathAssump`, for both $N \ge 1$ and the null regime $N = 0$.
- `sSIC_sizePath_consistency`, `sSIC_sizePath_consistency_null`: Supplement Theorem S5.2
  (`\ref{thm:ssicK}`) over the capped size-indexed path `sizeIndexedPath` without grid or
  path assumptions.
- `sSIC_consistency_labs`, `sSIC_consistency_labs_null`, `sSIC_sizePath_consistency_labs`,
  `sSIC_sizePath_consistency_labs_null`: instantiations for `labs`.
- `sSIC_consistency_labsGrid`, `sSIC_consistency_labsGrid_null`,
  `sSIC_sizePath_consistency_labsGrid`, `sSIC_sizePath_consistency_labsGrid_null`: instantiations
  for `labsGrid` ($M, R \ge 2$).
- `ssicNoiseAssump_gaussian_mad`, `sSIC_consistency_labs_gaussian_mad`,
  `sSIC_consistency_labs_gaussian_mad_null`, `sSIC_consistency_labsGrid_gaussian_mad`,
  `sSIC_consistency_labsGrid_gaussian_mad_null`, `trap_gaussian_sSIC_consistency`,
  `trap_gaussian_grid_sSIC_consistency`: Gaussian MAD noise consistency and joint non-vacuity
  witnesses on the two-kink trap signal.

## Source correspondence

Formalizes Section 5 (`\ref{sec:mms}`) and Supplement Sections S5.4--S5.6 (`\ref{thm:ssic}`,
`\ref{thm:ssicK}`) of Piotr Fryzlewicz, *"LABS: Extending the scope of binary segmentation via a
look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

section MeasurabilityAndProbabilityHelpers

private lemma measureReal_inter_ge_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Set Ω} (hA : NullMeasurableSet A μ) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have hsub : B ⊆ (A ∩ B) ∪ Aᶜ := fun ω hω ↦ by
    by_cases hωA : ω ∈ A
    · exact Or.inl ⟨hωA, hω⟩
    · exact Or.inr hωA
  have hle : μ.real B ≤ μ.real (A ∩ B) + μ.real Aᶜ :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le (A ∩ B) Aᶜ)
  have hc : μ.real Aᶜ = 1 - μ.real A := by
    rw [measureReal_compl₀ hA, probReal_univ]
  linarith

private lemma tendsto_prob_inter_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : ℕ → Set Ω}
    (hA : ∀ n : ℕ, NullMeasurableSet (A n) μ)
    (htA : Filter.Tendsto (fun n ↦ μ.real (A n)) Filter.atTop (nhds 1))
    (htB : Filter.Tendsto (fun n ↦ μ.real (B n)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n ↦ μ.real (A n ∩ B n)) Filter.atTop (nhds 1) := by
  have hlo : ∀ n : ℕ, μ.real (A n) + μ.real (B n) - 1 ≤ μ.real (A n ∩ B n) :=
    fun n ↦ measureReal_inter_ge_of_nullMeasurable (hA n)
  have hlim : Filter.Tendsto (fun n ↦ μ.real (A n) + μ.real (B n) - 1) Filter.atTop (nhds 1) := by
    simpa using (htA.add htB).sub (tendsto_const_nhds (x := (1 : ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (Filter.Eventually.of_forall hlo)
    (Filter.Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ)

private lemma nullMeasurableSet_noiseGoodEvent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ≥0} {ε : ℕ → Ω → ℝ}
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) (n : ℕ) :
    NullMeasurableSet (noiseGoodEvent n σ ε) μ := by
  have hε : ∀ t : ℕ, AEMeasurable (ε t) μ := fun t ↦ (hsubG t).aemeasurable
  rw [noiseGoodEvent_def]
  refine NullMeasurableSet.inter ?_ ?_
  · refine (Finset.range (n + 1)).nullMeasurableSet_biInter fun s _ ↦
      (Finset.Icc (s + 1) n).nullMeasurableSet_biInter fun e _ ↦
        (plCandidateSet s e).nullMeasurableSet_biInter fun b _ ↦ ?_
    have hm : AEMeasurable (fun ω ↦ |∑ t ∈ windowSet s e, contrastVec s e b t * ε t ω|) μ :=
      continuous_abs.measurable.comp_aemeasurable
        (Finset.aemeasurable_fun_sum _ fun t _ ↦ (hε t).const_mul _)
    exact hm.nullMeasurableSet_preimage measurableSet_Iic
  · refine (Finset.range (n + 1)).nullMeasurableSet_biInter fun s _ ↦
      (Finset.Icc (s + 1) n).nullMeasurableSet_biInter fun e _ ↦
        (plCandidateSet s e).nullMeasurableSet_biInter fun b _ ↦
          ((plCandidateSet s e).erase b).nullMeasurableSet_biInter fun b' _ ↦ ?_
    have hm : AEMeasurable (fun ω ↦
        |∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) * ε t ω| /
          Real.sqrt (∑ t ∈ windowSet s e,
            (contrastVec s e b t - contrastVec s e b' t) ^ 2)) μ :=
      (continuous_abs.measurable.comp_aemeasurable
        (Finset.aemeasurable_fun_sum _ fun t _ ↦ (hε t).const_mul _)).div_const _
    exact hm.nullMeasurableSet_preimage measurableSet_Iic

private lemma nullMeasurableSet_projNoiseGoodEvent' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ≥0} {ε : ℕ → Ω → ℝ}
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    (C_P : ℝ) (n : ℕ) :
    NullMeasurableSet (projNoiseGoodEvent C_P n σ ε) μ := by
  let obs : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ ε (i.1 + 1) ω)
  have hobs : AEMeasurable obs μ := by
    have hpi : AEMeasurable (fun (ω : Ω) (i : Fin n) ↦ ε (i.1 + 1) ω) μ :=
      aemeasurable_pi_iff.mpr fun i ↦ (hsubG (i.1 + 1)).aemeasurable
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp_aemeasurable hpi
  have hobs_eq : ∀ ω, obs ω = obsVec n (fun t ↦ ε t ω) := fun ω ↦ by
    ext i; simp [obs, obsVec_apply]
  let 𝒮 : Finset (Finset ℕ) :=
    (Finset.Icc 1 (n - 1)).powerset.filter (fun S ↦ 2 * S.card ≤ n)
  have hset :
      projNoiseGoodEvent C_P n σ ε =
        (⋂ S ∈ 𝒮, {ω | ‖(knotSubspace n S).starProjection (obs ω)‖ ^ 2 ≤
            C_P * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n}) ∩
        {ω | |‖obs ω‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2| ≤ (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2} := by
    ext ω
    simp only [projNoiseGoodEvent_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      𝒮, Finset.mem_filter, Finset.mem_powerset, and_imp, hobs_eq]
  rw [hset]
  refine NullMeasurableSet.inter ?_ ?_
  · refine 𝒮.nullMeasurableSet_biInter fun S _ ↦ ?_
    have hm : AEMeasurable (fun ω ↦ ‖(knotSubspace n S).starProjection (obs ω)‖ ^ 2) μ :=
      ((continuous_pow 2).comp (continuous_norm.comp
        (knotSubspace n S).starProjection.continuous)).measurable.comp_aemeasurable hobs
    exact hm.nullMeasurableSet_preimage measurableSet_Iic
  · have hm : AEMeasurable (fun ω ↦ |‖obs ω‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2|) μ :=
      (continuous_abs.comp (((continuous_pow 2).comp continuous_norm).sub
        continuous_const)).measurable.comp_aemeasurable hobs
    exact hm.nullMeasurableSet_preimage measurableSet_Iic

private lemma nullMeasurableSet_gridBandEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : ℝ≥0} {σHat : ℕ → Ω → ℝ} (hσHat : ∀ n : ℕ, AEMeasurable (σHat n) μ)
    (A : ℕ → Finset ℝ) (η ς : ℝ) (n : ℕ) :
    NullMeasurableSet {ω | ∃ a ∈ A n,
      (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ ssicThreshold a (σHat n ω) n ∧
      ssicThreshold a (σHat n ω) n ≤ ς * Real.sqrt (n : ℝ)} μ := by
  have heq : {ω | ∃ a ∈ A n,
      (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ ssicThreshold a (σHat n ω) n ∧
      ssicThreshold a (σHat n ω) n ≤ ς * Real.sqrt (n : ℝ)} =
      ⋃ a ∈ A n, {ω | ssicThreshold a (σHat n ω) n ∈
        Set.Icc ((1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)))
          (ς * Real.sqrt (n : ℝ))} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨a, ha1, ha2⟩ <;> exact ⟨a, ha1, ha2⟩
  rw [heq]
  refine (A n).nullMeasurableSet_biUnion fun a _ ↦ ?_
  have hm : AEMeasurable (fun ω ↦ ssicThreshold a (σHat n ω) n) μ := by
    simp_rw [ssicThreshold_def]
    exact ((hσHat n).const_mul a).mul_const _
  exact hm.nullMeasurableSet_preimage measurableSet_Icc

private lemma nullMeasurableSet_gridNullEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : ℝ≥0} {σHat : ℕ → Ω → ℝ} (hσHat : ∀ n : ℕ, AEMeasurable (σHat n) μ)
    (A : ℕ → Finset ℝ) (η : ℝ) (n : ℕ) :
    NullMeasurableSet {ω | ∃ a ∈ A n,
      (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤
        ssicThreshold a (σHat n ω) n} μ := by
  have heq : {ω | ∃ a ∈ A n,
      (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ ssicThreshold a (σHat n ω) n} =
      ⋃ a ∈ A n, {ω | ssicThreshold a (σHat n ω) n ∈
        Set.Ici ((1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)))} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨a, ha1, ha2⟩ <;> exact ⟨a, ha1, ha2⟩
  rw [heq]
  refine (A n).nullMeasurableSet_biUnion fun a _ ↦ ?_
  have hm : AEMeasurable (fun ω ↦ ssicThreshold a (σHat n ω) n) μ := by
    simp_rw [ssicThreshold_def]
    exact ((hσHat n).const_mul a).mul_const _
  exact hm.nullMeasurableSet_preimage measurableSet_Ici

private lemma exists_nat_mul_sqrt_log_le_mul_sqrt (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ C * Real.sqrt (Real.log (n : ℝ)) ≤ ε * Real.sqrt (n : ℝ) := by
  let M₀ : ℝ := max C 0
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * M₀ ^ 2 / ε ^ 2 + 2)
  refine ⟨max 2 (M ^ 2), fun n hn ↦ ⟨(by omega : 1 ≤ n), ?_⟩⟩
  have hn2 : 2 ≤ n := (le_max_left 2 (M ^ 2)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ))
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hsqrt_le : (M : ℝ) ≤ Real.sqrt (n : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast (le_max_right 2 (M ^ 2)).trans hn
  have hdiv : 2 * M₀ ^ 2 / ε ^ 2 ≤ Real.sqrt (n : ℝ) := by linarith
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hrpow_sq : (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (n : ℝ) := Real.sqrt_eq_rpow (n : ℝ) |>.symm
  have hmul_sq : M₀ ^ 2 * Real.log (n : ℝ) ≤ ε ^ 2 * (n : ℝ) := by
    calc M₀ ^ 2 * Real.log (n : ℝ)
        ≤ M₀ ^ 2 * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hrpow_sq ▸ hlog_le) (sq_nonneg M₀)
      _ = (2 * M₀ ^ 2) * Real.sqrt (n : ℝ) := by ring
      _ ≤ (ε ^ 2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right (((div_le_iff₀ hε2).mp hdiv).trans_eq (mul_comm _ _))
            (Real.sqrt_nonneg _)
      _ = ε ^ 2 * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
  have hsq_goal : (M₀ * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ (ε * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn, Real.sq_sqrt hn_pos.le]
    exact hmul_sq
  have hM₀ : M₀ * Real.sqrt (Real.log (n : ℝ)) ≤ ε * Real.sqrt (n : ℝ) :=
    le_of_sq_le_sq hsq_goal (mul_nonneg hε.le (Real.sqrt_nonneg _))
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)).trans hM₀

private lemma tendsto_prob_squeeze_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G P : ℕ → Set Ω}
    (hG : Filter.Tendsto (fun n ↦ μ.real (G n)) Filter.atTop (nhds 1))
    (hsub : ∀ᶠ n in Filter.atTop, G n ⊆ P n) :
    Filter.Tendsto (fun n ↦ μ.real (P n)) Filter.atTop (nhds 1) := by
  have hle : ∀ᶠ n in Filter.atTop, μ.real (G n) ≤ μ.real (P n) := by
    filter_upwards [hsub] with n hn
    exact measureReal_mono hn (measure_ne_top μ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hG tendsto_const_nhds hle
    (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ)

end MeasurabilityAndProbabilityHelpers

section GenericSSICConsistency

universe u

/-- **Supplement Theorem S5.1** (`\ref{thm:ssic}`, $N \ge 1$): consistency of strengthened SIC
selection over the threshold-grid solution path $\Pi_n = \{\hat{\mathcal{T}}(\lambda_a) :
a \in A_n\}$ for any deterministic procedure `algo` satisfying the uniform threshold-band
localization property on `noiseGoodEvent`. -/
theorem sSIC_consistency {N : ℕ} (hN : 0 < N) {q d : Fin N → ℝ}
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ)
    (algo : (ℕ → ℕ → Finset ℕ) → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ → Finset ℕ)
    (B : ℕ → ℕ → Finset ℕ)
    (hsub : ∀ (C_obs : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (lam : ℝ), algo B C_obs 0 n lam ⊆ Finset.Ioo 0 n)
    {lamUpper Cstar : ℝ}
    (hband : ∀ {η ς : ℝ}, 0 < η → 0 < ς → ς < lamUpper →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type u} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
        {θ₁ θ₂ : Fin (N + 1) → ℝ},
        ω ∈ noiseGoodEvent n σ ε →
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
        lam ≤ ς * Real.sqrt (n : ℝ) →
          let T_star := algo B (linContrast (fun t ↦ f t + ε t ω)) 0 n lam
          ∃ hcard : T_star.card = N, ∀ j : Fin N,
            |(T_star.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤
              Cstar * rBar n) :
    ∃ C ≥ 0, ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ε : ℕ → Ω → ℝ) (σHat : ℕ → Ω → ℝ),
      SsicNoiseAssump μ σ ε σHat →
      (∀ n : ℕ, AEMeasurable (σHat n) μ) →
      ∀ (A : ℕ → Finset ℝ) (hAne : ∀ n : ℕ, (A n).Nonempty) {η ς : ℝ},
        SsicGridAssump μ σ σHat A lamUpper η ς →
        ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ) (K : ℕ → ℕ),
          SsicPathAssump μ (fun n ω ↦ ssicGridPath algo B
            (linContrast (fun t ↦ f n t + ε t ω)) (σHat n ω) (A n) n) K →
          (∀ᶠ n in Filter.atTop,
            IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
              ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
          Filter.Tendsto (fun n ↦ μ.real {ω |
            let X := fun t ↦ f n t + ε t ω
            let Pi_n := ssicGridPath algo B (linContrast X) (σHat n ω) (A n) n
            let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
            ∃ hcard : T_hat.card = N, ∀ j : Fin N,
              |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
            Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC_nn, hdet⟩ := sSIC_consistent_on_event hN hq hq01 hd hσ hγ projNoiseConst_pos
    Cstar
  refine ⟨C, hC_nn, fun {Ω} _ μ _ ε σHat hnoise hσHat_meas A hAne {η ς} hgrid f θ₁ θ₂ K hpath
    hf ↦ ?_⟩
  rw [SsicNoiseAssump_def] at hnoise
  rw [SsicGridAssump_def] at hgrid
  rw [SsicPathAssump_def] at hpath
  rcases hnoise with ⟨_, hindep, _, hsubG, hvar, _⟩
  rcases hgrid with ⟨hη, hς0, hς_lt, htend_grid⟩
  rcases hpath with ⟨hK_lim, htend_path⟩
  obtain ⟨n_band, hn_band⟩ := hband hη hς0 hς_lt
  obtain ⟨n_core, hn_core⟩ := hdet hK_lim
  let E : ℕ → Set Ω := fun n ↦ noiseGoodEvent n σ ε
  let F : ℕ → Set Ω := fun n ↦ projNoiseGoodEvent projNoiseConst n σ ε
  let H : ℕ → Set Ω := fun n ↦ {ω | ∃ a ∈ A n,
    (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ ssicThreshold a (σHat n ω) n ∧
    ssicThreshold a (σHat n ω) n ≤ ς * Real.sqrt (n : ℝ)}
  let P_path : ℕ → Set Ω := fun n ↦ {ω | ∀ T ∈ ssicGridPath algo B
    (linContrast (fun t ↦ f n t + ε t ω)) (σHat n ω) (A n) n, T.card ≤ K n}
  have htE : Filter.Tendsto (fun n ↦ μ.real (E n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_noiseGoodEvent hindep hsubG
  have htF : Filter.Tendsto (fun n ↦ μ.real (F n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_projNoiseGoodEvent hσ hindep hsubG hvar
  have hmE : ∀ n, NullMeasurableSet (E n) μ := nullMeasurableSet_noiseGoodEvent hsubG
  have hmF : ∀ n, NullMeasurableSet (F n) μ :=
    nullMeasurableSet_projNoiseGoodEvent' hsubG projNoiseConst
  have hmH : ∀ n, NullMeasurableSet (H n) μ :=
    nullMeasurableSet_gridBandEvent hσHat_meas A η ς
  have htEF : Filter.Tendsto (fun n ↦ μ.real (E n ∩ F n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_inter_of_nullMeasurable hmE htE htF
  have htEFH : Filter.Tendsto (fun n ↦ μ.real ((E n ∩ F n) ∩ H n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_inter_of_nullMeasurable (fun n ↦ (hmE n).inter (hmF n)) htEF htend_grid
  have htG : Filter.Tendsto (fun n ↦ μ.real (((E n ∩ F n) ∩ H n) ∩ P_path n))
      Filter.atTop (𝓝 1) :=
    tendsto_prob_inter_of_nullMeasurable
      (fun n ↦ ((hmE n).inter (hmF n)).inter (hmH n)) htEFH htend_path
  refine tendsto_prob_squeeze_one htG ?_
  filter_upwards [hf, Filter.eventually_ge_atTop (max n_band n_core)] with n ⟨hf_n, hd_n⟩ hn
    ω hω
  rcases hω with ⟨⟨⟨hωE, hωF⟩, ⟨a, ha_mem, hlo, hhi⟩⟩, hωP⟩
  have hF_u : () ∈ projNoiseGoodEvent projNoiseConst n σ (fun t (_ : Unit) ↦ ε t ω) := by
    dsimp only [F] at hωF
    simpa only [projNoiseGoodEvent_def, Set.mem_ofPred_eq] using hωF
  let X := fun t ↦ f n t + ε t ω
  let Pi_n := ssicGridPath algo B (linContrast X) (σHat n ω) (A n) n
  let T_star := algo B (linContrast X) 0 n (ssicThreshold a (σHat n ω) n)
  let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
  have hTs_mem : T_star ∈ Pi_n := (mem_ssicGridPath _ _ _ _ _ _ _).mpr ⟨a, ha_mem, rfl⟩
  have hTs_loc := hn_band n ((le_max_left _ _).trans hn) hωE hf_n hd_n
    (ssicThreshold a (σHat n ω) n) hlo hhi
  have hPi_sub : ∀ T ∈ Pi_n, T ⊆ Finset.Icc 1 (n - 1) := fun T hT x hx ↦ by
    obtain ⟨a', _, rfl⟩ := (mem_ssicGridPath _ _ _ _ _ _ _).mp hT
    have hxo := Finset.mem_Ioo.mp (hsub (linContrast X) n (ssicThreshold a' (σHat n ω) n) hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hThat_mem : T_hat ∈ Pi_n := sSICMinimizer_mem n γ X _
  have hThat_le : sSIC n γ X T_hat ≤ sSIC n γ X T_star := sSICMinimizer_le n γ X _ hTs_mem
  exact hn_core n ((le_max_right _ _).trans hn) hf_n hd_n hF_u hPi_sub hωP hTs_mem hTs_loc
    hThat_mem hThat_le

/-- **Supplement Theorem S5.1** (`\ref{thm:ssic}`, $N = 0$ null regime): under `SsicNoiseAssump`,
`SsicGridAssumpNull`, and `SsicPathAssump`, the sSIC-selected model cardinality equals $0$ with
probability tending to $1$. -/
theorem sSIC_consistency_null {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ)
    (algo : (ℕ → ℕ → Finset ℕ) → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ → Finset ℕ)
    (B : ℕ → ℕ → Finset ℕ)
    (hsub : ∀ (C_obs : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (lam : ℝ), algo B C_obs 0 n lam ⊆ Finset.Ioo 0 n)
    (hband_null : ∀ {η : ℝ}, 0 < η →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type u} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
        {θ₁ θ₂ : Fin 1 → ℝ},
        ω ∈ noiseGoodEvent n σ ε →
        IsContinuousPiecewiseLinear f n 0 Fin.elim0 θ₁ θ₂ →
        ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
          algo B (linContrast (fun t ↦ f t + ε t ω)) 0 n lam = ∅)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℕ → Ω → ℝ) (σHat : ℕ → Ω → ℝ)
    (hnoise : SsicNoiseAssump μ σ ε σHat)
    (hσHat_meas : ∀ n : ℕ, AEMeasurable (σHat n) μ)
    (A : ℕ → Finset ℝ) (hAne : ∀ n : ℕ, (A n).Nonempty) {η : ℝ}
    (hgrid : SsicGridAssumpNull μ σ σHat A η)
    (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin 1 → ℝ) (K : ℕ → ℕ)
    (hpath : SsicPathAssump μ (fun n ω ↦ ssicGridPath algo B
      (linContrast (fun t ↦ f n t + ε t ω)) (σHat n ω) (A n) n) K)
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      let X := fun t ↦ f n t + ε t ω
      let Pi_n := ssicGridPath algo B (linContrast X) (σHat n ω) (A n) n
      let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
      T_hat.card = 0}) Filter.atTop (𝓝 1) := by
  rw [SsicNoiseAssump_def] at hnoise
  rw [SsicGridAssumpNull_def] at hgrid
  rw [SsicPathAssump_def] at hpath
  rcases hnoise with ⟨_, hindep, _, hsubG, hvar, _⟩
  rcases hgrid with ⟨hη, htend_grid⟩
  rcases hpath with ⟨hK_lim, htend_path⟩
  obtain ⟨n_band, hn_band⟩ := hband_null hη
  obtain ⟨n_core, hn_core⟩ := sSIC_consistent_on_event_null hσ hγ projNoiseConst_pos hK_lim
  let E : ℕ → Set Ω := fun n ↦ noiseGoodEvent n σ ε
  let F : ℕ → Set Ω := fun n ↦ projNoiseGoodEvent projNoiseConst n σ ε
  let H : ℕ → Set Ω := fun n ↦ {ω | ∃ a ∈ A n,
    (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ ssicThreshold a (σHat n ω) n}
  let P_path : ℕ → Set Ω := fun n ↦ {ω | ∀ T ∈ ssicGridPath algo B
    (linContrast (fun t ↦ f n t + ε t ω)) (σHat n ω) (A n) n, T.card ≤ K n}
  have htE : Filter.Tendsto (fun n ↦ μ.real (E n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_noiseGoodEvent hindep hsubG
  have htF : Filter.Tendsto (fun n ↦ μ.real (F n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_projNoiseGoodEvent hσ hindep hsubG hvar
  have hmE : ∀ n, NullMeasurableSet (E n) μ := nullMeasurableSet_noiseGoodEvent hsubG
  have hmF : ∀ n, NullMeasurableSet (F n) μ :=
    nullMeasurableSet_projNoiseGoodEvent' hsubG projNoiseConst
  have hmH : ∀ n, NullMeasurableSet (H n) μ :=
    nullMeasurableSet_gridNullEvent hσHat_meas A η
  have htEF : Filter.Tendsto (fun n ↦ μ.real (E n ∩ F n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_inter_of_nullMeasurable hmE htE htF
  have htEFH : Filter.Tendsto (fun n ↦ μ.real ((E n ∩ F n) ∩ H n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_inter_of_nullMeasurable (fun n ↦ (hmE n).inter (hmF n)) htEF htend_grid
  have htG : Filter.Tendsto (fun n ↦ μ.real (((E n ∩ F n) ∩ H n) ∩ P_path n))
      Filter.atTop (𝓝 1) :=
    tendsto_prob_inter_of_nullMeasurable
      (fun n ↦ ((hmE n).inter (hmF n)).inter (hmH n)) htEFH htend_path
  refine tendsto_prob_squeeze_one htG ?_
  filter_upwards [hf, Filter.eventually_ge_atTop (max n_band n_core)] with n hf_n hn ω hω
  rcases hω with ⟨⟨⟨hωE, hωF⟩, ⟨a, ha_mem, hlo⟩⟩, hωP⟩
  have hF_u : () ∈ projNoiseGoodEvent projNoiseConst n σ (fun t (_ : Unit) ↦ ε t ω) := by
    dsimp only [F] at hωF
    simpa only [projNoiseGoodEvent_def, Set.mem_ofPred_eq] using hωF
  let X := fun t ↦ f n t + ε t ω
  let Pi_n := ssicGridPath algo B (linContrast X) (σHat n ω) (A n) n
  let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
  have h_empty_eq : algo B (linContrast X) 0 n (ssicThreshold a (σHat n ω) n) = ∅ :=
    hn_band n ((le_max_left _ _).trans hn) hωE hf_n (ssicThreshold a (σHat n ω) n) hlo
  have hEmpty_mem : (∅ : Finset ℕ) ∈ Pi_n :=
    (mem_ssicGridPath _ _ _ _ _ _ _).mpr ⟨a, ha_mem, h_empty_eq⟩
  have hPi_sub : ∀ T ∈ Pi_n, T ⊆ Finset.Icc 1 (n - 1) := fun T hT x hx ↦ by
    obtain ⟨a', _, rfl⟩ := (mem_ssicGridPath _ _ _ _ _ _ _).mp hT
    have hxo := Finset.mem_Ioo.mp (hsub (linContrast X) n (ssicThreshold a' (σHat n ω) n) hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hThat_empty : T_hat = ∅ :=
    hn_core n ((le_max_right _ _).trans hn) hf_n hF_u hPi_sub hωP hEmpty_mem
      (sSICMinimizer_mem n γ X _) (sSICMinimizer_le n γ X _ hEmpty_mem)
  change T_hat.card = 0
  rw [hThat_empty, Finset.card_empty]

/-- **Supplement Theorem S5.2** (`\ref{thm:ssicK}`, $N \ge 1$): consistency of sSIC selection
over the capped size-indexed solution path `sizeIndexedPath (allThresholdOutputs ... n) (K n)`
whenever $K_n \to \infty$ and $K_n \log n / n \to 0$, requiring neither `SsicGridAssump` nor
`SsicPathAssump`. -/
theorem sSIC_sizePath_consistency {N : ℕ} (hN : 0 < N) {q d : Fin N → ℝ}
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ)
    (algo : (ℕ → ℕ → Finset ℕ) → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ → Finset ℕ)
    (B : ℕ → ℕ → Finset ℕ)
    (hsub : ∀ (C_obs : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (lam : ℝ), algo B C_obs 0 n lam ⊆ Finset.Ioo 0 n)
    {lamUpper Cstar : ℝ} (hlamU : 0 < lamUpper)
    (hband : ∀ {η ς : ℝ}, 0 < η → 0 < ς → ς < lamUpper →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type u} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
        {θ₁ θ₂ : Fin (N + 1) → ℝ},
        ω ∈ noiseGoodEvent n σ ε →
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
        lam ≤ ς * Real.sqrt (n : ℝ) →
          let T_star := algo B (linContrast (fun t ↦ f t + ε t ω)) 0 n lam
          ∃ hcard : T_star.card = N, ∀ j : Fin N,
            |(T_star.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤
              Cstar * rBar n) :
    ∃ C ≥ 0, ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ε : ℕ → Ω → ℝ),
      ProbabilityTheory.iIndepFun ε μ →
      (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) →
      (∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2) →
      ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ) (K : ℕ → ℕ),
        Filter.Tendsto K Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
          Filter.atTop (𝓝 0) →
        (∀ᶠ n in Filter.atTop,
          IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
            ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
        Filter.Tendsto (fun n ↦ μ.real {ω |
          let X := fun t ↦ f n t + ε t ω
          let 𝒞 := sizeIndexedPath (allThresholdOutputs (algo B (linContrast X) 0 n) n) (K n)
          ∃ h𝒞 : 𝒞.Nonempty,
            let T_hat := sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞
            ∃ hcard : T_hat.card = N, ∀ j : Fin N,
              |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
          Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC_nn, hdet⟩ := sSIC_consistent_on_event hN hq hq01 hd hσ hγ projNoiseConst_pos
    Cstar
  refine ⟨C, hC_nn, fun {Ω} _ μ _ ε hindep hsubG hvar f θ₁ θ₂ K hK_inf hK_log hf ↦ ?_⟩
  let ς : ℝ := lamUpper / 2
  have hς0 : 0 < ς := by dsimp [ς]; linarith
  have hς_lt : ς < lamUpper := by dsimp [ς]; linarith
  obtain ⟨n_band, hn_band⟩ := hband (η := 1) (ς := ς) one_pos hς0 hς_lt
  obtain ⟨n_lam, hn_lam⟩ := exists_nat_mul_sqrt_log_le_mul_sqrt (2 * (σ : ℝ) * Real.sqrt 8) ς hς0
  obtain ⟨n_core, hn_core⟩ := hdet hK_log
  obtain ⟨n_pos, hn_pos⟩ := rss_pos_of_projNoiseGoodEvent hq hq01 hσ projNoiseConst_pos hK_log
  obtain ⟨n_K, hn_K⟩ := Filter.eventually_atTop.mp (hK_inf.eventually_ge_atTop N)
  let E : ℕ → Set Ω := fun n ↦ noiseGoodEvent n σ ε
  let F : ℕ → Set Ω := fun n ↦ projNoiseGoodEvent projNoiseConst n σ ε
  have htE : Filter.Tendsto (fun n ↦ μ.real (E n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_noiseGoodEvent hindep hsubG
  have htF : Filter.Tendsto (fun n ↦ μ.real (F n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_projNoiseGoodEvent hσ hindep hsubG hvar
  have htEF : Filter.Tendsto (fun n ↦ μ.real (E n ∩ F n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_inter_of_nullMeasurable (nullMeasurableSet_noiseGoodEvent hsubG) htE htF
  refine tendsto_prob_squeeze_one htEF ?_
  filter_upwards [hf, Filter.eventually_ge_atTop
    (max (max n_band n_lam) (max (max n_core n_pos) n_K))] with n ⟨hf_n, hd_n⟩ hn ω hω
  rcases hω with ⟨hωE, hωF⟩
  have hF_u : () ∈ projNoiseGoodEvent projNoiseConst n σ (fun t (_ : Unit) ↦ ε t ω) := by
    dsimp only [F] at hωF
    simpa only [projNoiseGoodEvent_def, Set.mem_ofPred_eq] using hωF
  obtain ⟨hn1, hlam_hi'⟩ := hn_lam n ((le_max_right _ _).trans (le_max_left _ _) |>.trans hn)
  have hKN : N ≤ K n := hn_K n ((le_max_right _ _).trans (le_max_right _ _) |>.trans hn)
  let X := fun t ↦ f n t + ε t ω
  let lam_star : ℝ := (1 + 1) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ))
  have hlam_nn : 0 ≤ lam_star := by dsimp [lam_star]; positivity
  have hlam_hi : lam_star ≤ ς * Real.sqrt (n : ℝ) := by
    dsimp [lam_star]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    linarith [hlam_hi', show (1 + 1 : ℝ) * (σ : ℝ) * (Real.sqrt 8 * Real.sqrt (Real.log (n : ℝ))) =
      2 * (σ : ℝ) * Real.sqrt 8 * Real.sqrt (Real.log (n : ℝ)) by ring]
  have hTs_loc := hn_band n ((le_max_left _ _).trans (le_max_left _ _) |>.trans hn) hωE hf_n
    hd_n lam_star le_rfl hlam_hi
  rcases hTs_loc with ⟨hTs_card, hTs_loc'⟩
  let T_star := algo B (linContrast X) 0 n lam_star
  let outputs := allThresholdOutputs (algo B (linContrast X) 0 n) n
  let 𝒞 := sizeIndexedPath outputs (K n)
  have hTs_out : T_star ∈ outputs :=
    (mem_allThresholdOutputs (fun lam _ ↦ hsub _ n lam)).mpr ⟨lam_star, hlam_nn, rfl⟩
  have hTs_mem : T_star ∈ 𝒞 :=
    mem_sizeIndexedPath.mpr ⟨hTs_out, hTs_card.symm ▸ hKN⟩
  have h𝒞_ne : 𝒞.Nonempty := ⟨T_star, hTs_mem⟩
  have h𝒞_sub : ∀ T ∈ 𝒞, T ⊆ Finset.Icc 1 (n - 1) := fun T hT ↦
    allThresholdOutputs_subset_Icc _ n T (sizeIndexedPath_subset outputs (K n) hT)
  have h𝒞_card : ∀ T ∈ 𝒞, T.card ≤ K n := fun T hT ↦ sizeIndexedPath_card_le hT
  have hpos : ∀ T ∈ 𝒞, 0 < rss n X T := fun T hT ↦
    (hn_pos n ((le_max_right _ _).trans (le_max_left _ _) |>.trans
      (le_max_right _ _) |>.trans hn) hf_n hF_u T (h𝒞_sub T hT) (h𝒞_card T hT)).2
  refine ⟨h𝒞_ne, ?_⟩
  let T_hat := sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞_ne
  have hThat_mem : T_hat ∈ 𝒞 := sizeIndexedSSICMinimizer_mem n γ X h𝒞_ne
  have hThat_le : sSIC n γ X T_hat ≤ sSIC n γ X T_star :=
    sizeIndexedSSICMinimizer_le hn1 γ X h𝒞_ne hpos hTs_mem
  exact hn_core n ((le_max_left _ _).trans (le_max_left _ _) |>.trans
    (le_max_right _ _) |>.trans hn) hf_n hd_n hF_u h𝒞_sub h𝒞_card hTs_mem
    ⟨hTs_card, hTs_loc'⟩ hThat_mem hThat_le

/-- **Supplement Theorem S5.2** (`\ref{thm:ssicK}`, $N = 0$ null regime): consistency of sSIC
selection over the capped size-indexed path `sizeIndexedPath (allThresholdOutputs ... n) (K n)`
whenever $K_n \log n / n \to 0$. -/
theorem sSIC_sizePath_consistency_null {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ)
    (algo : (ℕ → ℕ → Finset ℕ) → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ → Finset ℕ)
    (B : ℕ → ℕ → Finset ℕ)
    (hsub : ∀ (C_obs : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (lam : ℝ), algo B C_obs 0 n lam ⊆ Finset.Ioo 0 n)
    (hband_null : ∀ {η : ℝ}, 0 < η →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type u} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
        {θ₁ θ₂ : Fin 1 → ℝ},
        ω ∈ noiseGoodEvent n σ ε →
        IsContinuousPiecewiseLinear f n 0 Fin.elim0 θ₁ θ₂ →
        ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
          algo B (linContrast (fun t ↦ f t + ε t ω)) 0 n lam = ∅)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    (hvar : ∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2)
    (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin 1 → ℝ) (K : ℕ → ℕ)
    (hK_log : Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0))
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      let X := fun t ↦ f n t + ε t ω
      let 𝒞 := sizeIndexedPath (allThresholdOutputs (algo B (linContrast X) 0 n) n) (K n)
      ∃ h𝒞 : 𝒞.Nonempty, (sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞).card = 0})
      Filter.atTop (𝓝 1) := by
  obtain ⟨n_band, hn_band⟩ := hband_null (η := 1) one_pos
  obtain ⟨n_core, hn_core⟩ := sSIC_consistent_on_event_null hσ hγ projNoiseConst_pos hK_log
  obtain ⟨n_pos, hn_pos⟩ := rss_pos_of_projNoiseGoodEvent_null hσ projNoiseConst_pos hK_log
  let E : ℕ → Set Ω := fun n ↦ noiseGoodEvent n σ ε
  let F : ℕ → Set Ω := fun n ↦ projNoiseGoodEvent projNoiseConst n σ ε
  have htE : Filter.Tendsto (fun n ↦ μ.real (E n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_noiseGoodEvent hindep hsubG
  have htF : Filter.Tendsto (fun n ↦ μ.real (F n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_projNoiseGoodEvent hσ hindep hsubG hvar
  have htEF : Filter.Tendsto (fun n ↦ μ.real (E n ∩ F n)) Filter.atTop (𝓝 1) :=
    tendsto_prob_inter_of_nullMeasurable (nullMeasurableSet_noiseGoodEvent hsubG) htE htF
  refine tendsto_prob_squeeze_one htEF ?_
  filter_upwards [hf, Filter.eventually_ge_atTop (max (max n_band n_core) (max n_pos 1))] with n
    hf_n hn ω hω
  rcases hω with ⟨hωE, hωF⟩
  have hF_u : () ∈ projNoiseGoodEvent projNoiseConst n σ (fun t (_ : Unit) ↦ ε t ω) := by
    dsimp only [F] at hωF
    simpa only [projNoiseGoodEvent_def, Set.mem_ofPred_eq] using hωF
  let X := fun t ↦ f n t + ε t ω
  let lam_star : ℝ := (1 + 1) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ))
  have hlam_nn : 0 ≤ lam_star := by dsimp [lam_star]; positivity
  have h_empty_eq : algo B (linContrast X) 0 n lam_star = ∅ :=
    hn_band n ((le_max_left _ _).trans (le_max_left _ _) |>.trans hn) hωE hf_n lam_star le_rfl
  let outputs := allThresholdOutputs (algo B (linContrast X) 0 n) n
  let 𝒞 := sizeIndexedPath outputs (K n)
  have hEmpty_out : (∅ : Finset ℕ) ∈ outputs :=
    (mem_allThresholdOutputs (fun lam _ ↦ hsub _ n lam)).mpr ⟨lam_star, hlam_nn, h_empty_eq⟩
  have hEmpty_mem : (∅ : Finset ℕ) ∈ 𝒞 :=
    mem_sizeIndexedPath.mpr ⟨hEmpty_out, Nat.zero_le _⟩
  have h𝒞_ne : 𝒞.Nonempty := ⟨∅, hEmpty_mem⟩
  have h𝒞_sub : ∀ T ∈ 𝒞, T ⊆ Finset.Icc 1 (n - 1) := fun T hT ↦
    allThresholdOutputs_subset_Icc _ n T (sizeIndexedPath_subset outputs (K n) hT)
  have h𝒞_card : ∀ T ∈ 𝒞, T.card ≤ K n := fun T hT ↦ sizeIndexedPath_card_le hT
  have hpos : ∀ T ∈ 𝒞, 0 < rss n X T := fun T hT ↦
    (hn_pos n ((le_max_left _ _).trans (le_max_right _ _) |>.trans hn) hf_n hF_u T
      (h𝒞_sub T hT) (h𝒞_card T hT)).2
  have hn1 : 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _) |>.trans hn
  refine ⟨h𝒞_ne, ?_⟩
  let T_hat := sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞_ne
  have hThat_empty : T_hat = ∅ :=
    hn_core n ((le_max_right _ _).trans (le_max_left _ _) |>.trans hn) hf_n hF_u h𝒞_sub
      h𝒞_card hEmpty_mem (sizeIndexedSSICMinimizer_mem n γ X h𝒞_ne)
      (sizeIndexedSSICMinimizer_le hn1 γ X h𝒞_ne hpos hEmpty_mem)
  change T_hat.card = 0
  rw [hThat_empty, Finset.card_empty]

end GenericSSICConsistency

section LABSCorollaries

private lemma plCandidateSet_interior (u v b : ℕ) (hb : b ∈ plCandidateSet u v) :
    u < b ∧ b < v :=
  Finset.mem_Ioo.mp (plCandidateSet_subset_Ioo u v hb)

/-- Consistency of grid-path sSIC selection applied to `labs` ($N \ge 1$, Section 5 /
Supplement Theorem S5.1). -/
theorem sSIC_consistency_labs {N : ℕ} (hN : 0 < N) {q d : Fin N → ℝ}
    (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ε : ℕ → Ω → ℝ) (σHat : ℕ → Ω → ℝ),
      SsicNoiseAssump μ σ ε σHat →
      (∀ n : ℕ, AEMeasurable (σHat n) μ) →
      ∀ (A : ℕ → Finset ℝ) (hAne : ∀ n : ℕ, (A n).Nonempty) {η ς : ℝ},
        SsicGridAssump μ σ σHat A ((1 / 2) * popLambdaDet q d) η ς →
        ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ) (K : ℕ → ℕ),
          SsicPathAssump μ (fun n ω ↦ ssicGridPath labs plCandidateSet
            (linContrast (fun t ↦ f n t + ε t ω)) (σHat n ω) (A n) n) K →
          (∀ᶠ n in Filter.atTop,
            IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
              ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
          Filter.Tendsto (fun n ↦ μ.real {ω |
            let X := fun t ↦ f n t + ε t ω
            let Pi_n := ssicGridPath labs plCandidateSet (linContrast X) (σHat n ω) (A n) n
            let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
            ∃ hcard : T_hat.card = N, ∀ j : Fin N,
              |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
            Filter.atTop (𝓝 1) :=
  sSIC_consistency hN hq hq01 hd hσ hγ labs plCandidateSet
    (fun C_obs n lam x hx ↦ Finset.mem_Ioo.mpr (labs_subset_Ioo _ C_obs plCandidateSet_interior
      0 n lam x hx))
    (fun hη hς0 hς ↦ labs_uniform_threshold_band hN hterm hnondeg hq hq01 hd hσ hη hς0 hς)

/-- Null consistency of grid-path sSIC selection applied to `labs` ($N = 0$, Supplement Theorem
S5.1). -/
theorem sSIC_consistency_labs_null {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℕ → Ω → ℝ) (σHat : ℕ → Ω → ℝ)
    (hnoise : SsicNoiseAssump μ σ ε σHat)
    (hσHat_meas : ∀ n : ℕ, AEMeasurable (σHat n) μ)
    (A : ℕ → Finset ℝ) (hAne : ∀ n : ℕ, (A n).Nonempty) {η : ℝ}
    (hgrid : SsicGridAssumpNull μ σ σHat A η)
    (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin 1 → ℝ) (K : ℕ → ℕ)
    (hpath : SsicPathAssump μ (fun n ω ↦ ssicGridPath labs plCandidateSet
      (linContrast (fun t ↦ f n t + ε t ω)) (σHat n ω) (A n) n) K)
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      let X := fun t ↦ f n t + ε t ω
      let Pi_n := ssicGridPath labs plCandidateSet (linContrast X) (σHat n ω) (A n) n
      let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
      T_hat.card = 0}) Filter.atTop (𝓝 1) :=
  sSIC_consistency_null hσ hγ labs plCandidateSet
    (fun C_obs n lam x hx ↦ Finset.mem_Ioo.mpr (labs_subset_Ioo _ C_obs plCandidateSet_interior
      0 n lam x hx))
    (fun hη ↦ labs_uniform_threshold_band_null hη hσ)
    μ ε σHat hnoise hσHat_meas A hAne hgrid f θ₁ θ₂ K hpath hf

/-- Consistency of size-indexed sSIC selection applied to `labs` ($N \ge 1$, Supplement Theorem
S5.2). -/
theorem sSIC_sizePath_consistency_labs {N : ℕ} (hN : 0 < N) {q d : Fin N → ℝ}
    (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ε : ℕ → Ω → ℝ),
      ProbabilityTheory.iIndepFun ε μ →
      (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) →
      (∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2) →
      ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ) (K : ℕ → ℕ),
        Filter.Tendsto K Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
          Filter.atTop (𝓝 0) →
        (∀ᶠ n in Filter.atTop,
          IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
            ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
        Filter.Tendsto (fun n ↦ μ.real {ω |
          let X := fun t ↦ f n t + ε t ω
          let 𝒞 := sizeIndexedPath (allThresholdOutputs (labs plCandidateSet (linContrast X) 0 n)
            n) (K n)
          ∃ h𝒞 : 𝒞.Nonempty,
            let T_hat := sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞
            ∃ hcard : T_hat.card = N, ∀ j : Fin N,
              |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
          Filter.atTop (𝓝 1) :=
  sSIC_sizePath_consistency hN hq hq01 hd hσ hγ labs plCandidateSet
    (fun C_obs n lam x hx ↦ Finset.mem_Ioo.mpr (labs_subset_Ioo _ C_obs plCandidateSet_interior
      0 n lam x hx))
    (mul_pos (by norm_num) (popLambdaDet_pos hN hterm hq hq01 hd))
    (fun hη hς0 hς ↦ labs_uniform_threshold_band hN hterm hnondeg hq hq01 hd hσ hη hς0 hς)

/-- Null consistency of size-indexed sSIC selection applied to `labs` ($N = 0$, Supplement Theorem
S5.2). -/
theorem sSIC_sizePath_consistency_labs_null {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    (hvar : ∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2)
    (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin 1 → ℝ) (K : ℕ → ℕ)
    (hK_log : Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0))
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      let X := fun t ↦ f n t + ε t ω
      let 𝒞 := sizeIndexedPath (allThresholdOutputs (labs plCandidateSet (linContrast X) 0 n) n)
        (K n)
      ∃ h𝒞 : 𝒞.Nonempty, (sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞).card = 0})
      Filter.atTop (𝓝 1) :=
  sSIC_sizePath_consistency_null hσ hγ labs plCandidateSet
    (fun C_obs n lam x hx ↦ Finset.mem_Ioo.mpr (labs_subset_Ioo _ C_obs plCandidateSet_interior
      0 n lam x hx))
    (fun hη ↦ labs_uniform_threshold_band_null hη hσ)
    μ ε hindep hsubG hvar f θ₁ θ₂ K hK_log hf

end LABSCorollaries

section LABSGridCorollaries

/-- Consistency of grid-path sSIC selection applied to `labsGrid` ($N \ge 1$, $M, R \ge 2$,
Section 5 / Supplement Theorem S5.1). -/
theorem sSIC_consistency_labsGrid {N M R : ℕ} (hN : 0 < N) (hM : 2 ≤ M) (hR : 2 ≤ R)
    {q d : Fin N → ℝ} (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ε : ℕ → Ω → ℝ) (σHat : ℕ → Ω → ℝ),
      SsicNoiseAssump μ σ ε σHat →
      (∀ n : ℕ, AEMeasurable (σHat n) μ) →
      ∀ (A : ℕ → Finset ℝ) (hAne : ∀ n : ℕ, (A n).Nonempty) {η ς : ℝ},
        SsicGridAssump μ σ σHat A ((1 / 2) * gridLambdaDet q d M R) η ς →
        ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ) (K : ℕ → ℕ),
          SsicPathAssump μ (fun n ω ↦ ssicGridPath
            (fun B C s e lam ↦ labsGrid B C s e lam M R) plCandidateSet
            (linContrast (fun t ↦ f n t + ε t ω)) (σHat n ω) (A n) n) K →
          (∀ᶠ n in Filter.atTop,
            IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
              ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
          Filter.Tendsto (fun n ↦ μ.real {ω |
            let X := fun t ↦ f n t + ε t ω
            let Pi_n := ssicGridPath (fun B C s e lam ↦ labsGrid B C s e lam M R)
              plCandidateSet (linContrast X) (σHat n ω) (A n) n
            let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
            ∃ hcard : T_hat.card = N, ∀ j : Fin N,
              |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
            Filter.atTop (𝓝 1) :=
  sSIC_consistency hN hq hq01 hd hσ hγ
    (fun B C s e lam ↦ labsGrid B C s e lam M R) plCandidateSet
    (fun C_obs n lam x hx ↦ Finset.mem_Ioo.mpr (labsGrid_subset_Ioo _ C_obs plCandidateSet_interior
      0 n lam M R x hx))
    (fun hη hς0 hς ↦ labsGrid_uniform_threshold_band hN hM hR hterm hnondeg hq hq01 hd hσ hη hς0
      hς)

/-- Null consistency of grid-path sSIC selection applied to `labsGrid` ($N = 0$,
Supplement Theorem S5.1). -/
theorem sSIC_consistency_labsGrid_null {M R : ℕ} {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ}
    (hγ : 1 < γ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℕ → Ω → ℝ) (σHat : ℕ → Ω → ℝ)
    (hnoise : SsicNoiseAssump μ σ ε σHat)
    (hσHat_meas : ∀ n : ℕ, AEMeasurable (σHat n) μ)
    (A : ℕ → Finset ℝ) (hAne : ∀ n : ℕ, (A n).Nonempty) {η : ℝ}
    (hgrid : SsicGridAssumpNull μ σ σHat A η)
    (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin 1 → ℝ) (K : ℕ → ℕ)
    (hpath : SsicPathAssump μ (fun n ω ↦ ssicGridPath
      (fun B C s e lam ↦ labsGrid B C s e lam M R) plCandidateSet
      (linContrast (fun t ↦ f n t + ε t ω)) (σHat n ω) (A n) n) K)
    (hf : ∀ᶠ n in Filter.atTop,
      IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      let X := fun t ↦ f n t + ε t ω
      let Pi_n := ssicGridPath (fun B C s e lam ↦ labsGrid B C s e lam M R)
        plCandidateSet (linContrast X) (σHat n ω) (A n) n
      let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
      T_hat.card = 0}) Filter.atTop (𝓝 1) := by
  refine sSIC_consistency_null hσ hγ
    (fun B C s e lam ↦ labsGrid B C s e lam M R) plCandidateSet
    (fun C_obs n lam x hx ↦ Finset.mem_Ioo.mpr (labsGrid_subset_Ioo _ C_obs plCandidateSet_interior
      0 n lam M R x hx))
    ?_ μ ε σHat hnoise hσHat_meas A hAne hgrid f θ₁ θ₂ K hpath hf
  intro η hη
  obtain ⟨n₀, hn₀⟩ := labsGrid_uniform_threshold_band_null hη hσ
  exact ⟨n₀, fun n hn {Ω ε ω f θ₁ θ₂} hω hf0 lam hlam ↦ hn₀ n hn hω hf0 M R lam hlam⟩

/-- Consistency of size-indexed sSIC selection applied to `labsGrid` ($N \ge 1$, $M, R \ge 2$,
Supplement Theorem S5.2). -/
theorem sSIC_sizePath_consistency_labsGrid {N M R : ℕ} (hN : 0 < N) (hM : 2 ≤ M) (hR : 2 ≤ R)
    {q d : Fin N → ℝ} (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ε : ℕ → Ω → ℝ),
      ProbabilityTheory.iIndepFun ε μ →
      (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) →
      (∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2) →
      ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ) (K : ℕ → ℕ),
        Filter.Tendsto K Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
          Filter.atTop (𝓝 0) →
        (∀ᶠ n in Filter.atTop,
          IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
            ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
        Filter.Tendsto (fun n ↦ μ.real {ω |
          let X := fun t ↦ f n t + ε t ω
          let 𝒞 := sizeIndexedPath (allThresholdOutputs
            (fun lam ↦ labsGrid plCandidateSet (linContrast X) 0 n lam M R) n) (K n)
          ∃ h𝒞 : 𝒞.Nonempty,
            let T_hat := sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞
            ∃ hcard : T_hat.card = N, ∀ j : Fin N,
              |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
          Filter.atTop (𝓝 1) :=
  sSIC_sizePath_consistency hN hq hq01 hd hσ hγ
    (fun B C s e lam ↦ labsGrid B C s e lam M R) plCandidateSet
    (fun C_obs n lam x hx ↦ Finset.mem_Ioo.mpr (labsGrid_subset_Ioo _ C_obs plCandidateSet_interior
      0 n lam M R x hx))
    (mul_pos (by norm_num) (gridLambdaDet_pos hN hM hterm hq hq01 hd))
    (fun hη hς0 hς ↦ labsGrid_uniform_threshold_band hN hM hR hterm hnondeg hq hq01 hd hσ hη hς0
      hς)

/-- Null consistency of size-indexed sSIC selection applied to `labsGrid` ($N = 0$,
Supplement Theorem S5.2). -/
theorem sSIC_sizePath_consistency_labsGrid_null {M R : ℕ} {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ}
    (hγ : 1 < γ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    (hvar : ∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2)
    (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin 1 → ℝ) (K : ℕ → ℕ)
    (hK_log : Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0))
    (hf : ∀ᶠ n in Filter.atTop,
      IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      let X := fun t ↦ f n t + ε t ω
      let 𝒞 := sizeIndexedPath (allThresholdOutputs
        (fun lam ↦ labsGrid plCandidateSet (linContrast X) 0 n lam M R) n) (K n)
      ∃ h𝒞 : 𝒞.Nonempty, (sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞).card = 0})
      Filter.atTop (𝓝 1) := by
  refine sSIC_sizePath_consistency_null hσ hγ
    (fun B C s e lam ↦ labsGrid B C s e lam M R) plCandidateSet
    (fun C_obs n lam x hx ↦ Finset.mem_Ioo.mpr (labsGrid_subset_Ioo _ C_obs plCandidateSet_interior
      0 n lam M R x hx))
    ?_ μ ε hindep hsubG hvar f θ₁ θ₂ K hK_log hf
  intro η hη
  obtain ⟨n₀, hn₀⟩ := labsGrid_uniform_threshold_band_null hη hσ
  exact ⟨n₀, fun n hn {Ω ε ω f θ₁ θ₂} hω hf0 lam hlam ↦ hn₀ n hn hω hf0 M R lam hlam⟩

end LABSGridCorollaries

section GaussianMADAndJointWitness

private lemma aemeasurable_hatSigmaMAD {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} (hε : ∀ t : ℕ, AEMeasurable (ε t) μ) (f : ℕ → ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦ hatSigmaMAD n (fun t ↦ f t + ε t ω)) μ := by
  by_cases hn : 3 ≤ n
  · have : NeZero (n - 2) := ⟨by omega⟩
    have heq : (fun ω ↦ hatSigmaMAD n (fun t ↦ f t + ε t ω)) = fun ω ↦
        ProbabilityTheory.centralSampleMedian (fun k : Fin (n - 2) ↦
          |secondDiff (fun t ↦ f t + ε t ω) k.1 -
            ProbabilityTheory.centralSampleMedian
              (fun j : Fin (n - 2) ↦ secondDiff (fun t ↦ f t + ε t ω) j.1)| /
            ProbabilityTheory.stdNormalQuantile (3 / 4)) := by
      ext ω; exact hatSigmaMAD_of_three_le hn _
    rw [heq]
    have hy : AEMeasurable (fun (ω : Ω) (k : Fin (n - 2)) ↦
        secondDiff (fun t ↦ f t + ε t ω) k.1) μ := by
      refine aemeasurable_pi_iff.mpr fun k ↦ ?_
      simp_rw [secondDiff_def]
      exact ((((hε (k.1 + 3)).const_add _).sub (((hε (k.1 + 2)).const_add _).const_mul 2)).add
        ((hε (k.1 + 1)).const_add _)).div_const _
    have hm : AEMeasurable (fun ω ↦ ProbabilityTheory.centralSampleMedian
        (fun j : Fin (n - 2) ↦ secondDiff (fun t ↦ f t + ε t ω) j.1)) μ :=
      ProbabilityTheory.measurable_centralSampleMedian.comp_aemeasurable hy
    have hw : AEMeasurable (fun (ω : Ω) (k : Fin (n - 2)) ↦
        |secondDiff (fun t ↦ f t + ε t ω) k.1 -
          ProbabilityTheory.centralSampleMedian
            (fun j : Fin (n - 2) ↦ secondDiff (fun t ↦ f t + ε t ω) j.1)| /
          ProbabilityTheory.stdNormalQuantile (3 / 4)) μ :=
      aemeasurable_pi_iff.mpr fun k ↦
        (continuous_abs.measurable.comp_aemeasurable ((hy.eval k).sub hm)).div_const _
    exact ProbabilityTheory.measurable_centralSampleMedian.comp_aemeasurable hw
  · have heq : (fun ω ↦ hatSigmaMAD n (fun t ↦ f t + ε t ω)) = fun _ ↦ (0 : ℝ) := by
      ext ω; exact hatSigmaMAD_of_lt_three (not_le.mp hn) _
    rw [heq]; exact aemeasurable_const

/-- Under i.i.d. $\mathcal{N}(0, \sigma^2)$ noise ($\sigma > 0$) and any continuous
piecewise-linear signal sequence, the MAD estimator `hatSigmaMAD` satisfies all conditions of
`SsicNoiseAssump` (`\ref{ass:ssicnoise}`). -/
theorem ssicNoiseAssump_gaussian_mad {N : ℕ} {f : ℕ → ℕ → ℝ}
    (τ : ℕ → Fin N → ℕ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ)
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n N (τ n) (θ₁ n) (θ₂ n))
    {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (ε t) (gaussianReal 0 (σ ^ 2)) μ) :
    SsicNoiseAssump μ σ ε (fun n ω ↦ hatSigmaMAD n (fun t ↦ f n t + ε t ω)) ∧
      ∀ n : ℕ, AEMeasurable (fun ω ↦ hatSigmaMAD n (fun t ↦ f n t + ε t ω)) μ := by
  have hident : ∀ t : ℕ, ProbabilityTheory.IdentDistrib (ε t) (ε 0) μ μ :=
    fun t ↦ (hlaw t).identDistrib (hlaw 0)
  have hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ := fun t ↦ by
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [← mgf_pos_iff, mgf_gaussianReal (hlaw t) s]; exact Real.exp_pos _
    · rw [mgf_gaussianReal (hlaw t) s, zero_mul, zero_add]
  have hvar : ∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2 := fun t ↦ by
    have hmap : ∫ ω, ε t ω ^ 2 ∂μ = ∫ x, x ^ 2 ∂(gaussianReal 0 (σ ^ 2)) := by
      rw [← (hlaw t).map_eq, integral_map (hlaw t).aemeasurable (by fun_prop)]
    have hvar0 : Var[fun x ↦ x; gaussianReal 0 (σ ^ 2)] = (σ : ℝ) ^ 2 := by simp [NNReal.coe_pow]
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar0
    rw [hmap]; simpa using hvar0
  refine ⟨?_, fun n ↦ aemeasurable_hatSigmaMAD (fun t ↦ (hlaw t).aemeasurable) (f n) n⟩
  rw [SsicNoiseAssump_def]
  exact ⟨hσ, hindep, hident, hsubG, hvar,
    tendsto_hatSigmaMAD_gaussian τ θ₁ θ₂ hf hσ μ ε hindep hlaw⟩

/-- End-to-end consistency of Section 5 grid-path sSIC selection with `labs` and the adaptive MAD
noise estimator `hatSigmaMAD` under i.i.d. $\mathcal{N}(0, \sigma^2)$ noise whenever the grid
eventually contains a fixed multiplier $a_\star > 2$ (Section 5, Supplement Theorem S5.1, and
Remark S5.2). -/
theorem sSIC_consistency_labs_gaussian_mad {N : ℕ} (hN : 0 < N) {q d : Fin N → ℝ}
    (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ε : ℕ → Ω → ℝ),
      ProbabilityTheory.iIndepFun ε μ →
      (∀ t : ℕ, ProbabilityTheory.HasLaw (ε t) (gaussianReal 0 (σ ^ 2)) μ) →
      ∀ (A : ℕ → Finset ℝ) (hAne : ∀ n : ℕ, (A n).Nonempty) {aStar : ℝ},
        2 < aStar → (∀ᶠ n in Filter.atTop, aStar ∈ A n) →
        ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ) (K : ℕ → ℕ),
          SsicPathAssump μ (fun n ω ↦ ssicGridPath labs plCandidateSet
            (linContrast (fun t ↦ f n t + ε t ω))
            (hatSigmaMAD n (fun t ↦ f n t + ε t ω)) (A n) n) K →
          (∀ᶠ n in Filter.atTop,
            IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
              ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
          Filter.Tendsto (fun n ↦ μ.real {ω |
            let X := fun t ↦ f n t + ε t ω
            let Pi_n := ssicGridPath labs plCandidateSet (linContrast X) (hatSigmaMAD n X) (A n) n
            let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
            ∃ hcard : T_hat.card = N, ∀ j : Fin N,
              |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
            Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC_nn, hcore⟩ := sSIC_consistency_labs hN hterm hnondeg hq hq01 hd hσ hγ
  refine ⟨C, hC_nn, fun {Ω} _ μ _ ε hindep hlaw A hAne {aStar} ha hA f θ₁ θ₂ K hpath hf ↦ ?_⟩
  have hf_pl : ∀ᶠ n in Filter.atTop,
      IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) := by
    filter_upwards [hf] with n hn; exact hn.1
  obtain ⟨hnoise, hmeas⟩ := ssicNoiseAssump_gaussian_mad (triangularKink q) θ₁ θ₂ hf_pl hσ μ ε
    hindep hlaw
  have hnoise' := hnoise
  rw [SsicNoiseAssump_def] at hnoise'
  obtain ⟨η, ς, hgrid⟩ := ssicGridAssump_of_exists_gt_two hσ hnoise'.2.2.2.2.2 ha hA
    (lamUpper := (1 / 2) * popLambdaDet q d)
    (mul_pos (by norm_num) (popLambdaDet_pos hN hterm hq hq01 hd))
  exact hcore μ ε _ hnoise hmeas A hAne hgrid f θ₁ θ₂ K hpath hf

/-- End-to-end null consistency of Section 5 grid-path sSIC selection with `labs` and the adaptive
MAD noise estimator `hatSigmaMAD` under i.i.d. $\mathcal{N}(0, \sigma^2)$ noise whenever the grid
eventually contains a fixed multiplier $a_\star > 2$ ($N = 0$, Section 5, Supplement Theorem S5.1,
and Remark S5.2). -/
theorem sSIC_consistency_labs_gaussian_mad_null {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (ε t) (gaussianReal 0 (σ ^ 2)) μ)
    (A : ℕ → Finset ℝ) (hAne : ∀ n : ℕ, (A n).Nonempty) {aStar : ℝ}
    (ha : 2 < aStar) (hA : ∀ᶠ n in Filter.atTop, aStar ∈ A n)
    (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin 1 → ℝ) (K : ℕ → ℕ)
    (hpath : SsicPathAssump μ (fun n ω ↦ ssicGridPath labs plCandidateSet
      (linContrast (fun t ↦ f n t + ε t ω))
      (hatSigmaMAD n (fun t ↦ f n t + ε t ω)) (A n) n) K)
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      let X := fun t ↦ f n t + ε t ω
      let Pi_n := ssicGridPath labs plCandidateSet (linContrast X) (hatSigmaMAD n X) (A n) n
      let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
      T_hat.card = 0}) Filter.atTop (𝓝 1) := by
  obtain ⟨hnoise, hmeas⟩ := ssicNoiseAssump_gaussian_mad (fun _ ↦ Fin.elim0) θ₁ θ₂ hf hσ μ ε
    hindep hlaw
  have hnoise' := hnoise
  rw [SsicNoiseAssump_def] at hnoise'
  obtain ⟨η, hgrid⟩ := ssicGridAssumpNull_of_exists_gt_two hσ hnoise'.2.2.2.2.2 ha hA
  exact sSIC_consistency_labs_null hσ hγ μ ε _ hnoise hmeas A hAne hgrid f θ₁ θ₂ K hpath hf

/-- End-to-end consistency of Section 5 grid-path sSIC selection with `labsGrid` ($M, R \ge 2$)
and the adaptive MAD noise estimator `hatSigmaMAD` under i.i.d. $\mathcal{N}(0, \sigma^2)$ noise
whenever the grid eventually contains a fixed multiplier $a_\star > 2$ (Section 5, Supplement
Theorem S5.1, and Remark S5.2). -/
theorem sSIC_consistency_labsGrid_gaussian_mad {N M R : ℕ} (hN : 0 < N) (hM : 2 ≤ M) (hR : 2 ≤ R)
    {q d : Fin N → ℝ} (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ε : ℕ → Ω → ℝ),
      ProbabilityTheory.iIndepFun ε μ →
      (∀ t : ℕ, ProbabilityTheory.HasLaw (ε t) (gaussianReal 0 (σ ^ 2)) μ) →
      ∀ (A : ℕ → Finset ℝ) (hAne : ∀ n : ℕ, (A n).Nonempty) {aStar : ℝ},
        2 < aStar → (∀ᶠ n in Filter.atTop, aStar ∈ A n) →
        ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ) (K : ℕ → ℕ),
          SsicPathAssump μ (fun n ω ↦ ssicGridPath
            (fun B C s e lam ↦ labsGrid B C s e lam M R) plCandidateSet
            (linContrast (fun t ↦ f n t + ε t ω))
            (hatSigmaMAD n (fun t ↦ f n t + ε t ω)) (A n) n) K →
          (∀ᶠ n in Filter.atTop,
            IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
              ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
          Filter.Tendsto (fun n ↦ μ.real {ω |
            let X := fun t ↦ f n t + ε t ω
            let Pi_n := ssicGridPath (fun B C s e lam ↦ labsGrid B C s e lam M R)
              plCandidateSet (linContrast X) (hatSigmaMAD n X) (A n) n
            let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
            ∃ hcard : T_hat.card = N, ∀ j : Fin N,
              |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
            Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC_nn, hcore⟩ :=
    sSIC_consistency_labsGrid hN hM hR hterm hnondeg hq hq01 hd hσ hγ
  refine ⟨C, hC_nn, fun {Ω} _ μ _ ε hindep hlaw A hAne {aStar} ha hA f θ₁ θ₂ K hpath hf ↦ ?_⟩
  have hf_pl : ∀ᶠ n in Filter.atTop,
      IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) := by
    filter_upwards [hf] with n hn; exact hn.1
  obtain ⟨hnoise, hmeas⟩ := ssicNoiseAssump_gaussian_mad (triangularKink q) θ₁ θ₂ hf_pl hσ μ ε
    hindep hlaw
  have hnoise' := hnoise
  rw [SsicNoiseAssump_def] at hnoise'
  obtain ⟨η, ς, hgrid⟩ := ssicGridAssump_of_exists_gt_two hσ hnoise'.2.2.2.2.2 ha hA
    (lamUpper := (1 / 2) * gridLambdaDet q d M R)
    (mul_pos (by norm_num) (gridLambdaDet_pos hN hM hterm hq hq01 hd))
  exact hcore μ ε _ hnoise hmeas A hAne hgrid f θ₁ θ₂ K hpath hf

/-- End-to-end null consistency of Section 5 grid-path sSIC selection with `labsGrid` and the
adaptive MAD noise estimator `hatSigmaMAD` under i.i.d. $\mathcal{N}(0, \sigma^2)$ noise whenever
the grid eventually contains a fixed multiplier $a_\star > 2$ ($N = 0$, Section 5, Supplement
Theorem S5.1, and Remark S5.2). -/
theorem sSIC_consistency_labsGrid_gaussian_mad_null {M R : ℕ} {σ : ℝ≥0} (hσ : 0 < (σ : ℝ))
    {γ : ℝ} (hγ : 1 < γ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (ε t) (gaussianReal 0 (σ ^ 2)) μ)
    (A : ℕ → Finset ℝ) (hAne : ∀ n : ℕ, (A n).Nonempty) {aStar : ℝ}
    (ha : 2 < aStar) (hA : ∀ᶠ n in Filter.atTop, aStar ∈ A n)
    (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin 1 → ℝ) (K : ℕ → ℕ)
    (hpath : SsicPathAssump μ (fun n ω ↦ ssicGridPath
      (fun B C s e lam ↦ labsGrid B C s e lam M R) plCandidateSet
      (linContrast (fun t ↦ f n t + ε t ω))
      (hatSigmaMAD n (fun t ↦ f n t + ε t ω)) (A n) n) K)
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      let X := fun t ↦ f n t + ε t ω
      let Pi_n := ssicGridPath (fun B C s e lam ↦ labsGrid B C s e lam M R)
        plCandidateSet (linContrast X) (hatSigmaMAD n X) (A n) n
      let T_hat := sSICMinimizer n γ X Pi_n (ssicGridPath_nonempty _ _ _ _ (hAne n) n)
      T_hat.card = 0}) Filter.atTop (𝓝 1) := by
  obtain ⟨hnoise, hmeas⟩ := ssicNoiseAssump_gaussian_mad (fun _ ↦ Fin.elim0) θ₁ θ₂ hf hσ μ ε
    hindep hlaw
  have hnoise' := hnoise
  rw [SsicNoiseAssump_def] at hnoise'
  obtain ⟨η, hgrid⟩ := ssicGridAssumpNull_of_exists_gt_two hσ hnoise'.2.2.2.2.2 ha hA
  exact sSIC_consistency_labsGrid_null hσ hγ μ ε _ hnoise hmeas A hAne hgrid f θ₁ θ₂ K hpath hf

private lemma trap_gaussian_sizePath_setup :
    ∃ (θ₁ θ₂ : ℕ → Fin 3 → ℝ),
      Filter.Tendsto (fun n : ℕ ↦ Nat.floor (Real.sqrt (n : ℝ))) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n : ℕ ↦
        (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) * Real.log (n : ℝ) / (n : ℝ))
        Filter.atTop (𝓝 0) ∧
      (∀ᶠ n in Filter.atTop,
        IsContinuousPiecewiseLinear (trapArraySignal n) n 2 (triangularKink trapKinks n)
          (θ₁ n) (θ₂ n) ∧
          ∀ j : Fin 2, θ₂ n j.succ - θ₂ n j.castSucc = trapJumps j / (n : ℝ)) := by
  let K : ℕ → ℕ := fun n ↦ Nat.floor (Real.sqrt (n : ℝ))
  have hK_inf : Filter.Tendsto K Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b ^ 2, fun n hn ↦ ?_⟩
    exact Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast hn))
  have hK_log : Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    have hlog_4 : Filter.Tendsto (fun n : ℕ ↦ 4 / (n : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_4
      (Filter.Eventually.of_forall fun n ↦ ?_) ?_
    · have h1 : (0 : ℝ) ≤ (K n : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ Real.log (n : ℝ) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hK_le : (K n : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hn_pos] at h1; linarith
      calc (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ)
          ≤ Real.sqrt (n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) := by
            gcongr
        _ = 4 / (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) =
                (n : ℝ) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
            have hpos4 : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
            field_simp [hn_pos.ne', hpos4]
            nlinarith [hmul]
  let θ₁ : ℕ → Fin 3 → ℝ := fun n ↦
    if hn : 6 ≤ n then Classical.choose (trapArraySignal_isContinuousPiecewiseLinear hn) else 0
  let θ₂ : ℕ → Fin 3 → ℝ := fun n ↦
    if hn : 6 ≤ n then Classical.choose
      (Classical.choose_spec (trapArraySignal_isContinuousPiecewiseLinear hn)) else 0
  have hf_ev : ∀ᶠ n in Filter.atTop,
      IsContinuousPiecewiseLinear (trapArraySignal n) n 2 (triangularKink trapKinks n)
        (θ₁ n) (θ₂ n) ∧
        ∀ j : Fin 2, θ₂ n j.succ - θ₂ n j.castSucc = trapJumps j / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    dsimp only [θ₁, θ₂]
    rw [dite_eq_left hn, dite_eq_left hn]
    exact Classical.choose_spec
      (Classical.choose_spec (trapArraySignal_isContinuousPiecewiseLinear hn))
  exact ⟨θ₁, θ₂, hK_inf, hK_log, hf_ev⟩

/-- Joint intended-domain non-vacuity and sSIC consistency on the flagship two-kink trap signal
(`trapKinks`, `trapJumps`, `trapArraySignal`) under i.i.d. Gaussian noise (`gaussianNoiseSpace`,
`gaussianNoiseMeasure σ`, `gaussianNoiseSeq`) with Section 5 exponent $\gamma = 1.01$ and
size-indexed cap $K_n = \lfloor \sqrt{n} \rfloor$. -/
theorem trap_gaussian_sSIC_consistency {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) :
    ∃ C ≥ 0, Filter.Tendsto (fun n : ℕ ↦ (gaussianNoiseMeasure σ).real {ω |
      let X := fun t ↦ trapArraySignal n t + gaussianNoiseSeq t ω
      let 𝒞 := sizeIndexedPath (allThresholdOutputs (labs plCandidateSet (linContrast X) 0 n) n)
        (Nat.floor (Real.sqrt (n : ℝ)))
      ∃ h𝒞 : 𝒞.Nonempty,
        let T_hat := sizeIndexedSSICMinimizer n (101 / 100 : ℝ) X 𝒞 h𝒞
        ∃ hcard : T_hat.card = 2, ∀ j : Fin 2,
          |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink trapKinks n j : ℝ)| ≤
            C * rBar n}) Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC_nn, hmain⟩ := sSIC_sizePath_consistency_labs (N := 2) (by decide)
    trap_popTerminates trap_popNonDegenerate trapKinks_strictMono trapKinks_mem_Ioo
    trapJumps_ne_zero hσ (by norm_num : (1 : ℝ) < 101 / 100)
  obtain ⟨θ₁, θ₂, hK_inf, hK_log, hf_ev⟩ := trap_gaussian_sizePath_setup
  exact ⟨C, hC_nn, hmain (gaussianNoiseMeasure σ) gaussianNoiseSeq (gaussianNoiseSeq_iIndepFun σ)
    (gaussianNoiseSeq_hasSubgaussianMGF σ) (gaussianNoiseSeq_integral_sq σ)
    trapArraySignal θ₁ θ₂ (fun n ↦ Nat.floor (Real.sqrt (n : ℝ))) hK_inf hK_log hf_ev⟩

/-- Joint intended-domain non-vacuity and sSIC consistency of `labsGrid` ($M = R = 2$) on the
flagship two-kink trap signal under i.i.d. Gaussian noise with Section 5 exponent $\gamma = 1.01$
and size-indexed cap $K_n = \lfloor \sqrt{n} \rfloor$. -/
theorem trap_gaussian_grid_sSIC_consistency {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) :
    ∃ C ≥ 0, Filter.Tendsto (fun n : ℕ ↦ (gaussianNoiseMeasure σ).real {ω |
      let X := fun t ↦ trapArraySignal n t + gaussianNoiseSeq t ω
      let 𝒞 := sizeIndexedPath (allThresholdOutputs
        (fun lam ↦ labsGrid plCandidateSet (linContrast X) 0 n lam 2 2) n)
        (Nat.floor (Real.sqrt (n : ℝ)))
      ∃ h𝒞 : 𝒞.Nonempty,
        let T_hat := sizeIndexedSSICMinimizer n (101 / 100 : ℝ) X 𝒞 h𝒞
        ∃ hcard : T_hat.card = 2, ∀ j : Fin 2,
          |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink trapKinks n j : ℝ)| ≤
            C * rBar n}) Filter.atTop (𝓝 1) := by
  obtain ⟨hterm, hnondeg, _⟩ := trap_gridPop_two_two
  obtain ⟨C, hC_nn, hmain⟩ := sSIC_sizePath_consistency_labsGrid (N := 2) (M := 2) (R := 2)
    (by decide) le_rfl le_rfl hterm hnondeg trapKinks_strictMono trapKinks_mem_Ioo
    trapJumps_ne_zero hσ (by norm_num : (1 : ℝ) < 101 / 100)
  obtain ⟨θ₁, θ₂, hK_inf, hK_log, hf_ev⟩ := trap_gaussian_sizePath_setup
  exact ⟨C, hC_nn, hmain (gaussianNoiseMeasure σ) gaussianNoiseSeq (gaussianNoiseSeq_iIndepFun σ)
    (gaussianNoiseSeq_hasSubgaussianMGF σ) (gaussianNoiseSeq_integral_sq σ)
    trapArraySignal θ₁ θ₂ (fun n ↦ Nat.floor (Real.sqrt (n : ℝ))) hK_inf hK_log hf_ev⟩

end GaussianMADAndJointWitness

end Papers.arxiv_2608_21122

end

end
