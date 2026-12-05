module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.SkorokhodRepresentation
public import PaperLib.Probability.RandomMeasure.CountingMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Papers.arxiv_2609_28503.FiniteDisplacements
public import Papers.arxiv_2609_28503.SpatialPrincipalValue
public import Papers.arxiv_2609_28503.UnrootingCoupling

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Unrooted Displacement Bounds, Tightness, and Joint Skorokhod Extraction

This module bridges the finite-volume unrooting coupling (`UnrootingCoupling.lean`) and the
Brascamp–Lieb / log-concave finite-volume estimates (`FiniteDisplacements.lean`) to the
thermodynamic-limit framework in Section 3.1 of Yan Ru Pei, "Uniform displacement bounds and Gibbs
limits for periodic one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean
axioms.

## Main Declarations

- `periodicEnsembleProb`: probability-measure wrapper for $\mu_N$ in
  `ProbabilityMeasure (CountingMeasure ℝ)`.
- `integral_sq_unrootedDisp_unrootingLaw_le`, `prob_abs_unrootedDisp_gt_le`,
  `integrable_exp_abs_unrootedDisp_unrootingLaw`, `integral_exp_abs_unrootedDisp_unrootingLaw_le`:
  uniform unrooted second-moment, exponential-tail, and MGF bounds.
- `unrootedMeasure_eq_matchingMeasure`: identification $\xi_N = \sum_j \delta_{y_j^{(N)}}$ in
  `CountingMeasure ℝ`.
- `isTightMeasureSet_periodicEnsembleProb_range`, `isCompact_closure_range_periodicEnsembleProb`,
  `isTightMeasureSet_prod`, `jointUnrootedLaw`, `isTightMeasureSet_range_jointUnrootedLaw`:
  vague relative compactness of $(\mu_N)$ and joint tightness of $(U_N, q^{(N)}, \xi_N)$ on
  $\mathbb{R} \times \mathbb{R}^{\mathbb{Z}} \times \mathrm{Conf}(\mathbb{R})$.
- `exists_strictMono_subseq_of_mapClusterPt`, `exists_jointSkorokhod_of_tendsto`,
  `exists_jointSkorokhod_of_mapClusterPt`: joint subsequence and clamped Skorokhod representation
  on $(\mathbb{R}, \mathrm{Leb}|_{[0,1)})$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28503

/-! ### 1. Periodic Ensemble Wrapper and Unrooted Moment Bounds -/

/-- Periodic ensemble law $\mu_N$ bundled as an element of
`ProbabilityMeasure (CountingMeasure ℝ)`. -/
def periodicEnsembleProb (a β : ℝ) (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    ProbabilityMeasure (CountingMeasure ℝ) :=
  ⟨periodicEnsembleLaw a β N, isProbabilityMeasure_periodicEnsembleLaw ha0 β hN⟩

theorem periodicEnsembleProb_def (a β : ℝ) (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    periodicEnsembleProb a β ha0 hN =
      ⟨periodicEnsembleLaw a β N, isProbabilityMeasure_periodicEnsembleLaw ha0 β hN⟩ := by rfl

@[simp, norm_cast]
theorem toMeasure_periodicEnsembleProb (a β : ℝ) (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    ((periodicEnsembleProb a β ha0 hN : ProbabilityMeasure (CountingMeasure ℝ)) :
      Measure (CountingMeasure ℝ)) = periodicEnsembleLaw a β N := by
  rw [periodicEnsembleProb_def]; rfl

/-- Uniform quadratic bound $\mathbb{E}[(q_j^{(N)})^2] \le C_a / \beta$. -/
theorem integral_sq_unrootedDisp_unrootingLaw_le {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {N : ℕ} (hN : 2 ≤ N) (j : ℤ) :
    ∫ ω, (unrootedDisp N ω j) ^ 2 ∂(unrootingLaw a β N) ≤ constC a / β :=
  integral_sq_unrootedDisp_le ha0 β (Nat.le_of_succ_le hN) j fun i ↦
    integral_sq_extendGrounded_sub_palmLaw_le ha0 ha1 hβ hN i

/-- Uniform exponential tail bound $\mathbb{P}(|q_j^{(N)}| > t) \le 2 e^{-\kappa t / \sigma}$. -/
theorem prob_abs_unrootedDisp_gt_le {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β)
    {N : ℕ} (hN : 2 ≤ N) (j : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    (unrootingLaw a β N).real {ω | t < |unrootedDisp N ω j|} ≤
      2 * Real.exp (-expTailRate * t / Real.sqrt (constC a / β)) :=
  measureReal_abs_unrootedDisp_gt_le ha0 β (Nat.le_of_succ_le hN) j fun i ↦
    prob_abs_extendGrounded_sub_gt_le_palmLaw ha0 ha1 hβ hN i ht

/-- Integrability of $e^{\kappa |q_j^{(N)}| / (2\sigma)}$ under `unrootingLaw a β N`. -/
theorem integrable_exp_abs_unrootedDisp_unrootingLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (j : ℤ) :
    Integrable (fun ω ↦ Real.exp
      (expTailRate * |unrootedDisp N ω j| / (2 * Real.sqrt (constC a / β))))
      (unrootingLaw a β N) :=
  integrable_continuous_comp_unrootedDisp ha0 β hN j
    (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).div_const _))

/-- Uniform exponential MGF bound $\mathbb{E}[e^{\kappa |q_j^{(N)}| / (2\sigma)}] \le 3$. -/
theorem integral_exp_abs_unrootedDisp_unrootingLaw_le {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {N : ℕ} (hN : 2 ≤ N) (j : ℤ) :
    ∫ ω, Real.exp (expTailRate * |unrootedDisp N ω j| / (2 * Real.sqrt (constC a / β)))
      ∂(unrootingLaw a β N) ≤ 3 := by
  have hle := integral_exp_abs_unrootedDisp_le ha0 β (Nat.le_of_succ_le hN) j
    (expTailRate / (2 * Real.sqrt (constC a / β))) fun i ↦ by
      have hi := (integral_exp_abs_extendGrounded_sub_le_palmLaw ha0 ha1 hβ hN i).2
      simpa only [← div_mul_eq_mul_div] using hi
  simpa only [div_mul_eq_mul_div] using hle

/-! ### 2. Matching Identification of `unrootedMeasure` -/

/-- Pointwise escape to infinity $|y_j^{(N)}| \to \infty$ as $|j| \to \infty$. -/
theorem tendsto_abs_unrootedPos_atTop {N : ℕ} (hN : 1 ≤ N)
    (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) :
    Tendsto (fun j : ℤ ↦ |unrootedPos N ω j|) cofinite atTop := by
  refine tendsto_atTop.mpr fun R ↦ eventually_cofinite.mpr ?_
  refine (finite_unrootedPos_mem_Ioo hN ω (max R 1)).subset fun j hj ↦ ?_
  rw [mem_ofPred_eq, mem_Ioo, ← abs_lt]
  exact not_le.mp fun h ↦ hj ((le_max_left R 1).trans h)

/-- Identification $\xi_N = \sum_{j \in \mathbb{Z}} \delta_{y_j^{(N)}}$ in `CountingMeasure ℝ`. -/
theorem unrootedMeasure_eq_matchingMeasure {N : ℕ} (hN : 1 ≤ N)
    (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) :
    unrootedMeasure N ω = matchingMeasure (unrootedPos N ω) :=
  CountingMeasure.toMeasure_injective
    ((unrootedMeasure_toMeasure_eq_sum_dirac hN ω).trans
      (matchingMeasure_toMeasure (tendsto_abs_unrootedPos_atTop hN ω)).symm)

/-! ### 3. Relative Compactness of $(\mu_N)$ and Product Tightness of $(U_N, q^{(N)}, \xi_N)$ -/

private lemma compactExhaustion_volume_eq_periodicEnsemble {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (K : CompactExhaustion ℝ) (m : ℕ) :
    ∫⁻ ξ, (ξ : Measure ℝ) (K m)
        ∂((periodicEnsembleProb a β ha0 hN : ProbabilityMeasure (CountingMeasure ℝ)) :
          Measure (CountingMeasure ℝ)) = ENNReal.ofReal (volume.real (K m)) := by
  have hm : MeasurableSet (K m) := (K.isCompact m).isClosed.measurableSet
  rw [toMeasure_periodicEnsembleProb, ← Measure.bind_apply hm
    CountingMeasure.measurable_toMeasure.aemeasurable,
    bind_periodicEnsembleLaw_eq_volume ha0 β hN, measureReal_def,
    ENNReal.ofReal_toReal (K.isCompact m).measure_lt_top.ne]

/-- Tightness of any indexed subfamily of `(periodicEnsembleProb a β ha0 _)`. -/
theorem isTightMeasureSet_periodicEnsembleProb_range {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {ι : Type*} {N_seq : ι → ℕ} (hN : ∀ i, 1 ≤ N_seq i) :
    IsTightMeasureSet
      {((P : ProbabilityMeasure (CountingMeasure ℝ)) : Measure (CountingMeasure ℝ)) |
        P ∈ Set.range (fun i ↦ periodicEnsembleProb a β ha0 (hN i))} :=
  let K := CompactExhaustion.choice ℝ
  ProbabilityTheory.isTightMeasureSet_range_of_forall_lintegral_compact_le K
    (fun i ↦ periodicEnsembleProb a β ha0 (hN i)) fun m ↦ ⟨volume.real (K m), fun i ↦
      (compactExhaustion_volume_eq_periodicEnsemble ha0 β (hN i) K m).le⟩

/-- Vague relative compactness of any indexed family `(periodicEnsembleProb a β ha0 _)`
in `ProbabilityMeasure (CountingMeasure ℝ)`. -/
theorem isCompact_closure_range_periodicEnsembleProb_of_index {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {ι : Type*} {N_seq : ι → ℕ} (hN : ∀ i, 1 ≤ N_seq i) :
    IsCompact (closure (Set.range (fun i ↦ periodicEnsembleProb a β ha0 (hN i)))) :=
  isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_periodicEnsembleProb_range ha0 β hN)

/-- Relative compactness of $(\mu_N)_{N \ge 1}$ in `ProbabilityMeasure (CountingMeasure ℝ)`. -/
theorem isCompact_closure_range_periodicEnsembleProb {a : ℝ} (ha0 : 0 < a) (β : ℝ) :
    IsCompact (closure (Set.range fun n : ℕ ↦
      periodicEnsembleProb a β ha0 (by omega : 1 ≤ n + 1))) :=
  isCompact_closure_range_periodicEnsembleProb_of_index ha0 β (N_seq := fun n ↦ n + 1)
    (fun _ ↦ by omega)

/-- Product tightness criterion: a family of measures on `α × β` with tight marginals is tight. -/
theorem isTightMeasureSet_prod {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β] [MeasurableSpace α] [MeasurableSpace β]
    [OpensMeasurableSpace α] [OpensMeasurableSpace β] {S : Set (Measure (α × β))}
    (h₁ : IsTightMeasureSet ((fun μ ↦ μ.map Prod.fst) '' S))
    (h₂ : IsTightMeasureSet ((fun μ ↦ μ.map Prod.snd) '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h₁ h₂ ⊢
  intro ε hε
  obtain ⟨K₁, hK₁, hS₁⟩ := h₁ (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨K₂, hK₂, hS₂⟩ := h₂ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, fun μ hμ ↦ ?_⟩
  have hsub : (K₁ ×ˢ K₂)ᶜ ⊆ Prod.fst ⁻¹' K₁ᶜ ∪ Prod.snd ⁻¹' K₂ᶜ := fun ⟨x, y⟩ hxy ↦ by
    rw [mem_compl_iff, mem_prod, not_and_or] at hxy
    exact hxy.imp id id
  calc μ (K₁ ×ˢ K₂)ᶜ
      ≤ μ (Prod.fst ⁻¹' K₁ᶜ ∪ Prod.snd ⁻¹' K₂ᶜ) := measure_mono hsub
    _ ≤ μ (Prod.fst ⁻¹' K₁ᶜ) + μ (Prod.snd ⁻¹' K₂ᶜ) := measure_union_le _ _
    _ = (μ.map Prod.fst) K₁ᶜ + (μ.map Prod.snd) K₂ᶜ := by
        rw [Measure.map_apply measurable_fst hK₁.isClosed.measurableSet.compl,
          Measure.map_apply measurable_snd hK₂.isClosed.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hS₁ _ ⟨μ, hμ, rfl⟩) (hS₂ _ ⟨μ, hμ, rfl⟩)
    _ = ε := ENNReal.add_halves ε

/-- Joint law of $(U_N, q^{(N)}, \xi_N)$ on `ℝ × (ℤ → ℝ) × CountingMeasure ℝ`. -/
def jointUnrootedLaw (a β : ℝ) (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    ProbabilityMeasure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ) :=
  ⟨(unrootingLaw a β N).map
    (fun ω ↦ (unrootedPhase ω, unrootedDisp N ω, unrootedMeasure N ω)),
    (Measure.isProbabilityMeasure_map_iff ((measurable_unrootedPhase N).prodMk
      ((measurable_unrootedDisp N).prodMk (measurable_unrootedMeasure hN))).aemeasurable).mpr
      (isProbabilityMeasure_unrootingLaw ha0 β hN)⟩

theorem jointUnrootedLaw_def (a β : ℝ) (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    jointUnrootedLaw a β ha0 hN = ⟨(unrootingLaw a β N).map
      (fun ω ↦ (unrootedPhase ω, unrootedDisp N ω, unrootedMeasure N ω)),
      (Measure.isProbabilityMeasure_map_iff ((measurable_unrootedPhase N).prodMk
        ((measurable_unrootedDisp N).prodMk (measurable_unrootedMeasure hN))).aemeasurable).mpr
        (isProbabilityMeasure_unrootingLaw ha0 β hN)⟩ := by rfl

@[simp, norm_cast]
theorem toMeasure_jointUnrootedLaw (a β : ℝ) (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    ((jointUnrootedLaw a β ha0 hN : ProbabilityMeasure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ)) :
      Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ)) = (unrootingLaw a β N).map
        (fun ω ↦ (unrootedPhase ω, unrootedDisp N ω, unrootedMeasure N ω)) := by
  rw [jointUnrootedLaw_def]; rfl

private lemma measurable_jointUnrootedMap {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun ω : (Fin (N - 1) → ℝ) × Fin N × ℝ ↦
      (unrootedPhase ω, unrootedDisp N ω, unrootedMeasure N ω)) :=
  (measurable_unrootedPhase N).prodMk
    ((measurable_unrootedDisp N).prodMk (measurable_unrootedMeasure hN))

private lemma map_fst_jointUnrootedLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (jointUnrootedLaw a β ha0 hN).map Prod.fst =
      (⟨uniformUnit, isProbabilityMeasure_uniformUnit⟩ : ProbabilityMeasure ℝ) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_jointUnrootedLaw,
    Measure.map_map measurable_fst (measurable_jointUnrootedMap hN)]
  exact map_unrootedPhase_unrootingLaw ha0 β hN

private lemma map_trd_jointUnrootedLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (jointUnrootedLaw a β ha0 hN).map (Prod.snd ∘ Prod.snd) = periodicEnsembleProb a β ha0 hN := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_jointUnrootedLaw, toMeasure_periodicEnsembleProb,
    Measure.map_map (measurable_snd.comp measurable_snd) (measurable_jointUnrootedMap hN)]
  exact map_unrootedMeasure_unrootingLaw ha0 β hN

private lemma isTightMeasureSet_unrootedDisp_range {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {N_seq : ℕ → ℕ} (hN : ∀ k, 2 ≤ N_seq k) :
    IsTightMeasureSet
      (Set.range fun k ↦ (unrootingLaw a β (N_seq k)).map (unrootedDisp (N_seq k))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp [hε_top]
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  set C : ℝ := constC a / β
  have hC_pos : 0 < C := div_pos (constC_pos ha0 ha1) hβ
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  let M : ℤ → ℝ := fun j ↦ Real.sqrt (C * 2 ^ (e.symm j + 1) / ε.toReal)
  have hM_sq (j : ℤ) : (M j) ^ 2 = C * 2 ^ (e.symm j + 1) / ε.toReal :=
    Real.sq_sqrt (by positivity)
  have hM_sq_pos (j : ℤ) : 0 < (M j) ^ 2 := by rw [hM_sq]; positivity
  let K : Set (ℤ → ℝ) := Set.univ.pi (fun j ↦ Icc (-M j) (M j))
  refine ⟨K, isCompact_univ_pi fun _ ↦ isCompact_Icc, ?_⟩
  rintro _ ⟨k, rfl⟩
  have _ := isProbabilityMeasure_unrootingLaw ha0 β (Nat.le_of_succ_le (hN k))
  have hcompl : Kᶜ ⊆ ⋃ j : ℤ, {f : ℤ → ℝ | f j ∉ Icc (-M j) (M j)} := fun f hf ↦ by
    simp only [K, mem_compl_iff, mem_univ_pi, not_forall] at hf
    exact mem_iUnion.mpr hf
  have hterm (j : ℤ) :
      ((unrootingLaw a β (N_seq k)).map (unrootedDisp (N_seq k))) {f | f j ∉ Icc (-M j) (M j)} ≤
        ENNReal.ofReal (ε.toReal / 2 / 2 ^ (e.symm j)) := by
    have hm : MeasurableSet {f : ℤ → ℝ | f j ∉ Icc (-M j) (M j)} :=
      (measurableSet_Icc.compl).preimage (measurable_pi_apply j)
    rw [Measure.map_apply (measurable_unrootedDisp (N_seq k)) hm]
    have hsub : (unrootedDisp (N_seq k)) ⁻¹' {f : ℤ → ℝ | f j ∉ Icc (-M j) (M j)} ⊆
        {ω | (M j) ^ 2 ≤ (unrootedDisp (N_seq k) ω j) ^ 2} := fun ω hω ↦ by
      simp only [mem_preimage, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hω ⊢
      have hMlt : M j < |unrootedDisp (N_seq k) ω j| := by
        rcases hω with hlt | hgt
        · exact lt_of_lt_of_le (lt_neg.mp hlt) (neg_le_abs _)
        · exact lt_of_lt_of_le hgt (le_abs_self _)
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mpr hMlt.le |>.trans_eq (sq_abs _)
    have hprob := measure_mono hsub (μ := unrootingLaw a β (N_seq k))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := unrootingLaw a β (N_seq k))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_continuous_comp_unrootedDisp ha0 β
        (Nat.le_of_succ_le (hN k)) j (continuous_pow 2))
      ((M j) ^ 2)
    have hint_le := integral_sq_unrootedDisp_unrootingLaw_le ha0 ha1 hβ (hN k) j
    have hreal_le : (unrootingLaw a β (N_seq k)).real
        {ω | (M j) ^ 2 ≤ (unrootedDisp (N_seq k) ω j) ^ 2} ≤
        ε.toReal / 2 / 2 ^ (e.symm j) := by
      have h1 : (M j) ^ 2 * (unrootingLaw a β (N_seq k)).real
          {ω | (M j) ^ 2 ≤ (unrootedDisp (N_seq k) ω j) ^ 2} ≤ C := hmarkov.trans hint_le
      have h2 := (le_div_iff₀' (hM_sq_pos j)).mpr h1
      refine h2.trans_eq ?_
      rw [hM_sq, pow_succ']
      field_simp [hC_pos.ne', hε_pos.ne']
    have hprob_real :
        (unrootingLaw a β (N_seq k))
          ((unrootedDisp (N_seq k)) ⁻¹' {f : ℤ → ℝ | f j ∉ Icc (-M j) (M j)}) ≤
        ENNReal.ofReal ((unrootingLaw a β (N_seq k)).real
          {ω | (M j) ^ 2 ≤ (unrootedDisp (N_seq k) ω j) ^ 2}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact hprob
    exact hprob_real.trans (ENNReal.ofReal_le_ofReal hreal_le)
  calc ((unrootingLaw a β (N_seq k)).map (unrootedDisp (N_seq k))) Kᶜ
      ≤ ((unrootingLaw a β (N_seq k)).map (unrootedDisp (N_seq k)))
          (⋃ j : ℤ, {f : ℤ → ℝ | f j ∉ Icc (-M j) (M j)}) := measure_mono hcompl
    _ ≤ ∑' j : ℤ, ((unrootingLaw a β (N_seq k)).map (unrootedDisp (N_seq k)))
          {f | f j ∉ Icc (-M j) (M j)} := measure_iUnion_le _
    _ ≤ ∑' j : ℤ, ENNReal.ofReal (ε.toReal / 2 / 2 ^ (e.symm j)) := tsum_le_tsum hterm
    _ = ∑' n : ℕ, ENNReal.ofReal (ε.toReal / 2 / 2 ^ n) := by
        rw [← e.tsum_eq]
        exact tsum_congr fun n ↦ by rw [e.symm_apply_apply]
    _ = ENNReal.ofReal (∑' n : ℕ, ε.toReal / 2 / 2 ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (summable_geometric_two' ε.toReal)).symm
    _ = ε := by rw [tsum_geometric_two', ENNReal.ofReal_toReal hε_top]

/-- Joint tightness of `jointUnrootedLaw` along any sequence `(N_seq k)` with `2 ≤ N_seq k`. -/
theorem isTightMeasureSet_range_jointUnrootedLaw {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {N_seq : ℕ → ℕ} (hN : ∀ k, 2 ≤ N_seq k) :
    IsTightMeasureSet
      {((P : ProbabilityMeasure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ)) :
          Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ)) |
        P ∈ Set.range (fun k ↦ jointUnrootedLaw a β ha0 (Nat.le_of_succ_le (hN k)))} := by
  let S : Set (Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ)) :=
    Set.range fun k ↦ (jointUnrootedLaw a β ha0 (Nat.le_of_succ_le (hN k)) :
      Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ))
  have hS_eq :
      {((P : ProbabilityMeasure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ)) :
          Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ)) |
        P ∈ Set.range (fun k ↦
          jointUnrootedLaw a β ha0 (Nat.le_of_succ_le (hN k)))} = S := by
    ext ν; simp [S]
  rw [hS_eq]
  refine isTightMeasureSet_prod ?_ (isTightMeasureSet_prod ?_ ?_)
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨Icc 0 1, isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hm :
        ((jointUnrootedLaw a β ha0 (Nat.le_of_succ_le (hN k)) :
            Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ)).map Prod.fst) (Icc (0 : ℝ) 1)ᶜ = 0 := by
      have h1 := congrArg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ)
        (map_fst_jointUnrootedLaw ha0 β (Nat.le_of_succ_le (hN k)))
      simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] at h1
      rw [h1]
      exact ae_iff.mp (ae_mem_Ico_uniformUnit.mono fun _ hu ↦ Ico_subset_Icc_self hu)
    rw [hm]
    exact bot_le
  · have himg : (fun μ : Measure ((ℤ → ℝ) × CountingMeasure ℝ) ↦ μ.map Prod.fst) ''
        ((fun μ : Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ) ↦ μ.map Prod.snd) '' S) =
        Set.range fun k ↦ (unrootingLaw a β (N_seq k)).map (unrootedDisp (N_seq k)) := by
      ext ν; simp only [S, mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
        refine ⟨k, ?_⟩
        rw [toMeasure_jointUnrootedLaw,
          Measure.map_map measurable_snd (measurable_jointUnrootedMap (Nat.le_of_succ_le (hN k))),
          Measure.map_map measurable_fst
            (measurable_snd.comp (measurable_jointUnrootedMap (Nat.le_of_succ_le (hN k))))]
        rfl
      · rintro ⟨k, rfl⟩
        refine ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, ?_⟩
        rw [toMeasure_jointUnrootedLaw,
          Measure.map_map measurable_snd (measurable_jointUnrootedMap (Nat.le_of_succ_le (hN k))),
          Measure.map_map measurable_fst
            (measurable_snd.comp (measurable_jointUnrootedMap (Nat.le_of_succ_le (hN k))))]
        rfl
    rw [himg]
    exact isTightMeasureSet_unrootedDisp_range ha0 ha1 hβ hN
  · have himg : (fun μ : Measure ((ℤ → ℝ) × CountingMeasure ℝ) ↦ μ.map Prod.snd) ''
        ((fun μ : Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ) ↦ μ.map Prod.snd) '' S) =
        {((P : ProbabilityMeasure (CountingMeasure ℝ)) : Measure (CountingMeasure ℝ)) |
          P ∈ Set.range (fun k ↦
            periodicEnsembleProb a β ha0 (Nat.le_of_succ_le (hN k)))} := by
      ext ν; simp only [S, mem_image, mem_range, mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
        refine ⟨periodicEnsembleProb a β ha0 (Nat.le_of_succ_le (hN k)), ⟨k, rfl⟩, ?_⟩
        have hm := congrArg ProbabilityMeasure.toMeasure
          (map_trd_jointUnrootedLaw ha0 β (Nat.le_of_succ_le (hN k)))
        rw [ProbabilityMeasure.toMeasure_map] at hm
        rw [Measure.map_map measurable_snd measurable_snd]
        exact hm.symm
      · rintro ⟨P, ⟨k, rfl⟩, rfl⟩
        refine ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, ?_⟩
        have hm := congrArg ProbabilityMeasure.toMeasure
          (map_trd_jointUnrootedLaw ha0 β (Nat.le_of_succ_le (hN k)))
        rw [ProbabilityMeasure.toMeasure_map] at hm
        rw [Measure.map_map measurable_snd measurable_snd]
        exact hm
    rw [himg]
    exact isTightMeasureSet_periodicEnsembleProb_range ha0 β _

/-! ### 4. Joint Subsequence Extraction and Clamped Skorokhod Representation -/

/-- Extract a strictly increasing convergent subsequence from a cluster point `MapClusterPt`. -/
theorem exists_strictMono_subseq_of_mapClusterPt {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {u : ℕ → X} {x : X} (hx : MapClusterPt x atTop u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 x)
  have hfreq (k M : ℕ) : ∃ n ≥ M, u n ∈ U k :=
    frequently_atTop.mp (mapClusterPt_iff_frequently.mp hx (U k) (hU.mem k)) M
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0 0)) fun k prev ↦
    Classical.choose (hfreq (k + 1) (prev + 1))
  have hφ_mem (k : ℕ) : u (φ k) ∈ U k := by
    cases k with
    | zero => exact (Classical.choose_spec (hfreq 0 0)).2
    | succ k => exact (Classical.choose_spec (hfreq (k + 1) (φ k + 1))).2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hfreq (k + 1) (φ k + 1))).1
  refine ⟨φ, hφ_mono, hU.toHasBasis.tendsto_right_iff.mpr fun k _ ↦ ?_⟩
  exact eventually_atTop.mpr ⟨k, fun j hj ↦ hU.antitone hj (hφ_mem j)⟩

/-- Given a convergent subsequence $\mu_{N_0(k)} \to \mu$ with $N_0(k) \to \infty$, extract a
further subsequence $N_{\mathrm{seq}}$ (with $2 \le N_{\mathrm{seq}}(k)$) and a Skorokhod
coupling on $(\mathbb{R}, \mathrm{Leb}|_{[0,1)})$ with everywhere clamped phases
$U_k(\omega), U(\omega) \in [0, 1)$. -/
theorem exists_jointSkorokhod_of_tendsto {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β)
    {N₀ : ℕ → ℕ} (hN₀ : ∀ k, 1 ≤ N₀ k) (hN₀_top : Tendsto N₀ atTop atTop)
    {μ : ProbabilityMeasure (CountingMeasure ℝ)}
    (hμ : Tendsto (fun k ↦ periodicEnsembleProb a β ha0 (hN₀ k)) atTop (𝓝 μ)) :
    ∃ (N_seq : ℕ → ℕ) (_hN_top : Tendsto N_seq atTop atTop) (hN2 : ∀ k, 2 ≤ N_seq k)
      (U_seq : ℕ → ℝ → ℝ) (q_seq : ℕ → ℤ → ℝ → ℝ) (ξ_seq : ℕ → ℝ → CountingMeasure ℝ)
      (U : ℝ → ℝ) (q : ℤ → ℝ → ℝ) (ξ : ℝ → CountingMeasure ℝ),
      let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
      (∀ k, Measurable (U_seq k)) ∧ (∀ k ω, U_seq k ω ∈ Ico (0 : ℝ) 1) ∧
      (∀ k j, Measurable (q_seq k j)) ∧ (∀ k, Measurable (ξ_seq k)) ∧
      Measurable U ∧ (∀ ω, U ω ∈ Ico (0 : ℝ) 1) ∧ (∀ j, Measurable (q j)) ∧ Measurable ξ ∧
      (∀ k, P₀.map (fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω)) =
        (jointUnrootedLaw a β ha0 (Nat.le_of_succ_le (hN2 k)) :
          Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ))) ∧
      P₀.map ξ = (μ : Measure (CountingMeasure ℝ)) ∧
      (∀ᵐ ω ∂P₀, Tendsto (fun k ↦ U_seq k ω) atTop (𝓝 (U ω))) ∧
      (∀ᵐ ω ∂P₀, ∀ j : ℤ, Tendsto (fun k ↦ q_seq k j ω) atTop (𝓝 (q j ω))) ∧
      (∀ᵐ ω ∂P₀, Tendsto (fun k ↦ ξ_seq k ω) atTop (𝓝 (ξ ω))) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hN₀_top.eventually_ge_atTop 2)
  let N₁ : ℕ → ℕ := fun k ↦ N₀ (k + k₀)
  have hN₁ : ∀ k, 2 ≤ N₁ k := fun k ↦ hk₀ (k + k₀) (Nat.le_add_left k₀ k)
  let Ps : ℕ → ProbabilityMeasure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ) :=
    fun k ↦ jointUnrootedLaw a β ha0 (Nat.le_of_succ_le (hN₁ k))
  have hcomp : IsCompact (closure (Set.range Ps)) :=
    isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_range_jointUnrootedLaw ha0 ha1 hβ hN₁)
  obtain ⟨Q, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.isSeqCompact fun k ↦ subset_closure ⟨k, rfl⟩
  let φ : ℕ → ℕ := fun k ↦ ψ k + k₀
  let N_seq : ℕ → ℕ := fun k ↦ N₀ (φ k)
  have hφ_top : Tendsto φ atTop atTop :=
    (tendsto_add_atTop_nat k₀).comp hψ_mono.tendsto_atTop
  have hN_top : Tendsto N_seq atTop atTop := hN₀_top.comp hφ_top
  have hN2 : ∀ k, 2 ≤ N_seq k := fun k ↦ hk₀ (φ k) (Nat.le_add_left k₀ _)
  have hQ_trd : Q.map (Prod.snd ∘ Prod.snd) = μ := by
    have hlim₁ : Tendsto (fun k ↦ (Ps (ψ k)).map (Prod.snd ∘ Prod.snd)) atTop
        (𝓝 (Q.map (Prod.snd ∘ Prod.snd))) :=
      ((ProbabilityMeasure.continuous_map
        (continuous_snd.comp continuous_snd)).tendsto Q).comp hψ_lim
    have hlim₂ : Tendsto (fun k ↦ (Ps (ψ k)).map (Prod.snd ∘ Prod.snd)) atTop (𝓝 μ) := by
      have heq : (fun k ↦ (Ps (ψ k)).map (Prod.snd ∘ Prod.snd)) =
          fun k ↦ periodicEnsembleProb a β ha0 (hN₀ (φ k)) := funext fun k ↦ by
        exact (map_trd_jointUnrootedLaw ha0 β (Nat.le_of_succ_le (hN₁ (ψ k)))).trans rfl
      rw [heq]
      exact hμ.comp hφ_top
    exact tendsto_nhds_unique hlim₁ hlim₂
  have hQ_fst : Q.map Prod.fst =
      (⟨uniformUnit, isProbabilityMeasure_uniformUnit⟩ : ProbabilityMeasure ℝ) := by
    have hlim₁ : Tendsto (fun k ↦ (Ps (ψ k)).map Prod.fst) atTop (𝓝 (Q.map Prod.fst)) :=
      ((ProbabilityMeasure.continuous_map continuous_fst).tendsto Q).comp hψ_lim
    have hlim₂ : Tendsto (fun k ↦ (Ps (ψ k)).map Prod.fst) atTop
        (𝓝 (⟨uniformUnit, isProbabilityMeasure_uniformUnit⟩ : ProbabilityMeasure ℝ)) := by
      have heq : (fun k ↦ (Ps (ψ k)).map Prod.fst) =
          fun _ ↦ (⟨uniformUnit, isProbabilityMeasure_uniformUnit⟩ : ProbabilityMeasure ℝ) :=
        funext fun k ↦ map_fst_jointUnrootedLaw ha0 β (Nat.le_of_succ_le (hN₁ (ψ k)))
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim₁ hlim₂
  obtain ⟨Ys, Y, hYs_meas, hY_meas, hYs_law, hY_law, hae_lim⟩ :=
    ProbabilityMeasure.exists_ae_tendsto_of_tendsto (Ps := fun k ↦ Ps (ψ k)) hψ_lim
  let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P₀ :=
    ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one
  let U_seq : ℕ → ℝ → ℝ := fun k ω ↦ if (Ys k ω).1 ∈ Ico (0 : ℝ) 1 then (Ys k ω).1 else 0
  let q_seq : ℕ → ℤ → ℝ → ℝ := fun k j ω ↦ (Ys k ω).2.1 j
  let ξ_seq : ℕ → ℝ → CountingMeasure ℝ := fun k ω ↦ (Ys k ω).2.2
  let U : ℝ → ℝ := fun ω ↦ if (Y ω).1 ∈ Ico (0 : ℝ) 1 then (Y ω).1 else 0
  let q : ℤ → ℝ → ℝ := fun j ω ↦ (Y ω).2.1 j
  let ξ : ℝ → CountingMeasure ℝ := fun ω ↦ (Y ω).2.2
  have hU_seq_meas (k : ℕ) : Measurable (U_seq k) :=
    Measurable.ite (measurableSet_Ico.preimage (measurable_fst.comp (hYs_meas k)))
      (measurable_fst.comp (hYs_meas k)) measurable_const
  have hU_meas : Measurable U :=
    Measurable.ite (measurableSet_Ico.preimage (measurable_fst.comp hY_meas))
      (measurable_fst.comp hY_meas) measurable_const
  have hU_seq_mem (k : ℕ) (ω : ℝ) : U_seq k ω ∈ Ico (0 : ℝ) 1 := by
    dsimp [U_seq]; split_ifs with h <;> [exact h; exact ⟨le_rfl, zero_lt_one⟩]
  have hU_mem (ω : ℝ) : U ω ∈ Ico (0 : ℝ) 1 := by
    dsimp [U]; split_ifs with h <;> [exact h; exact ⟨le_rfl, zero_lt_one⟩]
  have hq_seq_meas (k : ℕ) (j : ℤ) : Measurable (q_seq k j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp (hYs_meas k)))
  have hq_meas (j : ℤ) : Measurable (q j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hY_meas))
  have hξ_seq_meas (k : ℕ) : Measurable (ξ_seq k) :=
    measurable_snd.comp (measurable_snd.comp (hYs_meas k))
  have hξ_meas : Measurable ξ := measurable_snd.comp (measurable_snd.comp hY_meas)
  have hU_seq_ae (k : ℕ) : U_seq k =ᵐ[P₀] fun ω ↦ (Ys k ω).1 := by
    have hlaw : P₀.map (fun ω ↦ (Ys k ω).1) = uniformUnit := by
      rw [← Function.comp_def Prod.fst (Ys k), ← Measure.map_map measurable_fst (hYs_meas k),
        hYs_law k]
      have hm := congrArg ProbabilityMeasure.toMeasure
        (map_fst_jointUnrootedLaw ha0 β (Nat.le_of_succ_le (hN₁ (ψ k))))
      simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] at hm
      exact hm
    have hmem : ∀ᵐ ω ∂P₀, (Ys k ω).1 ∈ Ico (0 : ℝ) 1 :=
      ae_of_ae_map (measurable_fst.comp (hYs_meas k)).aemeasurable (hlaw ▸ ae_mem_Ico_uniformUnit)
    exact hmem.mono fun ω hω ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hω hnot
  have hU_ae : U =ᵐ[P₀] fun ω ↦ (Y ω).1 := by
    have hlaw : P₀.map (fun ω ↦ (Y ω).1) = uniformUnit := by
      rw [← Function.comp_def Prod.fst Y, ← Measure.map_map measurable_fst hY_meas, hY_law]
      have hm := congrArg ProbabilityMeasure.toMeasure hQ_fst
      simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] at hm
      exact hm
    have hmem : ∀ᵐ ω ∂P₀, (Y ω).1 ∈ Ico (0 : ℝ) 1 :=
      ae_of_ae_map (measurable_fst.comp hY_meas).aemeasurable (hlaw ▸ ae_mem_Ico_uniformUnit)
    exact hmem.mono fun ω hω ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hω hnot
  refine ⟨N_seq, hN_top, hN2, U_seq, q_seq, ξ_seq, U, q, ξ,
    hU_seq_meas, hU_seq_mem, hq_seq_meas, hξ_seq_meas, hU_meas, hU_mem, hq_meas, hξ_meas,
    fun k ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hae : (fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω)) =ᵐ[P₀] Ys k :=
      (hU_seq_ae k).mono fun ω hω ↦ by ext <;> [exact hω; rfl; rfl]
    exact (Measure.map_congr hae).trans (hYs_law k)
  · change P₀.map ((Prod.snd ∘ Prod.snd) ∘ Y) = (μ : Measure (CountingMeasure ℝ))
    rw [← Measure.map_map (measurable_snd.comp measurable_snd) hY_meas, hY_law]
    have hm := congrArg ProbabilityMeasure.toMeasure hQ_trd
    simp only [ProbabilityMeasure.toMeasure_map] at hm
    exact hm
  · filter_upwards [hae_lim, ae_all_iff.mpr hU_seq_ae, hU_ae] with ω hω hUk hUω
    have hfst := (continuous_fst.tendsto (Y ω)).comp hω
    rw [hUω]
    exact hfst.congr fun k ↦ (hUk k).symm
  · filter_upwards [hae_lim] with ω hω j
    exact (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).tendsto
      (Y ω)).comp hω
  · filter_upwards [hae_lim] with ω hω
    exact ((continuous_snd.comp continuous_snd).tendsto (Y ω)).comp hω

/-- Specialization of `exists_jointSkorokhod_of_tendsto` to any weak cluster point $\mu$ of
$(\mu_N)_{N \ge 1}$. -/
theorem exists_jointSkorokhod_of_mapClusterPt {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β)
    {μ : ProbabilityMeasure (CountingMeasure ℝ)}
    (hμ : MapClusterPt μ atTop
      (fun n : ℕ ↦ periodicEnsembleProb a β ha0 (by omega : 1 ≤ n + 1))) :
    ∃ (N_seq : ℕ → ℕ) (_hN_top : Tendsto N_seq atTop atTop) (hN2 : ∀ k, 2 ≤ N_seq k)
      (U_seq : ℕ → ℝ → ℝ) (q_seq : ℕ → ℤ → ℝ → ℝ) (ξ_seq : ℕ → ℝ → CountingMeasure ℝ)
      (U : ℝ → ℝ) (q : ℤ → ℝ → ℝ) (ξ : ℝ → CountingMeasure ℝ),
      let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
      (∀ k, Measurable (U_seq k)) ∧ (∀ k ω, U_seq k ω ∈ Ico (0 : ℝ) 1) ∧
      (∀ k j, Measurable (q_seq k j)) ∧ (∀ k, Measurable (ξ_seq k)) ∧
      Measurable U ∧ (∀ ω, U ω ∈ Ico (0 : ℝ) 1) ∧ (∀ j, Measurable (q j)) ∧ Measurable ξ ∧
      (∀ k, P₀.map (fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω)) =
        (jointUnrootedLaw a β ha0 (Nat.le_of_succ_le (hN2 k)) :
          Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ))) ∧
      P₀.map ξ = (μ : Measure (CountingMeasure ℝ)) ∧
      (∀ᵐ ω ∂P₀, Tendsto (fun k ↦ U_seq k ω) atTop (𝓝 (U ω))) ∧
      (∀ᵐ ω ∂P₀, ∀ j : ℤ, Tendsto (fun k ↦ q_seq k j ω) atTop (𝓝 (q j ω))) ∧
      (∀ᵐ ω ∂P₀, Tendsto (fun k ↦ ξ_seq k ω) atTop (𝓝 (ξ ω))) := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_subseq_of_mapClusterPt hμ
  exact exists_jointSkorokhod_of_tendsto ha0 ha1 hβ (N₀ := fun k ↦ φ k + 1)
    (fun _ ↦ by omega) ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop) hφ_lim

end Papers.arxiv_2609_28503
