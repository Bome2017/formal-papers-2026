module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Keslin,
   "A Proof of the Convergence a Lipschitz Upper Confidence Bound",
   arXiv:2608.03081 (V2.tex), https://arxiv.org/abs/2608.03081.
   Original paper copyright (c) 2026 Gregory Keslin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2608_03081.DesignDiscrepancy

import Mathlib.Probability.Moments.Variance

/-!
# Uniform Law of Large Numbers and Expectation Gap on Bounded Lipschitz Classes

Formalizes Lemma 1 (`\label{lemma: ulln}`, lines 139–210) and Lemma 2 (`\label{lemma: deltaGapExp}`,
lines 212–267) of Section 2 in Gregory Keslin, *"A Proof of the Convergence a Lipschitz Upper
Confidence Bound"* (`V2.tex`).

## Main declarations

* **Moment & integrability bounds**:
  `Papers.arxiv_2608_03081.integrable_sq_singleTermDiscrepancy_designRepLaw_of_bound`,
  `Papers.arxiv_2608_03081.integral_sq_singleTermDiscrepancy_designRepLaw_le`,
  `Papers.arxiv_2608_03081.integrable_singleTermDiscrepancy_designRepLaw_of_bound`.
* **Lemma 1**: `Papers.arxiv_2608_03081.supDeviationBoundedLipschitz`,
  `Papers.arxiv_2608_03081.measurable_supDeviationBoundedLipschitz`,
  `Papers.arxiv_2608_03081.uniform_lln_boundedLipschitzClass`,
  `Papers.arxiv_2608_03081.tendsto_prob_lt_supDeviationBoundedLipschitz`.
* **Lemma 2**:
  `Papers.arxiv_2608_03081.expectation_gap_boundedLipschitzClass`.
* **Source discrepancies**: None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2608_03081

/-! ### Moment and Integrability Bounds for Bounded Candidates -/

section DiscrepancyMoments

private lemma nonempty_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] : Nonempty X := by
  by_contra h; rw [not_nonempty_iff] at h
  have huniv : π Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at huniv; exact zero_ne_one huniv

private lemma measurable_prod_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℕ × α → β} (hf : ∀ m : ℕ, Measurable fun a : α ↦ f (m, a)) : Measurable f := fun s hs ↦ by
  rw [show f ⁻¹' s = ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ ((fun a : α ↦ f (m, a)) ⁻¹' s) by ext ⟨m, a⟩; simp]
  exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod (hf m hs)

private lemma integrable_fin_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (f : Fin k → Ω → ℝ) (hf : ∀ i : Fin k, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i : Fin k, f i ω) P := by
  induction k with | zero => simp | succ k ih =>
    simp_rw [Fin.sum_univ_succ]; exact (hf 0).add (ih _ fun i ↦ hf i.succ)

private lemma memLp_two_fin_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (f : Fin k → Ω → ℝ) (hf : ∀ i : Fin k, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i : Fin k, f i ω) 2 P := by
  induction k with | zero => simp | succ k ih =>
    simp_rw [Fin.sum_univ_succ]; exact (hf 0).add (ih _ fun i ↦ hf i.succ)

private lemma integral_fin_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (f : Fin k → Ω → ℝ) (hf : ∀ i : Fin k, Integrable (f i) P) :
    ∫ ω, ∑ i : Fin k, f i ω ∂P = ∑ i : Fin k, ∫ ω, f i ω ∂P := by
  induction k with | zero => simp | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    rw [integral_add (hf 0) (integrable_fin_sum P _ fun i ↦ hf i.succ), ih _ fun i ↦ hf i.succ]

private lemma measurable_inv_repSampleStd_pair {X : Type*} [MeasurableSpace X]
    {m : X → ℕ} (hm : Measurable m) :
    Measurable fun p : X × (ℕ → ℝ) ↦ (repSampleStd (m p.1) p.2)⁻¹ := by
  have h : Measurable fun q : ℕ × (ℕ → ℝ) ↦ (repSampleStd q.1 q.2)⁻¹ :=
    measurable_prod_nat fun k ↦ (measurable_repSampleStd k).inv
  exact h.comp ((hm.comp measurable_fst).prodMk measurable_snd)

private lemma measurable_singleTermDiscrepancy_pair {X : Type*} [MeasurableSpace X]
    {m : X → ℕ} (hm : Measurable m) {φ : X → ℝ} (hφ : Measurable φ) :
    Measurable fun p : X × (ℕ → ℝ) ↦ singleTermDiscrepancy (m p.1) (φ p.1) p.2 := by
  have h : Measurable fun q : ℕ × (ℝ × (ℕ → ℝ)) ↦ singleTermDiscrepancy q.1 q.2.1 q.2.2 :=
    measurable_prod_nat fun k ↦ measurable_uncurry_singleTermDiscrepancy k
  exact h.comp ((hm.comp measurable_fst).prodMk ((hφ.comp measurable_fst).prodMk measurable_snd))

private lemma integrable_of_lintegral_designRepLaw_le {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] {μ σ : X → ℝ} (hμ : Measurable μ)
    (hσ : Measurable σ) {g : X × (ℕ → ℝ) → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ p, 0 ≤ g p)
    {C : ℝ} (hbound : ∀ x : X, ∫ y, g (x, y) ∂gaussianRepMeasure μ σ x ≤ C)
    (hint_x : ∀ x : X, Integrable (fun y ↦ g (x, y)) (gaussianRepMeasure μ σ x)) :
    Integrable g (designRepLaw π μ σ) := by
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, designRepLaw_def, Measure.lintegral_compProd hg_meas.eNorm]
  have hinner : ∀ x : X, ∫⁻ y, ‖g (x, y)‖ₑ ∂gaussianRepKernel μ σ x ≤ ENNReal.ofReal C := by
    intro x; rw [gaussianRepKernel_apply_of_measurable hμ hσ,
      show (∫⁻ y, ‖g (x, y)‖ₑ ∂gaussianRepMeasure μ σ x) =
          ENNReal.ofReal (∫ y, g (x, y) ∂gaussianRepMeasure μ σ x) by
        rw [ofReal_integral_eq_lintegral_ofReal (hint_x x) (.of_forall fun y ↦ hg_nonneg (x, y))]
        exact lintegral_congr fun y ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg (x, y))]]
    exact ENNReal.ofReal_le_ofReal (hbound x)
  exact (lintegral_mono hinner).trans_lt
    (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)

private lemma integral_designRepLaw_le_of_nonneg {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] {μ σ : X → ℝ} (hμ : Measurable μ)
    (hσ : Measurable σ) {g : X × (ℕ → ℝ) → ℝ} (hg_int : Integrable g (designRepLaw π μ σ))
    (hg_nonneg : ∀ p, 0 ≤ g p) {C : ℝ}
    (hbound : ∀ x : X, ∫ y, g (x, y) ∂gaussianRepMeasure μ σ x ≤ C) :
    ∫ p, g p ∂designRepLaw π μ σ ≤ C := by
  rw [integral_designRepLaw hμ hσ hg_int, ← show ∫ _x : X, C ∂π = C by
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]]
  exact integral_mono
    (((integrable_designRepLaw_iff hμ hσ hg_int.aestronglyMeasurable).1 hg_int).2.congr
      (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg (x, y))])))
    (integrable_const C) hbound

private lemma integral_inv_sq_repSampleStd_le_of_min {X : Type*} {μ σ : X → ℝ} {x : X}
    {m : ℕ} (hm : 3 < m) {σ_min : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : σ_min ≤ σ x) :
    ∫ y, (repSampleStd m y)⁻¹ ^ 2 ∂gaussianRepMeasure μ σ x ≤ 3 / σ_min ^ 2 :=
  (integral_inv_sq_repSampleStd_le_gaussianRepMeasure hm (lt_of_lt_of_le hσ_min hσ_lo)).trans
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hσ_min)
      (pow_le_pow_left₀ hσ_min.le hσ_lo 2))

private lemma integral_inv_repSampleStd_le_two_div {X : Type*} {μ σ : X → ℝ} {x : X}
    {m : ℕ} (hm : 3 < m) {σ_min : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : σ_min ≤ σ x) :
    ∫ y, (repSampleStd m y)⁻¹ ∂gaussianRepMeasure μ σ x ≤ 2 / σ_min := by
  have hvar := variance_nonneg (repSampleStd m)⁻¹ (gaussianRepMeasure μ σ x)
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq
    (measurable_repSampleStd m).inv.aestronglyMeasurable).2
    (integrable_inv_sq_repSampleStd_gaussianRepMeasure (μ := μ) hm
      (lt_of_lt_of_le hσ_min hσ_lo)))] at hvar
  simp only [Pi.pow_apply, Pi.inv_apply] at hvar
  have hsq_le : (∫ y, (repSampleStd m y)⁻¹ ∂gaussianRepMeasure μ σ x) ^ 2 ≤ (2 / σ_min) ^ 2 :=
    (by linarith : (∫ y, (repSampleStd m y)⁻¹ ∂gaussianRepMeasure μ σ x) ^ 2 ≤
      ∫ y, (repSampleStd m y)⁻¹ ^ 2 ∂gaussianRepMeasure μ σ x).trans
      ((integral_inv_sq_repSampleStd_le_of_min hm hσ_min hσ_lo).trans
        (by rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg σ_min)))
  exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2

private lemma integral_sq_singleTermDiscrepancy_le_of_bounds {X : Type*} {μ σ : X → ℝ} {x : X}
    {m N_k : ℕ} (hm : 3 < m) (hm_le : m ≤ N_k) {σ_min : ℝ} (hσ_min : 0 < σ_min)
    (hσ_lo : σ_min ≤ σ x) {M_μ u val : ℝ} (hM_μ : |μ x| ≤ M_μ) (hu : |val| ≤ u) :
    ∫ y, singleTermDiscrepancy m val y ^ 2 ∂gaussianRepMeasure μ σ x ≤
      3 * (1 + (N_k : ℝ) * (u + M_μ) ^ 2 / σ_min ^ 2) := by
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hratio : ((m : ℝ) - 1) / ((m : ℝ) - 3) ≤ 3 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (m : ℝ) - 3)]; linarith
  have hsq_diff : (μ x - val) ^ 2 ≤ (u + M_μ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [add_le_add hM_μ hu])) 2
  have hterm : (m : ℝ) * (μ x - val) ^ 2 / σ x ^ 2 ≤ (N_k : ℝ) * (u + M_μ) ^ 2 / σ_min ^ 2 :=
    (div_le_div_of_nonneg_right
      (mul_le_mul (by exact_mod_cast hm_le) hsq_diff (sq_nonneg _) (Nat.cast_nonneg N_k))
      (sq_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hσ_min)
      (pow_le_pow_left₀ hσ_min.le hσ_lo 2))
  rw [integral_sq_singleTermDiscrepancy_gaussianRepMeasure hm (lt_of_lt_of_le hσ_min hσ_lo) val]
  exact mul_le_mul hratio (add_le_add le_rfl hterm) (by positivity) zero_le_three

/-- Square-integrability of `singleTermDiscrepancy (n k p.1) (φ p.1) p.2` under
`designRepLaw π μ σ` for bounded continuous `μ, φ` and `σ ≥ σ_min > 0`. -/
theorem integrable_sq_singleTermDiscrepancy_designRepLaw_of_bound {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] {k N_k : ℕ} {n : ℕ → X → ℕ}
    (hn_meas : Measurable (n k)) (hn_gt3 : ∀ x, 3 < n k x) (hn_le : ∀ x, n k x ≤ N_k)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x)
    {φ : X → ℝ} (hφ_cont : Continuous φ) {u : ℝ} (hu : ∀ x, |φ x| ≤ u) :
    Integrable (fun p : X × (ℕ → ℝ) ↦ singleTermDiscrepancy (n k p.1) (φ p.1) p.2 ^ 2)
      (designRepLaw π μ σ) := by
  obtain ⟨M_μ, hM_μ⟩ := (isCompact_range (continuous_abs.comp hμ_cont)).bddAbove
  exact integrable_of_lintegral_designRepLaw_le π hμ_cont.measurable hσ_cont.measurable
    ((measurable_singleTermDiscrepancy_pair hn_meas hφ_cont.measurable).pow_const 2)
    (fun _ ↦ sq_nonneg _)
    (fun x ↦ integral_sq_singleTermDiscrepancy_le_of_bounds (hn_gt3 x) (hn_le x) hσ_min
      (hσ_lo x) (hM_μ (Set.mem_range_self x)) (hu x))
    (fun x ↦ integrable_sq_singleTermDiscrepancy_gaussianRepMeasure (hn_gt3 x)
      (lt_of_lt_of_le hσ_min (hσ_lo x)) (φ x))

/-- Uniform second-moment upper bound for `singleTermDiscrepancy (n k p.1) (φ p.1) p.2` under
`designRepLaw π μ σ`. -/
theorem integral_sq_singleTermDiscrepancy_designRepLaw_le {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] {k N_k : ℕ} {n : ℕ → X → ℕ}
    (hn_meas : Measurable (n k)) (hn_gt3 : ∀ x, 3 < n k x) (hn_le : ∀ x, n k x ≤ N_k)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x)
    {φ : X → ℝ} (hφ_cont : Continuous φ) {M_μ u : ℝ}
    (hM_μ : ∀ x, |μ x| ≤ M_μ) (hu : ∀ x, |φ x| ≤ u) :
    ∫ p : X × (ℕ → ℝ), singleTermDiscrepancy (n k p.1) (φ p.1) p.2 ^ 2 ∂designRepLaw π μ σ ≤
      3 * (1 + (N_k : ℝ) * (u + M_μ) ^ 2 / σ_min ^ 2) :=
  integral_designRepLaw_le_of_nonneg π hμ_cont.measurable hσ_cont.measurable
    (integrable_sq_singleTermDiscrepancy_designRepLaw_of_bound (π := π) hn_meas hn_gt3 hn_le
      hμ_cont hσ_cont hσ_min hσ_lo hφ_cont hu)
    (fun _ ↦ sq_nonneg _)
    (fun x ↦ integral_sq_singleTermDiscrepancy_le_of_bounds (hn_gt3 x) (hn_le x) hσ_min
      (hσ_lo x) (hM_μ x) (hu x))

/-- Integrability of `singleTermDiscrepancy (n k p.1) (φ p.1) p.2` under `designRepLaw π μ σ`
for bounded continuous `μ, φ` and `σ ≥ σ_min > 0`. -/
theorem integrable_singleTermDiscrepancy_designRepLaw_of_bound {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] {k N_k : ℕ} {n : ℕ → X → ℕ}
    (hn_meas : Measurable (n k)) (hn_gt3 : ∀ x, 3 < n k x) (hn_le : ∀ x, n k x ≤ N_k)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x)
    {φ : X → ℝ} (hφ_cont : Continuous φ) {u : ℝ} (hu : ∀ x, |φ x| ≤ u) :
    Integrable (fun p : X × (ℕ → ℝ) ↦ singleTermDiscrepancy (n k p.1) (φ p.1) p.2)
      (designRepLaw π μ σ) :=
  ((memLp_two_iff_integrable_sq
    (measurable_singleTermDiscrepancy_pair hn_meas hφ_cont.measurable).aestronglyMeasurable).2
    (integrable_sq_singleTermDiscrepancy_designRepLaw_of_bound (π := π) hn_meas hn_gt3 hn_le
      hμ_cont hσ_cont hσ_min hσ_lo hφ_cont hu)).integrable one_le_two

end DiscrepancyMoments

/-! ### Lemma 1: Uniform Law of Large Numbers on $\overline{M}_\lambda^u$ -/

section UniformLLN

/-- Supremum normalized discrepancy deviation over `boundedLipschitzClass L u`:
`sup_{φ ∈ boundedLipschitzClass L u} |d^1(φ) - 𝔼[d^1(φ)]| / k` (`V2.tex` line 142). -/
def supDeviationBoundedLipschitz {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (k : ℕ) (n : ℕ → X → ℕ) (π : Measure X) (μ σ : X → ℝ) (L u : ℝ)
    (ω : Fin k → X × (ℕ → ℝ)) : ℝ :=
  sSup ((fun φ : X → ℝ ↦
    |designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ -
      ∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) φ
        ∂randomDesignRepLaw k π μ σ| / (k : ℝ)) '' boundedLipschitzClass L u)

lemma supDeviationBoundedLipschitz_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (k : ℕ) (n : ℕ → X → ℕ) (π : Measure X) (μ σ : X → ℝ) (L u : ℝ) :
    supDeviationBoundedLipschitz k n π μ σ L u = fun ω ↦ sSup ((fun φ : X → ℝ ↦
      |designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ -
        ∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) φ
          ∂randomDesignRepLaw k π μ σ| / (k : ℝ)) '' boundedLipschitzClass L u) := rfl

lemma supDeviationBoundedLipschitz_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (k : ℕ) (n : ℕ → X → ℕ) (π : Measure X) (μ σ : X → ℝ) (L u : ℝ)
    (ω : Fin k → X × (ℕ → ℝ)) :
    supDeviationBoundedLipschitz k n π μ σ L u ω = sSup ((fun φ : X → ℝ ↦
      |designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ -
        ∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) φ
          ∂randomDesignRepLaw k π μ σ| / (k : ℝ)) '' boundedLipschitzClass L u) := rfl

private def normDevAt {X : Type*} [MeasurableSpace X] (k : ℕ) (n : ℕ → X → ℕ)
    (π : Measure X) (μ σ : X → ℝ) (φ : X → ℝ) (ω : Fin k → X × (ℕ → ℝ)) : ℝ :=
  |designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ -
    ∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) φ
      ∂randomDesignRepLaw k π μ σ| / (k : ℝ)

private lemma integral_sum_inv_repSampleStd_le {X : Type*} [MeasurableSpace X]
    {π : Measure X} [IsProbabilityMeasure π] {k : ℕ} {n : ℕ → X → ℕ} {μ σ : X → ℝ} {σ_min : ℝ}
    (hn_gt3 : ∀ x, 3 < n k x) (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x)
    (hinv_int : Integrable (fun p : X × (ℕ → ℝ) ↦ (repSampleStd (n k p.1) p.2)⁻¹)
      (designRepLaw π μ σ)) :
    ∫ ω, ∑ i : Fin k, (repSampleStd (n k (ω i).1) (ω i).2)⁻¹
      ∂randomDesignRepLaw k π μ σ ≤ (k : ℝ) * (2 / σ_min) := by
  have hcoord := (iIndepFun_randomDesignRepLaw k π μ σ).2
  rw [integral_fin_sum _ _ fun i ↦ (hcoord i).integrable_fun_comp hinv_int]
  refine (Finset.sum_le_sum (g := fun _ : Fin k ↦ 2 / σ_min) fun i _ ↦ ?_).trans_eq (by simp)
  rw [← Function.comp_def (f := fun p : X × (ℕ → ℝ) ↦ (repSampleStd (n k p.1) p.2)⁻¹),
    (hcoord i).integral_comp hinv_int.aestronglyMeasurable]
  exact integral_designRepLaw_le_of_nonneg π hμ hσ hinv_int
    (fun _ ↦ inv_nonneg.2 (repSampleStd_nonneg _ _))
    (fun x ↦ integral_inv_repSampleStd_le_two_div (hn_gt3 x) hσ_min (hσ_lo x))

section PrivateHelpers

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
  {π : Measure X} [IsProbabilityMeasure π] {n : ℕ → X → ℕ} {μ σ : X → ℝ} {σ_min : ℝ}

private lemma integrable_designDiscrepancy_randomDesign_of_bound {k N_k : ℕ}
    (hn_meas : Measurable (n k)) (hn_gt3 : ∀ x, 3 < n k x) (hn_le : ∀ x, n k x ≤ N_k)
    (hμ_cont : Continuous μ) (hσ_cont : Continuous σ) (hσ_min : 0 < σ_min)
    (hσ_lo : ∀ x, σ_min ≤ σ x) {φ : X → ℝ} (hφ_cont : Continuous φ) {u : ℝ} (hu : ∀ x, |φ x| ≤ u) :
    Integrable (fun ω : Fin k → X × (ℕ → ℝ) ↦
      designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ)
      (randomDesignRepLaw k π μ σ) := by
  simp_rw [designDiscrepancy_apply]
  exact integrable_fin_sum _ _ fun i ↦
    ((iIndepFun_randomDesignRepLaw k π μ σ).2 i).integrable_fun_comp
      (integrable_singleTermDiscrepancy_designRepLaw_of_bound (π := π) hn_meas hn_gt3 hn_le
        hμ_cont hσ_cont hσ_min hσ_lo hφ_cont hu)

private lemma abs_integral_designDiscrepancy_sub_le {k N_k : ℕ}
    (hn_meas : Measurable (n k)) (hn_gt3 : ∀ x, 3 < n k x) (hn_le : ∀ x, n k x ≤ N_k)
    (hμ_cont : Continuous μ) (hσ_cont : Continuous σ) (hσ_min : 0 < σ_min)
    (hσ_lo : ∀ x, σ_min ≤ σ x) {φ₁ φ₂ : X → ℝ} (hφ₁_cont : Continuous φ₁)
    (hφ₂_cont : Continuous φ₂) {u δ : ℝ} (hu₁ : ∀ x, |φ₁ x| ≤ u) (hu₂ : ∀ x, |φ₂ x| ≤ u)
    (hδ : ∀ z : X, |φ₁ z - φ₂ z| ≤ δ) :
    |∫ ω, designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ₁
        ∂randomDesignRepLaw k π μ σ -
      ∫ ω, designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ₂
        ∂randomDesignRepLaw k π μ σ| ≤ δ * (k : ℝ) * √(N_k : ℝ) * (2 / σ_min) := by
  have _hne := nonempty_of_isProbabilityMeasure π
  have hδ_nonneg : 0 ≤ δ := (abs_nonneg _).trans (hδ (Classical.arbitrary X))
  have hint₁ := integrable_designDiscrepancy_randomDesign_of_bound (π := π) hn_meas hn_gt3
    hn_le hμ_cont hσ_cont hσ_min hσ_lo hφ₁_cont hu₁
  have hint₂ := integrable_designDiscrepancy_randomDesign_of_bound (π := π) hn_meas hn_gt3
    hn_le hμ_cont hσ_cont hσ_min hσ_lo hφ₂_cont hu₂
  rw [← integral_sub hint₁ hint₂]
  have hinv_int := integrable_of_lintegral_designRepLaw_le π hμ_cont.measurable hσ_cont.measurable
    (measurable_inv_repSampleStd_pair hn_meas) (fun _ ↦ inv_nonneg.2 (repSampleStd_nonneg _ _))
    (fun x ↦ integral_inv_repSampleStd_le_two_div (hn_gt3 x) hσ_min (hσ_lo x))
    (fun x ↦ integrable_inv_repSampleStd_gaussianRepMeasure
      (lt_trans (by decide : 2 < 3) (hn_gt3 x)) (lt_of_lt_of_le hσ_min (hσ_lo x)))
  have hsum_exp := integral_sum_inv_repSampleStd_le (π := π) hn_gt3 hμ_cont.measurable
    hσ_cont.measurable hσ_min hσ_lo hinv_int
  refine (abs_integral_le_integral_abs.trans (integral_mono (hint₁.sub hint₂).abs
    ((integrable_fin_sum _ _ fun i ↦
      ((iIndepFun_randomDesignRepLaw k π μ σ).2 i).integrable_fun_comp hinv_int).const_mul _)
    fun ω ↦ (abs_designDiscrepancy_sub_le k n _ _ hδ).trans (by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hn_le (ω i).1))) hδ_nonneg)
        (inv_nonneg.2 (repSampleStd_nonneg _ _))))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hsum_exp (by positivity)).trans_eq (by ring)

private lemma supDeviation_bddAbove_and_eq_iSup {k : ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) {L u : ℝ} :
    ∃ D : Set (X → ℝ), D.Countable ∧ D ⊆ boundedLipschitzClass L u ∧
      ∀ ω : Fin k → X × (ℕ → ℝ),
        BddAbove ((fun φ ↦ normDevAt k n π μ σ φ ω) '' boundedLipschitzClass L u) ∧
        supDeviationBoundedLipschitz k n π μ σ L u ω = ⨆ g : D, normDevAt k n π μ σ g.1 ω := by
  have _hne := nonempty_of_isProbabilityMeasure π
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := exists_countable_dense_boundedLipschitzClass (X := X) L u
  refine ⟨D, hD_cnt, hD_sub, fun ω ↦ ?_⟩
  set F : (X → ℝ) → ℝ := fun φ ↦ normDevAt k n π μ σ φ ω
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · have hS_empty : boundedLipschitzClass (X := X) L u = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun φ hφ ↦ let ⟨g, hg, _⟩ := hD_dense φ hφ 1 zero_lt_one; Set.notMem_empty g hg
    have : IsEmpty (∅ : Set (X → ℝ)) := Set.isEmpty_coe_sort.mpr rfl
    simp [F, supDeviationBoundedLipschitz, hS_empty]
  · have : Nonempty D := hD_ne.to_subtype
    obtain ⟨N_k, hn_le_k⟩ := exists_bound_replicationSchedule_at hn_lip k
    set C_ω : ℝ := (∑ i : Fin k, √(n k (ω i).1 : ℝ) / repSampleStd (n k (ω i).1) (ω i).2) +
      (k : ℝ) * √(N_k : ℝ) * (2 / σ_min)
    have hC_nonneg : 0 ≤ C_ω := add_nonneg
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (Real.sqrt_nonneg _) (repSampleStd_nonneg _ _))
      (by positivity)
    have hF_lip : ∀ {φ₁ φ₂ : X → ℝ} {δ : ℝ}, φ₁ ∈ boundedLipschitzClass L u →
        φ₂ ∈ boundedLipschitzClass L u → (∀ z : X, |φ₁ z - φ₂ z| ≤ δ) → F φ₁ ≤ F φ₂ + δ * C_ω := by
      intro φ₁ φ₂ δ hφ₁ hφ₂ hδ
      have hδ_nonneg : 0 ≤ δ := (abs_nonneg _).trans (hδ (Classical.arbitrary X))
      have hd₁ := abs_designDiscrepancy_sub_le k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) hδ
      have hd₂ := abs_integral_designDiscrepancy_sub_le (π := π)
        (measurable_replicationSchedule hn_lip k) (hn_gt3 k) hn_le_k hμ_cont hσ_cont hσ_min
        hσ_lo (continuous_of_mem_lipschitzClass hφ₁.1) (continuous_of_mem_lipschitzClass hφ₂.1)
        hφ₁.2.2 hφ₂.2.2 hδ
      set d : (X → ℝ) → ℝ := fun ψ ↦ designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ψ
      set Ed : (X → ℝ) → ℝ := fun ψ ↦ ∫ ω',
        designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) ψ ∂randomDesignRepLaw k π μ σ
      have htri : |d φ₁ - Ed φ₁| ≤ |d φ₂ - Ed φ₂| + δ * C_ω := by
        linarith [abs_sub_abs_le_abs_sub (d φ₁ - Ed φ₁) (d φ₂ - Ed φ₂),
          (congr_arg abs (by ring : (d φ₁ - Ed φ₁) - (d φ₂ - Ed φ₂) =
            (d φ₁ - d φ₂) - (Ed φ₁ - Ed φ₂))).trans_le (abs_sub _ _),
          show δ * C_ω = δ * ∑ i : Fin k, √(n k (ω i).1 : ℝ) / repSampleStd (n k (ω i).1) (ω i).2 +
            δ * (k : ℝ) * √(N_k : ℝ) * (2 / σ_min) by dsimp [C_ω]; ring]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [F, normDevAt, Nat.cast_zero, div_zero]; linarith [mul_nonneg hδ_nonneg hC_nonneg]
      · have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        dsimp [F, normDevAt]; rw [div_le_iff₀ hkR]
        calc |d φ₁ - Ed φ₁| ≤ |d φ₂ - Ed φ₂| + δ * C_ω * (k : ℝ) := by
                nlinarith [mul_nonneg hδ_nonneg hC_nonneg]
          _ = (|d φ₂ - Ed φ₂| / (k : ℝ) + δ * C_ω) * (k : ℝ) := by field_simp [hkR.ne']
    obtain ⟨G₁, hG₁_sub, hG₁_net⟩ :=
      exists_finset_net_boundedLipschitzClass (X := X) L u zero_lt_one
    have hbdd_S : BddAbove (F '' boundedLipschitzClass L u) := by
      refine ⟨G₁.sup' (let ⟨g₀, hg₀⟩ := hD_ne; let ⟨g₁, hg₁, _⟩ := hG₁_net g₀ (hD_sub hg₀)
        ⟨g₁, hg₁⟩) F + C_ω, ?_⟩
      rintro _ ⟨φ, hφ, rfl⟩; obtain ⟨g₁, hg₁, hclose⟩ := hG₁_net φ hφ
      linarith [Finset.le_sup' F hg₁,
        hF_lip hφ (hG₁_sub hg₁) fun z ↦ by simpa only [abs_sub_comm] using hclose z]
    have hbdd_D : BddAbove (Set.range fun g : D ↦ F g.1) :=
      let ⟨B, hB⟩ := hbdd_S; ⟨B, Set.forall_mem_range.mpr fun g ↦ hB ⟨g.1, hD_sub g.2, rfl⟩⟩
    refine ⟨hbdd_S, le_antisymm (csSup_le ((hD_ne.mono hD_sub).image _) ?_)
      (ciSup_le fun g ↦ le_csSup hbdd_S ⟨g.1, hD_sub g.2, rfl⟩)⟩
    rintro _ ⟨φ, hφ, rfl⟩; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨g, hgD, hg_close⟩ := hD_dense φ hφ (ε / (C_ω + 1)) (div_pos hε (by linarith))
    have hmul : (ε / (C_ω + 1)) * C_ω ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < C_ω + 1)]; nlinarith
    have h1 := hF_lip hφ (hD_sub hgD) fun z ↦ by simpa only [abs_sub_comm] using hg_close z
    have h2 := le_ciSup hbdd_D ⟨g, hgD⟩
    dsimp only [F, normDevAt] at *
    linarith

end PrivateHelpers

/-- Measurability of `supDeviationBoundedLipschitz k n π μ σ L u` on a compact Borel
pseudometric space `X`. -/
@[fun_prop]
lemma measurable_supDeviationBoundedLipschitz {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {k : ℕ} {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) (L u : ℝ) :
    Measurable (supDeviationBoundedLipschitz k n π μ σ L u) := by
  obtain ⟨D, hD_cnt, hD_sub, hD_eq⟩ := supDeviation_bddAbove_and_eq_iSup (π := π) (k := k)
    hn_lip hn_gt3 hμ_cont hσ_cont hσ_min hσ_lo (L := L) (u := u)
  have : Countable D := hD_cnt.to_subtype
  rw [show supDeviationBoundedLipschitz k n π μ σ L u = fun ω ↦ ⨆ g : D, normDevAt k n π μ σ g.1 ω
    from funext fun ω ↦ (hD_eq ω).2]
  exact Measurable.iSup fun g ↦ ((continuous_abs.measurable.comp
    (((measurable_designDiscrepancy (measurable_replicationSchedule hn_lip k)
      (continuous_of_mem_lipschitzClass (hD_sub g.2).1).measurable).comp
        ((measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)))).sub
      measurable_const)).div_const _)

/-- Equivalence between `ε < supDeviationBoundedLipschitz ... ω` and existence of a witnessing
function `φ ∈ boundedLipschitzClass L u` when `0 ≤ L` and `0 ≤ u`. -/
theorem mem_setOf_lt_supDeviationBoundedLipschitz_iff {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {k : ℕ} {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x)
    {L u ε : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) (ω : Fin k → X × (ℕ → ℝ)) :
    ε < supDeviationBoundedLipschitz k n π μ σ L u ω ↔
      ∃ φ ∈ boundedLipschitzClass L u,
        ε < |designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ -
          ∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) φ
            ∂randomDesignRepLaw k π μ σ| / (k : ℝ) := by
  obtain ⟨_, _, _, hD_eq⟩ := supDeviation_bddAbove_and_eq_iSup (π := π) (k := k) hn_lip hn_gt3
    hμ_cont hσ_cont hσ_min hσ_lo (L := L) (u := u)
  change ε < sSup ((fun φ ↦ normDevAt k n π μ σ φ ω) '' boundedLipschitzClass L u) ↔ _
  rw [lt_csSup_iff (hD_eq ω).1 ((boundedLipschitzClass_nonempty_iff (X := X).mpr ⟨hL, hu⟩).image _)]
  simp only [Set.mem_image, exists_exists_and_eq_and]; rfl

private lemma variance_designRepLaw_le_of_sq_le {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] {μ σ : X → ℝ} (hμ : Measurable μ)
    (hσ : Measurable σ) {f : X × (ℕ → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_sq : Integrable (fun p ↦ f p ^ 2) (designRepLaw π μ σ)) {V : ℝ}
    (hbound : ∀ x : X, ∫ y, f (x, y) ^ 2 ∂gaussianRepMeasure μ σ x ≤ V) :
    Var[f; designRepLaw π μ σ] ≤ V := by
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 hf_sq)]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_; simp only [Pi.pow_apply]
  exact integral_designRepLaw_le_of_nonneg π hμ hσ hf_sq (fun _ ↦ sq_nonneg _) hbound

private lemma chebyshev_sum_randomDesign_ge_le {X : Type*} [MeasurableSpace X]
    (k : ℕ) (hk : 0 < k) (π : Measure X) [IsProbabilityMeasure π] (μ σ : X → ℝ)
    {f : X × (ℕ → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_sq : Integrable (fun p ↦ f p ^ 2) (designRepLaw π μ σ))
    {V c : ℝ} (hV : Var[f; designRepLaw π μ σ] ≤ V) (hc : 0 < c) :
    (randomDesignRepLaw k π μ σ).real {ω : Fin k → X × (ℕ → ℝ) |
      c ≤ |(∑ i : Fin k, f (ω i)) -
        ∫ ω', ∑ i : Fin k, f (ω' i) ∂randomDesignRepLaw k π μ σ|} ≤ (k : ℝ) * V / c ^ 2 := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hf_mem := (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 hf_sq
  have hS_mem := memLp_two_fin_sum (randomDesignRepLaw k π μ σ)
    (fun i : Fin k ↦ fun ω : Fin k → X × (ℕ → ℝ) ↦ f (ω i)) fun i ↦
      (memLp_two_iff_integrable_sq ((hf_meas.comp (measurable_pi_apply i)).aestronglyMeasurable)).2
        (((iIndepFun_randomDesignRepLaw k π μ σ).2 i).integrable_fun_comp hf_sq)
  have hS_var :
      Var[fun ω : Fin k → X × (ℕ → ℝ) ↦ ∑ i : Fin k, f (ω i); randomDesignRepLaw k π μ σ] ≤
        (k : ℝ) * V := by
    rw [← show (∑ _i : Fin k, fun ω : Fin k → X × (ℕ → ℝ) ↦ f (ω _i)) =
        fun ω ↦ ∑ i : Fin k, f (ω i) from funext fun ω ↦ Finset.sum_apply ω Finset.univ _,
      randomDesignRepLaw_def, variance_sum_pi (fun _ ↦ hf_mem)]
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_left hV hkR.le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hS_mem hc)
  rw [← measureReal_def,
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hreal
  exact hreal.trans (div_le_div_of_nonneg_right hS_var (sq_nonneg _))

section PrivateProbBounds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {π : Measure X} [IsProbabilityMeasure π] {k : ℕ} {n : ℕ → X → ℕ} {μ σ : X → ℝ} {σ_min : ℝ}

private lemma prob_invRepSampleStd_avg_gt_le (hk : 0 < k)
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x) :
    (randomDesignRepLaw k π μ σ).real {ω : Fin k → X × (ℕ → ℝ) |
      3 / σ_min < (1 / (k : ℝ)) * ∑ i : Fin k, (repSampleStd (n k (ω i).1) (ω i).2)⁻¹} ≤
      3 / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hf_meas := measurable_inv_repSampleStd_pair (measurable_replicationSchedule hn_lip k)
  have hf_sq := integrable_of_lintegral_designRepLaw_le π hμ_cont.measurable hσ_cont.measurable
    (hf_meas.pow_const 2) (fun _ ↦ sq_nonneg _)
    (fun x ↦ integral_inv_sq_repSampleStd_le_of_min (hn_gt3 k x) hσ_min (hσ_lo x))
    (fun x ↦ by
      change Integrable (fun y ↦ (repSampleStd (n k x) y)⁻¹ ^ 2) (gaussianRepMeasure μ σ x)
      exact integrable_inv_sq_repSampleStd_gaussianRepMeasure (hn_gt3 k x)
        (lt_of_lt_of_le hσ_min (hσ_lo x)))
  have hS_exp := integral_sum_inv_repSampleStd_le (π := π) (hn_gt3 k) hμ_cont.measurable
    hσ_cont.measurable hσ_min hσ_lo
    (((memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 hf_sq).integrable one_le_two)
  have hvar := variance_designRepLaw_le_of_sq_le π hμ_cont.measurable hσ_cont.measurable hf_meas
    hf_sq (fun x ↦ integral_inv_sq_repSampleStd_le_of_min (hn_gt3 k x) hσ_min (hσ_lo x))
  have hsub : {ω : Fin k → X × (ℕ → ℝ) | 3 / σ_min <
      (1 / (k : ℝ)) * ∑ i : Fin k, (repSampleStd (n k (ω i).1) (ω i).2)⁻¹} ⊆
      {ω : Fin k → X × (ℕ → ℝ) | (k : ℝ) / σ_min ≤
        |(∑ i : Fin k, (repSampleStd (n k (ω i).1) (ω i).2)⁻¹) -
          ∫ ω', ∑ i : Fin k, (repSampleStd (n k (ω' i).1) (ω' i).2)⁻¹
            ∂randomDesignRepLaw k π μ σ|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    set S : ℝ := ∑ i : Fin k, (repSampleStd (n k (ω i).1) (ω i).2)⁻¹
    have h1 : 3 * (k : ℝ) / σ_min < S := by
      rw [div_lt_iff₀ hσ_min] at hω ⊢
      linarith [mul_lt_mul_of_pos_right hω hkR,
        show (1 / (k : ℝ)) * S * σ_min * (k : ℝ) = S * σ_min by field_simp [hkR.ne']]
    linarith [hS_exp, le_abs_self (S - ∫ ω', ∑ i : Fin k,
      (repSampleStd (n k (ω' i).1) (ω' i).2)⁻¹ ∂randomDesignRepLaw k π μ σ),
      show 2 * (k : ℝ) / σ_min = (k : ℝ) * (2 / σ_min) by ring,
      show 3 * (k : ℝ) / σ_min = 2 * (k : ℝ) / σ_min + (k : ℝ) / σ_min by ring]
  refine (measureReal_mono hsub).trans
    ((chebyshev_sum_randomDesign_ge_le k hk π μ σ hf_meas hf_sq hvar (c := (k : ℝ) / σ_min)
      (by positivity)).trans_eq ?_)
  rw [div_eq_div_iff (by positivity) hkR.ne']; ring

private lemma prob_designDiscrepancy_dev_gt_le [CompactSpace X] {N : ℕ} (hk : 0 < k)
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) (hn_le : ∀ k x, n k x ≤ N)
    (hμ_cont : Continuous μ) (hσ_cont : Continuous σ) (hσ_min : 0 < σ_min)
    (hσ_lo : ∀ x, σ_min ≤ σ x) {g : X → ℝ} (hg_cont : Continuous g) {M_μ u η : ℝ}
    (hM_μ : ∀ x, |μ x| ≤ M_μ) (hu : ∀ x, |g x| ≤ u) (hη : 0 < η) :
    (randomDesignRepLaw k π μ σ).real {ω | η < normDevAt k n π μ σ g ω} ≤
      (3 * (1 + (N : ℝ) * (u + M_μ) ^ 2 / σ_min ^ 2)) / ((k : ℝ) * η ^ 2) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hn_meas := measurable_replicationSchedule hn_lip k
  have hf_meas := measurable_singleTermDiscrepancy_pair hn_meas hg_cont.measurable
  have hf_sq := integrable_sq_singleTermDiscrepancy_designRepLaw_of_bound (π := π) hn_meas
    (hn_gt3 k) (hn_le k) hμ_cont hσ_cont hσ_min hσ_lo hg_cont hu
  have hf_var := variance_designRepLaw_le_of_sq_le π hμ_cont.measurable hσ_cont.measurable hf_meas
    hf_sq (fun x ↦ integral_sq_singleTermDiscrepancy_le_of_bounds (hn_gt3 k x) (hn_le k x) hσ_min
      (hσ_lo x) (hM_μ x) (hu x))
  have hsub : {ω | η < normDevAt k n π μ σ g ω} ⊆ {ω : Fin k → X × (ℕ → ℝ) | (k : ℝ) * η ≤
      |(∑ i : Fin k, singleTermDiscrepancy (n k (ω i).1) (g (ω i).1) (ω i).2) -
        ∫ ω', ∑ i : Fin k, singleTermDiscrepancy (n k (ω' i).1) (g (ω' i).1) (ω' i).2
          ∂randomDesignRepLaw k π μ σ|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, normDevAt, designDiscrepancy_apply] at hω ⊢
    rw [lt_div_iff₀ hkR] at hω; linarith
  refine (measureReal_mono hsub).trans ((chebyshev_sum_randomDesign_ge_le k hk π μ σ hf_meas
    hf_sq hf_var (by positivity)).trans_eq ?_)
  field_simp [hkR.ne', hη.ne']

end PrivateProbBounds

private lemma uniform_lln_event_subset_union {X : Type*} [PseudoMetricSpace X]
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N) {n : ℕ → X → ℕ} (hn_le : ∀ k x, n k x ≤ N)
    {σ_min L u ε : ℝ} (hσ_min : 0 < σ_min) (hε : 0 < ε) {E_φ : (X → ℝ) → ℝ}
    {G : Finset (X → ℝ)}
    (hG_net : ∀ φ ∈ boundedLipschitzClass L u,
      ∃ g ∈ G, ∀ z : X, |g z - φ z| ≤ (ε / 3) * σ_min / (3 * (N : ℝ)))
    (hE_lip : ∀ {φ g : X → ℝ}, φ ∈ boundedLipschitzClass L u → g ∈ G →
      (∀ z : X, |g z - φ z| ≤ (ε / 3) * σ_min / (3 * (N : ℝ))) →
      |E_φ g - E_φ φ| / (k : ℝ) ≤ ε / 3) :
    {ω : Fin k → X × (ℕ → ℝ) | ∃ φ ∈ boundedLipschitzClass L u,
      ε < |designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ - E_φ φ| / (k : ℝ)} ⊆
      {ω | 3 / σ_min < (1 / (k : ℝ)) * ∑ i : Fin k, (repSampleStd (n k (ω i).1) (ω i).2)⁻¹} ∪
      ⋃ g ∈ G, {ω | ε / 3 <
        |designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) g - E_φ g| / (k : ℝ)} := by
  intro ω hω
  by_cases hA : (1 / (k : ℝ)) * ∑ i : Fin k, (repSampleStd (n k (ω i).1) (ω i).2)⁻¹ ≤ 3 / σ_min
  · right; simp only [Set.mem_iUnion, exists_prop]
    by_contra hnot; push Not at hnot; rcases hω with ⟨φ, hφ, hφ_gt⟩
    obtain ⟨g, hgG, hg_close⟩ := hG_net φ hφ
    have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk; have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsqrtN : √(N : ℝ) ≤ N :=
      (Real.sqrt_le_sqrt (by nlinarith : (N : ℝ) ≤ (N : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq (Nat.cast_nonneg N))
    set δ : ℝ := (ε / 3) * σ_min / (3 * (N : ℝ))
    set S_ω : ℝ := ∑ i : Fin k, (repSampleStd (n k (ω i).1) (ω i).2)⁻¹
    set d : (X → ℝ) → ℝ := fun ψ ↦ designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ψ
    have hd1 : |d φ - d g| / (k : ℝ) ≤ ε / 3 := by
      have habs := abs_designDiscrepancy_sub_le k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
        (φ₁ := φ) (φ₂ := g) (fun z ↦ by simpa only [abs_sub_comm] using hg_close z)
      rw [div_le_iff₀ hkR]
      calc |d φ - d g|
          ≤ δ * ((N : ℝ) * S_ω) := habs.trans (mul_le_mul_of_nonneg_left (by
              dsimp [S_ω]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right
                ((Real.sqrt_le_sqrt (Nat.cast_le.mpr (hn_le k (ω i).1))).trans hsqrtN)
                (inv_nonneg.2 (repSampleStd_nonneg _ _))) (by positivity))
        _ = (δ * (N : ℝ) * ((1 / (k : ℝ)) * S_ω)) * (k : ℝ) := by field_simp [hkR.ne']
        _ ≤ (δ * (N : ℝ) * (3 / σ_min)) * (k : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by positivity)) hkR.le
        _ = (ε / 3) * (k : ℝ) := by dsimp [δ]; field_simp [hNR_pos.ne', hσ_min.ne']
    have hd2 := hE_lip hφ hgG hg_close
    have hd_mid : |d g - E_φ g| / (k : ℝ) ≤ ε / 3 :=
      not_lt.mp (by simpa only [Set.mem_ofPred_eq] using hnot g hgG)
    rw [div_le_iff₀ hkR] at hd1 hd2 hd_mid; rw [lt_div_iff₀ hkR] at hφ_gt
    linarith [show |d φ - E_φ φ| ≤ |d φ - d g| + |d g - E_φ g| + |E_φ g - E_φ φ| by
      have h1 := abs_add_le (d φ - d g) (d g - E_φ φ)
      have h2 := abs_add_le (d g - E_φ g) (E_φ g - E_φ φ); simp only [sub_add_sub_cancel] at *
      linarith]
  · exact Or.inl (not_le.mp hA)

/-- **Lemma 1 (`\label{lemma: ulln}`, `V2.tex` lines 139–210)**: Uniform Law of Large Numbers for
normalized design discrepancy `d^1(φ) / k` over `boundedLipschitzClass L u` when `n k x ≤ N`. -/
theorem uniform_lln_boundedLipschitzClass {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {N : ℕ} (hn_le : ∀ k x, n k x ≤ N)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x)
    {L u ε : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) (hε : 0 < ε) :
    Tendsto (fun k ↦ (randomDesignRepLaw k π μ σ).real
      {ω | ∃ φ ∈ boundedLipschitzClass L u,
        ε < |designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ -
          ∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) φ
            ∂randomDesignRepLaw k π μ σ| / (k : ℝ)})
      atTop (𝓝 0) := by
  have _hne := nonempty_of_isProbabilityMeasure π
  have _hne_class := boundedLipschitzClass_nonempty_iff (X := X).mpr ⟨hL, hu⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (lt_trans (by decide : 0 < 3)
    (hn_gt3 0 (Classical.arbitrary X))) (hn_le 0 (Classical.arbitrary X))
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  obtain ⟨M_μ, hM_μ_range⟩ := (isCompact_range (continuous_abs.comp hμ_cont)).bddAbove
  have hM_μ : ∀ x : X, |μ x| ≤ M_μ := fun x ↦ hM_μ_range (Set.mem_range_self x)
  obtain ⟨G, hG_sub, hG_net⟩ := exists_finset_net_boundedLipschitzClass (X := X) L u
    (by positivity : 0 < (ε / 3) * σ_min / (3 * (N : ℝ)))
  set C_g : ℝ := 3 * (1 + (N : ℝ) * (u + M_μ) ^ 2 / σ_min ^ 2)
  set C_tot : ℝ := 3 + (G.card : ℝ) * C_g / (ε / 3) ^ 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun k : ℕ ↦ C_tot / (k : ℝ)) atTop (𝓝 0))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set Ed : (X → ℝ) → ℝ := fun ψ ↦
    ∫ ω', designDiscrepancy k n (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) ψ ∂randomDesignRepLaw k π μ σ
  have hE_lip : ∀ {φ g : X → ℝ}, φ ∈ boundedLipschitzClass L u → g ∈ G →
      (∀ z : X, |g z - φ z| ≤ (ε / 3) * σ_min / (3 * (N : ℝ))) →
      |Ed g - Ed φ| / (k : ℝ) ≤ ε / 3 := by
    intro φ g hφ hgG hg_close
    have habs := abs_integral_designDiscrepancy_sub_le (π := π)
      (measurable_replicationSchedule hn_lip k) (hn_gt3 k) (hn_le k) hμ_cont hσ_cont hσ_min hσ_lo
      (continuous_of_mem_lipschitzClass (hG_sub hgG).1) (continuous_of_mem_lipschitzClass hφ.1)
      (hG_sub hgG).2.2 hφ.2.2 hg_close
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
    have hsqrtN : √(N : ℝ) ≤ N :=
      (Real.sqrt_le_sqrt (by nlinarith : (N : ℝ) ≤ (N : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq (Nat.cast_nonneg N))
    rw [div_le_iff₀ hkR]
    calc |Ed g - Ed φ|
        ≤ ((ε / 3) * σ_min / (3 * (N : ℝ)) * (k : ℝ)) * (√(N : ℝ) * (2 / σ_min)) := by
            convert habs using 1; ring
      _ ≤ ((ε / 3) * σ_min / (3 * (N : ℝ)) * (k : ℝ)) * ((N : ℝ) * (3 / σ_min)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsqrtN (div_le_div_of_nonneg_right (by norm_num)
              hσ_min.le) (by positivity) (Nat.cast_nonneg N)) (by positivity)
      _ = (ε / 3) * (k : ℝ) := by field_simp [hNR_pos.ne', hσ_min.ne']
  have hsub := uniform_lln_event_subset_union hk hN_pos hn_le hσ_min hε hG_net hE_lip
  have hA := prob_invRepSampleStd_avg_gt_le (π := π) hk hn_lip hn_gt3 hμ_cont hσ_cont hσ_min hσ_lo
  calc (randomDesignRepLaw k π μ σ).real {ω | ∃ φ ∈ boundedLipschitzClass L u,
          ε < |designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ - Ed φ| / (k : ℝ)}
      ≤ 3 / (k : ℝ) + ∑ g ∈ G, (randomDesignRepLaw k π μ σ).real
          {ω | ε / 3 < normDevAt k n π μ σ g ω} := (measureReal_mono hsub).trans
            ((measureReal_union_le _ _).trans (add_le_add hA (measureReal_biUnion_finset_le G _)))
    _ ≤ 3 / (k : ℝ) + ∑ _g ∈ G, (C_g / ((k : ℝ) * (ε / 3) ^ 2)) :=
          add_le_add le_rfl (Finset.sum_le_sum fun g hg ↦ prob_designDiscrepancy_dev_gt_le
            (π := π) hk hn_lip hn_gt3 hn_le hμ_cont hσ_cont hσ_min hσ_lo
            (continuous_of_mem_lipschitzClass (hG_sub hg).1) hM_μ (hG_sub hg).2.2 (by positivity))
    _ = C_tot / (k : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, C_tot]; field_simp [hkR.ne', hε.ne']

/-- Corollary of Lemma 1 (`\label{lemma: ulln}`, `V2.tex` line 142) for
`supDeviationBoundedLipschitz`. -/
theorem tendsto_prob_lt_supDeviationBoundedLipschitz {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x) {N : ℕ} (hn_le : ∀ k x, n k x ≤ N)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x)
    {L u ε : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) (hε : 0 < ε) :
    Tendsto (fun k ↦ (randomDesignRepLaw k π μ σ).real
      {ω | ε < supDeviationBoundedLipschitz k n π μ σ L u ω}) atTop (𝓝 0) := by
  convert uniform_lln_boundedLipschitzClass hn_lip hn_gt3 hn_le hμ_cont hσ_cont hσ_min hσ_lo
    hL hu hε using 3
  · ext ω; exact mem_setOf_lt_supDeviationBoundedLipschitz_iff (π := π) hn_lip hn_gt3 hμ_cont
      hσ_cont hσ_min hσ_lo hL hu ω
  · infer_instance

end UniformLLN

/-! ### Lemma 2: Expectation Gap on $\overline{M}_\lambda^u$ -/

section ExpectationGap

private lemma integrable_inner_singleTermDiscrepancy {X : Type*} [MeasurableSpace X]
    {π : Measure X} [IsProbabilityMeasure π] {k : ℕ} {n : ℕ → X → ℕ} {μ σ ψ : X → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ)
    (hint : Integrable (fun p : X × (ℕ → ℝ) ↦ singleTermDiscrepancy (n k p.1) (ψ p.1) p.2)
      (designRepLaw π μ σ)) :
    Integrable (fun x ↦ ∫ y, singleTermDiscrepancy (n k x) (ψ x) y ∂gaussianRepMeasure μ σ x) π :=
  (((integrable_designRepLaw_iff hμ hσ hint.aestronglyMeasurable).1 hint).2).congr
    (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (singleTermDiscrepancy_nonneg _ _ _)]))

/-- **Lemma 2 (`\label{lemma: deltaGapExp}`, `V2.tex` lines 212–267)**: uniform positive
expectation gap on `boundedLipschitzClass L u` when `∫ x, |φ x - μ x| ∂π ≥ η₀ > 0`. -/
theorem expectation_gap_boundedLipschitzClass {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {n : ℕ → X → ℕ}
    (hn_lip : ∃ L_n : ℝ, ∀ k (x x' : X), (n k x : ℝ) - (n k x' : ℝ) ≤ L_n * dist x x')
    (hn_gt3 : ∀ k x, 3 < n k x)
    {μ σ : X → ℝ} (hμ_cont : Continuous μ) (hσ_cont : Continuous σ)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lo : ∀ x, σ_min ≤ σ x)
    (hσ_hi : ∀ x, σ x ≤ σ_max)
    {L u η₀ : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) (hη₀ : 0 < η₀)
    (hsep : ∀ φ ∈ boundedLipschitzClass L u, η₀ ≤ ∫ x, |φ x - μ x| ∂π) :
    ∃ δ > 0, ∀ k : ℕ, 0 < k → ∀ φ ∈ boundedLipschitzClass L u,
      δ + (∫ ω, designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ
        ∂randomDesignRepLaw k π μ σ) / (k : ℝ) ≤
      (∫ ω, designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ
        ∂randomDesignRepLaw k π μ σ) / (k : ℝ) := by
  have _hne := nonempty_of_isProbabilityMeasure π
  obtain ⟨φ₀, hφ₀⟩ := boundedLipschitzClass_nonempty_iff (X := X).mpr ⟨hL, hu⟩
  obtain ⟨M_μ, hM_μ_range⟩ := (isCompact_range (continuous_abs.comp hμ_cont)).bddAbove
  have hM_μ : ∀ x : X, |μ x| ≤ M_μ := fun x ↦ hM_μ_range (Set.mem_range_self x)
  set B : ℝ := u + M_μ; set ε : ℝ := min (η₀ / 2) (η₀ / (2 * (B + 1)))
  have hB_nonneg : 0 ≤ B := add_nonneg hu ((abs_nonneg _).trans (hM_μ (Classical.arbitrary X)))
  have hε_pos : 0 < ε := lt_min (half_pos hη₀) (by positivity)
  have hε_mul_le : ε * (B + 1) ≤ η₀ / 2 := by
    have h1 := min_le_right (η₀ / 2) (η₀ / (2 * (B + 1)))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hσ_max_pos : 0 < σ_max := lt_of_lt_of_le
    (lt_of_lt_of_le hσ_min (hσ_lo (Classical.arbitrary X))) (hσ_hi (Classical.arbitrary X))
  have hgap_pos : 0 < stdGaussianAbsGap (2 * ε / σ_max) := stdGaussianAbsGap_pos (by positivity)
  refine ⟨stdGaussianAbsGap (2 * ε / σ_max) * ε, mul_pos hgap_pos hε_pos, fun k hk φ hφ ↦ ?_⟩
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hφ_cont : Continuous φ := continuous_of_mem_lipschitzClass hφ.1
  let E_φ : Set X := {x : X | ε < |φ x - μ x|}
  have hE_meas : MeasurableSet E_φ :=
    (isOpen_lt continuous_const (continuous_abs.comp (hφ_cont.sub hμ_cont))).measurableSet
  have hint_abs : Integrable (fun x : X ↦ |φ x - μ x|) π := (integrable_const B).mono'
    (continuous_abs.comp (hφ_cont.sub hμ_cont)).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (add_le_add (hφ.2.2 x) (hM_μ x)))
  have hE_le : ∫ x in E_φ, |φ x - μ x| ∂π ≤ B * π.real E_φ :=
    (setIntegral_mono_on hint_abs.integrableOn (integrable_const B).integrableOn hE_meas
      fun x _ ↦ (abs_sub _ _).trans (add_le_add (hφ.2.2 x) (hM_μ x))).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have hEc_le : ∫ x in E_φᶜ, |φ x - μ x| ∂π ≤ ε :=
    (setIntegral_mono_on hint_abs.integrableOn (integrable_const ε).integrableOn hE_meas.compl
      fun x hx ↦ not_lt.mp hx).trans (by
      have h1 : π.real E_φᶜ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq
        (by rw [measureReal_def, measure_univ, ENNReal.toReal_one])
      rw [setIntegral_const, smul_eq_mul, mul_comm]; nlinarith)
  have hE_mass : ε ≤ π.real E_φ := by
    have h1 : η₀ ≤ B * π.real E_φ + ε := by
      linarith [(integral_add_compl hE_meas hint_abs).symm, hsep φ hφ, hsep φ₀ hφ₀]
    have : 0 ≤ π.real E_φ := measureReal_nonneg
    nlinarith [le_trans hε_mul_le (by linarith [min_le_left (η₀ / 2) (η₀ / (2 * (B + 1)))] :
      η₀ / 2 ≤ (B + 1) * π.real E_φ)]
  obtain ⟨N_k, hn_le_k⟩ := exists_bound_replicationSchedule_at hn_lip k
  have hn_meas := measurable_replicationSchedule hn_lip k
  have hint_φ := integrable_singleTermDiscrepancy_designRepLaw_of_bound (π := π) hn_meas (hn_gt3 k)
    hn_le_k hμ_cont hσ_cont hσ_min hσ_lo hφ_cont hφ.2.2
  have hint_μ := integrable_singleTermDiscrepancy_designRepLaw_of_bound (π := π) hn_meas (hn_gt3 k)
    hn_le_k hμ_cont hσ_cont hσ_min hσ_lo hμ_cont hM_μ
  let g_φ : X → ℝ := fun x ↦ ∫ y, singleTermDiscrepancy (n k x) (φ x) y ∂gaussianRepMeasure μ σ x
  let g_μ : X → ℝ := fun x ↦ ∫ y, singleTermDiscrepancy (n k x) (μ x) y ∂gaussianRepMeasure μ σ x
  have hg_φ_int :=
    integrable_inner_singleTermDiscrepancy hμ_cont.measurable hσ_cont.measurable hint_φ
  have hg_μ_int :=
    integrable_inner_singleTermDiscrepancy hμ_cont.measurable hσ_cont.measurable hint_μ
  have hset_ge := setIntegral_ge_of_const_le_real hE_meas (measure_ne_top π E_φ)
    (c := stdGaussianAbsGap (2 * ε / σ_max)) (fun x hx ↦ by
      have hx' : ε ≤ |μ x - φ x| := by rw [abs_sub_comm]; exact le_of_lt hx
      simp only [Pi.sub_apply]
      linarith [stdGaussianAbsGap_add_integral_singleTermDiscrepancy_le (μ := μ) (σ := σ) (x := x)
        (hn_gt3 k x) (lt_of_lt_of_le hσ_min (hσ_lo x)) (hσ_hi x) hε_pos hx'])
    (hg_φ_int.sub hg_μ_int).integrableOn
  have hint_ge := setIntegral_le_integral (s := E_φ) (hg_φ_int.sub hg_μ_int)
    (.of_forall fun x ↦ sub_nonneg.2
      (integral_singleTermDiscrepancy_true_le (hn_gt3 k x) (lt_of_lt_of_le hσ_min (hσ_lo x)) (φ x)))
  simp only [Pi.sub_apply] at hset_ge hint_ge
  rw [integral_sub hg_φ_int hg_μ_int] at hint_ge
  rw [integral_designDiscrepancy_randomDesign k π hμ_cont.measurable hσ_cont.measurable hint_φ,
    mul_div_cancel_left₀ _ hkR.ne',
    integral_designDiscrepancy_randomDesign k π hμ_cont.measurable hσ_cont.measurable hint_μ,
    mul_div_cancel_left₀ _ hkR.ne']
  linarith [mul_le_mul_of_nonneg_left hE_mass hgap_pos.le]

end ExpectationGap

end Papers.arxiv_2608_03081
