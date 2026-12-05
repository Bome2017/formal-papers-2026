module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2610_07162.Defs
public import Papers.arxiv_2610_07162.DriftCoverage
public import Papers.arxiv_2610_07162.DualGeometry
public import Papers.arxiv_2610_07162.MarketRisk
public import Papers.arxiv_2610_07162.TwoBudgetReduction
public import Papers.arxiv_2610_07162.TwoBudgetSet

/-!
# Structured WRAP Algorithms, Exponential Tilting, and Nonstationary Market Witness

One-step and multistep two-budget WRAP attainment/feasibility, mini-batch reductions, exponential
tilting, and a multi-period ($d = 2, r = 1, T = 2, N = 3, k = 1, p = 2$) joint market non-vacuity
witness for `arXiv:2610.07162v1` under standard Lean axioms. Source discrepancies: None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_07162
open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
local notation "WTraj" => WeightedTrajectory

section StructuredFeasibility
variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
private lemma mem_tiltStepFeasibleSet_iff {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ} {X : Fin N → WTraj κ lam p}
    {L : WTraj κ lam p → ℝ} {τ α : ℝ} : α ∈ tiltStepFeasibleSet ϕ w X L τ ↔ 0 ≤ α ∧
      (∀ n, 0 ≤ 1 + α * centeredLoss w X L n) ∧
        ∑ n, ENNReal.ofReal (w n) * ϕ (1 + α * centeredLoss w X L n) ≤ ENNReal.ofReal τ := Iff.rfl
private lemma tiltStep_def (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p)
    (L : WTraj κ lam p → ℝ) (τ : ℝ) : tiltStep ϕ w X L τ =
      if 0 < weightedLossStd w X L then sSup (tiltStepFeasibleSet ϕ w X L τ) else 0 := rfl
private lemma structuredMultipliers_apply (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p)
    (L : WTraj κ lam p → ℝ) (τ : ℝ) (n : Fin N) : structuredMultipliers ϕ w X L τ n =
      if 0 < weightedLossStd w X L then 1 + tiltStep ϕ w X L τ * centeredLoss w X L n else 1 := rfl
private lemma structuredWeights_apply (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p)
    (L : WTraj κ lam p → ℝ) (τ : ℝ) (n : Fin N) :
    structuredWeights ϕ w X L τ n = w n * structuredMultipliers ϕ w X L τ n := rfl
private lemma structuredPaths_apply (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) (ϕ : ℝ → ℝ≥0∞)
    (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (ε τ : ℝ) (n : Fin N) :
    structuredPaths κ lam p ϕ w X L ε τ n =
      if 0 < transportSensitivity κ lam p (structuredWeights ϕ w X L τ) X L then
        X n + (ε * pathDualNorm κ lam p (pathGrad L (X n)) ^ (conjugateExp p - 1) *
          transportSensitivity κ lam p (structuredWeights ϕ w X L τ) X L ^ (1 - conjugateExp p)) •
            pathDualMaximizer κ lam p (pathGrad L (X n))
      else X n := rfl
/-- Weighted empirical mean of `centeredLoss` vanishes for any `IsWeightVec w`. -/
theorem sum_centeredLoss_eq_zero {w : Fin N → ℝ} (hw : IsWeightVec w) (X : Fin N → WTraj κ lam p)
    (L : WTraj κ lam p → ℝ) : ∑ n : Fin N, w n * centeredLoss w X L n = 0 := by
  simp_rw [centeredLoss_def, mul_sub]; rw [Finset.sum_sub_distrib, ← weightedLossMean_def,
    ← Finset.sum_mul, hw.sum_eq_one, one_mul, sub_self]
/-- Weighted second moment of `centeredLoss` equals `weightedLossStd w X L ^ 2`. -/
theorem sum_centeredLoss_sq_eq_sq_weightedLossStd {w : Fin N → ℝ} (hw : IsWeightVec w)
    (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) :
    ∑ n : Fin N, w n * centeredLoss w X L n ^ 2 = weightedLossStd w X L ^ 2 := by
  rw [weightedLossStd_def]; simp_rw [← centeredLoss_def]
  exact (Real.sq_sqrt (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hw.nonneg n) (sq_nonneg _))).symm
/-- Distinct sample losses on two positive-weight scenarios imply positive `weightedLossStd`. -/
theorem weightedLossStd_pos_of_ne {w : Fin N → ℝ} (hw : IsWeightVec w) {X : Fin N → WTraj κ lam p}
    {L : WTraj κ lam p → ℝ} {n₁ n₂ : Fin N} (hw₁ : 0 < w n₁) (hw₂ : 0 < w n₂)
    (hne : L (X n₁) ≠ L (X n₂)) : 0 < weightedLossStd w X L := by
  rw [weightedLossStd_def, Real.sqrt_pos]; by_contra hnp
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hw.nonneg j) (sq_nonneg _)).mp
    (le_antisymm (not_lt.mp hnp) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw.nonneg j)
      (sq_nonneg _)))
  have heq {n : Fin N} (hn : 0 < w n) := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (h0 n (Finset.mem_univ n))).resolve_left hn.ne'))
  exact hne ((heq hw₁).trans (heq hw₂).symm)
/-- A nonzero sample gradient on a positive-weight scenario implies `0 < transportSensitivity`. -/
theorem transportSensitivity_pos_of_pathGrad_ne_zero (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {w : Fin N → ℝ} (hw : IsWeightVec w) {X : Fin N → WTraj κ lam p} {L : WTraj κ lam p → ℝ}
    {n₀ : Fin N} (hwn₀ : 0 < w n₀) (hg : pathGrad L (X n₀) ≠ 0) :
    0 < transportSensitivity κ lam p w X L := by
  rw [transportSensitivity_def]; refine Real.rpow_pos_of_pos (lt_of_lt_of_le (mul_pos hwn₀
    (Real.rpow_pos_of_pos (pathDualNorm_pos_of_ne_zero hκ hlam hg) (conjugateExp p))) ?_) _
  exact Finset.single_le_sum (f := fun n ↦ w n * pathDualNorm κ lam p (pathGrad L (X n)) ^
    conjugateExp p) (fun n _ ↦ mul_nonneg (hw.nonneg n) (Real.rpow_nonneg
      (pathDualNorm_nonneg hκ hlam p _) _)) (Finset.mem_univ n₀)
/-- When `0 < weightedLossStd w X L`, some positive-weight scenario has `centeredLoss < 0`. -/
theorem exists_pos_weight_centeredLoss_neg {w : Fin N → ℝ} (hw : IsWeightVec w)
    {X : Fin N → WTraj κ lam p} {L : WTraj κ lam p → ℝ} (hσ : 0 < weightedLossStd w X L) :
    ∃ n : Fin N, 0 < w n ∧ centeredLoss w X L n < 0 := by
  by_contra! hge
  have hnn : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w n * centeredLoss w X L n := fun n _ ↦ by
    rcases (hw.nonneg n).eq_or_lt with h0 | hp <;> [simp [← h0]; exact mul_nonneg hp.le (hge n hp)]
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (sum_centeredLoss_eq_zero hw X L)
  have hsq0 : ∑ n : Fin N, w n * centeredLoss w X L n ^ 2 = 0 := Finset.sum_eq_zero fun n _ ↦ by
    rcases mul_eq_zero.mp (hall0 n (Finset.mem_univ n)) with h | h <;> simp [h]
  linarith [sq_pos_of_pos hσ, sum_centeredLoss_sq_eq_sq_weightedLossStd hw X L]
/-- Zero belongs to `tiltStepFeasibleSet ϕ w X L τ` for any entropy function $\phi$. -/
theorem zero_mem_tiltStepFeasibleSet {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ) (w : Fin N → ℝ)
    (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (τ : ℝ) :
    (0 : ℝ) ∈ tiltStepFeasibleSet ϕ w X L τ := ⟨le_rfl, fun _ ↦ by simp, by simp [hϕ.map_one]⟩
/-- Nonemptiness of `tiltStepFeasibleSet ϕ w X L τ` for `IsEntropyFunction ϕ`. -/
theorem nonempty_tiltStepFeasibleSet {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ) (w : Fin N → ℝ)
    (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (τ : ℝ) :
    (tiltStepFeasibleSet ϕ w X L τ).Nonempty := ⟨0, zero_mem_tiltStepFeasibleSet hϕ w X L τ⟩
/-- Upper boundedness of `tiltStepFeasibleSet ϕ w X L τ` when `0 < weightedLossStd w X L`. -/
theorem bddAbove_tiltStepFeasibleSet (ϕ : ℝ → ℝ≥0∞) {w : Fin N → ℝ} (hw : IsWeightVec w)
    {X : Fin N → WTraj κ lam p} {L : WTraj κ lam p → ℝ} (hσ : 0 < weightedLossStd w X L) (τ : ℝ) :
    BddAbove (tiltStepFeasibleSet ϕ w X L τ) :=
  let ⟨n₀, _, hY⟩ := exists_pos_weight_centeredLoss_neg hw hσ
  ⟨1 / (-centeredLoss w X L n₀),
    fun _ hα ↦ (le_div_iff₀ (neg_pos.mpr hY)).mpr (by linarith [hα.2.1 n₀])⟩
/-- Topological closedness of `tiltStepFeasibleSet ϕ w X L τ` for any entropy function $\phi$. -/
theorem isClosed_tiltStepFeasibleSet {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ) (w : Fin N → ℝ)
    (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (τ : ℝ) :
    IsClosed (tiltStepFeasibleSet ϕ w X L τ) := by
  let S : Set ℝ := Set.Ici 0 ∩ ⋂ n : Fin N, {α : ℝ | 0 ≤ 1 + α * centeredLoss w X L n}
  have hS : IsClosed S := isClosed_Ici.inter (isClosed_iInter fun _ ↦ isClosed_le continuous_const
    (continuous_const.add (continuous_id.mul continuous_const)))
  have hF : LowerSemicontinuousOn
      (fun α ↦ ∑ n : Fin N, ENNReal.ofReal (w n) * ϕ (1 + α * centeredLoss w X L n)) S :=
    lowerSemicontinuousOn_sum fun n _ ↦ (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
      |>.comp_lowerSemicontinuousOn (hϕ.lscOn.comp
        (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun _ hα ↦ mem_iInter.mp hα.2 n) fun _ _ h ↦ mul_le_mul_right h _)
  obtain ⟨v, hv, heq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hF (ENNReal.ofReal τ)
  convert hS.inter hv using 1; rw [← heq]; ext α
  simp only [mem_tiltStepFeasibleSet_iff, S, Set.mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter,
    mem_preimage, mem_Iic, and_assoc]
/-- Attainment of `tiltStep ϕ w X L τ` on `tiltStepFeasibleSet` when `0 < weightedLossStd`. -/
theorem isGreatest_tiltStep {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ) {w : Fin N → ℝ}
    (hw : IsWeightVec w) {X : Fin N → WTraj κ lam p} {L : WTraj κ lam p → ℝ}
    (hσ : 0 < weightedLossStd w X L) (τ : ℝ) :
    IsGreatest (tiltStepFeasibleSet ϕ w X L τ) (tiltStep ϕ w X L τ) := by
  rw [tiltStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hσ h]
  have hbdd := bddAbove_tiltStepFeasibleSet ϕ hw hσ τ
  exact ⟨(isClosed_tiltStepFeasibleSet hϕ w X L τ).csSup_mem
    (nonempty_tiltStepFeasibleSet hϕ w X L τ) hbdd, fun _ hα ↦ le_csSup hbdd hα⟩
/-- Membership `tiltStep ϕ w X L τ ∈ tiltStepFeasibleSet ϕ w X L τ` when `0 < weightedLossStd`. -/
theorem tiltStep_mem_feasibleSet {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ) {w : Fin N → ℝ}
    (hw : IsWeightVec w) {X : Fin N → WTraj κ lam p} {L : WTraj κ lam p → ℝ}
    (hσ : 0 < weightedLossStd w X L) (τ : ℝ) :
    tiltStep ϕ w X L τ ∈ tiltStepFeasibleSet ϕ w X L τ := (isGreatest_tiltStep hϕ hw hσ τ).1
/-- Nonnegativity `0 ≤ tiltStep ϕ w X L τ` for `IsEntropyFunction ϕ` and `IsWeightVec w`. -/
theorem tiltStep_nonneg {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ) {w : Fin N → ℝ}
    (hw : IsWeightVec w) (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (τ : ℝ) :
    0 ≤ tiltStep ϕ w X L τ := by
  by_cases hσ : 0 < weightedLossStd w X L <;>
    [exact (tiltStep_mem_feasibleSet hϕ hw hσ τ).1; simp [tiltStep_def, hσ]]
/-- Feasibility of `structuredMultipliers ϕ w X L τ` in `anchorReweightSet ϕ w τ`. -/
theorem structuredMultipliers_mem_anchorReweightSet {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ)
    {w : Fin N → ℝ} (hw : IsWeightVec w) (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ)
    (τ : ℝ) : structuredMultipliers ϕ w X L τ ∈ anchorReweightSet ϕ w τ := by
  by_cases hσ : 0 < weightedLossStd w X L
  · have hmem := tiltStep_mem_feasibleSet hϕ hw hσ τ
    rw [show structuredMultipliers ϕ w X L τ = fun n ↦ 1 + tiltStep ϕ w X L τ * centeredLoss w X L n
      by ext n; simp [structuredMultipliers_apply, hσ]]
    refine ⟨hmem.2.1, ?_, hmem.2.2⟩
    simp_rw [mul_add, mul_one, ← mul_left_comm (tiltStep ϕ w X L τ)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw.sum_eq_one,
      sum_centeredLoss_eq_zero hw X L, mul_zero, add_zero]
  · rw [show structuredMultipliers ϕ w X L τ = fun _ ↦ 1 by
      ext n; simp [structuredMultipliers_apply, hσ]]
    exact ⟨fun _ ↦ zero_le_one, by simp [hw.sum_eq_one], by simp [hϕ.map_one]⟩
/-- `structuredWeights ϕ w X L τ` belongs to the probability simplex for `IsEntropyFunction ϕ`. -/
theorem isWeightVec_structuredWeights {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ) {w : Fin N → ℝ}
    (hw : IsWeightVec w) (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (τ : ℝ) :
    IsWeightVec (structuredWeights ϕ w X L τ) :=
  let ha := structuredMultipliers_mem_anchorReweightSet hϕ hw X L τ
  ⟨fun n ↦ mul_nonneg (hw.nonneg n) (ha.1 n), ha.2.1⟩
/-- Perturbed samples `XHat` and `a ∈ anchorReweightSet` within budget lie in `twoBudgetBall`. -/
theorem finiteProbMeasure_mem_twoBudgetBall_of_sum_dist_rpow_le (hp : 1 < p) {ϕ : ℝ → ℝ≥0∞}
    (hϕ : IsEntropyFunction ϕ) {Ξ : Set (WTraj κ lam p)} {X XHat : Fin N → WTraj κ lam p}
    {w a : Fin N → ℝ} {ε τ : ℝ} (hw : IsWeightVec w) (hX : ∀ n, X n ∈ Ξ) (hXHat : ∀ n, XHat n ∈ Ξ)
    (ha : a ∈ anchorReweightSet ϕ w τ)
    (hcost : ∑ n : Fin N, (w n * a n) * dist (X n) (XHat n) ^ p ≤ ε ^ p) :
    finiteProbMeasure XHat (fun n ↦ w n * a n) ∈
      twoBudgetBall p ϕ Ξ (finiteProbMeasure X w) ε τ := by
  have hlaw : (∑ n, ENNReal.ofReal (w n * a n) • Measure.dirac (XHat n)) =
      finiteProbMeasure XHat (fun n ↦ w n * a n) := by simp [finiteProbMeasure_def]
  refine hlaw ▸ mem_twoBudgetBall_of_mem_innerSliceFeasibleSet hϕ hw hX ha
    ⟨fun n ↦ ⟨Measure.dirac.isProbabilityMeasure, by simp [hXHat n]⟩, ?_⟩
  simp_rw [lintegral_dirac, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (zero_lt_one.trans hp).le,
    ← ENNReal.ofReal_mul (mul_nonneg (hw.nonneg _) (ha.1 _))]
  exact (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (mul_nonneg (hw.nonneg n) (ha.1 n))
    (Real.rpow_nonneg dist_nonneg p)).symm.trans_le (ENNReal.ofReal_le_ofReal hcost)
/-- Weighted $p$-th power transport displacement of `structuredPaths` is at most $\varepsilon^p$. -/
theorem sum_structuredWeights_dist_rpow_le (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ) {w : Fin N → ℝ} (hw : IsWeightVec w)
    (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ) :
    ∑ n : Fin N, structuredWeights ϕ w X L τ n *
      dist (X n) (structuredPaths κ lam p ϕ w X L ε τ n) ^ p ≤ ε ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; let q := conjugateExp p
  have hq_pos : 0 < q := zero_lt_one.trans (conjugateExp_gt_one hp)
  let wHat := structuredWeights ϕ w X L τ; have hwHat := isWeightVec_structuredWeights hϕ hw X L τ
  let ΥHat := transportSensitivity κ lam p wHat X L
  let A (n : Fin N) := pathDualNorm κ lam p (pathGrad L (X n))
  by_cases hΥ : 0 < ΥHat
  · have hΥ_q : ∑ n : Fin N, wHat n * A n ^ q = ΥHat ^ q := by
      dsimp only [ΥHat, A, q]; rw [transportSensitivity_def, ← Real.rpow_mul (Finset.sum_nonneg
        fun n _ ↦ mul_nonneg (hwHat.nonneg n) (Real.rpow_nonneg (pathDualNorm_nonneg hκ hlam p _)
          _)), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hpt (n : Fin N) : dist (X n) (structuredPaths κ lam p ϕ w X L ε τ n) ^ p =
        ε ^ p * A n ^ q * (ΥHat ^ (1 - q)) ^ p := by
      rw [structuredPaths_apply, ite_eq_left_iff.mpr fun h ↦ absurd hΥ h, dist_eq_norm,
        sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
      by_cases hg : pathGrad L (X n) = 0
      · dsimp only [A]; rw [hg, pathDualMaximizer_zero, norm_zero, mul_zero,
          Real.zero_rpow hp_pos.ne', pathDualNorm_zero hp, Real.zero_rpow hq_pos.ne', mul_zero,
          zero_mul]
      · have hAn : 0 ≤ A n := pathDualNorm_nonneg hκ hlam p _
        rw [norm_pathDualMaximizer hp hκ hlam hg, mul_one, abs_of_nonneg (mul_nonneg
            (mul_nonneg hε (Real.rpow_nonneg hAn _)) (Real.rpow_nonneg hΥ.le _)),
          Real.mul_rpow (mul_nonneg hε (Real.rpow_nonneg hAn _)) (Real.rpow_nonneg hΥ.le _),
          Real.mul_rpow hε (Real.rpow_nonneg hAn _), ← Real.rpow_mul hAn,
          sub_one_mul_eq_conjugateExp hp]
    simp_rw [hpt]; rw [show ∑ n : Fin N, wHat n * (ε ^ p * A n ^ q * (ΥHat ^ (1 - q)) ^ p) =
        ε ^ p * ((ΥHat ^ (1 - q)) ^ p * ∑ n : Fin N, wHat n * A n ^ q) by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hΥ_q, ← Real.rpow_mul hΥ.le, ← Real.rpow_add hΥ,
      show (1 - q) * p + q = 0 by linarith [sub_one_mul_eq_conjugateExp hp], Real.rpow_zero,
      mul_one]
  · dsimp only [ΥHat, wHat] at hΥ; simp [structuredPaths_apply, hΥ, hp_pos.ne', Real.rpow_nonneg hε]
/-- When $X_n, \widehat X_n \in \Xi$, `structuredAttackLaw` lies in `twoBudgetBall`. -/
theorem structuredAttackLaw_mem_twoBudgetBall_of_mem (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ) {Ξ : Set (WTraj κ lam p)}
    {w : Fin N → ℝ} (hw : IsWeightVec w) {X : Fin N → WTraj κ lam p} (hX : ∀ n, X n ∈ Ξ)
    (L : WTraj κ lam p → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ)
    (hXHat : ∀ n, structuredPaths κ lam p ϕ w X L ε τ n ∈ Ξ) :
    structuredAttackLaw κ lam p ϕ w X L ε τ ∈ twoBudgetBall p ϕ Ξ (finiteProbMeasure X w) ε τ :=
  finiteProbMeasure_mem_twoBudgetBall_of_sum_dist_rpow_le hp hϕ hw hX hXHat
    (structuredMultipliers_mem_anchorReweightSet hϕ hw X L τ)
    (sum_structuredWeights_dist_rpow_le hp hκ hlam hϕ hw X L hε τ)
/-- Optimal tilt step `tiltStep ϕ w X L 0 = 0` for any locally regular entropy function. -/
@[simp] theorem tiltStep_zero_eq_zero {ϕ : ℝ → ℝ≥0∞} (hreg : IsLocallyRegularEntropy ϕ)
    (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) :
    tiltStep ϕ w X L 0 = 0 := by
  rw [tiltStep_def]; split_ifs with hσ; swap; · rfl
  obtain ⟨n₀, -, hn₀⟩ : ∃ n ∈ (Finset.univ : Finset (Fin N)),
      0 < w n * centeredLoss w X L n ^ 2 := by
    by_contra! h; rw [weightedLossStd_def] at hσ; simp_rw [← centeredLoss_def] at hσ
    exact hσ.ne' (Real.sqrt_eq_zero_of_nonpos (Finset.sum_nonpos h))
  have hYne : centeredLoss w X L n₀ ≠ 0 := fun h0 ↦ by simp [h0] at hn₀
  rw [show tiltStepFeasibleSet ϕ w X L 0 = {0} from Subset.antisymm (fun α hα ↦ by
    have ht0 := nonpos_iff_eq_zero.mp ((Finset.single_le_sum (fun _ _ ↦ bot_le)
      (Finset.mem_univ n₀)).trans (by simpa only [ENNReal.ofReal_zero] using hα.2.2))
    have heq1 := eq_one_of_phi_eq_zero hreg (hα.2.1 n₀) ((mul_eq_zero.mp ht0).resolve_left
      (ENNReal.ofReal_pos.mpr (pos_of_mul_pos_left hn₀ (sq_nonneg _))).ne')
    exact mem_singleton_iff.mpr ((mul_eq_zero.mp (by linarith : α * _ = 0)).resolve_right hYne))
    (singleton_subset_iff.mpr (zero_mem_tiltStepFeasibleSet hreg.isEntropy w X L 0)),
    csSup_singleton]
/-- At $\tau = 0$, `structuredMultipliers` equals $\mathbf{1}$ for locally regular $\phi$. -/
@[simp] theorem structuredMultipliers_zero_tau {ϕ : ℝ → ℝ≥0∞} (hreg : IsLocallyRegularEntropy ϕ)
    (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) :
    structuredMultipliers ϕ w X L 0 = fun _ ↦ 1 := by
  ext n; rw [structuredMultipliers_apply]; split_ifs <;> [simp [tiltStep_zero_eq_zero hreg]; rfl]
/-- At $\tau = 0$, `structuredWeights` equals $w$ for locally regular $\phi$. -/
@[simp] theorem structuredWeights_zero_tau {ϕ : ℝ → ℝ≥0∞} (hreg : IsLocallyRegularEntropy ϕ)
    (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) :
    structuredWeights ϕ w X L 0 = w := by
  ext n; simp [structuredWeights_apply, structuredMultipliers_zero_tau hreg]
/-- At $\varepsilon = 0$, `structuredPaths` equals the unperturbed trajectory sample $X$. -/
@[simp] theorem structuredPaths_zero_eps (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (τ : ℝ) :
    structuredPaths κ lam p ϕ w X L 0 τ = X := by
  ext n : 1; rw [structuredPaths_apply]; split_ifs <;> simp
end StructuredFeasibility
section BatchOneStepWRAP
variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
/-- Normalized mini-batch reference weights $\bar w_j = w_j / \sum_{m \in \mathcal{I}} w_m$. -/
def batchWeights (w : Fin N → ℝ) (I : Finset (Fin N)) : ↥I → ℝ := fun j ↦ w j.1 / ∑ m ∈ I, w m
/-- Mini-batch trajectory restriction $j \mapsto X_j$ on $\mathcal{I} \subseteq \mathrm{Fin}\,N$. -/
def batchSample {E : Type*} (X : Fin N → E) (I : Finset (Fin N)) : ↥I → E := fun j ↦ X j.1
/-- `batchWeights w I` is a valid `IsWeightVec` when weights on $\mathcal{I}$ sum positively. -/
theorem isWeightVec_batchWeights {w : Fin N → ℝ} {I : Finset (Fin N)}
    (hw_nn : ∀ j ∈ I, 0 ≤ w j) (hw_pos : 0 < ∑ j ∈ I, w j) : IsWeightVec (batchWeights w I) := by
  refine ⟨fun j ↦ div_nonneg (hw_nn j.1 j.2) hw_pos.le, ?_⟩; simp only [batchWeights,
    ← Finset.sum_div]; rw [Finset.univ_eq_attach, Finset.sum_attach I w, div_self hw_pos.ne']
/-- One-step WRAP adversarial batch weights $\widehat w_j = \bar w_j a_j$ on $\mathcal{I}$. -/
def wrapOneStepBatchWeights (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p)
    (I : Finset (Fin N)) (L : WTraj κ lam p → ℝ) (τ : ℝ) : ↥I → ℝ :=
  let e := (I.orderIsoOfFin rfl).toEquiv
  fun j ↦ structuredWeights ϕ (batchWeights w I ∘ e) (batchSample X I ∘ e) L τ (e.symm j)
/-- One-step WRAP perturbed batch trajectories $\widehat X_j$ on $\mathcal{I}$. -/
def wrapOneStepBatchPaths (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) (ϕ : ℝ → ℝ≥0∞)
    (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (I : Finset (Fin N)) (L : WTraj κ lam p → ℝ)
    (ε τ : ℝ) : ↥I → WTraj κ lam p :=
  let e := (I.orderIsoOfFin rfl).toEquiv
  fun j ↦ structuredPaths κ lam p ϕ (batchWeights w I ∘ e) (batchSample X I ∘ e) L ε τ (e.symm j)
/-- Inner adversarial batch objective $\sum_{j \in \mathcal{I}} \widehat w_j L(\widehat X_j)$. -/
def advBatchObjective (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) (ϕ : ℝ → ℝ≥0∞)
    (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (I : Finset (Fin N)) (L : WTraj κ lam p → ℝ)
    (ε τ : ℝ) : ℝ := ∑ j : ↥I, wrapOneStepBatchWeights ϕ w X I L τ j *
      L (wrapOneStepBatchPaths κ lam p ϕ w X I L ε τ j)
/-- Mixture outer mini-batch objective combining clean empirical risk and `advBatchObjective`. -/
def mixedBatchObjective (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) (ϕ : ℝ → ℝ≥0∞)
    (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (I : Finset (Fin N)) (L : WTraj κ lam p → ℝ)
    (ε τ lam_adv : ℝ) : ℝ :=
  (1 - lam_adv) * (∑ j : ↥I, batchWeights w I j * L (batchSample X I j)) +
    lam_adv * advBatchObjective κ lam p ϕ w X I L ε τ
/-- One-step Wasserstein Projection Gradient Descent (WPGD) batch paths on $\mathcal{I}$. -/
def wpgdOneStepBatchPaths (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (X : Fin N → WTraj κ lam p) (I : Finset (Fin N)) (L : WTraj κ lam p → ℝ) (ε : ℝ) :
    ↥I → WTraj κ lam p :=
  let q := conjugateExp p
  let Υ_I := (∑ j : ↥I, (I.card : ℝ)⁻¹ * pathDualNorm κ lam p (pathGrad L (X j.1)) ^ q) ^ (1 / q)
  if 0 < Υ_I then fun j ↦
    let g_j := pathGrad L (X j.1)
    X j.1 + (ε * pathDualNorm κ lam p g_j ^ (q - 1) * Υ_I ^ (1 - q)) • pathDualMaximizer κ lam p g_j
  else batchSample X I
private lemma structured_comp_equiv {M : ℕ} (σ : Fin M ≃ Fin N) (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ)
    (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (ε τ : ℝ) (m : Fin M) :
    structuredWeights ϕ (w ∘ σ) (X ∘ σ) L τ m = structuredWeights ϕ w X L τ (σ m) ∧
      structuredPaths κ lam p ϕ (w ∘ σ) (X ∘ σ) L ε τ m =
        structuredPaths κ lam p ϕ w X L ε τ (σ m) := by
  have hmean : weightedLossMean (w ∘ σ) (X ∘ σ) L = weightedLossMean w X L :=
    σ.sum_comp fun n ↦ w n * L (X n)
  have hcent (k : Fin M) : centeredLoss (w ∘ σ) (X ∘ σ) L k = centeredLoss w X L (σ k) := by
    simp [centeredLoss_def, hmean]
  have hstd : weightedLossStd (w ∘ σ) (X ∘ σ) L = weightedLossStd w X L := by
    rw [weightedLossStd_def, weightedLossStd_def]; congr 1; simp_rw [Function.comp_apply, hmean]
    exact σ.sum_comp fun n ↦ w n * (L (X n) - weightedLossMean w X L) ^ 2
  have hset : tiltStepFeasibleSet ϕ (w ∘ σ) (X ∘ σ) L τ = tiltStepFeasibleSet ϕ w X L τ := by
    ext α; simp only [mem_tiltStepFeasibleSet_iff, hcent, Function.comp_apply]
    exact and_congr_right fun _ ↦ and_congr
      ⟨fun h n ↦ by simpa using h (σ.symm n), fun h k ↦ h (σ k)⟩
      (by rw [σ.sum_comp (fun n ↦ ENNReal.ofReal (w n) * ϕ (1 + α * centeredLoss w X L n))])
  have hwHat : structuredWeights ϕ (w ∘ σ) (X ∘ σ) L τ = structuredWeights ϕ w X L τ ∘ σ := by
    ext k; simp [structuredWeights_apply, structuredMultipliers_apply, tiltStep_def, hstd, hset,
      hcent]
  have hΥ : transportSensitivity κ lam p (structuredWeights ϕ (w ∘ σ) (X ∘ σ) L τ) (X ∘ σ) L =
      transportSensitivity κ lam p (structuredWeights ϕ w X L τ) X L := by
    rw [hwHat, transportSensitivity_def, transportSensitivity_def]; congr 1
    exact σ.sum_comp fun n ↦
      structuredWeights ϕ w X L τ n * pathDualNorm κ lam p (pathGrad L (X n)) ^ conjugateExp p
  exact ⟨congrFun hwHat m, by simp only [structuredPaths_apply, hΥ, Function.comp_apply]⟩
/-- Adversarial mini-batch weights `wrapOneStepBatchWeights` form a valid `IsWeightVec` on `↥I`. -/
theorem isWeightVec_wrapOneStepBatchWeights {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ)
    {w : Fin N → ℝ} {I : Finset (Fin N)} (hw_nn : ∀ j ∈ I, 0 ≤ w j) (hw_pos : 0 < ∑ j ∈ I, w j)
    (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (τ : ℝ) :
    IsWeightVec (wrapOneStepBatchWeights ϕ w X I L τ) := by
  let e := (I.orderIsoOfFin rfl).toEquiv; have hb := isWeightVec_batchWeights hw_nn hw_pos
  have hsw := isWeightVec_structuredWeights hϕ
    ⟨fun m ↦ hb.nonneg (e m), (e.sum_comp (batchWeights w I)).trans hb.sum_eq_one⟩
    (batchSample X I ∘ e) L τ
  exact ⟨fun j ↦ hsw.nonneg (e.symm j), (e.symm.sum_comp
    (structuredWeights ϕ (batchWeights w I ∘ e) (batchSample X I ∘ e) L τ)).trans hsw.sum_eq_one⟩
/-- On `I = Finset.univ`, `advBatchObjective` equals expected loss under `structuredAttackLaw`. -/
theorem advBatchObjective_univ_eq_integral {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ)
    {w : Fin N → ℝ} (hw : IsWeightVec w) (X : Fin N → WTraj κ lam p) (L : WTraj κ lam p → ℝ)
    (ε τ : ℝ) : advBatchObjective κ lam p ϕ w X Finset.univ L ε τ =
      ∫ x, L x ∂(structuredAttackLaw κ lam p ϕ w X L ε τ) := by
  let e := ((Finset.univ : Finset (Fin N)).orderIsoOfFin rfl).toEquiv
  let u : ↥(Finset.univ : Finset (Fin N)) ≃ Fin N :=
    ⟨Subtype.val, fun n ↦ ⟨n, Finset.mem_univ n⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩; let σ := e.trans u
  have hbw : batchWeights w Finset.univ ∘ e = w ∘ σ := by
    ext m; change w (e m).1 / ∑ k ∈ Finset.univ, w k = w (e m).1; rw [hw.sum_eq_one, div_one]
  have hσs (j : ↥(Finset.univ : Finset (Fin N))) : σ (e.symm j) = j.1 :=
    congrArg u (e.apply_symm_apply j)
  rw [advBatchObjective, structuredAttackLaw_def, MeasureTheory.integral_finiteProbMeasure _
    (isWeightVec_structuredWeights hϕ hw X L τ).nonneg L]
  simp_rw [show ∀ j, wrapOneStepBatchWeights ϕ w X Finset.univ L τ j =
      structuredWeights ϕ w X L τ j.1 from fun j ↦ by
    change structuredWeights ϕ (batchWeights w Finset.univ ∘ e) _ L τ (e.symm j) = _
    rw [hbw, show batchSample X Finset.univ ∘ e = X ∘ σ from rfl,
      (structured_comp_equiv σ ϕ w X L ε τ (e.symm j)).1, hσs j],
    show ∀ j, wrapOneStepBatchPaths κ lam p ϕ w X Finset.univ L ε τ j =
      structuredPaths κ lam p ϕ w X L ε τ j.1 from fun j ↦ by
    change structuredPaths κ lam p ϕ (batchWeights w Finset.univ ∘ e) _ L ε τ (e.symm j) = _
    rw [hbw, show batchSample X Finset.univ ∘ e = X ∘ σ from rfl,
      (structured_comp_equiv σ ϕ w X L ε τ (e.symm j)).2, hσs j], smul_eq_mul]
  exact u.sum_comp fun n ↦ structuredWeights ϕ w X L τ n * L (structuredPaths κ lam p ϕ w X L ε τ n)
/-- At $\tau = 0$, `wrapOneStepBatchWeights` equals `batchWeights` for locally regular $\phi$. -/
@[simp] theorem wrapOneStepBatchWeights_zero_tau {ϕ : ℝ → ℝ≥0∞} (hreg : IsLocallyRegularEntropy ϕ)
    (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (I : Finset (Fin N)) (L : WTraj κ lam p → ℝ) :
    wrapOneStepBatchWeights ϕ w X I L 0 = batchWeights w I := by
  ext j; simp [wrapOneStepBatchWeights, structuredWeights_zero_tau hreg]
/-- At $\varepsilon = 0$, `wrapOneStepBatchPaths` reduces to `batchSample X I`. -/
@[simp] theorem wrapOneStepBatchPaths_zero_eps (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (I : Finset (Fin N))
    (L : WTraj κ lam p → ℝ) (τ : ℝ) : wrapOneStepBatchPaths κ lam p ϕ w X I L 0 τ =
      batchSample X I := by ext j i t; simp [wrapOneStepBatchPaths, structuredPaths_zero_eps]
/-- Under $\tau = 0$ and uniform weights $1/N$, batch one-step WRAP recovers one-step WPGD. -/
theorem wrapOneStepBatch_uniform_zero_tau_eq_wpgd [NeZero N] {ϕ : ℝ → ℝ≥0∞}
    (hreg : IsLocallyRegularEntropy ϕ) (X : Fin N → WTraj κ lam p) {I : Finset (Fin N)}
    (hI : I.Nonempty) (L : WTraj κ lam p → ℝ) (ε : ℝ) :
    let w_unif : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
    wrapOneStepBatchWeights ϕ w_unif X I L 0 = (fun _ : ↥I ↦ (I.card : ℝ)⁻¹) ∧
      wrapOneStepBatchPaths κ lam p ϕ w_unif X I L ε 0 = wpgdOneStepBatchPaths κ lam p X I L ε := by
  intro w_unif; let e := (I.orderIsoOfFin rfl).toEquiv
  have hbw_unif : batchWeights w_unif I = fun _ : ↥I ↦ (I.card : ℝ)⁻¹ := by
    ext j; simp only [batchWeights, w_unif, Finset.sum_const, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N), Nat.cast_ne_zero.mpr hI.card_pos.ne']
  refine ⟨by rw [wrapOneStepBatchWeights_zero_tau hreg, hbw_unif], ?_⟩
  have hΥ_eq : transportSensitivity κ lam p (structuredWeights ϕ (batchWeights w_unif I ∘ e)
      (batchSample X I ∘ e) L 0) (batchSample X I ∘ e) L =
      (∑ m : ↥I, (I.card : ℝ)⁻¹ * pathDualNorm κ lam p (pathGrad L (X m.1)) ^ conjugateExp p) ^
        (1 / conjugateExp p) := by
    rw [structuredWeights_zero_tau hreg, transportSensitivity_def]; congr 1
    simp_rw [Function.comp_apply, hbw_unif]; exact e.sum_comp fun m : ↥I ↦
      (I.card : ℝ)⁻¹ * pathDualNorm κ lam p (pathGrad L (X m.1)) ^ conjugateExp p
  ext j : 1; dsimp only [wrapOneStepBatchPaths, wpgdOneStepBatchPaths]
  rw [structuredPaths_apply, hΥ_eq]; split_ifs <;> simp [batchSample]
/-- Endpoint specializations $\lambda_{\mathrm{adv}} \in \{0, 1\}$ of `mixedBatchObjective`. -/
theorem mixedBatchObjective_endpoints (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WTraj κ lam p) (I : Finset (Fin N))
    (L : WTraj κ lam p → ℝ) (ε τ : ℝ) :
    mixedBatchObjective κ lam p ϕ w X I L ε τ 0 =
        (∑ j : ↥I, batchWeights w I j * L (batchSample X I j)) ∧
      mixedBatchObjective κ lam p ϕ w X I L ε τ 1 = advBatchObjective κ lam p ϕ w X I L ε τ := by
  simp [mixedBatchObjective]
end BatchOneStepWRAP
section MultiStepWRAP
variable {d T M : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
/-- Inner-loop state of multistep WRAP on an $M$-scenario weighted batch. -/
structure WrapMultiStepState {d T M : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) where
  /-- Scenario probability multipliers $a_n \ge 0$. -/
  a : Fin M → ℝ
  /-- Reweighted scenario probabilities $\widehat w_n = \bar w_n a_n$. -/
  wHat : Fin M → ℝ
  /-- Normalized pathwise perturbation directions $d_n$. -/
  d : Fin M → WTraj κ lam p
  /-- Pathwise transport-budget allocations $b_n \ge 0$. -/
  b : Fin M → ℝ
  /-- Perturbed trajectories $\widehat X_n = X_{\mathrm{batch},n} + b_n d_n$. -/
  XHat : Fin M → WTraj κ lam p
/-- Initial multistep WRAP state (`a = 1`, `wHat = w_bar`, `d = 0`, `b = 0`, `XHat = X_batch`). -/
def wrapMultiStepInit (w_bar : Fin M → ℝ) (X_batch : Fin M → WTraj κ lam p) :
    WrapMultiStepState (M := M) κ lam p :=
  { a := fun _ ↦ 1, wHat := w_bar, d := 0, b := 0, XHat := X_batch }
/-- Normalized ascent-direction update $d_n \leftarrow \widetilde d_n / \|\widetilde d_n\|$. -/
def wrapDirUpdate (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (d_prev G : Fin M → WTraj κ lam p) (ε η_lr : ℝ) (n : Fin M) : WTraj κ lam p :=
  let d_tilde := d_prev n + (η_lr / ε) • pathDualMaximizer κ lam p (G n)
  if 0 < ‖d_tilde‖ then ‖d_tilde‖⁻¹ • d_tilde else 0
/-- Weighted $\ell_p$-rescaled transport budget update $b_n$ along directions `d_new`. -/
def wrapAllocUpdate (p : ℝ) (wHat b_prev : Fin M → ℝ) (G d_new : Fin M → WTraj κ lam p)
    (ε η_lr : ℝ) : Fin M → ℝ :=
  let q := conjugateExp p; let posInner : Fin M → ℝ := fun n ↦ max (pathInner (G n) (d_new n)) 0
  let Υ_step : ℝ := (∑ n : Fin M, wHat n * posInner n ^ q) ^ (1 / q)
  let b_raw : Fin M → ℝ := fun n ↦
    if 0 < Υ_step then b_prev n + η_lr * posInner n ^ (q - 1) * Υ_step ^ (1 - q) else b_prev n
  let S_b : ℝ := (∑ j : Fin M, wHat j * b_raw j ^ p) ^ (1 / p)
  fun n ↦ if 0 < S_b then ε * b_raw n / S_b else 0
/-- One inner iteration of multistep WRAP updating `(a, wHat, d, b, XHat)` with stepsize `η_lr`. -/
def wrapMultiStepStep (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) (ϕ : ℝ → ℝ≥0∞)
    (w_bar : Fin M → ℝ) (X_batch : Fin M → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (ε τ η_lr : ℝ)
    (st : WrapMultiStepState (M := M) κ lam p) : WrapMultiStepState (M := M) κ lam p :=
  let X_curr : Fin M → WTraj κ lam p := fun n ↦ X_batch n + st.b n • st.d n
  let a_new := structuredMultipliers ϕ w_bar X_curr L τ
  let wHat_new := structuredWeights ϕ w_bar X_curr L τ
  if 0 < ε then
    let G : Fin M → WTraj κ lam p := fun n ↦ pathGrad L (X_curr n)
    let d_new := wrapDirUpdate κ lam p st.d G ε η_lr
    let b_new := wrapAllocUpdate p wHat_new st.b G d_new ε η_lr
    { a := a_new, wHat := wHat_new, d := d_new, b := b_new,
      XHat := fun n ↦ X_batch n + b_new n • d_new n }
  else { a := a_new, wHat := wHat_new, d := 0, b := 0, XHat := X_batch }
/-- Multistep WRAP executed for $K$ inner iterations from `wrapMultiStepInit`. -/
def wrapMultiStep (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) (ϕ : ℝ → ℝ≥0∞)
    (w_bar : Fin M → ℝ) (X_batch : Fin M → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (ε τ η_lr : ℝ) :
    ℕ → WrapMultiStepState (M := M) κ lam p
  | 0 => wrapMultiStepInit w_bar X_batch
  | K + 1 => wrapMultiStepStep κ lam p ϕ w_bar X_batch L ε τ η_lr
      (wrapMultiStep κ lam p ϕ w_bar X_batch L ε τ η_lr K)
private lemma wrapAllocUpdate_nonneg_and_sum_le (hp : 1 < p) {wHat b_prev : Fin M → ℝ}
    (hwHat : IsWeightVec wHat) (hb_nn : ∀ n, 0 ≤ b_prev n) (G d_new : Fin M → WTraj κ lam p)
    {ε η_lr : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η_lr) :
    (∀ n, 0 ≤ wrapAllocUpdate p wHat b_prev G d_new ε η_lr n) ∧
      ∑ n : Fin M, wHat n * wrapAllocUpdate p wHat b_prev G d_new ε η_lr n ^ p ≤ ε ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; let q := conjugateExp p
  let posInner (n : Fin M) : ℝ := max (pathInner (G n) (d_new n)) 0
  let Υ_step : ℝ := (∑ n : Fin M, wHat n * posInner n ^ q) ^ (1 / q)
  let b_raw (n : Fin M) : ℝ :=
    if 0 < Υ_step then b_prev n + η_lr * posInner n ^ (q - 1) * Υ_step ^ (1 - q) else b_prev n
  let S_b : ℝ := (∑ j : Fin M, wHat j * b_raw j ^ p) ^ (1 / p)
  have hb_raw (n : Fin M) : 0 ≤ b_raw n := by
    dsimp only [b_raw]; split_ifs with hΥ; swap; · exact hb_nn n
    exact add_nonneg (hb_nn n) (mul_nonneg (mul_nonneg hη (Real.rpow_nonneg (le_max_right _ 0) _))
      (Real.rpow_nonneg hΥ.le _))
  refine ⟨fun n ↦ ?_, ?_⟩
  · change 0 ≤ if 0 < S_b then ε * b_raw n / S_b else 0
    split_ifs with hSb <;> [exact div_nonneg (mul_nonneg hε (hb_raw n)) hSb.le; exact le_rfl]
  · change ∑ n : Fin M, wHat n * (if 0 < S_b then ε * b_raw n / S_b else 0) ^ p ≤ ε ^ p
    by_cases hSb : 0 < S_b
    · have hSb_p : S_b ^ p = ∑ j : Fin M, wHat j * b_raw j ^ p := by
        dsimp only [S_b]; rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hwHat.nonneg j) (Real.rpow_nonneg (hb_raw j) p)),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hSb h,
        Real.div_rpow (mul_nonneg hε (hb_raw _)) hSb.le p, Real.mul_rpow hε (hb_raw _)]
      rw [show ∑ n : Fin M, wHat n * (ε ^ p * b_raw n ^ p / S_b ^ p) =
          (ε ^ p / S_b ^ p) * ∑ n : Fin M, wHat n * b_raw n ^ p by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        ← hSb_p, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hSb p).ne']
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSb, Real.zero_rpow hp_pos.ne', mul_zero,
        Finset.sum_const_zero]; exact Real.rpow_nonneg hε p
/-- Two-budget invariants preserved across every iterate $K \in \mathbb{N}$ of `wrapMultiStep`. -/
theorem wrapMultiStep_invariants (hp : 1 < p) {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ)
    {w_bar : Fin M → ℝ} (hw : IsWeightVec w_bar) (X_batch : Fin M → WTraj κ lam p)
    (L : WTraj κ lam p → ℝ) {ε η_lr : ℝ} (hε : 0 ≤ ε) (τ : ℝ) (hη : 0 ≤ η_lr) (K : ℕ) :
    let st := wrapMultiStep κ lam p ϕ w_bar X_batch L ε τ η_lr K
    st.a ∈ anchorReweightSet ϕ w_bar τ ∧ st.wHat = (fun n ↦ w_bar n * st.a n) ∧
      IsWeightVec st.wHat ∧ (∀ n, 0 ≤ st.b n) ∧ (∀ n, ‖st.d n‖ ≤ 1) ∧
      (∀ n, st.XHat n = X_batch n + st.b n • st.d n) ∧
      ∑ n : Fin M, st.wHat n * dist (X_batch n) (st.XHat n) ^ p ≤ ε ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  induction K with
  | zero =>
    intro st; dsimp only [st, wrapMultiStep, wrapMultiStepInit]
    refine ⟨⟨fun _ ↦ zero_le_one, by simp [hw.sum_eq_one], by simp [hϕ.map_one]⟩,
      by ext n; simp, hw, fun _ ↦ le_rfl, fun _ ↦ by simp, fun _ ↦ by simp, ?_⟩
    simp_rw [dist_self, Real.zero_rpow hp_pos.ne', mul_zero, Finset.sum_const_zero]
    exact Real.rpow_nonneg hε p
  | succ K ih =>
    intro st'; let st := wrapMultiStep κ lam p ϕ w_bar X_batch L ε τ η_lr K
    let X_curr : Fin M → WTraj κ lam p := fun n ↦ X_batch n + st.b n • st.d n
    let G : Fin M → WTraj κ lam p := fun n ↦ pathGrad L (X_curr n)
    have ha_new := structuredMultipliers_mem_anchorReweightSet hϕ hw X_curr L τ
    have hwHat_new := isWeightVec_structuredWeights hϕ hw X_curr L τ
    dsimp only [st', wrapMultiStep, wrapMultiStepStep]; split_ifs with hε_pos
    · obtain ⟨hb_new, hsum_le⟩ := wrapAllocUpdate_nonneg_and_sum_le hp hwHat_new ih.2.2.2.1 G
        (wrapDirUpdate κ lam p st.d G ε η_lr) hε hη
      have hd_le (n : Fin M) : ‖wrapDirUpdate κ lam p st.d G ε η_lr n‖ ≤ 1 := by
        dsimp only [wrapDirUpdate]; split_ifs with h <;>
          [rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']; simp]
      refine ⟨ha_new, rfl, hwHat_new, hb_new, hd_le, fun _ ↦ rfl,
        (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg ?_
          hp_pos.le) (hwHat_new.nonneg n)).trans hsum_le⟩
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hb_new n)]; exact mul_le_of_le_one_right (hb_new n) (hd_le n)
    · refine ⟨ha_new, rfl, hwHat_new, fun _ ↦ le_rfl, fun _ ↦ by simp, fun _ ↦ by simp, ?_⟩
      dsimp only; simp_rw [dist_self, Real.zero_rpow hp_pos.ne', mul_zero, Finset.sum_const_zero]
      exact Real.rpow_nonneg hε p
/-- When $X_{\mathrm{batch},n}, \widehat X_n \in \Xi$, multistep WRAP lies in `twoBudgetBall`. -/
theorem wrapMultiStep_mem_twoBudgetBall (hp : 1 < p) {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ)
    {Ξ : Set (WTraj κ lam p)} {w_bar : Fin M → ℝ} (hw : IsWeightVec w_bar)
    {X_batch : Fin M → WTraj κ lam p} (hX_batch : ∀ n, X_batch n ∈ Ξ) (L : WTraj κ lam p → ℝ)
    {ε η_lr : ℝ} (hε : 0 ≤ ε) (τ : ℝ) (hη : 0 ≤ η_lr) (K : ℕ)
    (hXHat : ∀ n, (wrapMultiStep κ lam p ϕ w_bar X_batch L ε τ η_lr K).XHat n ∈ Ξ) :
    let st := wrapMultiStep κ lam p ϕ w_bar X_batch L ε τ η_lr K
    finiteProbMeasure st.XHat st.wHat ∈
      twoBudgetBall p ϕ Ξ (finiteProbMeasure X_batch w_bar) ε τ := by
  intro st; dsimp only [st]
  obtain ⟨ha, hw_eq, -, -, -, -, hcost⟩ := wrapMultiStep_invariants hp hϕ hw X_batch L hε τ hη K
  rw [hw_eq] at hcost ⊢; exact finiteProbMeasure_mem_twoBudgetBall_of_sum_dist_rpow_le hp hϕ hw
    hX_batch hXHat ha hcost
/-- At $\tau = 0$, `wrapMultiStep` keeps `a = 1` and `wHat = w_bar` for locally regular $\phi$. -/
theorem wrapMultiStep_zero_tau {ϕ : ℝ → ℝ≥0∞} (hreg : IsLocallyRegularEntropy ϕ)
    (w_bar : Fin M → ℝ) (X_batch : Fin M → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (ε η_lr : ℝ)
    (K : ℕ) : (wrapMultiStep κ lam p ϕ w_bar X_batch L ε 0 η_lr K).a = (fun _ ↦ 1) ∧
      (wrapMultiStep κ lam p ϕ w_bar X_batch L ε 0 η_lr K).wHat = w_bar := by
  cases K; · exact ⟨rfl, rfl⟩
  dsimp only [wrapMultiStep, wrapMultiStepStep]; split_ifs <;>
    exact ⟨structuredMultipliers_zero_tau hreg _ _ _, structuredWeights_zero_tau hreg _ _ _⟩
/-- At $\varepsilon = 0$ and $K \ge 1$, multistep WRAP coincides with one-step pure reweighting. -/
theorem wrapMultiStep_zero_eps (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) (ϕ : ℝ → ℝ≥0∞)
    (w_bar : Fin M → ℝ) (X_batch : Fin M → WTraj κ lam p) (L : WTraj κ lam p → ℝ) (τ η_lr : ℝ)
    {K : ℕ} (hK : 1 ≤ K) : let st := wrapMultiStep κ lam p ϕ w_bar X_batch L 0 τ η_lr K
    st.XHat = X_batch ∧ st.b = 0 ∧ st.d = 0 ∧
      st.a = structuredMultipliers ϕ w_bar X_batch L τ ∧
      st.wHat = structuredWeights ϕ w_bar X_batch L τ := by
  have hstep {st : WrapMultiStepState (M := M) κ lam p} (hb : st.b = 0) :
      wrapMultiStepStep κ lam p ϕ w_bar X_batch L 0 τ η_lr st =
        { a := structuredMultipliers ϕ w_bar X_batch L τ,
          wHat := structuredWeights ϕ w_bar X_batch L τ, d := 0, b := 0, XHat := X_batch } := by
    have hX : (fun n : Fin M ↦ X_batch n + st.b n • st.d n) = X_batch := by ext n i t; simp [hb]
    dsimp only [wrapMultiStepStep]; rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (0 : ℝ) h).elim, hX]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hK); clear hK
  have heq : wrapMultiStep κ lam p ϕ w_bar X_batch L 0 τ η_lr (m + 1) =
      { a := structuredMultipliers ϕ w_bar X_batch L τ,
        wHat := structuredWeights ϕ w_bar X_batch L τ, d := 0, b := 0, XHat := X_batch } := by
    induction m with | zero => exact hstep rfl | succ m ih => exact hstep (congrArg _ ih)
  intro st; dsimp only [st]; rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
end MultiStepWRAP
section ExponentialTilting
/-- Normalized exponential-tilting multipliers $a_n(s) = \exp(s L_n) / \sum_j w_j \exp(s L_j)$. -/
def expTiltMultipliers {N : ℕ} (w L : Fin N → ℝ) (s : ℝ) (n : Fin N) : ℝ :=
  Real.exp (s * L n) / ∑ j : Fin N, w j * Real.exp (s * L j)
private lemma sum_mul_exp_pos {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w) (L : Fin N → ℝ)
    (s : ℝ) : 0 < ∑ j : Fin N, w j * Real.exp (s * L j) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin N, 0 < w j := by
    by_contra! hall; linarith [hw.sum_eq_one,
      Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ le_antisymm (hall j) (hw.nonneg j)]
  exact lt_of_lt_of_le (mul_pos hj₀ (Real.exp_pos _)) (Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (hw.nonneg j) (Real.exp_pos _).le) (Finset.mem_univ j₀))
/-- Strict positivity of `expTiltMultipliers w L s n` for any simplex weight vector $w$. -/
theorem expTiltMultipliers_pos {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w) (L : Fin N → ℝ)
    (s : ℝ) (n : Fin N) : 0 < expTiltMultipliers w L s n :=
  div_pos (Real.exp_pos _) (sum_mul_exp_pos hw L s)
/-- Normalization identity $\sum_{n=1}^N w_n a_n(s) = 1$ for `expTiltMultipliers`. -/
theorem sum_mul_expTiltMultipliers_eq_one {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w)
    (L : Fin N → ℝ) (s : ℝ) : ∑ n : Fin N, w n * expTiltMultipliers w L s n = 1 := by
  simp_rw [expTiltMultipliers, ← mul_div_assoc, ← Finset.sum_div]
  exact div_self (sum_mul_exp_pos hw L s).ne'
/-- Exponentially tilted weights $n \mapsto w_n a_n(s)$ form a valid `IsWeightVec`. -/
theorem isWeightVec_mul_expTiltMultipliers {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w)
    (L : Fin N → ℝ) (s : ℝ) : IsWeightVec (fun n : Fin N ↦ w n * expTiltMultipliers w L s n) :=
  ⟨fun n ↦ mul_nonneg (hw.nonneg n) (expTiltMultipliers_pos hw L s n).le,
    sum_mul_expTiltMultipliers_eq_one hw L s⟩
/-- Small-parameter expansion $a_n(s) = 1 + s (L_n - \sum_j w_j L_j) + o(s)$ as $s \to 0$. -/
theorem isLittleO_expTiltMultipliers {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w)
    (L : Fin N → ℝ) (n : Fin N) :
    (fun s : ℝ ↦ expTiltMultipliers w L s n - (1 + s * (L n - ∑ j : Fin N, w j * L j))) =o[𝓝 0]
      id := by
  have hd_num : HasDerivAt (fun s : ℝ ↦ Real.exp (s * L n)) (L n) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (L n)).exp
  have hd_den : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin N, w j * Real.exp (s * L j))
      (∑ j : Fin N, w j * L j) 0 := by
    simpa using HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦
      (((hasDerivAt_id (0 : ℝ)).mul_const (L j)).exp).const_mul (w j)
  have hden0 : (∑ j : Fin N, w j * Real.exp ((0 : ℝ) * L j)) = 1 := by simp [hw.sum_eq_one]
  have hd_quot : HasDerivAt (fun s : ℝ ↦ expTiltMultipliers w L s n)
      (L n - ∑ j : Fin N, w j * L j) 0 := by
    convert hd_num.div hd_den (hden0 ▸ one_ne_zero) using 1 <;> [rfl; (rw [hden0]; simp)]
  have hexp0 : expTiltMultipliers w L 0 n = 1 := by rw [expTiltMultipliers, hden0]; simp
  refine hd_quot.isLittleO.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall sub_zero)
  dsimp only; rw [hexp0, sub_zero, smul_eq_mul]; ring
end ExponentialTilting
section JointMarketWitness
/-- Positive time-weight vector $\kappa = (1, 1, 1)$ for the two-period ($T = 2$) market witness. -/
def witnessKappa : Fin 3 → ℝ := ![1, 1, 1]
/-- Anisotropic state-component scale $\lambda = (1, 2)$ for the two-feature ($d = 2$) witness. -/
def witnessLam : Fin 2 → ℝ := ![1, 2]
private lemma witnessKappa_pos (t : Fin 3) : 0 < witnessKappa t := by
  fin_cases t <;> norm_num [witnessKappa]
private lemma witnessLam_pos (i : Fin 2) : 0 < witnessLam i := by
  fin_cases i <;> norm_num [witnessLam]
private abbrev WitnessTraj : Type := WTraj witnessKappa witnessLam 2
private lemma norm_basisTrajectory_zero (t₀ : Fin 3) :
    ‖(basisTrajectory 0 t₀ : WitnessTraj)‖ = 1 := by
  let e : WitnessTraj := basisTrajectory 0 t₀
  have hc0 : compSupNorm witnessKappa (e.toRaw 0) = 1 := le_antisymm
    (Finset.sup'_le _ _ fun t _ ↦ by fin_cases t₀ <;> fin_cases t <;> simp [e, witnessKappa])
    ((le_of_eq (by fin_cases t₀ <;> simp [e, witnessKappa] :
      (1 : ℝ) = witnessKappa t₀ * |e.toRaw 0 t₀|)).trans
        (Finset.le_sup' (fun t ↦ witnessKappa t * |e.toRaw 0 t|) (Finset.mem_univ t₀)))
  have hc1 : compSupNorm witnessKappa (e.toRaw 1) = 0 := le_antisymm
    (Finset.sup'_le _ _ fun t _ ↦ by fin_cases t <;> simp [e, witnessKappa])
    (compSupNorm_nonneg witnessKappa_pos _)
  rw [norm_eq_pathNorm (by norm_num) witnessKappa_pos witnessLam_pos, pathNorm_def,
    Fin.sum_univ_two, hc0, hc1]; norm_num [witnessLam]
/-- **Intended-domain multi-period joint non-vacuity witness**: an explicit ($d = 2, r = 1, T = 2,
N = 3, k = 1, p = 2$) nonstationary market on $\Xi = \overline{B}_{10}(0)$ inhabiting all standing
drift, risk, entropy, regularity, and positive-sensitivity assumptions simultaneously. -/
theorem exists_nonstationary_market_joint_witness :
    let hr : 1 ≤ 2 := by decide
    ∃ (Ξ : Set (WTraj witnessKappa witnessLam 2))
      (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (_ : IsProbabilityMeasure P₀)
      (P : Fin 4 → Measure (WTraj witnessKappa witnessLam 2))
      (X_rv : Fin 3 → Ω → WTraj witnessKappa witnessLam 2)
      (ϱ p₀ : ℝ) (δ : HedgingArchitecture 1 2 2 1) (Φ : (Fin 2 → Fin 3 → ℝ) → ℝ)
      (X_obs : Fin 3 → WTraj witnessKappa witnessLam 2) (w : Fin 3 → ℝ)
      (ϑ₀ : (Fin 2 → Fin 1 → ℝ) × ℝ), (IsPathSpace Ξ ∧ 0 < Metric.diam Ξ) ∧
      (NonstationarySamplingDrift P₀ Ξ P X_rv ϱ ∧ 0 < ϱ ∧
        0 < (TauCeti.wassersteinEDist ∞ (P 0) (P 1)).toReal) ∧
      (IsOCELoss (entropicOCELoss 1) ∧ IsLocallyRegularEntropy klEntropy) ∧
      LossRegularity Ξ X_obs (fun ϑ x ↦ dhLoss hr p₀ δ Φ (entropicOCELoss 1) ϑ x.toRaw) ∧
      (IsWeightVec w ∧ w 0 < w 2 ∧ 1 < effSampleSize w ∧
        0 < weightedLossStd w X_obs (fun x ↦ dhLoss hr p₀ δ Φ (entropicOCELoss 1) ϑ₀ x.toRaw) ∧
        0 < transportSensitivity witnessKappa witnessLam 2 w X_obs
          (fun x ↦ dhLoss hr p₀ δ Φ (entropicOCELoss 1) ϑ₀ x.toRaw)) := by
  intro hr; let Ξ : Set WitnessTraj := Metric.closedBall 0 10
  let e₀₀ : WitnessTraj := basisTrajectory 0 0; let e₀₂ : WitnessTraj := basisTrajectory 0 2
  have he₀₀ : ‖e₀₀‖ = 1 := norm_basisTrajectory_zero 0
  have he₀₂ : ‖e₀₂‖ = 1 := norm_basisTrajectory_zero 2
  let shiftPath (m : Fin 4) : WitnessTraj := (m.val : ℝ) • e₀₀
  have hΞ_comp : IsCompact Ξ := isCompact_closedBall 0 10
  have hΞ_path : IsPathSpace Ξ := isPathSpace_of_isCompact hΞ_comp
  have hshift_mem (m : Fin 4) : shiftPath m ∈ Ξ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he₀₀, mul_one,
      abs_of_nonneg (Nat.cast_nonneg m.val)]
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ m.isLt)).trans (by norm_num)
  have hstep_dist (n : Fin 3) : dist (shiftPath n.castSucc) (shiftPath n.succ) = 1 := by
    rw [dist_eq_norm, show shiftPath n.castSucc - shiftPath n.succ = (-1 : ℝ) • e₀₀ by
      ext i t; simp only [shiftPath, toRaw_sub, toRaw_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring,
      norm_smul, he₀₀]; simp
  have h01 : dist (shiftPath 0) (shiftPath 1) = 1 := hstep_dist 0
  have hdiam_pos : 0 < Metric.diam Ξ := lt_of_lt_of_le (h01.symm ▸ zero_lt_one)
    (Metric.dist_le_diam_of_mem hΞ_path.bounded (hshift_mem 0) (hshift_mem 1))
  let P (m : Fin 4) : Measure WitnessTraj := Measure.dirac (shiftPath m)
  let Ω : Type := Fin 3 → WitnessTraj; let P₀ : Measure Ω := Measure.pi fun n : Fin 3 ↦ P n.castSucc
  let X_rv (n : Fin 3) (ω : Ω) : WitnessTraj := ω n
  have hdrift : NonstationarySamplingDrift P₀ Ξ P X_rv 1 :=
    { drift_nonneg := zero_le_one, measurable_sample := measurable_pi_apply
      laws_probOn := fun m ↦ ⟨Measure.dirac.isProbabilityMeasure, by simp [P, hshift_mem m]⟩
      indep_sample := ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
      sample_law := fun n ↦ (measurePreserving_eval (fun m : Fin 3 ↦ P m.castSucc) n).map_eq
      step_drift := fun n ↦ by
        rw [TauCeti.wassersteinEDist_dirac_dirac ENNReal.top_ne_zero, edist_dist, hstep_dist n] }
  have hW01_pos : 0 < (TauCeti.wassersteinEDist ∞ (P 0) (P 1)).toReal := by
    rw [TauCeti.wassersteinEDist_dirac_dirac ENNReal.top_ne_zero, edist_dist, h01]; simp
  let δ : HedgingArchitecture 1 2 2 1 := fun t θ hist _ ↦ θ 0 * hist 1 ⟨t.val, t.val.lt_succ_self⟩
  let Φ (X : Fin 2 → Fin 3 → ℝ) : ℝ := X 0 2
  let X_obs : Fin 3 → WitnessTraj := ![0, e₀₂, (2 : ℝ) • e₀₂]
  have hX_obs_int (n : Fin 3) : X_obs n ∈ interior Ξ :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball.mpr (by
      rw [dist_zero_right]; fin_cases n <;> simp [X_obs, norm_smul, he₀₂]; norm_num))
  have hcoord_cd (i : Fin 2) (t : Fin 3) : ContDiff ℝ ⊤ (fun x : WitnessTraj ↦ x.toRaw i t) :=
    (LinearMap.toContinuousLinearMap
      ⟨⟨fun x : WitnessTraj ↦ x.toRaw i t, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩).contDiff
  have hloss_cd (ϑ : (Fin 2 → Fin 1 → ℝ) × ℝ) :
      ContDiff ℝ ⊤ (fun x : WitnessTraj ↦ dhLoss hr 0 δ Φ (entropicOCELoss 1) ϑ x.toRaw) := by
    have hpnl_cd : ContDiff ℝ ⊤ (fun x : WitnessTraj ↦ pnl hr 0 δ Φ ϑ.1 x.toRaw) := by
      rw [show (fun x : WitnessTraj ↦ pnl hr 0 δ Φ ϑ.1 x.toRaw) =
          fun x ↦ (ϑ.1 0 0 * x.toRaw 1 0 * (x.toRaw 0 1 - x.toRaw 0 0) +
            ϑ.1 1 0 * x.toRaw 1 1 * (x.toRaw 0 2 - x.toRaw 0 1)) - x.toRaw 0 2 by
        ext x; simp only [pnl_def, zero_add, Fin.sum_univ_two, Fin.sum_univ_one, holdingsAt_apply,
          δ, pathPrefix_apply, assetPrices_apply, Φ]; rfl]
      exact (((contDiff_const.mul (hcoord_cd 1 0)).mul ((hcoord_cd 0 1).sub (hcoord_cd 0 0))).add
        ((contDiff_const.mul (hcoord_cd 1 1)).mul ((hcoord_cd 0 2).sub (hcoord_cd 0 1)))).sub
          (hcoord_cd 0 2)
    change ContDiff ℝ ⊤ (fun x : WitnessTraj ↦
      ϑ.2 + (Real.exp (1 * (-pnl hr 0 δ Φ ϑ.1 x.toRaw - ϑ.2)) - 1) / 1)
    exact contDiff_const.add (((Real.contDiff_exp.comp
      (contDiff_const.mul (hpnl_cd.neg.sub contDiff_const))).sub contDiff_const).div_const 1)
  have hreg_loss : LossRegularity Ξ X_obs
      (fun ϑ x ↦ dhLoss hr 0 δ Φ (entropicOCELoss 1) ϑ x.toRaw) :=
    { mem_interior := hX_obs_int, measurable_loss := fun ϑ ↦ (hloss_cd ϑ).continuous.measurable
      bdd_on_pathSpace := fun ϑ ↦
        let ⟨B, hB⟩ := (hΞ_comp.image (continuous_abs.comp (hloss_cd ϑ).continuous)).bddAbove
        ⟨B, fun x hx ↦ hB ⟨x, hx, rfl⟩⟩
      taylor_at_sample := fun ϑ n ↦
        isLittleO_sub_pathInner_pathGrad ((hloss_cd ϑ).differentiable (by simp) (X_obs n)) }
  let w : Fin 3 → ℝ := truncatedPolyWeights 2 10 1 3
  have hw : IsWeightVec w := isWeightVec_truncatedPolyWeights_of_lt (by decide) 2 (by norm_num)
  have ⟨hw0, hw1, hw2⟩ : w 0 = 1 / 16 ∧ w 1 = 6 / 16 ∧ w 2 = 9 / 16 := by
    simp [w, truncatedPolyWeights_def, Fin.sum_univ_three, truncatedPolyRaw_apply]; norm_num
  let ϑ₀ : (Fin 2 → Fin 1 → ℝ) × ℝ := (fun _ _ ↦ 1, 0)
  let L₀ : WitnessTraj → ℝ := fun x ↦ dhLoss hr 0 δ Φ (entropicOCELoss 1) ϑ₀ x.toRaw
  have hL₀_line (s : ℝ) : L₀ (s • e₀₂) = Real.exp s - 1 := by
    have hpnl_line : pnl hr 0 δ Φ ϑ₀.1 (s • e₀₂).toRaw = -s := by
      rw [pnl_def, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [holdingsAt_apply, δ, pathPrefix_apply, assetPrices_apply, Φ, e₀₂]
    change ϑ₀.2 + entropicOCELoss 1 (-pnl hr 0 δ Φ ϑ₀.1 (s • e₀₂).toRaw - ϑ₀.2) = Real.exp s - 1
    rw [hpnl_line]; simp [ϑ₀, entropicOCELoss_apply]
  have hσ_pos : 0 < weightedLossStd w X_obs L₀ := weightedLossStd_pos_of_ne hw (n₁ := 0) (n₂ := 1)
    (by rw [hw0]; norm_num) (by rw [hw1]; norm_num) (by
      rw [show L₀ (X_obs 0) = 0 by simpa [X_obs] using hL₀_line 0,
        show L₀ (X_obs 1) = Real.exp 1 - 1 by simpa [X_obs] using hL₀_line 1]
      exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)).ne)
  have hgrad_ne : pathGrad L₀ (X_obs 0) ≠ 0 := fun h0 ↦ by
    have hg : HasDerivAt (fun s : ℝ ↦ s • e₀₂) e₀₂ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀₂
    have hd_fderiv : HasDerivAt (L₀ ∘ fun s : ℝ ↦ s • e₀₂) ((fderiv ℝ L₀ 0) e₀₂) 0 :=
      (((hloss_cd ϑ₀).differentiable (by simp) 0).hasFDerivAt).comp_hasDerivAt_of_eq 0 hg
        (zero_smul ℝ e₀₂).symm
    have hd_exp : HasDerivAt (L₀ ∘ fun s : ℝ ↦ s • e₀₂) 1 0 := by
      change HasDerivAt (fun s : ℝ ↦ L₀ (s • e₀₂)) 1 0
      simp_rw [hL₀_line]; simpa using (Real.hasDerivAt_exp 0).sub_const 1
    linarith [hd_fderiv.unique hd_exp, show (fderiv ℝ L₀ 0) e₀₂ = 0 by
      simpa [X_obs, pathGrad_def, e₀₂] using congrArg (fun G : WitnessTraj ↦ G.toRaw 0 2) h0]
  exact ⟨Ξ, Ω, inferInstance, P₀, inferInstance, P, X_rv, 1, 0, δ, Φ, X_obs, w, ϑ₀,
    ⟨hΞ_path, hdiam_pos⟩, ⟨hdrift, zero_lt_one, hW01_pos⟩,
    ⟨isOCELoss_entropicOCELoss zero_lt_one, isLocallyRegularEntropy_klEntropy⟩, hreg_loss,
    ⟨hw, by rw [hw0, hw2]; norm_num,
      by rw [effSampleSize_def, Fin.sum_univ_three, hw0, hw1, hw2]; norm_num, hσ_pos,
      transportSensitivity_pos_of_pathGrad_ne_zero witnessKappa_pos witnessLam_pos
        hw (n₀ := 0) (by rw [hw0]; norm_num) hgrad_ne⟩⟩
end JointMarketWitness
end Papers.arxiv_2610_07162
