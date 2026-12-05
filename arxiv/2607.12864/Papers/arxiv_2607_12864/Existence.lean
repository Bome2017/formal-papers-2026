module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.HeatEstimates

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spatial Muller's Ratchet: Existence of Non-Negative Mild Solutions

Unconditional construction of global non-negative mild solutions to the deterministic spatial
Muller's ratchet PDE system under standard Lean axioms (`arXiv:2607.12864`), together with
finiteness of the weighted space-time slab measure $\hat{\lambda}$ and existence in
$L_{4\deg q_-}([0, T] \times \mathbb{R}, \hat{\lambda}; \ell_1)$.

## Main declarations

* `instIsFiniteMeasureWeightedSlabMeasure`, `weightedSlabMeasure_univ_lt_top`: finiteness of the
  weighted slab measure `weightedSlabMeasure T` for every $T \in \mathbb{R}$.
* `memLp_weightedSlabMeasure_of_memLp_top`: continuous embedding from
  $L_\infty([0, T] \times \mathbb{R}; \ell_1)$ into $L_r([0, T] \times \mathbb{R},
  \hat{\lambda}; \ell_1)$.
* `exists_global_nonneg_mildSolution`: unconditional existence of a global $\ell_1^+$-valued mild
  solution satisfying the pointwise Duhamel equation on $[0, \infty) \times \mathbb{R}$ and
  belonging to $L_\infty([0, T] \times \mathbb{R}; \ell_1)$ for every $T > 0$.
* `exists_mildSolution_weightedSlab`: local mild solution existence in
  $L_{4\deg q_-}([0, T] \times \mathbb{R}, \hat{\lambda}; \ell_1)$ with Lebesgue-a.e.
  non-negative coordinates.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_measure_time_space_box_i}`, `\label{Paper02_functional_space_L1_l1}`:
    `instIsFiniteMeasureWeightedSlabMeasure`, `weightedSlabMeasure_univ_lt_top`,
    `memLp_weightedSlabMeasure_of_memLp_top`.
  * `\label{Paper02_absolutely_continuity_limiting_process}` (Proposition 5.6),
    `\label{Paper02_coordinate_wise_strong_duhamel}`:
    `exists_global_nonneg_mildSolution`, `exists_mildSolution_weightedSlab`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-! ### 1. Finiteness of the Weighted Slab Measure and $L_\infty \hookrightarrow L_r$ -/

/-- The weighted space-time slab measure $\hat{\lambda}$ on $[0, T] \times \mathbb{R}$ is a finite
measure for every $T \in \mathbb{R}$. -/
instance instIsFiniteMeasureWeightedSlabMeasure (T : ℝ) :
    IsFiniteMeasure (weightedSlabMeasure T) := by
  rw [weightedSlabMeasure_def]
  have hprod : volume.restrict (Icc (0 : ℝ) T ×ˢ (univ : Set ℝ)) =
      (volume.restrict (Icc (0 : ℝ) T)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (fun p : ℝ × ℝ ↦ 1 / (1 + |p.2| ^ 2))
      (volume.restrict (Icc (0 : ℝ) T ×ˢ (univ : Set ℝ))) := by
    rw [hprod]
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc (0 : ℝ) T)) :=
      integrableOn_const measure_Icc_lt_top.ne
    exact (h1.mul_prod integrable_inv_one_add_sq).congr (Eventually.of_forall fun p ↦ by
      simp [sq_abs, one_div])
  exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral

/-- Total mass finiteness $\hat{\lambda}(\mathbb{R}^2) < \infty$ of `weightedSlabMeasure T`. -/
theorem weightedSlabMeasure_univ_lt_top (T : ℝ) : weightedSlabMeasure T univ < ⊤ :=
  measure_lt_top (weightedSlabMeasure T) univ

/-- Every essentially bounded measurable field on $[0, T] \times \mathbb{R}$ belongs to
$L_r([0, T] \times \mathbb{R}, \hat{\lambda}; \ell_1)$ for every exponent $r \in [0, \infty]$. -/
theorem memLp_weightedSlabMeasure_of_memLp_top {T : ℝ} {r : ℝ≥0∞} {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hu : MemLp (Function.uncurry u) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ))) :
    MemLp (Function.uncurry u) r (weightedSlabMeasure T) := by
  have hac : weightedSlabMeasure T ≪ volume.restrict (Icc (0 : ℝ) T ×ˢ univ) := by
    rw [weightedSlabMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have htop : MemLp (Function.uncurry u) ⊤ (weightedSlabMeasure T) :=
    memLp_top_of_bound (hu.aestronglyMeasurable.mono_ac hac)
      (eLpNorm (Function.uncurry u) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ))).toReal
      (hac.ae_le (ae_norm_le_eLpNorm_toReal hu))
  exact htop.mono_exponent le_top

/-! ### 2. Positive-Part Projection, Radial Retraction, and Damped Truncated Reaction -/

private lemma memℓp_posPart (z : ℓ¹(ℕ, ℝ)) : Memℓp (fun k : ℕ ↦ max (z k) 0) 1 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (summable_abs_lp_one z)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  rw [abs_of_nonneg (le_max_right (z k) 0)]
  exact max_le_iff.mpr ⟨le_abs_self (z k), abs_nonneg (z k)⟩

private def posPartLp (z : ℓ¹(ℕ, ℝ)) : ℓ¹(ℕ, ℝ) :=
  ⟨fun k ↦ max (z k) 0, memℓp_posPart z⟩

private lemma posPartLp_apply (z : ℓ¹(ℕ, ℝ)) (k : ℕ) : posPartLp z k = max (z k) 0 := rfl

private lemma isNonnegSeq_posPartLp (z : ℓ¹(ℕ, ℝ)) : IsNonnegSeq (posPartLp z) :=
  fun k ↦ le_max_right (z k) 0

private lemma posPartLp_eq_self {z : ℓ¹(ℕ, ℝ)} (hz : IsNonnegSeq z) : posPartLp z = z := by
  ext k; exact max_eq_left (hz k)

private lemma norm_posPartLp_sub_le (z z' : ℓ¹(ℕ, ℝ)) :
    ‖posPartLp z - posPartLp z'‖ ≤ ‖z - z'‖ := by
  rw [norm_lp_one_eq_tsum_abs, norm_lp_one_eq_tsum_abs]
  refine (summable_abs_lp_one _).tsum_le_tsum (fun k ↦ ?_) (summable_abs_lp_one _)
  simp only [lp.coeFn_sub, Pi.sub_apply, posPartLp_apply]
  rcases le_total (z k) 0 with h1 | h1 <;> rcases le_total (z' k) 0 with h2 | h2
  · simp [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2,
      abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left h1, max_eq_left h2]

private lemma norm_posPartLp_le (z : ℓ¹(ℕ, ℝ)) : ‖posPartLp z‖ ≤ ‖z‖ := by
  simpa [posPartLp_eq_self isNonnegSeq_zero] using norm_posPartLp_sub_le z 0

private def retractNonnegBall (R : ℝ) (z : ℓ¹(ℕ, ℝ)) : ℓ¹(ℕ, ℝ) :=
  if ‖posPartLp z‖ ≤ R then posPartLp z else (R / ‖posPartLp z‖) • posPartLp z

private lemma isNonnegSeq_retractNonnegBall {R : ℝ} (hR : 0 < R) (z : ℓ¹(ℕ, ℝ)) :
    IsNonnegSeq (retractNonnegBall R z) := by
  dsimp [retractNonnegBall]; split_ifs with hle
  · exact isNonnegSeq_posPartLp z
  · push Not at hle; exact (isNonnegSeq_posPartLp z).smul (div_nonneg hR.le (hR.trans hle).le)

private lemma norm_retractNonnegBall_le_R {R : ℝ} (hR : 0 < R) (z : ℓ¹(ℕ, ℝ)) :
    ‖retractNonnegBall R z‖ ≤ R := by
  dsimp [retractNonnegBall]; split_ifs with hle
  · exact hle
  · push Not at hle
    have hw : 0 < ‖posPartLp z‖ := hR.trans hle
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hw.le), div_mul_cancel₀ R hw.ne']

private lemma norm_retractNonnegBall_le_norm {R : ℝ} (hR : 0 < R) (z : ℓ¹(ℕ, ℝ)) :
    ‖retractNonnegBall R z‖ ≤ ‖z‖ := by
  dsimp [retractNonnegBall]; split_ifs with hle
  · exact norm_posPartLp_le z
  · push Not at hle
    have hw : 0 < ‖posPartLp z‖ := hR.trans hle
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hw.le), div_mul_cancel₀ R hw.ne']
    exact hle.le.trans (norm_posPartLp_le z)

private lemma retractNonnegBall_eq_self {R : ℝ} {z : ℓ¹(ℕ, ℝ)} (hz : IsNonnegSeq z)
    (hzR : ‖z‖ ≤ R) : retractNonnegBall R z = z := by
  simp [retractNonnegBall, posPartLp_eq_self hz, hzR]

private lemma norm_radial_sub_le {R : ℝ} (hR : 0 < R) (w w' : ℓ¹(ℕ, ℝ)) :
    ‖(if ‖w‖ ≤ R then w else (R / ‖w‖) • w) -
      (if ‖w'‖ ≤ R then w' else (R / ‖w'‖) • w')‖ ≤ 2 * ‖w - w'‖ := by
  have hmixed {a b : ℓ¹(ℕ, ℝ)} (ha : R < ‖a‖) (hb : ‖b‖ ≤ R) :
      ‖(R / ‖a‖) • a - b‖ ≤ 2 * ‖a - b‖ := by
    have ha0 : 0 < ‖a‖ := hR.trans ha
    have hr_nn : 0 ≤ R / ‖a‖ := div_nonneg hR.le ha0.le
    have hr_le : R / ‖a‖ ≤ 1 := (div_le_one ha0).mpr ha.le
    rw [show (R / ‖a‖) • a - b = (R / ‖a‖) • (a - b) + (R / ‖a‖ - 1) • b by
      rw [smul_sub, sub_smul, one_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr_nn, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hr_le), neg_sub]
    have h1 : R / ‖a‖ * ‖a - b‖ ≤ ‖a - b‖ := mul_le_of_le_one_left (norm_nonneg _) hr_le
    have hb_div : ‖b‖ / ‖a‖ ≤ 1 := (div_le_one ha0).mpr (hb.trans ha.le)
    have h2 : (1 - R / ‖a‖) * ‖b‖ ≤ ‖a - b‖ :=
      calc (1 - R / ‖a‖) * ‖b‖ = (‖a‖ - R) * (‖b‖ / ‖a‖) := by field_simp [ha0.ne']
        _ ≤ (‖a‖ - R) * 1 := mul_le_mul_of_nonneg_left hb_div (sub_nonneg.mpr ha.le)
        _ ≤ ‖a‖ - ‖b‖ := by linarith
        _ ≤ ‖a - b‖ := norm_sub_norm_le a b
    linarith
  by_cases hw : ‖w‖ ≤ R <;> by_cases hw' : ‖w'‖ ≤ R <;>
    simp only [hw, hw', ite_true, ite_false]
  · linarith [norm_nonneg (w - w')]
  · push Not at hw'; rw [norm_sub_rev, norm_sub_rev w w']; exact hmixed hw' hw
  · push Not at hw; exact hmixed hw hw'
  · push Not at hw hw'
    have hw0 : 0 < ‖w‖ := hR.trans hw
    have hw'0 : 0 < ‖w'‖ := hR.trans hw'
    have hr_nn : 0 ≤ R / ‖w‖ := div_nonneg hR.le hw0.le
    have hr_le : R / ‖w‖ ≤ 1 := (div_le_one hw0).mpr hw.le
    rw [show (R / ‖w‖) • w - (R / ‖w'‖) • w' =
        (R / ‖w‖) • (w - w') + (R / ‖w‖ - R / ‖w'‖) • w' by rw [smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr_nn, Real.norm_eq_abs]
    have h1 : R / ‖w‖ * ‖w - w'‖ ≤ ‖w - w'‖ := mul_le_of_le_one_left (norm_nonneg _) hr_le
    have h2 : |R / ‖w‖ - R / ‖w'‖| * ‖w'‖ ≤ ‖w - w'‖ := by
      rw [show R / ‖w‖ - R / ‖w'‖ = R * (‖w'‖ - ‖w‖) / (‖w‖ * ‖w'‖) by
        field_simp [hw0.ne', hw'0.ne'], abs_div, abs_mul, abs_of_pos hR,
        abs_of_pos (mul_pos hw0 hw'0)]
      calc R * |‖w'‖ - ‖w‖| / (‖w‖ * ‖w'‖) * ‖w'‖
          = (R / ‖w‖) * |‖w'‖ - ‖w‖| := by field_simp [hw0.ne', hw'0.ne']
        _ ≤ 1 * ‖w - w'‖ := by
            rw [abs_sub_comm]
            exact mul_le_mul hr_le (abs_norm_sub_norm_le w w') (abs_nonneg _) zero_le_one
        _ = ‖w - w'‖ := one_mul _
    linarith

private lemma norm_retractNonnegBall_sub_le {R : ℝ} (hR : 0 < R) (z z' : ℓ¹(ℕ, ℝ)) :
    ‖retractNonnegBall R z - retractNonnegBall R z'‖ ≤ 2 * ‖z - z'‖ :=
  (norm_radial_sub_le hR (posPartLp z) (posPartLp z')).trans
    (mul_le_mul_of_nonneg_left (norm_posPartLp_sub_le z z') (by norm_num))

private lemma exists_reactionTerm_bound_of_le {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : 0 < R) :
    ∃ B_F ≥ 0, ∀ z : ℓ¹(ℕ, ℝ), IsNonnegSeq z → ‖z‖ ≤ R →
      ‖reactionTerm s qPos qNeg μ z‖ ≤ B_F := by
  obtain ⟨Bp, hBp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (f := fun u : ℝ ↦ qPos.eval u) qPos.continuous.continuousOn
  obtain ⟨Bn, hBn⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (f := fun u : ℝ ↦ qNeg.eval u) qNeg.continuous.continuousOn
  refine ⟨R * (max Bp 0 + max Bn 0), by positivity, fun z hz hzR ↦ ?_⟩
  have hqp : qPos.eval ‖z‖ ≤ max Bp 0 :=
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBp ‖z‖ ⟨norm_nonneg z, hzR⟩)).trans
      (le_max_left _ _)
  have hqn : qNeg.eval ‖z‖ ≤ max Bn 0 :=
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBn ‖z‖ ⟨norm_nonneg z, hzR⟩)).trans
      (le_max_left _ _)
  exact (norm_reactionTerm_le hs hq hμ hz).trans
    (mul_le_mul hzR (add_le_add hqp hqn)
      (add_nonneg (hq.eval_nonneg_pos _ (norm_nonneg z))
        (hq.eval_nonneg_neg _ (norm_nonneg z))) hR.le)

private def dampedReaction (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ R Λ : ℝ)
    (z : ℓ¹(ℕ, ℝ)) : ℓ¹(ℕ, ℝ) :=
  reactionTerm s qPos qNeg μ (retractNonnegBall R z) + Λ • retractNonnegBall R z

private lemma isNonnegSeq_dampedReaction {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {R Λ : ℝ} (hR : 0 < R)
    (hΛ : ∀ u ∈ Icc (0 : ℝ) R, qNeg.eval u ≤ Λ) (z : ℓ¹(ℕ, ℝ)) :
    IsNonnegSeq (dampedReaction s qPos qNeg μ R Λ z) := by
  intro k
  let w := retractNonnegBall R z
  have hw : IsNonnegSeq w := isNonnegSeq_retractNonnegBall hR z
  have hwR : ‖w‖ ≤ R := norm_retractNonnegBall_le_R hR z
  have hqp : 0 ≤ qPos.eval ‖w‖ := hq.eval_nonneg_pos ‖w‖ (norm_nonneg w)
  have hqΛ : 0 ≤ Λ - qNeg.eval ‖w‖ := sub_nonneg.mpr (hΛ ‖w‖ ⟨norm_nonneg w, hwR⟩)
  have h1m : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
  change 0 ≤ (reactionTerm s qPos qNeg μ w + Λ • w) k
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    reactionTerm_apply hs, reactionTermCoord_def]
  have hsh : 0 ≤ (if 1 ≤ k then s (k - 1) * μ * w (k - 1) else 0) := by
    split_ifs; · exact mul_nonneg (mul_nonneg (hs.nonneg _) hμ.1) (hw _)
    · exact le_rfl
  have hbirth : 0 ≤ qPos.eval ‖w‖ *
      (s k * (1 - μ) * w k + (if 1 ≤ k then s (k - 1) * μ * w (k - 1) else 0)) :=
    mul_nonneg hqp (add_nonneg (mul_nonneg (mul_nonneg (hs.nonneg k) h1m) (hw k)) hsh)
  linarith [mul_nonneg hqΛ (hw k)]

private lemma dampedReaction_bounds {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {R Λ : ℝ} (hR : 0 < R) (hΛ0 : 0 ≤ Λ) :
    ∃ B_G ≥ 0, ∃ L_G > 0,
      (∀ z : ℓ¹(ℕ, ℝ), ‖dampedReaction s qPos qNeg μ R Λ z‖ ≤ B_G) ∧
      (∀ z z' : ℓ¹(ℕ, ℝ),
        ‖dampedReaction s qPos qNeg μ R Λ z - dampedReaction s qPos qNeg μ R Λ z'‖ ≤
          L_G * ‖z - z'‖) := by
  obtain ⟨B_F, hBF, hFbdd⟩ := exists_reactionTerm_bound_of_le hs hq hμ hR
  obtain ⟨L, hL, hLip⟩ := reactionTerm_lipschitz_on_bounded hs hq hμ hR
  refine ⟨B_F + Λ * R, by positivity, 2 * (L + Λ), by positivity, fun z ↦ ?_, fun z z' ↦ ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hΛ0]
    exact add_le_add (hFbdd _ (isNonnegSeq_retractNonnegBall hR z)
      (norm_retractNonnegBall_le_R hR z))
      (mul_le_mul_of_nonneg_left (norm_retractNonnegBall_le_R hR z) hΛ0)
  · let w := retractNonnegBall R z
    let w' := retractNonnegBall R z'
    rw [show dampedReaction s qPos qNeg μ R Λ z - dampedReaction s qPos qNeg μ R Λ z' =
        (reactionTerm s qPos qNeg μ w - reactionTerm s qPos qNeg μ w') + Λ • (w - w') by
      dsimp [dampedReaction, w, w']; rw [smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hΛ0]
    have hFw := hLip w w' (isNonnegSeq_retractNonnegBall hR z)
      (isNonnegSeq_retractNonnegBall hR z') (norm_retractNonnegBall_le_R hR z)
      (norm_retractNonnegBall_le_R hR z')
    calc ‖reactionTerm s qPos qNeg μ w - reactionTerm s qPos qNeg μ w'‖ + Λ * ‖w - w'‖
        ≤ (L + Λ) * ‖w - w'‖ := by linarith
      _ ≤ (L + Λ) * (2 * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left (norm_retractNonnegBall_sub_le hR z z') (by positivity)
      _ = 2 * (L + Λ) * ‖z - z'‖ := by ring

/-! ### 3. Elementary Calculus, Heat Semigroup, and Damped Duhamel Helpers -/

private lemma integral_pow_div_factorial_Icc (L : ℝ) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    ∫ τ in Icc (0 : ℝ) t, L * ((L * τ) ^ j / (j.factorial : ℝ)) =
      (L * t) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  have hderiv (τ : ℝ) : HasDerivAt (fun s : ℝ ↦ (L * s) ^ (j + 1) / ((j + 1).factorial : ℝ))
      (L * ((L * τ) ^ j / (j.factorial : ℝ))) τ := by
    have hd := (((hasDerivAt_id τ).const_mul L).pow (j + 1)).div_const ((j + 1).factorial : ℝ)
    refine hd.congr_deriv ?_
    dsimp
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    field_simp [hne]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ L * ((L * τ) ^ j / (j.factorial : ℝ)))
      volume 0 t := (by fun_prop : Continuous _).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ) hint]
  simp [zero_pow (Nat.succ_ne_zero j)]

private lemma integral_exp_neg_mul_Icc (Λ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in Icc a b, Λ * exp (-Λ * (s - a)) = 1 - exp (-Λ * (b - a)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv (s : ℝ) : HasDerivAt (fun r : ℝ ↦ -exp (-Λ * (r - a)))
      (Λ * exp (-Λ * (s - a))) s := by
    have hd := ((((hasDerivAt_id s).sub_const a).const_mul (-Λ)).exp).neg
    refine hd.congr_deriv ?_
    dsimp
    have heq : -(exp (-Λ * (s - a)) * (-Λ * 1)) = Λ * exp (-Λ * (s - a)) := by ring
    exact heq
  have hint : IntervalIntegrable (fun s : ℝ ↦ Λ * exp (-Λ * (s - a))) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint]
  simp; ring

private lemma integral_exp_linear_Icc (Λ Mf K₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in Icc (0 : ℝ) t, exp (Λ * τ) * (K₀ + Λ * (Mf + K₀ * τ)) =
      exp (Λ * t) * (Mf + K₀ * t) - Mf := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  have hderiv (τ : ℝ) : HasDerivAt (fun s : ℝ ↦ exp (Λ * s) * (Mf + K₀ * s))
      (exp (Λ * τ) * (K₀ + Λ * (Mf + K₀ * τ))) τ := by
    have h1 := ((hasDerivAt_id τ).const_mul Λ).exp
    have h2 := (hasDerivAt_const τ Mf).add ((hasDerivAt_id τ).const_mul K₀)
    exact (h1.mul h2).congr_deriv (by dsimp; ring)
  have hint : IntervalIntegrable (fun τ : ℝ ↦ exp (Λ * τ) * (K₀ + Λ * (Mf + K₀ * τ)))
      volume 0 t := (by fun_prop : Continuous _).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ) hint]
  simp

private lemma exp_neg_mul_le_one {Λ s : ℝ} (hΛ : 0 ≤ Λ) (hs : 0 ≤ s) : exp (-Λ * s) ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΛ) hs)

private lemma norm_heatSemigroup_le_of_forall {m t : ℝ} (hm : 0 < m)
    {v : ℝ → ℓ¹(ℕ, ℝ)} {M : ℝ} (hM : ∀ y : ℝ, ‖v y‖ ≤ M) (x : ℝ) :
    ‖heatSemigroup m t v x‖ ≤ M := by
  by_cases ht : 0 < t
  · exact norm_heatSemigroup_le hm ht (Eventually.of_forall hM) x
  · rw [heatSemigroup_of_nonpos (not_lt.mp ht)]; exact hM x

private lemma heatSemigroup_const_smul (m t c : ℝ) (v : ℝ → ℓ¹(ℕ, ℝ)) (x : ℝ) :
    heatSemigroup m t (fun y ↦ c • v y) x = c • heatSemigroup m t v x := by
  rw [heatSemigroup_def, heatSemigroup_def]; split_ifs with ht
  · rw [← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ smul_comm _ _ _)
  · rfl

private lemma heatSemigroup_add_fun {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    {u v : ℝ → ℓ¹(ℕ, ℝ)} (hu : AEStronglyMeasurable u volume) {Mu : ℝ}
    (hMu : ∀ᵐ y ∂volume, ‖u y‖ ≤ Mu) (hv : AEStronglyMeasurable v volume) {Mv : ℝ}
    (hMv : ∀ᵐ y ∂volume, ‖v y‖ ≤ Mv) (x : ℝ) :
    heatSemigroup m t (fun y ↦ u y + v y) x =
      heatSemigroup m t u x + heatSemigroup m t v x := by
  rw [heatSemigroup_of_pos ht, heatSemigroup_of_pos ht, heatSemigroup_of_pos ht,
    ← integral_add (integrable_gaussianKernel_smul hm ht hu hMu x)
      (integrable_gaussianKernel_smul hm ht hv hMv x)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ smul_add _ _ _)

private lemma norm_heatSemigroup_sub_le {m t M : ℝ} (hm : 0 < m) (ht : 0 < t)
    {u v : ℝ → ℓ¹(ℕ, ℝ)} (hu : AEStronglyMeasurable u volume) {Mu : ℝ}
    (hMu : ∀ᵐ y ∂volume, ‖u y‖ ≤ Mu) (hv : AEStronglyMeasurable v volume) {Mv : ℝ}
    (hMv : ∀ᵐ y ∂volume, ‖v y‖ ≤ Mv) (hd : ∀ y : ℝ, ‖u y - v y‖ ≤ M) (x : ℝ) :
    ‖heatSemigroup m t u x - heatSemigroup m t v x‖ ≤ M := by
  have hsub : heatSemigroup m t (fun y ↦ u y - v y) x =
      heatSemigroup m t u x - heatSemigroup m t v x := by
    rw [heatSemigroup_of_pos ht, heatSemigroup_of_pos ht, heatSemigroup_of_pos ht,
      ← integral_sub (integrable_gaussianKernel_smul hm ht hu hMu x)
        (integrable_gaussianKernel_smul hm ht hv hMv x)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ smul_sub _ _ _)
  rw [← hsub]
  exact norm_heatSemigroup_le hm ht (Eventually.of_forall hd) x

private def sumRangeCLM (J : ℕ) : ℓ¹(ℕ, ℝ) →L[ℝ] ℝ :=
  ∑ k ∈ Finset.range (J + 1), lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k

private lemma sumRangeCLM_apply (J : ℕ) (z : ℓ¹(ℕ, ℝ)) :
    sumRangeCLM J z = ∑ k ∈ Finset.range (J + 1), z k :=
  sum_apply _ _ _

private lemma sum_heatSemigroup_le {m t M : ℝ} (hm : 0 < m) (ht : 0 < t)
    {g : ℝ → ℓ¹(ℕ, ℝ)} (hg : AEStronglyMeasurable g volume) {B : ℝ}
    (hB : ∀ᵐ y ∂volume, ‖g y‖ ≤ B) (J : ℕ)
    (hsum : ∀ᵐ y ∂volume, (∑ k ∈ Finset.range (J + 1), g y k) ≤ M) (x : ℝ) :
    (∑ k ∈ Finset.range (J + 1), heatSemigroup m t g x k) ≤ M := by
  have hint := integrable_gaussianKernel_smul hm ht hg hB x
  have heq : (∑ k ∈ Finset.range (J + 1), heatSemigroup m t g x k) =
      ∫ y : ℝ, gaussianKernel m t (x - y) * (∑ k ∈ Finset.range (J + 1), g y k) := by
    rw [← sumRangeCLM_apply, heatSemigroup_of_pos ht, ← (sumRangeCLM J).integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      change sumRangeCLM J (gaussianKernel m t (x - y) • g y) = _
      rw [map_smul, smul_eq_mul, sumRangeCLM_apply])
  have hint_sum : Integrable
      (fun y : ℝ ↦ gaussianKernel m t (x - y) * ∑ k ∈ Finset.range (J + 1), g y k) volume :=
    ((sumRangeCLM J).integrable_comp hint).congr (Eventually.of_forall fun y ↦ by
      change sumRangeCLM J (gaussianKernel m t (x - y) • g y) = _
      rw [map_smul, smul_eq_mul, sumRangeCLM_apply])
  rw [heq]
  refine (integral_mono_ae hint_sum ((integrable_gaussianKernel_sub hm ht x).mul_const M)
    (hsum.mono fun y hy ↦ mul_le_mul_of_nonneg_left hy (gaussianKernel_nonneg _ _ _))).trans_eq ?_
  rw [integral_mul_const, integral_gaussianKernel_sub hm ht x, one_mul]

private lemma stronglyMeasurable_heatSemigroup_uncurry (m : ℝ) {f : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ heatSemigroup m p.1 f p.2) := by
  simp_rw [heatSemigroup_def]
  exact StronglyMeasurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((((measurable_gaussianKernel_pair m).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))).stronglyMeasurable.smul
      (hf.comp_measurable measurable_snd)).integral_prod_right)
    (hf.comp_measurable measurable_snd)

private lemma stronglyMeasurable_heatSemigroup_triple (m : ℝ) {g : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hg : StronglyMeasurable (Function.uncurry g)) :
    StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦
      heatSemigroup m (q.1.1 - q.2) (g q.2) q.1.2) := by
  simp_rw [heatSemigroup_def]
  have ht : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 - q.2) :=
    (measurable_fst.comp measurable_fst).sub measurable_snd
  have hx : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) :=
    measurable_snd.comp measurable_fst
  exact StronglyMeasurable.ite (measurableSet_lt measurable_const ht)
    ((((measurable_gaussianKernel_pair m).comp
      ((ht.comp measurable_fst).prodMk
        ((hx.comp measurable_fst).sub measurable_snd))).stronglyMeasurable.smul
      (hg.comp_measurable ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd))).integral_prod_right)
    (hg.comp_measurable (measurable_snd.prodMk hx))

private lemma stronglyMeasurable_dampedDuhamel_slice (m Λ : ℝ) {g : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hg : StronglyMeasurable (Function.uncurry g)) (t x : ℝ) :
    StronglyMeasurable (fun τ : ℝ ↦
      exp (-Λ * (t - τ)) • heatSemigroup m (t - τ) (g τ) x) := by
  have hexp : Continuous (fun τ : ℝ ↦ exp (-Λ * (t - τ))) := by fun_prop
  exact hexp.measurable.stronglyMeasurable.smul
    ((stronglyMeasurable_heatSemigroup_triple m hg).comp_measurable
      ((measurable_const (a := (t, x))).prodMk measurable_id))

private lemma stronglyMeasurable_dampedDuhamel_uncurry (m Λ : ℝ) {g : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hg : StronglyMeasurable (Function.uncurry g)) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦
      ∫ τ in Icc (0 : ℝ) p.1, exp (-Λ * (p.1 - τ)) • heatSemigroup m (p.1 - τ) (g τ) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦
      ∫ τ in Icc (0 : ℝ) p.1, exp (-Λ * (p.1 - τ)) • heatSemigroup m (p.1 - τ) (g τ) p.2) =
      fun p ↦ ∫ τ : ℝ, if 0 ≤ τ ∧ τ ≤ p.1 then
        exp (-Λ * (p.1 - τ)) • heatSemigroup m (p.1 - τ) (g τ) p.2 else 0 :=
    funext fun p ↦ by
      rw [← integral_indicator measurableSet_Icc]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ by
        simp [Set.indicator, Set.mem_Icc])
  rw [heq]
  have hmset : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1.1} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hexp : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ exp (-Λ * (q.1.1 - q.2))) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_fst.comp measurable_fst).sub measurable_snd)))
  exact (StronglyMeasurable.ite hmset
    (hexp.stronglyMeasurable.smul (stronglyMeasurable_heatSemigroup_triple m hg))
    stronglyMeasurable_const).integral_prod_right

private lemma integrableOn_dampedDuhamel_of_forall {m Λ B : ℝ} (hm : 0 < m) (hΛ : 0 ≤ Λ)
    {g : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hg : StronglyMeasurable (Function.uncurry g))
    (hB : ∀ τ y : ℝ, ‖g τ y‖ ≤ B) (t x : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ exp (-Λ * (t - τ)) • heatSemigroup m (t - τ) (g τ) x)
      (Icc 0 t) volume := by
  refine (integrableOn_const (C := B) measure_Icc_lt_top.ne).mono'
    (stronglyMeasurable_dampedDuhamel_slice m Λ hg t x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_mul (exp_neg_mul_le_one hΛ (sub_nonneg.mpr hτ.2))
    (norm_heatSemigroup_le_of_forall hm (hB τ) x) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul B)

private def slabCut (T : ℝ) (g : ℝ → ℝ → ℓ¹(ℕ, ℝ)) (τ y : ℝ) : ℓ¹(ℕ, ℝ) :=
  if τ ∈ Ioc (0 : ℝ) T then g τ y else 0

private lemma stronglyMeasurable_slabCut (T : ℝ) {g : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hg : StronglyMeasurable (Function.uncurry g)) :
    StronglyMeasurable (Function.uncurry (slabCut T g)) :=
  StronglyMeasurable.ite (measurableSet_Ioc.preimage measurable_fst) hg stronglyMeasurable_const

private lemma dampedDuhamel_slabCut_eq (m T Λ : ℝ) (g : ℝ → ℝ → ℓ¹(ℕ, ℝ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    (∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) • heatSemigroup m (t - τ) (slabCut T g τ) x) =
      ∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) • heatSemigroup m (t - τ) (g τ) x := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume 0)] with τ hτ hne0
  have hτIoc : τ ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne0), hτ.2.trans ht.2⟩
  have heq : slabCut T g τ = g τ := funext fun _ ↦ by simp only [slabCut, hτIoc, ite_true]
  rw [heq]

/-! ### 4. Slab Mild Solution Construction via Picard Iteration and Damping Cancellation -/

private def picardIter (m T Λ : ℝ) (f : ℝ → ℓ¹(ℕ, ℝ)) (G : ℓ¹(ℕ, ℝ) → ℓ¹(ℕ, ℝ)) :
    ℕ → ℝ → ℝ → ℓ¹(ℕ, ℝ)
  | 0, t, x => if t ∈ Icc (0 : ℝ) T then exp (-Λ * t) • heatSemigroup m t f x else 0
  | n + 1, t, x =>
      if t ∈ Icc (0 : ℝ) T then
        exp (-Λ * t) • heatSemigroup m t f x +
          ∫ τ in Icc (0 : ℝ) t,
            exp (-Λ * (t - τ)) •
              heatSemigroup m (t - τ) (fun y ↦ G (picardIter m T Λ f G n τ y)) x
      else 0

private lemma picardIter_props {m T Λ B_G : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hΛ0 : 0 ≤ Λ) (hBG : 0 ≤ B_G) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {G : ℓ¹(ℕ, ℝ) → ℓ¹(ℕ, ℝ)} (hG_cont : Continuous G)
    (hG_nn : ∀ z, IsNonnegSeq (G z)) (hG_bdd : ∀ z, ‖G z‖ ≤ B_G) (n : ℕ) :
    StronglyMeasurable (Function.uncurry (picardIter m T Λ f G n)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (picardIter m T Λ f G n t x)) ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ,
        ‖picardIter m T Λ f G n t x‖ ≤ (eLpNorm f ⊤ volume).toReal + T * B_G) := by
  let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
  have hf_ae : ∀ᵐ y ∂volume, ‖f y‖ ≤ Mf := ae_norm_le_eLpNorm_toReal hf.memLp_top
  have hmset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) T} :=
    measurableSet_Icc.preimage measurable_fst
  have hbase : StronglyMeasurable (fun p : ℝ × ℝ ↦ exp (-Λ * p.1) • heatSemigroup m p.1 f p.2) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_fst)).stronglyMeasurable.smul
      (stronglyMeasurable_heatSemigroup_uncurry m hf.stronglyMeasurable)
  induction n with
  | zero =>
    refine ⟨StronglyMeasurable.ite hmset hbase stronglyMeasurable_const,
      fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
    · simp only [picardIter, ht, ite_true]
      exact (isNonnegSeq_heatSemigroup hm ht.1 hf.stronglyMeasurable.aestronglyMeasurable
        hf_ae hf.nonneg x).smul (exp_pos _).le
    · have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
      simp only [picardIter, htIcc, ite_true]
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      have h1 : exp (-Λ * t) * ‖heatSemigroup m t f x‖ ≤ 1 * Mf :=
        mul_le_mul (exp_neg_mul_le_one hΛ0 ht.1.le) (norm_heatSemigroup_le hm ht.1 hf_ae x)
          (norm_nonneg _) zero_le_one
      linarith [mul_nonneg hT.le hBG]
  | succ n ih =>
    have hGn_sm :
        StronglyMeasurable (Function.uncurry fun τ y ↦ G (picardIter m T Λ f G n τ y)) :=
      hG_cont.comp_stronglyMeasurable ih.1
    refine ⟨StronglyMeasurable.ite hmset
      (hbase.add (stronglyMeasurable_dampedDuhamel_uncurry m Λ hGn_sm))
      stronglyMeasurable_const, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
    · simp only [picardIter, ht, ite_true]
      refine ((isNonnegSeq_heatSemigroup hm ht.1 hf.stronglyMeasurable.aestronglyMeasurable
        hf_ae hf.nonneg x).smul (exp_pos _).le).add
        (isNonnegSeq_integral
          (integrableOn_dampedDuhamel_of_forall hm hΛ0 hGn_sm (fun _ _ ↦ hG_bdd _) t x) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact (isNonnegSeq_heatSemigroup hm (sub_nonneg.mpr hτ.2)
        (hGn_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hG_bdd _) (fun _ ↦ hG_nn _) x).smul (exp_pos _).le
    · have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
      simp only [picardIter, htIcc, ite_true]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      have h1 : exp (-Λ * t) * ‖heatSemigroup m t f x‖ ≤ Mf := by
        simpa using mul_le_mul (exp_neg_mul_le_one hΛ0 ht.1.le)
          (norm_heatSemigroup_le hm ht.1 hf_ae x) (norm_nonneg _) zero_le_one
      have h2 : ‖∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) •
          heatSemigroup m (t - τ) (fun y ↦ G (picardIter m T Λ f G n τ y)) x‖ ≤ T * B_G := by
        refine (norm_integral_le_of_norm_le
          (integrableOn_const (C := B_G) measure_Icc_lt_top.ne) ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
          exact (mul_le_mul (exp_neg_mul_le_one hΛ0 (sub_nonneg.mpr hτ.2))
            (norm_heatSemigroup_le_of_forall hm (fun _ ↦ hG_bdd _) x)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul B_G)
        · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            sub_zero, ENNReal.toReal_ofReal ht.1.le]
          exact mul_le_mul_of_nonneg_right ht.2 hBG
      linarith

private lemma picardIter_diff_le {m T Λ B_G L_G : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hΛ0 : 0 ≤ Λ) (hBG : 0 ≤ B_G) (hLG : 0 < L_G) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {G : ℓ¹(ℕ, ℝ) → ℓ¹(ℕ, ℝ)} (hG_cont : Continuous G) (hG_nn : ∀ z, IsNonnegSeq (G z))
    (hG_bdd : ∀ z, ‖G z‖ ≤ B_G) (hG_lip : ∀ z z', ‖G z - G z'‖ ≤ L_G * ‖z - z'‖) (n : ℕ) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      ‖picardIter m T Λ f G (n + 1) t x - picardIter m T Λ f G n t x‖ ≤
        (B_G * T) * ((L_G * t) ^ n / (n.factorial : ℝ)) := by
  induction n with
  | zero =>
    intro t ht x
    simp only [picardIter, ht, ite_true, add_sub_cancel_left, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (C := B_G) measure_Icc_lt_top.ne) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact (mul_le_mul (exp_neg_mul_le_one hΛ0 (sub_nonneg.mpr hτ.2))
        (norm_heatSemigroup_le_of_forall hm (fun _ ↦ hG_bdd _) x)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul B_G)
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht.1]
      nlinarith [ht.2]
  | succ n ih =>
    intro t ht x
    have hGn1 : StronglyMeasurable
        (Function.uncurry fun τ y ↦ G (picardIter m T Λ f G (n + 1) τ y)) :=
      hG_cont.comp_stronglyMeasurable
        (picardIter_props hm hT hΛ0 hBG hf hG_cont hG_nn hG_bdd (n + 1)).1
    have hGn0 : StronglyMeasurable
        (Function.uncurry fun τ y ↦ G (picardIter m T Λ f G n τ y)) :=
      hG_cont.comp_stronglyMeasurable
        (picardIter_props hm hT hΛ0 hBG hf hG_cont hG_nn hG_bdd n).1
    have hp2 : picardIter m T Λ f G (n + 2) t x = exp (-Λ * t) • heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) •
          heatSemigroup m (t - τ) (fun y ↦ G (picardIter m T Λ f G (n + 1) τ y)) x := by
      rw [picardIter]; simp only [ht, ite_true]
    have hp1 : picardIter m T Λ f G (n + 1) t x = exp (-Λ * t) • heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) •
          heatSemigroup m (t - τ) (fun y ↦ G (picardIter m T Λ f G n τ y)) x := by
      rw [picardIter]; simp only [ht, ite_true]
    rw [hp2, hp1, add_sub_add_left_eq_sub, ← integral_sub
      (integrableOn_dampedDuhamel_of_forall hm hΛ0 hGn1 (fun _ _ ↦ hG_bdd _) t x)
      (integrableOn_dampedDuhamel_of_forall hm hΛ0 hGn0 (fun _ _ ↦ hG_bdd _) t x)]
    have hmaj : IntegrableOn
        (fun τ : ℝ ↦ (B_G * T) * (L_G * ((L_G * τ) ^ n / (n.factorial : ℝ))))
        (Icc 0 t) volume := (by fun_prop : Continuous _).integrableOn_Icc
    refine (norm_integral_le_of_norm_le hmaj ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hne
      have hpos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)
      have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      have hhs := norm_heatSemigroup_sub_le hm hpos
        (hGn1.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hG_bdd _)
        (hGn0.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hG_bdd _)
        (fun y ↦ (hG_lip _ _).trans (mul_le_mul_of_nonneg_left (ih τ hτT y) hLG.le)) x
      calc exp (-Λ * (t - τ)) *
            ‖heatSemigroup m (t - τ) (fun y ↦ G (picardIter m T Λ f G (n + 1) τ y)) x -
              heatSemigroup m (t - τ) (fun y ↦ G (picardIter m T Λ f G n τ y)) x‖
          ≤ 1 * (L_G * ((B_G * T) * ((L_G * τ) ^ n / (n.factorial : ℝ)))) :=
            mul_le_mul (exp_neg_mul_le_one hΛ0 hpos.le) hhs (norm_nonneg _) zero_le_one
        _ = (B_G * T) * (L_G * ((L_G * τ) ^ n / (n.factorial : ℝ))) := by ring
    · rw [integral_const_mul, integral_pow_div_factorial_Icc L_G ht.1 n]

private lemma exists_damped_truncated_slab {m T Λ B_G L_G : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hΛ0 : 0 ≤ Λ) (hBG : 0 ≤ B_G) (hLG : 0 < L_G) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {G : ℓ¹(ℕ, ℝ) → ℓ¹(ℕ, ℝ)} (hG_nn : ∀ z, IsNonnegSeq (G z)) (hG_bdd : ∀ z, ‖G z‖ ≤ B_G)
    (hG_lip : ∀ z z', ‖G z - G z'‖ ≤ L_G * ‖z - z'‖) :
    ∃ u : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      StronglyMeasurable (Function.uncurry u) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (u t x)) ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖u t x‖ ≤ (eLpNorm f ⊤ volume).toReal + T * B_G) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
        u t x = exp (-Λ * t) • heatSemigroup m t f x +
          ∫ τ in Icc (0 : ℝ) t,
            exp (-Λ * (t - τ)) • heatSemigroup m (t - τ) (fun y ↦ G (u τ y)) x) := by
  have hG_cont : Continuous G := by
    rw [Metric.continuous_iff]; intro z ε hε
    refine ⟨ε / L_G, div_pos hε hLG, fun z' hz' ↦ ?_⟩
    rw [dist_eq_norm] at hz' ⊢
    exact (hG_lip z' z).trans_lt ((lt_div_iff₀' hLG).mp hz')
  have hprops := picardIter_props hm hT hΛ0 hBG hf hG_cont hG_nn hG_bdd
  have hdiff := picardIter_diff_le hm hT hΛ0 hBG hLG hf hG_cont hG_nn hG_bdd hG_lip
  have hcauchy : ∀ t x : ℝ, CauchySeq (fun n ↦ picardIter m T Λ f G n t x) := fun t x ↦ by
    refine cauchySeq_of_dist_le_of_summable
      (fun n : ℕ ↦ (B_G * T) * ((L_G * T) ^ n / (n.factorial : ℝ))) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (L_G * T)).mul_left (B_G * T))
    rw [dist_comm, dist_eq_norm]
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · refine (hdiff n t ht x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hLG.le ht.1)
          (mul_le_mul_of_nonneg_left ht.2 hLG.le) n)
        (Nat.cast_nonneg _)
    · have h0 : picardIter m T Λ f G n t x = 0 := by cases n <;> simp [picardIter, ht]
      have h1 : picardIter m T Λ f G (n + 1) t x = 0 := by simp [picardIter, ht]
      rw [h1, h0, sub_self, norm_zero]; positivity
  let u : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun t x ↦ limUnder atTop (fun n ↦ picardIter m T Λ f G n t x)
  have htend : ∀ t x : ℝ, Tendsto (fun n ↦ picardIter m T Λ f G n t x) atTop (𝓝 (u t x)) :=
    fun t x ↦ (hcauchy t x).tendsto_limUnder
  have hu_sm : StronglyMeasurable (Function.uncurry u) :=
    stronglyMeasurable_of_tendsto atTop (fun n ↦ (hprops n).1)
      (tendsto_pi_nhds.mpr fun p ↦ htend p.1 p.2)
  refine ⟨u, hu_sm, fun t ht x k ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · exact ge_of_tendsto' (((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.tendsto _).comp
      (htend t x)) fun n ↦ (hprops n).2.1 t ht x k
  · exact le_of_tendsto' ((continuous_norm.tendsto _).comp (htend t x))
      fun n ↦ (hprops n).2.2 t ht x
  · have hhs_tend : ∀ τ ∈ Icc (0 : ℝ) t,
        Tendsto (fun n ↦ exp (-Λ * (t - τ)) •
          heatSemigroup m (t - τ) (fun y ↦ G (picardIter m T Λ f G n τ y)) x)
          atTop (𝓝 (exp (-Λ * (t - τ)) •
            heatSemigroup m (t - τ) (fun y ↦ G (u τ y)) x)) := by
      intro τ _
      refine Tendsto.const_smul ?_ _
      by_cases hpos : 0 < t - τ
      · simp_rw [heatSemigroup_of_pos hpos]
        refine tendsto_integral_of_dominated_convergence
          (fun y ↦ gaussianKernel m (t - τ) (x - y) * B_G)
          (fun n ↦ (((continuous_gaussianKernel hm hpos).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
            ((hG_cont.comp_stronglyMeasurable (hprops n).1).comp_measurable
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable))
          ((integrable_gaussianKernel_sub hm hpos x).mul_const B_G)
          (fun _ ↦ Eventually.of_forall fun y ↦ ?_)
          (Eventually.of_forall fun y ↦
            (hG_cont.continuousAt.tendsto.comp (htend τ y)).const_smul _)
        rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (hG_bdd _) (gaussianKernel_nonneg _ _ _)
      · simp_rw [heatSemigroup_of_nonpos (not_lt.mp hpos)]
        exact hG_cont.continuousAt.tendsto.comp (htend τ x)
    have hint_tend : Tendsto (fun n ↦ ∫ τ in Icc (0 : ℝ) t,
        exp (-Λ * (t - τ)) •
          heatSemigroup m (t - τ) (fun y ↦ G (picardIter m T Λ f G n τ y)) x)
        atTop (𝓝 (∫ τ in Icc (0 : ℝ) t,
          exp (-Λ * (t - τ)) • heatSemigroup m (t - τ) (fun y ↦ G (u τ y)) x)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B_G)
        (fun n ↦ (stronglyMeasurable_dampedDuhamel_slice m Λ
          (g := fun τ y ↦ G (picardIter m T Λ f G n τ y))
          (hG_cont.comp_stronglyMeasurable (hprops n).1) t x).aestronglyMeasurable)
        (integrableOn_const measure_Icc_lt_top.ne) (fun _ ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
        exact (mul_le_mul (exp_neg_mul_le_one hΛ0 (sub_nonneg.mpr hτ.2))
          (norm_heatSemigroup_le_of_forall hm (fun _ ↦ hG_bdd _) x)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul B_G)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        exact hhs_tend τ hτ
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (htend t x))
      (by simpa [picardIter, ht] using tendsto_const_nhds.add hint_tend)

private lemma slab_cutoff_bound {m T R Λ B_G : ℝ} (hm : 0 < m) (hT : 0 < T) (hR : 0 < R)
    (hΛ0 : 0 ≤ Λ) {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hu_sm : StronglyMeasurable (Function.uncurry u))
    (hu_nn : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (u t x))
    (hu_bdd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖u t x‖ ≤ (eLpNorm f ⊤ volume).toReal + T * B_G)
    (hG_bdd : ∀ z, ‖dampedReaction s qPos qNeg μ R Λ z‖ ≤ B_G)
    (hG_cont : Continuous (dampedReaction s qPos qNeg μ R Λ))
    (hu_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      u t x = exp (-Λ * t) • heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) •
          heatSemigroup m (t - τ) (fun y ↦ dampedReaction s qPos qNeg μ R Λ (u τ y)) x) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ,
      ‖u t x‖ ≤ (eLpNorm f ⊤ volume).toReal +
        max 0 (sSup ((fun r : ℝ ↦ r * (qPos.eval r - qNeg.eval r)) '' Ici 0)) * t := by
  let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
  let K₀ : ℝ := max 0 (sSup ((fun r : ℝ ↦ r * (qPos.eval r - qNeg.eval r)) '' Ici 0))
  let G := dampedReaction s qPos qNeg μ R Λ
  have hMf0 : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hK₀0 : 0 ≤ K₀ := le_max_left 0 _
  have hf_ae : ∀ᵐ y ∂volume, ‖f y‖ ≤ Mf := ae_norm_le_eLpNorm_toReal hf.memLp_top
  have hGu_sm : StronglyMeasurable (Function.uncurry fun τ y ↦ G (u τ y)) :=
    hG_cont.comp_stronglyMeasurable hu_sm
  have hstep : ∀ φ : ℝ → ℝ, Continuous φ →
      (∀ τ ∈ Ioc (0 : ℝ) T, ∀ y : ℝ, ‖u τ y‖ ≤ φ τ) →
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ,
        exp (Λ * t) * ‖u t x‖ ≤ Mf + ∫ τ in Icc (0 : ℝ) t, exp (Λ * τ) * (K₀ + Λ * φ τ) := by
    intro φ hφ_cont hφ_le t ht x
    have hint_t := integrableOn_dampedDuhamel_of_forall hm hΛ0 hGu_sm (fun _ _ ↦ hG_bdd _) t x
    have hsum_le : ∀ J : ℕ, (∑ k ∈ Finset.range (J + 1), u t x k) ≤
        exp (-Λ * t) * Mf + ∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) * (K₀ + Λ * φ τ) := by
      intro J
      have hsum_eq : (∑ k ∈ Finset.range (J + 1), u t x k) =
          exp (-Λ * t) * (∑ k ∈ Finset.range (J + 1), heatSemigroup m t f x k) +
          ∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) *
            (∑ k ∈ Finset.range (J + 1), heatSemigroup m (t - τ) (fun y ↦ G (u τ y)) x k) := by
        have hc := congrArg (sumRangeCLM J) (hu_eq t ⟨ht.1.le, ht.2⟩ x)
        rw [map_add, map_smul, smul_eq_mul, ← (sumRangeCLM J).integral_comp_comm hint_t,
          sumRangeCLM_apply, sumRangeCLM_apply] at hc
        refine hc.trans (congrArg _ (integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)))
        change sumRangeCLM J (exp (-Λ * (t - τ)) • _) = _
        rw [map_smul, smul_eq_mul, sumRangeCLM_apply]
      have hinit_le : (∑ k ∈ Finset.range (J + 1), heatSemigroup m t f x k) ≤ Mf :=
        sum_heatSemigroup_le hm ht.1 hf.stronglyMeasurable.aestronglyMeasurable hf_ae J
          (hf_ae.mono fun y hy ↦ by
            refine ((summable_lp_one (f y)).sum_le_tsum _ fun k _ ↦ hf.nonneg y k).trans ?_
            rwa [← (hf.nonneg y).norm_eq_tsum]) x
      have hint_lhs : IntegrableOn (fun τ : ℝ ↦ exp (-Λ * (t - τ)) *
          (∑ k ∈ Finset.range (J + 1), heatSemigroup m (t - τ) (fun y ↦ G (u τ y)) x k))
          (Icc 0 t) volume :=
        ((sumRangeCLM J).integrable_comp hint_t).congr (Eventually.of_forall fun τ ↦ by
          change sumRangeCLM J (exp (-Λ * (t - τ)) • _) = _
          rw [map_smul, smul_eq_mul, sumRangeCLM_apply])
      have hint_rhs : IntegrableOn (fun τ : ℝ ↦ exp (-Λ * (t - τ)) * (K₀ + Λ * φ τ))
          (Icc 0 t) volume := (by fun_prop : Continuous _).integrableOn_Icc
      have hduh_le : (∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) *
          (∑ k ∈ Finset.range (J + 1), heatSemigroup m (t - τ) (fun y ↦ G (u τ y)) x k)) ≤
          ∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) * (K₀ + Λ * φ τ) := by
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume 0),
          ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hne0 hnet
        have hpos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hnet)
        have hτ_mem : τ ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne0), hτ.2.trans ht.2⟩
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        refine sum_heatSemigroup_le (g := fun y ↦ G (u τ y)) hm hpos
          (hGu_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ hG_bdd _) J (Eventually.of_forall fun y ↦ ?_) x
        let w := retractNonnegBall R (u τ y)
        have hw : IsNonnegSeq w := isNonnegSeq_retractNonnegBall hR (u τ y)
        have hw_sum : (∑ k ∈ Finset.range (J + 1), w k) ≤ φ τ :=
          (((summable_lp_one w).sum_le_tsum _ fun k _ ↦ hw k).trans_eq hw.norm_eq_tsum.symm).trans
            ((norm_retractNonnegBall_le_norm hR (u τ y)).trans (hφ_le τ hτ_mem y))
        have hG_sum : (∑ k ∈ Finset.range (J + 1), G (u τ y) k) =
            (∑ k ∈ Finset.range (J + 1), reactionTerm s qPos qNeg μ w k) +
              Λ * (∑ k ∈ Finset.range (J + 1), w k) := by
          rw [← sumRangeCLM_apply, show G (u τ y) = reactionTerm s qPos qNeg μ w + Λ • w from rfl,
            map_add, map_smul, smul_eq_mul, sumRangeCLM_apply, sumRangeCLM_apply]
        rw [hG_sum]
        exact add_le_add ((sum_reactionTerm_le_sSup hs hq hμ hw J).trans (le_max_right 0 _))
          (mul_le_mul_of_nonneg_left hw_sum hΛ0)
      rw [hsum_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left hinit_le (exp_pos _).le) hduh_le
    have hlim : Tendsto (fun J : ℕ ↦ ∑ k ∈ Finset.range (J + 1), u t x k) atTop (𝓝 ‖u t x‖) := by
      rw [(hu_nn t ⟨ht.1.le, ht.2⟩ x).norm_eq_tsum]
      exact (summable_lp_one (u t x)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hmul := mul_le_mul_of_nonneg_left (le_of_tendsto' hlim hsum_le) (exp_pos (Λ * t)).le
    rw [mul_add, ← mul_assoc, ← Real.exp_add, show Λ * t + -Λ * t = 0 by ring, Real.exp_zero,
      one_mul, ← integral_const_mul] at hmul
    refine hmul.trans_eq (congrArg (Mf + ·) (integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)))
    dsimp only; rw [← mul_assoc, ← Real.exp_add, show Λ * t + -Λ * (t - τ) = Λ * τ by ring]
  let B_exp : ℝ := exp (Λ * T) * (Mf + T * max B_G 0)
  let φ : ℕ → ℝ → ℝ := fun j τ ↦
    Mf + K₀ * τ + exp (-Λ * τ) * B_exp * ((Λ * τ) ^ j / (j.factorial : ℝ))
  have hind : ∀ j : ℕ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖u t x‖ ≤ φ j t := by
    intro j
    induction j with
    | zero =>
      intro t ht x
      simp only [φ, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      have h1 : ‖u t x‖ ≤ Mf + T * max B_G 0 := by
        linarith [hu_bdd t ht x, mul_le_mul_of_nonneg_left (le_max_left B_G 0) hT.le]
      have h2 : Mf + T * max B_G 0 ≤ exp (-Λ * t) * B_exp := by
        dsimp [B_exp]
        rw [← mul_assoc, ← Real.exp_add, show -Λ * t + Λ * T = Λ * (T - t) by ring]
        exact le_mul_of_one_le_left (by positivity)
          (one_le_exp (mul_nonneg hΛ0 (sub_nonneg.mpr ht.2)))
      linarith [mul_nonneg hK₀0 ht.1.le]
    | succ j ih =>
      intro t ht x
      have hst := hstep (φ j) (by dsimp [φ]; fun_prop) ih t ht x
      have hint_eq : (∫ τ in Icc (0 : ℝ) t, exp (Λ * τ) * (K₀ + Λ * φ j τ)) =
          (exp (Λ * t) * (Mf + K₀ * t) - Mf) +
            B_exp * ((Λ * t) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
        have hcongr : (fun τ : ℝ ↦ exp (Λ * τ) * (K₀ + Λ * φ j τ)) =
            fun τ ↦ exp (Λ * τ) * (K₀ + Λ * (Mf + K₀ * τ)) +
              B_exp * (Λ * ((Λ * τ) ^ j / (j.factorial : ℝ))) := by
          ext τ; dsimp [φ]
          have hexp1 : exp (Λ * τ) * exp (-Λ * τ) = 1 := by
            rw [← Real.exp_add, show Λ * τ + -Λ * τ = 0 by ring, Real.exp_zero]
          calc exp (Λ * τ) * (K₀ + Λ * (Mf + K₀ * τ +
                exp (-Λ * τ) * B_exp * ((Λ * τ) ^ j / (j.factorial : ℝ))))
              = exp (Λ * τ) * (K₀ + Λ * (Mf + K₀ * τ)) +
                  (exp (Λ * τ) * exp (-Λ * τ)) *
                    (B_exp * (Λ * ((Λ * τ) ^ j / (j.factorial : ℝ)))) := by ring
            _ = exp (Λ * τ) * (K₀ + Λ * (Mf + K₀ * τ)) +
                  B_exp * (Λ * ((Λ * τ) ^ j / (j.factorial : ℝ))) := by rw [hexp1, one_mul]
        rw [hcongr, integral_add (by fun_prop : Continuous _).integrableOn_Icc
          (by fun_prop : Continuous _).integrableOn_Icc,
          integral_exp_linear_Icc Λ Mf K₀ ht.1.le, integral_const_mul,
          integral_pow_div_factorial_Icc Λ ht.1.le j]
      rw [hint_eq] at hst
      have hmul := mul_le_mul_of_nonneg_left hst (exp_pos (-Λ * t)).le
      have hexp1 : exp (-Λ * t) * exp (Λ * t) = 1 := by
        rw [← Real.exp_add, show -Λ * t + Λ * t = 0 by ring, Real.exp_zero]
      have hlhs_eq : exp (-Λ * t) * (exp (Λ * t) * ‖u t x‖) = ‖u t x‖ := by
        rw [← mul_assoc, hexp1, one_mul]
      have hrhs_eq : exp (-Λ * t) *
          (Mf + (exp (Λ * t) * (Mf + K₀ * t) - Mf +
            B_exp * ((Λ * t) ^ (j + 1) / ((j + 1).factorial : ℝ)))) = φ (j + 1) t := by
        dsimp [φ]
        calc exp (-Λ * t) *
              (Mf + (exp (Λ * t) * (Mf + K₀ * t) - Mf +
                B_exp * ((Λ * t) ^ (j + 1) / ((j + 1).factorial : ℝ))))
            = (exp (-Λ * t) * exp (Λ * t)) * (Mf + K₀ * t) +
                exp (-Λ * t) * B_exp * ((Λ * t) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by ring
          _ = Mf + K₀ * t +
                exp (-Λ * t) * B_exp * ((Λ * t) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
              rw [hexp1, one_mul]
      rwa [hlhs_eq, hrhs_eq] at hmul
  intro t ht x
  have hlim : Tendsto (fun j : ℕ ↦ φ j t) atTop (𝓝 (Mf + K₀ * t)) := by
    dsimp [φ]
    simpa using tendsto_const_nhds.add
      (((Real.summable_pow_div_factorial (Λ * t)).tendsto_atTop_zero).const_mul
        (exp (-Λ * t) * B_exp))
  exact ge_of_tendsto' hlim fun j ↦ hind j t ht x

private lemma heatSemigroup_damped_duhamel_comm {m s t Λ B_H : ℝ} (hm : 0 < m)
    (hs_pos : 0 < s) (hts_pos : 0 < t - s) (hΛ0 : 0 ≤ Λ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {H_u : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hH_sm : StronglyMeasurable (Function.uncurry H_u)) (hH_bdd : ∀ τ y : ℝ, ‖H_u τ y‖ ≤ B_H)
    {V : ℝ → ℓ¹(ℕ, ℝ)}
    (hV : V = fun y ↦ exp (-Λ * s) • heatSemigroup m s f y +
      ∫ τ in Icc (0 : ℝ) s, exp (-Λ * (s - τ)) • heatSemigroup m (s - τ) (H_u τ) y) (x : ℝ) :
    heatSemigroup m (t - s) V x = exp (-Λ * s) • heatSemigroup m t f x +
      ∫ τ in Icc (0 : ℝ) s, exp (-Λ * (s - τ)) • heatSemigroup m (t - τ) (H_u τ) x := by
  let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
  have hf_ae : ∀ᵐ y ∂volume, ‖f y‖ ≤ Mf := ae_norm_le_eLpNorm_toReal hf.memLp_top
  have hp1_sm : AEStronglyMeasurable (fun y ↦ exp (-Λ * s) • heatSemigroup m s f y) volume :=
    (((stronglyMeasurable_heatSemigroup_uncurry m hf.stronglyMeasurable).comp_measurable
      ((measurable_const (a := s)).prodMk measurable_id)).aestronglyMeasurable).const_smul
      (exp (-Λ * s))
  have hp1_bdd : ∀ᵐ y ∂volume, ‖exp (-Λ * s) • heatSemigroup m s f y‖ ≤ Mf :=
    Eventually.of_forall fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      simpa using mul_le_mul (exp_neg_mul_le_one hΛ0 hs_pos.le)
        (norm_heatSemigroup_le hm hs_pos hf_ae y) (norm_nonneg _) zero_le_one
  have hp2_sm : AEStronglyMeasurable
      (fun y ↦ ∫ τ in Icc (0 : ℝ) s, exp (-Λ * (s - τ)) • heatSemigroup m (s - τ) (H_u τ) y)
      volume :=
    ((stronglyMeasurable_dampedDuhamel_uncurry m Λ hH_sm).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hp2_bdd : ∀ᵐ y ∂volume,
      ‖∫ τ in Icc (0 : ℝ) s, exp (-Λ * (s - τ)) • heatSemigroup m (s - τ) (H_u τ) y‖ ≤
        s * B_H :=
    Eventually.of_forall fun y ↦ by
      refine (norm_integral_le_of_norm_le
        (integrableOn_const (C := B_H) measure_Icc_lt_top.ne) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
        exact (mul_le_mul (exp_neg_mul_le_one hΛ0 (sub_nonneg.mpr hτ.2))
          (norm_heatSemigroup_le_of_forall hm (hH_bdd τ) y)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul B_H)
      · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hs_pos.le]
  rw [hV, heatSemigroup_add_fun hm hts_pos hp1_sm hp1_bdd hp2_sm hp2_bdd x,
    heatSemigroup_const_smul,
    ← heatSemigroup_add hm hts_pos.le hs_pos.le hf.stronglyMeasurable.aestronglyMeasurable
      hf_ae x, show t - s + s = t by ring]
  refine congrArg (exp (-Λ * s) • heatSemigroup m t f x + ·) ?_
  rw [heatSemigroup_of_pos hts_pos]
  have hfub : Integrable (fun p : ℝ × ℝ ↦ gaussianKernel m (t - s) (x - p.1) •
      (exp (-Λ * (s - p.2)) • heatSemigroup m (s - p.2) (H_u p.2) p.1))
      (volume.prod (volume.restrict (Icc (0 : ℝ) s))) := by
    have hae : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ gaussianKernel m (t - s) (x - p.1) •
        (exp (-Λ * (s - p.2)) • heatSemigroup m (s - p.2) (H_u p.2) p.1))
        (volume.prod (volume.restrict (Icc (0 : ℝ) s))) :=
      ((((continuous_gaussianKernel hm hts_pos).comp
        (continuous_const.sub continuous_fst)).measurable.stronglyMeasurable).smul
        ((Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.sub measurable_snd))).stronglyMeasurable.smul
          ((stronglyMeasurable_heatSemigroup_triple m hH_sm).comp_measurable
            ((measurable_const.prodMk measurable_fst).prodMk
              measurable_snd)))).aestronglyMeasurable
    refine ((integrable_gaussianKernel_sub hm hts_pos x).mul_prod
      (integrableOn_const (C := B_H) measure_Icc_lt_top.ne)).mono' hae ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Icc (0 : ℝ) s))),
        p.2 ∈ Icc (0 : ℝ) s := by
      have hprod : volume.prod (volume.restrict (Icc (0 : ℝ) s)) =
          (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) s) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hprod]
      exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun _ hp ↦ hp.2
    filter_upwards [hmem] with p hp
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _),
      Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (exp_neg_mul_le_one hΛ0 (sub_nonneg.mpr hp.2))
        (norm_heatSemigroup_le_of_forall hm (hH_bdd p.2) p.1)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul B_H))
      (gaussianKernel_nonneg _ _ _)
  rw [show (∫ y : ℝ, gaussianKernel m (t - s) (x - y) •
      ∫ τ in Icc (0 : ℝ) s, exp (-Λ * (s - τ)) • heatSemigroup m (s - τ) (H_u τ) y) =
      ∫ y : ℝ, ∫ τ in Icc (0 : ℝ) s, gaussianKernel m (t - s) (x - y) •
        (exp (-Λ * (s - τ)) • heatSemigroup m (s - τ) (H_u τ) y) from
    integral_congr_ae (Eventually.of_forall fun _ ↦ (integral_smul _ _).symm),
    integral_integral_swap hfub]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have hcomm : (∫ y : ℝ, gaussianKernel m (t - s) (x - y) •
      (exp (-Λ * (s - τ)) • heatSemigroup m (s - τ) (H_u τ) y)) =
      exp (-Λ * (s - τ)) • heatSemigroup m (t - s) (heatSemigroup m (s - τ) (H_u τ)) x := by
    rw [heatSemigroup_of_pos hts_pos, ← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ smul_comm _ _ _)
  have hH_tau : AEStronglyMeasurable (H_u τ) volume :=
    (hH_sm.comp_measurable
      ((measurable_const (a := τ)).prodMk measurable_id)).aestronglyMeasurable
  rw [hcomm, ← heatSemigroup_add hm hts_pos.le (sub_nonneg.mpr hτ.2) hH_tau
    (Eventually.of_forall (hH_bdd τ)) x, show t - s + (s - τ) = t - τ by ring]

private lemma undamp_duhamel_slab {m T R Λ : ℝ} (hm : 0 < m) (hR : 0 < R) (hΛ0 : 0 ≤ Λ)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hu_sm : StronglyMeasurable (Function.uncurry u))
    (hu_nn : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (u t x))
    (hu_R : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖u t x‖ ≤ R)
    (hu_damped : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      u t x = exp (-Λ * t) • heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) •
          heatSemigroup m (t - τ)
            (fun y ↦ reactionTerm s qPos qNeg μ (u τ y) + Λ • u τ y) x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      u t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (u τ y)) x := by
  obtain ⟨B_F, hBF, hFbdd⟩ := exists_reactionTerm_bound_of_le hs hq hμ hR
  let B_H : ℝ := B_F + Λ * R
  let U_u := slabCut T u
  let F_u := slabCut T fun τ y ↦ reactionTerm s qPos qNeg μ (u τ y)
  let H_u : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ F_u τ y + Λ • U_u τ y
  have hU_sm := stronglyMeasurable_slabCut T hu_sm
  have hF_sm := stronglyMeasurable_slabCut T
    (g := fun τ y ↦ reactionTerm s qPos qNeg μ (u τ y))
    (stronglyMeasurable_reactionTerm_comp hs hu_sm)
  have hH_sm : StronglyMeasurable (Function.uncurry H_u) := hF_sm.add (hU_sm.const_smul Λ)
  have hU_bdd : ∀ τ y : ℝ, ‖U_u τ y‖ ≤ R := fun τ y ↦ by
    dsimp [U_u, slabCut]; split_ifs with hτ; · exact hu_R τ hτ y
    · rw [norm_zero]; exact hR.le
  have hF_bdd : ∀ τ y : ℝ, ‖F_u τ y‖ ≤ B_F := fun τ y ↦ by
    dsimp [F_u, slabCut]; split_ifs with hτ
    · exact hFbdd _ (hu_nn τ hτ y) (hu_R τ hτ y)
    · rw [norm_zero]; exact hBF
  have hH_bdd : ∀ τ y : ℝ, ‖H_u τ y‖ ≤ B_H := fun τ y ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hΛ0]
    exact add_le_add (hF_bdd τ y) (mul_le_mul_of_nonneg_left (hU_bdd τ y) hΛ0)
  have hu_H_eq : ∀ r ∈ Icc (0 : ℝ) T, ∀ y : ℝ,
      u r y = exp (-Λ * r) • heatSemigroup m r f y +
        ∫ τ in Icc (0 : ℝ) r, exp (-Λ * (r - τ)) • heatSemigroup m (r - τ) (H_u τ) y := by
    intro r hrI y
    have hcut : H_u = slabCut T (fun τ z ↦ reactionTerm s qPos qNeg μ (u τ z) + Λ • u τ z) := by
      funext τ z; dsimp [H_u, F_u, U_u, slabCut]; split_ifs <;> simp
    rw [hu_damped r hrI y, hcut, dampedDuhamel_slabCut_eq m T Λ _ hrI y]
  intro t ht x
  rcases ht.1.eq_or_lt with rfl | htpos
  · rw [hu_damped 0 ht x, Measure.restrict_eq_zero.mpr (by simp : volume (Icc (0 : ℝ) 0) = 0)]
    simp
  · let I_val : ℓ¹(ℕ, ℝ) := ∫ r in Icc (0 : ℝ) t, Λ • heatSemigroup m (t - r) (U_u r) x
    have hI_congr : I_val = ∫ r in Icc (0 : ℝ) t,
        ((Λ * exp (-Λ * r)) • heatSemigroup m t f x +
          ∫ τ in Icc (0 : ℝ) r, (Λ * exp (-Λ * (r - τ))) •
            heatSemigroup m (t - τ) (H_u τ) x) := by
      dsimp [I_val]; refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume 0),
        ae_restrict_of_ae (Measure.ae_ne volume t)] with r hr_cc hne0 hnet
      have hr_pos : 0 < r := lt_of_le_of_ne hr_cc.1 (Ne.symm hne0)
      have hrIoc : r ∈ Ioc (0 : ℝ) T := ⟨hr_pos, hr_cc.2.trans ht.2⟩
      have hUr_eq : U_u r = fun y ↦ exp (-Λ * r) • heatSemigroup m r f y +
          ∫ τ in Icc (0 : ℝ) r, exp (-Λ * (r - τ)) • heatSemigroup m (r - τ) (H_u τ) y :=
        funext fun y ↦ by
          simp only [U_u, slabCut, hrIoc, ite_true]
          exact hu_H_eq r ⟨hr_pos.le, hrIoc.2⟩ y
      rw [heatSemigroup_damped_duhamel_comm hm hr_pos (sub_pos.mpr (lt_of_le_of_ne hr_cc.2 hnet))
        hΛ0 hf hH_sm hH_bdd hUr_eq x, smul_add, mul_smul, ← integral_smul]
      exact congrArg _ (integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [mul_smul]))
    have htri_fub : Integrable
        (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then
          (Λ * exp (-Λ * (p.1 - p.2))) • heatSemigroup m (t - p.2) (H_u p.2) x else 0)
        ((volume.restrict (Icc (0 : ℝ) t)).prod (volume.restrict (Icc (0 : ℝ) t))) := by
      have hsm_tri : StronglyMeasurable
          (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then
            (Λ * exp (-Λ * (p.1 - p.2))) • heatSemigroup m (t - p.2) (H_u p.2) x else 0) :=
        StronglyMeasurable.ite (measurableSet_le measurable_snd measurable_fst)
          ((measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_fst.sub measurable_snd)))).stronglyMeasurable.smul
            ((stronglyMeasurable_heatSemigroup_triple m hH_sm).comp_measurable
              ((measurable_const (a := (t, x))).prodMk measurable_snd)))
          stronglyMeasurable_const
      refine (integrable_const (Λ * B_H)).mono' hsm_tri.aestronglyMeasurable ?_
      refine Eventually.of_forall fun p ↦ ?_
      split_ifs with hle
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hΛ0, abs_of_pos (exp_pos _)]
        calc Λ * exp (-Λ * (p.1 - p.2)) * ‖heatSemigroup m (t - p.2) (H_u p.2) x‖
            ≤ Λ * 1 * B_H := mul_le_mul
              (mul_le_mul_of_nonneg_left (exp_neg_mul_le_one hΛ0 (sub_nonneg.mpr hle)) hΛ0)
              (norm_heatSemigroup_le_of_forall hm (hH_bdd p.2) x) (norm_nonneg _) (by positivity)
          _ = Λ * B_H := by ring
      · rw [norm_zero]; positivity
    have hinner_eq : ∀ r ∈ Icc (0 : ℝ) t,
        (∫ τ in Icc (0 : ℝ) r, (Λ * exp (-Λ * (r - τ))) •
          heatSemigroup m (t - τ) (H_u τ) x) =
        ∫ τ in Icc (0 : ℝ) t, if τ ≤ r then
          (Λ * exp (-Λ * (r - τ))) • heatSemigroup m (t - τ) (H_u τ) x else 0 := by
      intro r hr_cc
      have hinter : Iic r ∩ Icc (0 : ℝ) t = Icc (0 : ℝ) r := by
        ext τ; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hr_cc.2⟩⟩
      change _ = ∫ τ in Icc (0 : ℝ) t, (Iic r).indicator
        (fun τ ↦ (Λ * exp (-Λ * (r - τ))) • heatSemigroup m (t - τ) (H_u τ) x) τ
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        hinter]
    have hI_eval : I_val = (1 - exp (-Λ * t)) • heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t, (1 - exp (-Λ * (t - τ))) • heatSemigroup m (t - τ) (H_u τ) x := by
      rw [hI_congr, integral_add
        (((by fun_prop : Continuous fun r : ℝ ↦ Λ * exp (-Λ * r)).integrableOn_Icc).smul_const _)
        (htri_fub.integral_prod_left.congr
          ((ae_restrict_mem measurableSet_Icc).mono fun r hr_cc ↦ (hinner_eq r hr_cc).symm)),
        integral_smul_const, show ∫ r in Icc (0 : ℝ) t, Λ * exp (-Λ * r) = 1 - exp (-Λ * t) by
          simpa using integral_exp_neg_mul_Icc Λ htpos.le,
        integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono hinner_eq),
        integral_integral_swap htri_fub]
      refine congrArg ((1 - exp (-Λ * t)) • heatSemigroup m t f x + ·) (integral_congr_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hinter : Ici τ ∩ Icc (0 : ℝ) t = Icc τ t := by
        ext r; simp only [mem_inter_iff, mem_Ici, mem_Icc]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hτ.1.trans h.1, h.2⟩⟩
      have h_ind : (∫ r in Icc (0 : ℝ) t, if τ ≤ r then
          (Λ * exp (-Λ * (r - τ))) • heatSemigroup m (t - τ) (H_u τ) x else 0) =
          ∫ r in Icc τ t, (Λ * exp (-Λ * (r - τ))) • heatSemigroup m (t - τ) (H_u τ) x := by
        change (∫ r in Icc (0 : ℝ) t, (Ici τ).indicator
          (fun r ↦ (Λ * exp (-Λ * (r - τ))) • heatSemigroup m (t - τ) (H_u τ) x) r) = _
        rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          hinter]
      rw [h_ind, integral_smul_const, integral_exp_neg_mul_Icc Λ hτ.2]
    have hint_damped_H := integrableOn_dampedDuhamel_of_forall hm hΛ0 hH_sm hH_bdd t x
    have hint_undamped_H : IntegrableOn
        (fun τ : ℝ ↦ heatSemigroup m (t - τ) (H_u τ) x) (Icc 0 t) volume := by
      simpa using integrableOn_dampedDuhamel_of_forall hm le_rfl hH_sm hH_bdd t x
    have hint_F : IntegrableOn
        (fun τ : ℝ ↦ heatSemigroup m (t - τ) (F_u τ) x) (Icc 0 t) volume := by
      simpa using integrableOn_dampedDuhamel_of_forall hm le_rfl hF_sm hF_bdd t x
    have hint_U : IntegrableOn
        (fun τ : ℝ ↦ Λ • heatSemigroup m (t - τ) (U_u τ) x) (Icc 0 t) volume := by
      have h0 : IntegrableOn
          (fun τ : ℝ ↦ heatSemigroup m (t - τ) (U_u τ) x) (Icc 0 t) volume := by
        simpa using integrableOn_dampedDuhamel_of_forall hm le_rfl hU_sm hU_bdd t x
      exact (Integrable.smul Λ h0).congr (Eventually.of_forall fun _ ↦ rfl)
    have hint_one_sub : IntegrableOn
        (fun τ : ℝ ↦ (1 - exp (-Λ * (t - τ))) • heatSemigroup m (t - τ) (H_u τ) x)
        (Icc 0 t) volume :=
      (hint_undamped_H.sub hint_damped_H).congr
        (Eventually.of_forall fun _ ↦ by simp [sub_smul, one_smul])
    have hsplit_H : (∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (H_u τ) x) =
        (∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (F_u τ) x) + I_val := by
      dsimp [I_val]; rw [← integral_add hint_F hint_U]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hnet
      have hpos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hnet)
      have hF_tau : AEStronglyMeasurable (F_u τ) volume :=
        (hF_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have hU_tau : AEStronglyMeasurable (fun y ↦ Λ • U_u τ y) volume :=
        ((hU_sm.comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable).const_smul Λ
      have hU_tau_bdd : ∀ᵐ y ∂volume, ‖Λ • U_u τ y‖ ≤ Λ * R :=
        Eventually.of_forall fun y ↦ by
          rw [norm_smul, Real.norm_of_nonneg hΛ0]
          exact mul_le_mul_of_nonneg_left (hU_bdd τ y) hΛ0
      dsimp only [H_u]
      rw [heatSemigroup_add_fun hm hpos hF_tau (Eventually.of_forall (hF_bdd τ))
        hU_tau hU_tau_bdd x, heatSemigroup_const_smul]
    have hsum_u_I : u t x + I_val =
        heatSemigroup m t f x +
          (∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (F_u τ) x) + I_val := by
      calc u t x + I_val
          = (exp (-Λ * t) • heatSemigroup m t f x +
              (1 - exp (-Λ * t)) • heatSemigroup m t f x) +
            ((∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) • heatSemigroup m (t - τ) (H_u τ) x) +
              ∫ τ in Icc (0 : ℝ) t,
                (1 - exp (-Λ * (t - τ))) • heatSemigroup m (t - τ) (H_u τ) x) := by
            rw [hu_H_eq t ht x, hI_eval]; abel
        _ = heatSemigroup m t f x +
              (∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (F_u τ) x) + I_val := by
            rw [← add_smul, show exp (-Λ * t) + (1 - exp (-Λ * t)) = 1 by ring, one_smul,
              ← integral_add hint_damped_H hint_one_sub,
              show (∫ τ in Icc (0 : ℝ) t,
                  (fun r ↦ exp (-Λ * (t - r)) • heatSemigroup m (t - r) (H_u r) x +
                    (1 - exp (-Λ * (t - r))) • heatSemigroup m (t - r) (H_u r) x) τ) =
                ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (H_u τ) x from
                integral_congr_ae (Eventually.of_forall fun τ ↦ by
                  dsimp only
                  rw [← add_smul, show exp (-Λ * (t - τ)) + (1 - exp (-Λ * (t - τ))) = 1 by ring,
                    one_smul]),
              hsplit_H, add_assoc]
    have hcut0 := dampedDuhamel_slabCut_eq m T 0
      (fun τ y ↦ reactionTerm s qPos qNeg μ (u τ y)) ht x
    simp only [neg_zero, zero_mul, Real.exp_zero, one_smul] at hcut0
    rw [add_right_cancel hsum_u_I, ← hcut0]

private lemma exists_slab_mildSolution {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) :
    ∃ u : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      StronglyMeasurable (Function.uncurry u) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (u t x)) ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ,
        ‖u t x‖ ≤ (eLpNorm f ⊤ volume).toReal +
          max 0 (sSup ((fun r : ℝ ↦ r * (qPos.eval r - qNeg.eval r)) '' Ici 0)) * t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
        u t x = heatSemigroup m t f x +
          ∫ τ in Icc (0 : ℝ) t,
            heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (u τ y)) x) := by
  let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
  let K₀ : ℝ := max 0 (sSup ((fun r : ℝ ↦ r * (qPos.eval r - qNeg.eval r)) '' Ici 0))
  have hMf0 : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hK₀0 : 0 ≤ K₀ := le_max_left 0 _
  let R : ℝ := Mf + K₀ * T + 1
  have hR : 0 < R := by positivity
  obtain ⟨Bn, hBn⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (f := fun r : ℝ ↦ qNeg.eval r) qNeg.continuous.continuousOn
  let Λ : ℝ := max Bn 0
  have hΛ0 : 0 ≤ Λ := le_max_right Bn 0
  have hΛ_ge : ∀ r ∈ Icc (0 : ℝ) R, qNeg.eval r ≤ Λ := fun r hr ↦
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBn r hr)).trans (le_max_left _ _)
  obtain ⟨B_G, hBG, L_G, hLG, hG_bdd, hG_lip⟩ := dampedReaction_bounds hs hq hμ hR hΛ0
  have hG_cont : Continuous (dampedReaction s qPos qNeg μ R Λ) := by
    rw [Metric.continuous_iff]; intro z ε hε
    refine ⟨ε / L_G, div_pos hε hLG, fun z' hz' ↦ ?_⟩
    rw [dist_eq_norm] at hz' ⊢
    exact (hG_lip z' z).trans_lt ((lt_div_iff₀' hLG).mp hz')
  obtain ⟨u, hu_sm, hu_nn, hu_bdd, hu_eq⟩ := exists_damped_truncated_slab hm hT hΛ0 hBG hLG hf
    (isNonnegSeq_dampedReaction hs hq hμ hR hΛ_ge) hG_bdd hG_lip
  have hu_lin := slab_cutoff_bound hm hT hR hΛ0 hs hq hμ hf hu_sm hu_nn hu_bdd hG_bdd hG_cont
    hu_eq
  have hu_R : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖u t x‖ ≤ R := fun t ht x ↦ by
    have hkt : K₀ * t ≤ K₀ * T := mul_le_mul_of_nonneg_left ht.2 hK₀0
    dsimp [R]; linarith [hu_lin t ht x]
  have hu_damped : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      u t x = exp (-Λ * t) • heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t, exp (-Λ * (t - τ)) •
          heatSemigroup m (t - τ)
            (fun y ↦ reactionTerm s qPos qNeg μ (u τ y) + Λ • u τ y) x := by
    intro t ht x
    rw [hu_eq t ht x]
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with τ hτ hne0
    have hτIoc : τ ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne0), hτ.2.trans ht.2⟩
    have hG_eq : (fun y ↦ dampedReaction s qPos qNeg μ R Λ (u τ y)) =
        fun y ↦ reactionTerm s qPos qNeg μ (u τ y) + Λ • u τ y :=
      funext fun y ↦ by
        dsimp [dampedReaction]
        rw [retractNonnegBall_eq_self (hu_nn τ ⟨hτIoc.1.le, hτIoc.2⟩ y) (hu_R τ hτIoc y)]
    rw [hG_eq]
  exact ⟨u, hu_sm, hu_nn, hu_lin,
    undamp_duhamel_slab hm hR hΛ0 hs hq hμ hf hu_sm
      (fun t ht x ↦ hu_nn t ⟨ht.1.le, ht.2⟩ x) hu_R hu_damped⟩

/-! ### 5. Slab Uniqueness, Global Gluing, and Existence in $L_{4\deg q_-}(\hat{\lambda})$ -/

private lemma slab_duhamel_eq_on_Icc {m T A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} {u₁ u₂ : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hu₁_sm : StronglyMeasurable (Function.uncurry u₁))
    (hu₂_sm : StronglyMeasurable (Function.uncurry u₂))
    (hu₁_nn : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (u₁ t x))
    (hu₂_nn : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (u₂ t x))
    (hu₁_A : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖u₁ t x‖ ≤ A)
    (hu₂_A : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖u₂ t x‖ ≤ A)
    (hu₁_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      u₁ t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (u₁ τ y)) x)
    (hu₂_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      u₂ t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (u₂ τ y)) x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, u₁ t x = u₂ t x := by
  obtain ⟨L, hL, hLip⟩ := reactionTerm_lipschitz_on_bounded hs hq hμ hA
  obtain ⟨B_F, hBF, hFbdd⟩ := exists_reactionTerm_bound_of_le hs hq hμ hA
  let F₁ := slabCut T fun τ y ↦ reactionTerm s qPos qNeg μ (u₁ τ y)
  let F₂ := slabCut T fun τ y ↦ reactionTerm s qPos qNeg μ (u₂ τ y)
  have hF₁_sm := stronglyMeasurable_slabCut T
    (g := fun τ y ↦ reactionTerm s qPos qNeg μ (u₁ τ y))
    (stronglyMeasurable_reactionTerm_comp hs hu₁_sm)
  have hF₂_sm := stronglyMeasurable_slabCut T
    (g := fun τ y ↦ reactionTerm s qPos qNeg μ (u₂ τ y))
    (stronglyMeasurable_reactionTerm_comp hs hu₂_sm)
  have hF₁_bdd : ∀ τ y : ℝ, ‖F₁ τ y‖ ≤ B_F := fun τ y ↦ by
    dsimp [F₁, slabCut]; split_ifs with hτ
    · exact hFbdd _ (hu₁_nn τ hτ y) (hu₁_A τ hτ y)
    · rw [norm_zero]; exact hBF
  have hF₂_bdd : ∀ τ y : ℝ, ‖F₂ τ y‖ ≤ B_F := fun τ y ↦ by
    dsimp [F₂, slabCut]; split_ifs with hτ
    · exact hFbdd _ (hu₂_nn τ hτ y) (hu₂_A τ hτ y)
    · rw [norm_zero]; exact hBF
  have hind : ∀ j : ℕ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ,
      ‖u₁ t x - u₂ t x‖ ≤ (2 * A) * ((L * t) ^ j / (j.factorial : ℝ)) := by
    intro j
    induction j with
    | zero =>
      intro t ht x
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      calc ‖u₁ t x - u₂ t x‖ ≤ ‖u₁ t x‖ + ‖u₂ t x‖ := norm_sub_le _ _
        _ ≤ A + A := add_le_add (hu₁_A t ht x) (hu₂_A t ht x)
        _ = 2 * A := by ring
    | succ j ih =>
      intro t ht x
      have hint1 :
          IntegrableOn (fun τ : ℝ ↦ heatSemigroup m (t - τ) (F₁ τ) x) (Icc 0 t) volume := by
        simpa using integrableOn_dampedDuhamel_of_forall hm le_rfl hF₁_sm hF₁_bdd t x
      have hint2 :
          IntegrableOn (fun τ : ℝ ↦ heatSemigroup m (t - τ) (F₂ τ) x) (Icc 0 t) volume := by
        simpa using integrableOn_dampedDuhamel_of_forall hm le_rfl hF₂_sm hF₂_bdd t x
      have hc1 := dampedDuhamel_slabCut_eq m T 0
        (fun τ y ↦ reactionTerm s qPos qNeg μ (u₁ τ y)) ⟨ht.1.le, ht.2⟩ x
      have hc2 := dampedDuhamel_slabCut_eq m T 0
        (fun τ y ↦ reactionTerm s qPos qNeg μ (u₂ τ y)) ⟨ht.1.le, ht.2⟩ x
      simp only [neg_zero, zero_mul, Real.exp_zero, one_smul] at hc1 hc2
      rw [hu₁_eq t ⟨ht.1.le, ht.2⟩ x, hu₂_eq t ⟨ht.1.le, ht.2⟩ x, add_sub_add_left_eq_sub,
        ← hc1, ← hc2, ← integral_sub hint1 hint2]
      have hmaj : IntegrableOn
          (fun τ : ℝ ↦ (2 * A) * (L * ((L * τ) ^ j / (j.factorial : ℝ)))) (Icc 0 t) volume :=
        (by fun_prop : Continuous _).integrableOn_Icc
      refine (norm_integral_le_of_norm_le hmaj ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume 0),
          ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hne0 hnet
        have hpos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hnet)
        have hτIoc : τ ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne0), hτ.2.trans ht.2⟩
        have hF₁_tau : AEStronglyMeasurable (F₁ τ) volume :=
          (hF₁_sm.comp_measurable
            ((measurable_const (a := τ)).prodMk measurable_id)).aestronglyMeasurable
        have hF₂_tau : AEStronglyMeasurable (F₂ τ) volume :=
          (hF₂_sm.comp_measurable
            ((measurable_const (a := τ)).prodMk measurable_id)).aestronglyMeasurable
        refine (norm_heatSemigroup_sub_le
          (M := L * ((2 * A) * ((L * τ) ^ j / (j.factorial : ℝ)))) hm hpos hF₁_tau
          (Eventually.of_forall (hF₁_bdd τ)) hF₂_tau
          (Eventually.of_forall (hF₂_bdd τ)) (fun y ↦ ?_) x).trans_eq (by ring)
        simp only [F₁, F₂, slabCut, hτIoc, ite_true]
        exact (hLip _ _ (hu₁_nn τ hτIoc y) (hu₂_nn τ hτIoc y) (hu₁_A τ hτIoc y)
          (hu₂_A τ hτIoc y)).trans (mul_le_mul_of_nonneg_left (ih τ hτIoc y) hL.le)
      · rw [integral_const_mul, integral_pow_div_factorial_Icc L ht.1.le j]
  intro t ht x
  rcases ht.1.eq_or_lt with rfl | htpos
  · rw [hu₁_eq 0 ht x, hu₂_eq 0 ht x,
      Measure.restrict_eq_zero.mpr (by simp : volume (Icc (0 : ℝ) 0) = 0)]
    simp
  · have hlim : Tendsto (fun j : ℕ ↦ (2 * A) * ((L * t) ^ j / (j.factorial : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((Real.summable_pow_div_factorial (L * t)).tendsto_atTop_zero).const_mul (2 * A)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (ge_of_tendsto' hlim fun j ↦ hind j t ⟨htpos, ht.2⟩ x))

/-- Unconditional global existence of a non-negative mild solution to the spatial Muller's ratchet
PDE system satisfying the pointwise Duhamel equation on $[0, \infty) \times \mathbb{R}$ and
essential boundedness on every finite-horizon slab $[0, T] \times \mathbb{R}$. -/
theorem exists_global_nonneg_mildSolution {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) :
    ∃ v : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      IsMildSolution m s qPos qNeg μ f v ∧
      (∀ t ≥ 0, ∀ x : ℝ, IsNonnegSeq (v t x)) ∧
      (∀ t ≥ 0, ∀ x : ℝ,
        v t x = heatSemigroup m t f x +
          ∫ τ in Icc (0 : ℝ) t,
            heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x) ∧
      (∀ T > 0, MemLp (Function.uncurry v) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ))) := by
  let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
  let K₀ : ℝ := max 0 (sSup ((fun r : ℝ ↦ r * (qPos.eval r - qNeg.eval r)) '' Ici 0))
  have hMf0 : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hK₀0 : 0 ≤ K₀ := le_max_left 0 _
  have hslab (N : ℕ) := exists_slab_mildSolution hm (T := (N + 1 : ℝ)) (by positivity) hs hq hμ hf
  choose vSeq hv_sm hv_nn hv_bdd hv_eq using hslab
  have hcompat : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ →
      ∀ t ∈ Icc (0 : ℝ) (N₁ + 1 : ℝ), ∀ x : ℝ, vSeq N₁ t x = vSeq N₂ t x := by
    intro N₁ N₂ hle
    let A : ℝ := Mf + K₀ * (N₂ + 1 : ℝ) + 1
    have hN₁₂ : (N₁ + 1 : ℝ) ≤ (N₂ + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hle 1
    exact slab_duhamel_eq_on_Icc hm (A := A) (by positivity) hs hq hμ (hv_sm N₁) (hv_sm N₂)
      (fun t ht x ↦ hv_nn N₁ t ⟨ht.1.le, ht.2⟩ x)
      (fun t ht x ↦ hv_nn N₂ t ⟨ht.1.le, ht.2.trans hN₁₂⟩ x)
      (fun t ht x ↦ by
        have hkt : K₀ * t ≤ K₀ * (N₂ + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left (ht.2.trans hN₁₂) hK₀0
        dsimp [A]; linarith [hv_bdd N₁ t ht x])
      (fun t ht x ↦ by
        have hkt : K₀ * t ≤ K₀ * (N₂ + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left (ht.2.trans hN₁₂) hK₀0
        dsimp [A]; linarith [hv_bdd N₂ t ⟨ht.1, ht.2.trans hN₁₂⟩ x])
      (hv_eq N₁) (fun t ht x ↦ hv_eq N₂ t ⟨ht.1, ht.2.trans hN₁₂⟩ x)
  let v : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun t x ↦ if 0 ≤ t then vSeq (Nat.floor t) t x else 0
  have hv_agree : ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) (N + 1 : ℝ), ∀ x : ℝ, v t x = vSeq N t x := by
    intro N t ht x
    dsimp [v]; rw [ite_eq_left_iff.mpr (absurd ht.1)]
    have hfl : t ∈ Icc (0 : ℝ) ((Nat.floor t : ℝ) + 1) := ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
    exact (hcompat (le_max_left (Nat.floor t) N) t hfl x).trans
      (hcompat (le_max_right (Nat.floor t) N) t ht x).symm
  have hv_glob_sm : StronglyMeasurable (Function.uncurry v) := by
    let wSeq : ℕ → ℝ × ℝ → ℓ¹(ℕ, ℝ) := fun N p ↦
      if p.1 ∈ Icc (0 : ℝ) (N + 1 : ℝ) then vSeq N p.1 p.2 else 0
    refine stronglyMeasurable_of_tendsto atTop (f := wSeq) (fun N ↦
      StronglyMeasurable.ite (measurableSet_Icc.preimage measurable_fst) (hv_sm N)
        stronglyMeasurable_const) (tendsto_pi_nhds.mpr fun p ↦ ?_)
    by_cases hp : 0 ≤ p.1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.floor p.1)] with N hN
      have hpN : p.1 ∈ Icc (0 : ℝ) (N + 1 : ℝ) := by
        refine ⟨hp, (Nat.lt_floor_add_one p.1).le.trans ?_⟩
        exact_mod_cast Nat.add_le_add_right hN 1
      dsimp [wSeq]; simp only [hpN, ite_true]
      exact hv_agree N p.1 hpN p.2
    · exact tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ by
        have hpN : p.1 ∉ Icc (0 : ℝ) (N + 1 : ℝ) := fun h ↦ hp h.1
        dsimp [wSeq, v, Function.uncurry]; simp only [hp, hpN, ite_false])
  have hv_glob_nn : ∀ t ≥ 0, ∀ x : ℝ, IsNonnegSeq (v t x) := fun t ht x ↦ by
    have htN : t ∈ Icc (0 : ℝ) ((Nat.floor t : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    rw [hv_agree (Nat.floor t) t htN x]; exact hv_nn (Nat.floor t) t htN x
  have hv_glob_duh : ∀ t ≥ 0, ∀ x : ℝ,
      v t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x := by
    intro t ht x
    let N := Nat.floor t
    have htN : t ∈ Icc (0 : ℝ) (N + 1 : ℝ) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    rw [hv_agree N t htN x, hv_eq N t htN x]
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hτN : τ ∈ Icc (0 : ℝ) (N + 1 : ℝ) := ⟨hτ.1, hτ.2.trans htN.2⟩
    rw [show (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) =
      fun y ↦ reactionTerm s qPos qNeg μ (vSeq N τ y) from
      funext fun y ↦ by rw [hv_agree N τ hτN y]]
  have hv_memLp : ∀ T > 0,
      MemLp (Function.uncurry v) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) := by
    intro T hT
    let N := Nat.floor T
    have hTN : T ≤ (N + 1 : ℝ) := (Nat.lt_floor_add_one T).le
    refine memLp_top_of_bound hv_glob_sm.aestronglyMeasurable (Mf + K₀ * (N + 1 : ℝ)) ?_
    have hnull : volume ({p : ℝ × ℝ | p.1 = 0}) = 0 := by
      rw [show {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) by ext p; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with p hp hne0
    have hpN : p.1 ∈ Ioc (0 : ℝ) (N + 1 : ℝ) :=
      ⟨lt_of_le_of_ne hp.1.1 (Ne.symm hne0), hp.1.2.trans hTN⟩
    change ‖v p.1 p.2‖ ≤ Mf + K₀ * (N + 1 : ℝ)
    rw [hv_agree N p.1 ⟨hpN.1.le, hpN.2⟩ p.2]
    linarith [hv_bdd N p.1 hpN p.2, mul_le_mul_of_nonneg_left hpN.2 hK₀0]
  let fv : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun t y ↦ reactionTerm s qPos qNeg μ (v t y)
  have hfv_sm : StronglyMeasurable (Function.uncurry fv) :=
    stronglyMeasurable_reactionTerm_comp hs hv_glob_sm
  have hMild : IsMildSolution m s qPos qNeg μ f v := by
    refine ⟨hv_glob_sm, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_Ici.prod MeasurableSet.univ)] with p hp
      have hp0 : 0 ≤ p.1 := hp.1
      let T₁ : ℝ := p.1 + 1
      have hT₁ : 0 < T₁ := by dsimp [T₁]; linarith
      have hF_top : MemLp (Function.uncurry fv) ⊤ (volume.restrict (Icc (0 : ℝ) T₁ ×ˢ univ)) :=
        memLp_top_reactionTerm_comp hs hq hμ hv_glob_sm
          ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun q hqI ↦
            hv_glob_nn q.1 hqI.1.1 q.2)
          (hv_memLp T₁ hT₁)
      have hslice := ae_slab_slice_norm_le hfv_sm hF_top
      have hsub : Icc (0 : ℝ) p.1 ⊆ Icc (0 : ℝ) T₁ :=
        Icc_subset_Icc_right (by dsimp [T₁]; linarith)
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset hsub hslice,
        ae_restrict_of_ae (Measure.ae_ne volume p.1)] with t ht htM hnet
      exact integrable_gaussianKernel_mul hm (sub_pos.mpr (lt_of_le_of_ne ht.2 hnet))
        ((hfv_sm.comp_measurable
          (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)
        (htM.mono fun y hy ↦ by rwa [abs_of_nonneg (norm_nonneg _)]) p.2
    · filter_upwards [ae_restrict_mem (measurableSet_Ici.prod MeasurableSet.univ)] with p hp
      have hp0 : 0 ≤ p.1 := hp.1
      let T₁ : ℝ := p.1 + 1
      have hT₁ : 0 < T₁ := by dsimp [T₁]; linarith
      have hF_top : MemLp (Function.uncurry fv) ⊤ (volume.restrict (Icc (0 : ℝ) T₁ ×ˢ univ)) :=
        memLp_top_reactionTerm_comp hs hq hμ hv_glob_sm
          ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun q hqI ↦
            hv_glob_nn q.1 hqI.1.1 q.2)
          (hv_memLp T₁ hT₁)
      exact ⟨integrableOn_heatSemigroup_duhamel hm hfv_sm hF_top
        ⟨hp0, by dsimp [T₁]; linarith⟩ p.2, hv_glob_duh p.1 hp0 p.2⟩
  exact ⟨v, hMild, hv_glob_nn, hv_glob_duh, hv_memLp⟩

/-- Local mild solution existence in $L_{4\deg q_-}([0, T] \times \mathbb{R}, \hat{\lambda};
\ell_1)$ with Lebesgue-almost-everywhere non-negative coordinates. -/
theorem exists_mildSolution_weightedSlab {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {T : ℝ} (hT : 0 < T) :
    ∃ v : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      MemLp (Function.uncurry v) (4 * qNeg.natDegree : ℝ≥0∞) (weightedSlabMeasure T) ∧
      IsLocalMildSolution T m s qPos qNeg μ f v ∧
      ∀ k : ℕ, ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), 0 ≤ v p.1 p.2 k := by
  obtain ⟨v, hMild, hNonneg, _, hMemTop⟩ := exists_global_nonneg_mildSolution hm hs hq hμ hf
  refine ⟨v, memLp_weightedSlabMeasure_of_memLp_top (hMemTop T hT), hMild.toLocal T, fun k ↦ ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
  exact hNonneg p.1 hp.1.1 p.2 k

end Papers.arxiv_2607_12864
