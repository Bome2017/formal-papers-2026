module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.MCEM
public import Papers.arxiv_2608_25280.AugmentedPosterior
public import Papers.arxiv_2608_25280.ReportingAndGrouping
public import PaperLib.Statistics.ExponentialFamily.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Convex.Coercivity

/-!
# Faithfulness Bridges, Directed Pseudolikelihood, MCEM Identities, and Non-Vacuity Witnesses

Completes faithfulness bridges across Sections 2, 3, and 4 of Han, Modisette, Li, and Haque
(`arXiv:2608.25280v1`): directed ERGM pseudolikelihood completion, canonical exponential-family
carrier bridges over `Measure.count`, MCEM fixed-point and complete-data log-likelihood bridges,
undirected/directed pseudolikelihood grouping corollaries, pairwise range oscillation equivalence,
uniqueness of the penalized logistic pseudolikelihood minimizer, and non-degenerate witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_25280

/-! ### 1. Directed ERGM Pseudolikelihood Completion (Section 2.2, eqs. (5)–(9)) -/

section DirectedPseudolikelihood

/-- Directed ERGM pseudolikelihood $PL(\theta)$ over `directedDyads V` (eqs. (5)–(6)). -/
def ergmPseudoLikDigraph {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (θ : Fin p → ℝ) : ℝ :=
  ∏ e ∈ directedDyads V,
    @ite ℝ (D.1.Adj e.1 e.2) (Classical.propDecidable _)
      (condDyadProbDigraph s θ D e.1 e.2)
      (1 - condDyadProbDigraph s θ D e.1 e.2)

theorem ergmPseudoLikDigraph_def {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (θ : Fin p → ℝ) :
    ergmPseudoLikDigraph s D θ = ∏ e ∈ directedDyads V,
      @ite ℝ (D.1.Adj e.1 e.2) (Classical.propDecidable _)
        (condDyadProbDigraph s θ D e.1 e.2)
        (1 - condDyadProbDigraph s θ D e.1 e.2) := by rfl

/-- Strict positivity of `condDyadProbDigraph` for `i ≠ j`. -/
theorem condDyadProbDigraph_pos {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ) (θ : Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (i j : V) (hij : i ≠ j) :
    0 < condDyadProbDigraph s θ D i j := by
  rw [condDyadProbDigraph_eq_logistic s θ D i j hij]; positivity

/-- Strict upper bound `condDyadProbDigraph s θ D i j < 1` for `i ≠ j`. -/
theorem condDyadProbDigraph_lt_one {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ) (θ : Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (i j : V) (hij : i ≠ j) :
    condDyadProbDigraph s θ D i j < 1 := by
  rw [condDyadProbDigraph_eq_logistic s θ D i j hij, div_lt_one (by positivity)]
  linarith [Real.exp_pos (dotProduct θ (digraphChangeStat s D i j hij))]

/-- Strict positivity of `ergmPseudoLikDigraph`. -/
theorem ergmPseudoLikDigraph_pos {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (θ : Fin p → ℝ) :
    0 < ergmPseudoLikDigraph s D θ := by
  rw [ergmPseudoLikDigraph_def]
  refine Finset.prod_pos fun e he ↦ ?_
  have hij : e.1 ≠ e.2 := mem_directedDyads.mp he
  split_ifs
  · exact condDyadProbDigraph_pos s θ D e.1 e.2 hij
  · exact sub_pos.mpr (condDyadProbDigraph_lt_one s θ D e.1 e.2 hij)

/-- Logarithm identity `Real.log (ergmPseudoLikDigraph s D θ) = ergmLogPseudoLikDigraph s D θ`
(eq. (9)). -/
theorem log_ergmPseudoLikDigraph_eq {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) (θ : Fin p → ℝ) :
    Real.log (ergmPseudoLikDigraph s D θ) = ergmLogPseudoLikDigraph s D θ := by
  rw [ergmPseudoLikDigraph_def, ergmLogPseudoLikDigraph_def, Real.log_prod]
  · rw [← Finset.sum_attach (directedDyads V) (fun e : V × V ↦
      Real.log (@ite ℝ (D.1.Adj e.1 e.2) (Classical.propDecidable _)
        (condDyadProbDigraph s θ D e.1 e.2) (1 - condDyadProbDigraph s θ D e.1 e.2)))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    set hij : e.1.1 ≠ e.1.2 := mem_directedDyads.mp e.2
    set eta : ℝ := dotProduct θ (digraphChangeStat s D e.1.1 e.1.2 hij)
    have hlog := condDyadProbDigraph_eq_logistic s θ D e.1.1 e.1.2 hij
    have h1E : 0 < 1 + Real.exp eta := by positivity
    split_ifs
    · rw [hlog, Real.log_div (Real.exp_pos _).ne' h1E.ne', Real.log_exp, one_mul]
    · have hsub : 1 - Real.exp eta / (1 + Real.exp eta) = 1 / (1 + Real.exp eta) := by
        field_simp [h1E.ne']; ring
      rw [hlog, hsub, Real.log_div one_ne_zero h1E.ne', Real.log_one, zero_mul, zero_sub]
  · intro e he
    have hij : e.1 ≠ e.2 := mem_directedDyads.mp he
    split_ifs
    · exact (condDyadProbDigraph_pos s θ D e.1 e.2 hij).ne'
    · exact (sub_pos.mpr (condDyadProbDigraph_lt_one s θ D e.1 e.2 hij)).ne'

end DirectedPseudolikelihood

/-! ### 2. Canonical Exponential-Family Carrier Bridges -/

section ExponentialFamilyBridges

/-- Bridge identifying `ergmPartition s θ` with `ProbabilityTheory.partitionFn` over
`Measure.count` and unit carrier density `fun _ ↦ 1`. -/
theorem ergmPartition_eq_partitionFn {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [DiscreteMeasurableSpace 𝒴] {p : ℕ} (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) :
    ergmPartition s θ = ProbabilityTheory.partitionFn Measure.count (fun _ ↦ 1) s θ := by
  rw [ergmPartition_def, ProbabilityTheory.partitionFn_def,
    MeasureTheory.integral_count (fun x : 𝒴 ↦
      ProbabilityTheory.expFamilyIntegrand (fun _ ↦ 1) s θ x)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ProbabilityTheory.expFamilyIntegrand_apply, one_mul, dotProduct]

/-- Bridge identifying `ergmProb s θ y` with `ProbabilityTheory.expFamilyPDFReal` over
`Measure.count` with unit carrier density. -/
theorem ergmProb_eq_expFamilyPDFReal {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴]
    [DiscreteMeasurableSpace 𝒴] {p : ℕ} (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) (y : 𝒴) :
    ergmProb s θ y =
      ProbabilityTheory.expFamilyPDFReal Measure.count (fun _ ↦ 1) s θ y := by
  rw [ergmProb_def, ProbabilityTheory.expFamilyPDFReal_apply, one_mul,
    ProbabilityTheory.logPartition_apply, ← ergmPartition_eq_partitionFn s θ,
    Real.exp_sub, Real.exp_log (ergmPartition_pos s θ), dotProduct]

/-- Bridge identifying `ergmMeasure s θ` with `ProbabilityTheory.expFamilyMeasure` over
`Measure.count` with unit carrier density. -/
theorem ergmMeasure_eq_expFamilyMeasure {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴]
    [DiscreteMeasurableSpace 𝒴] {p : ℕ} (s : 𝒴 → Fin p → ℝ) (θ : Fin p → ℝ) :
    ergmMeasure s θ =
      ProbabilityTheory.expFamilyMeasure Measure.count (fun _ ↦ 1) s θ := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [ergmMeasure_def, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
    ergmPMF_apply, ergmProb_eq_expFamilyPDFReal s θ y, ProbabilityTheory.expFamilyMeasure_def,
    withDensity_apply _ (measurableSet_singleton y), Measure.restrict_singleton,
    Measure.count_singleton, one_smul, MeasureTheory.lintegral_dirac]

/-- Bridge identifying `ergmLogLik s y θ` with `ProbabilityTheory.expFamilyLogLik` over
`Measure.count` with unit carrier density. -/
theorem ergmLogLik_eq_expFamilyLogLik {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴]
    [DiscreteMeasurableSpace 𝒴] {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (θ : Fin p → ℝ) :
    ergmLogLik s y θ =
      ProbabilityTheory.expFamilyLogLik Measure.count (fun _ ↦ 1) s (s y) θ := by
  rw [ergmLogLik_eq_log_ergmProb s y θ, ergmProb_eq_expFamilyPDFReal s θ y,
    ProbabilityTheory.expFamilyPDFReal_apply, one_mul, Real.log_exp,
    ProbabilityTheory.expFamilyLogLik_apply]

/-- Bridge identifying `ergmStatMean s θ j` with `ProbabilityTheory.expFamilyMeanParam` over
`Measure.count` with unit carrier density. -/
theorem ergmStatMean_eq_expFamilyMeanParam {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴] {p : ℕ} (s : 𝒴 → Fin p → ℝ)
    (θ : Fin p → ℝ) (j : Fin p) :
    ergmStatMean s θ j =
      ProbabilityTheory.expFamilyMeanParam Measure.count (fun _ ↦ 1) s θ j := by
  have hint := ProbabilityTheory.integral_expFamilyMeasure_eq (μ := Measure.count)
    (a := fun _ : 𝒴 ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one) (T := s)
    Measurable.of_discrete θ (fun x ↦ s x j)
  rw [ProbabilityTheory.expFamilyMeanParam_apply, hint, MeasureTheory.integral_count,
    ergmStatMean_def]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [ergmProb_eq_expFamilyPDFReal s θ u]

end ExponentialFamilyBridges

/-! ### 3. MCEM Fixed-Point and Complete-Data Log-Likelihood Bridges -/

section MCEMBridges

/-- Positivity of the fixed-point denominator
`B_M - p * mcemAuxFnH (mcemDelta lam₁ (p / (2 * A_M)))` whenever
`mcemRootFnG p A_M B_M lam₁ = 0`. -/
theorem mcemDenom_pos_of_mcemRootFnG_eq_zero {p : ℕ} {A_M B_M lam₁ : ℝ} (hp : 0 < p)
    (hA : 0 < A_M) (hlam₁ : 0 < lam₁) (hg : mcemRootFnG p A_M B_M lam₁ = 0) :
    0 < B_M - (p : ℝ) * mcemAuxFnH (mcemDelta lam₁ ((p : ℝ) / (2 * A_M))) := by
  set lam₂ : ℝ := (p : ℝ) / (2 * A_M)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hlam₂_pos : 0 < lam₂ := by dsimp only [lam₂]; positivity
  rw [mcemRootFnG_def] at hg
  change (p : ℝ) / lam₁ + (p : ℝ) * (lam₁ / (2 * lam₂)) * mcemAuxFnH (mcemDelta lam₁ lam₂) -
      (lam₁ / (2 * lam₂)) * B_M = 0 at hg
  have heq : (lam₁ / (2 * lam₂)) * (B_M - (p : ℝ) * mcemAuxFnH (mcemDelta lam₁ lam₂)) =
      (p : ℝ) / lam₁ := by linarith
  exact pos_of_mul_pos_right (heq.symm ▸ div_pos hp_pos hlam₁)
    (div_pos hlam₁ (mul_pos two_pos hlam₂_pos)).le

/-- Fixed-point equivalence `\eqref{eq:lambda1_fixed_point_main}`:
`mcemRootFnG p A_M B_M lam₁ = 0` iff
`lam₁ ^ 2 = (2 * p * lam₂) / (B_M - p * mcemAuxFnH (mcemDelta lam₁ lam₂))` with
`lam₂ = p / (2 * A_M)`. -/
theorem mcemRootFnG_eq_zero_iff_fixed_point {p : ℕ} {A_M B_M lam₁ : ℝ} (hp : 0 < p)
    (hA : 0 < A_M) (hlam₁ : 0 < lam₁) :
    let lam₂ : ℝ := (p : ℝ) / (2 * A_M)
    mcemRootFnG p A_M B_M lam₁ = 0 ↔
      lam₁ ^ 2 = (2 * (p : ℝ) * lam₂) /
        (B_M - (p : ℝ) * mcemAuxFnH (mcemDelta lam₁ lam₂)) := by
  dsimp only; set lam₂ : ℝ := (p : ℝ) / (2 * A_M)
  set denom : ℝ := B_M - (p : ℝ) * mcemAuxFnH (mcemDelta lam₁ lam₂)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hlam₂_pos : 0 < lam₂ := by dsimp only [lam₂]; positivity
  have hnum_pos : 0 < 2 * (p : ℝ) * lam₂ := by positivity
  have hexpand : mcemRootFnG p A_M B_M lam₁ =
      (2 * (p : ℝ) * lam₂ - lam₁ ^ 2 * denom) / (2 * lam₁ * lam₂) := by
    rw [mcemRootFnG_def]; dsimp only [denom, lam₂]; field_simp [hlam₁.ne', hlam₂_pos.ne']; ring
  refine ⟨fun hg ↦ ?_, fun hfp ↦ ?_⟩
  · have hdp := mcemDenom_pos_of_mcemRootFnG_eq_zero hp hA hlam₁ hg
    rw [hexpand, div_eq_zero_iff] at hg
    exact (eq_div_iff hdp.ne').mpr (sub_eq_zero.mp (hg.resolve_right (by positivity))).symm
  · have hdp : 0 < denom := by
      by_contra hle; rw [not_lt] at hle
      linarith [div_nonpos_of_nonneg_of_nonpos hnum_pos.le hle, sq_pos_of_pos hlam₁]
    rw [hexpand, (eq_div_iff hdp.ne').mp hfp, sub_self, zero_div]

/-- Existence and uniqueness of the positive fixed point of `\eqref{eq:lambda1_fixed_point_main}`
for `0 < p`, `0 < A_M`, and `1 < B_M / p`. -/
theorem existsUnique_mcem_fixed_point {p : ℕ} {A_M B_M : ℝ} (hp : 0 < p) (hA : 0 < A_M)
    (hB : 1 < B_M / (p : ℝ)) :
    let lam₂ : ℝ := (p : ℝ) / (2 * A_M)
    ∃! lam₁ : ℝ, 0 < lam₁ ∧
      lam₁ ^ 2 = (2 * (p : ℝ) * lam₂) /
        (B_M - (p : ℝ) * mcemAuxFnH (mcemDelta lam₁ lam₂)) := by
  dsimp only
  obtain ⟨lam₁, ⟨hlam₁, hg⟩, huniq⟩ := existsUnique_mcemRootFnG_root hp hA hB
  exact ⟨lam₁, ⟨hlam₁, (mcemRootFnG_eq_zero_iff_fixed_point hp hA hlam₁).1 hg⟩,
    fun x ⟨hx, hfp⟩ ↦ huniq x ⟨hx, (mcemRootFnG_eq_zero_iff_fixed_point hp hA hx).2 hfp⟩⟩

/-- Complete-data log-likelihood $\ell_c(\lambda_1, \lambda_2 \mid y, \theta, t)$ up to an
additive constant independent of $(\lambda_1, \lambda_2)$ (eq.
`\eqref{eq:complete_loglik_lambda_clean}`). -/
def completeDataLogLik {p : ℕ} (θ t : Fin p → ℝ) (lam1 lam2 : ℝ) : ℝ :=
  (p : ℝ) * Real.log lam1 -
    (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) -
    lam2 * (∑ j : Fin p, (t j / (t j - 1)) * (θ j) ^ 2) -
    (lam1 ^ 2 / (4 * lam2)) * (∑ j : Fin p, t j)

theorem completeDataLogLik_def {p : ℕ} (θ t : Fin p → ℝ) (lam1 lam2 : ℝ) :
    completeDataLogLik θ t lam1 lam2 =
      (p : ℝ) * Real.log lam1 -
        (p : ℝ) * Real.log (Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) -
        lam2 * (∑ j : Fin p, (t j / (t j - 1)) * (θ j) ^ 2) -
        (lam1 ^ 2 / (4 * lam2)) * (∑ j : Fin p, t j) := by rfl

/-- Exact logarithm identity connecting `completeDataUnnormDensity s y lam1 lam2 (θ, t)` to
`completeDataLogLik θ t lam1 lam2` for `1 < t j`, `0 < lam1`, and `0 < lam2`. -/
theorem log_completeDataUnnormDensity_eq_completeDataLogLik {𝒴 : Type*} [Fintype 𝒴]
    [Nonempty 𝒴] {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (θ : Fin p → ℝ) {t : Fin p → ℝ}
    (ht : ∀ j : Fin p, 1 < t j) :
    Real.log (completeDataUnnormDensity s y lam1 lam2 (θ, t)) =
      completeDataLogLik θ t lam1 lam2 +
        (Real.log (ergmProb s θ y) - (p : ℝ) * Real.log (2 * Real.sqrt Real.pi) -
          (1 / 2 : ℝ) * ∑ j : Fin p, Real.log (t j - 1)) := by
  have hpi : 0 < 2 * Real.sqrt Real.pi := mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)
  have hgam : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
    Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
  have hc : 0 < lam1 / (2 * Real.sqrt Real.pi *
      Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) := by positivity
  let f : Fin p → ℝ := fun j ↦
    (lam1 / (2 * Real.sqrt Real.pi *
      Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)))) *
      ((t j - 1) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((lam2 * t j / (t j - 1)) * (θ j) ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t j))
  have hf_pos : ∀ j : Fin p, 0 < f j := fun j ↦ by
    have hsub : 0 < t j - 1 := sub_pos.mpr (ht j); dsimp only [f]; positivity
  have hdens_eq : completeDataUnnormDensity s y lam1 lam2 (θ, t) =
      ergmProb s θ y * ∏ j : Fin p, f j := by
    rw [completeDataUnnormDensity_def, mul_assoc, condGaussPrior_def, truncGammaLatentPrior_def,
      ← Finset.prod_mul_distrib]
    refine congrArg (ergmProb s θ y * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
    rw [condGaussPrior1D_mul_truncGammaLatentPrior1D hlam1 hlam2 (t j) (θ j),
      condLatentWeight1D_def]
    simp only [ht j, ↓reduceIte, f]
  have hlog_term : ∀ j : Fin p, Real.log (f j) =
      (Real.log lam1 - Real.log (2 * Real.sqrt Real.pi) -
        Real.log (Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)))) -
        (1 / 2 : ℝ) * Real.log (t j - 1) -
        lam2 * ((t j / (t j - 1)) * (θ j) ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t j := fun j ↦ by
    have hsub : 0 < t j - 1 := sub_pos.mpr (ht j)
    have hrpow : (t j - 1) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hsub _).ne'
    dsimp only [f]
    rw [Real.log_mul hc.ne' (mul_ne_zero hrpow (Real.exp_pos _).ne'),
      Real.log_mul hrpow (Real.exp_pos _).ne',
      Real.log_div hlam1.ne' (mul_pos hpi hgam).ne', Real.log_mul hpi.ne' hgam.ne',
      Real.log_rpow hsub, Real.log_exp]
    ring
  rw [hdens_eq, Real.log_mul (ergmProb_pos s θ y).ne'
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hf_pos j).ne'),
    Real.log_prod fun j _ ↦ (hf_pos j).ne']
  simp_rw [hlog_term, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, completeDataLogLik_def]
  ring

/-- Averaging `completeDataLogLik` over $M > 0$ draws yields `mcemObjective` in terms of
`mcemSummaryA` and `mcemSummaryB`. -/
theorem avg_completeDataLogLik_eq_mcemObjective {M p : ℕ} (hM : 0 < M)
    (θ t : Fin M → Fin p → ℝ) (lam1 lam2 : ℝ) :
    (1 / (M : ℝ)) * ∑ m : Fin M, completeDataLogLik (θ m) (t m) lam1 lam2 =
      mcemObjective p (mcemSummaryA θ t) (mcemSummaryB t) lam1 lam2 := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  simp_rw [completeDataLogLik_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [mcemObjective_def, mcemSummaryA_def, mcemSummaryB_def, mcemDelta_def]
  field_simp [hM_ne]

/-- Sample-average complete-data log-density identity combining
`log_completeDataUnnormDensity_eq_completeDataLogLik` and
`avg_completeDataLogLik_eq_mcemObjective`. -/
theorem avg_log_completeDataUnnormDensity_eq_mcemObjective {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {M p : ℕ} (hM : 0 < M) (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (θ : Fin M → Fin p → ℝ) {t : Fin M → Fin p → ℝ}
    (ht : ∀ m j, 1 < t m j) :
    (1 / (M : ℝ)) * ∑ m : Fin M,
        Real.log (completeDataUnnormDensity s y lam1 lam2 (θ m, t m)) =
      mcemObjective p (mcemSummaryA θ t) (mcemSummaryB t) lam1 lam2 +
        (1 / (M : ℝ)) * ∑ m : Fin M,
          (Real.log (ergmProb s (θ m) y) - (p : ℝ) * Real.log (2 * Real.sqrt Real.pi) -
            (1 / 2 : ℝ) * ∑ j : Fin p, Real.log (t m j - 1)) := by
  simp_rw [fun m ↦ log_completeDataUnnormDensity_eq_completeDataLogLik s y hlam1 hlam2 (θ m)
    (ht m), Finset.sum_add_distrib, mul_add, avg_completeDataLogLik_eq_mcemObjective hM]

end MCEMBridges

/-! ### 4. Pseudolikelihood & Full-Likelihood Grouping Bridges and Non-Vacuity Witnesses -/

section GroupingBridgesAndWitnesses

/-- Exact bridge between `-ergmLogPseudoLikDigraph s D θ + elasticNetPenalty lam1 lam2 θ` on
`{D : Digraph V // D.IsLoopless}` and `plElasticNetObj` over `directedDyads V`. -/
theorem ergmLogPseudoLikDigraph_neg_add_penalty_eq_plElasticNetObj {V : Type*} [Fintype V]
    [DecidableEq V] {p : ℕ} (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) [DecidableRel D.1.Adj] (lam1 lam2 : ℝ)
    (θ : Fin p → ℝ) :
    -ergmLogPseudoLikDigraph s D θ + elasticNetPenalty lam1 lam2 θ =
      plElasticNetObj
        (fun idx : Fin (directedDyads V).card ↦
          let elt := (directedDyads V).equivFin.symm idx
          digraphChangeStat s D elt.1.1 elt.1.2 (mem_directedDyads.mp elt.2))
        (fun idx : Fin (directedDyads V).card ↦
          let e := ((directedDyads V).equivFin.symm idx).1
          if D.1.Adj e.1 e.2 then (1 : ℝ) else 0)
        lam1 lam2 θ := by
  classical
  rw [ergmLogPseudoLikDigraph_def, plElasticNetObj_def]
  congr 1; rw [← Finset.sum_neg_distrib]; symm
  refine Finset.sum_equiv (directedDyads V).equivFin.symm
    (fun idx ↦ ⟨fun _ ↦ Finset.mem_attach _ _, fun _ ↦ Finset.mem_univ _⟩) fun idx _ ↦ ?_
  rw [logisticLoss_def]
  by_cases hadj : D.1.Adj ((directedDyads V).equivFin.symm idx).1.1
      ((directedDyads V).equivFin.symm idx).1.2
  · simp only [hadj, ↓reduceIte, one_mul]; rw [dotProduct_comm]; ring
  · simp only [hadj, ↓reduceIte, zero_mul, sub_zero]; rw [dotProduct_comm]; ring

private lemma abs_sub_le_of_isMinOn_dyads {ι : Type*} {p : ℕ} (dyads : Finset ι)
    (chg : {e // e ∈ dyads} → Fin p → ℝ) (yInd : {e // e ∈ dyads} → ℝ)
    (hy0 : ∀ e, 0 ≤ yInd e) (hy1 : ∀ e, yInd e ≤ 1) {lam1 lam2 : ℝ} (hlam2 : 0 < lam2)
    {F : (Fin p → ℝ) → ℝ}
    (hF : ∀ θ, F θ = plElasticNetObj (fun m ↦ chg (dyads.equivFin.symm m))
      (fun m ↦ yInd (dyads.equivFin.symm m)) lam1 lam2 θ)
    {θhat : Fin p → ℝ} (hmin : IsMinOn F Set.univ θhat)
    {j k : Fin p} (hj : θhat j ≠ 0) (hk : θhat k ≠ 0)
    (hsign : coordSign (θhat j) = coordSign (θhat k)) :
    |θhat j - θhat k| ≤ (∑ e ∈ dyads.attach, |chg e j - chg e k|) / (2 * lam2) ∧
      (∑ e ∈ dyads.attach, |chg e j - chg e k|) / (2 * lam2) ≤
        (Real.sqrt (dyads.card : ℝ) *
          Real.sqrt (∑ e ∈ dyads.attach, (chg e j - chg e k) ^ 2)) / (2 * lam2) := by
  have hmin_pl : IsMinOn (plElasticNetObj (fun m ↦ chg (dyads.equivFin.symm m))
      (fun m ↦ yInd (dyads.equivFin.symm m)) lam1 lam2) Set.univ θhat := fun θ hθ ↦ by
    change plElasticNetObj _ _ _ _ θhat ≤ plElasticNetObj _ _ _ _ θ
    rw [← hF θhat, ← hF θ]; exact hmin hθ
  have hpl := abs_sub_le_of_isMinOn_plElasticNetObj (fun m ↦ hy0 _) (fun m ↦ hy1 _)
    hlam2 hmin_pl hj hk hsign
  have hsum : ∀ g : {e // e ∈ dyads} → ℝ,
      (∑ m : Fin dyads.card, g (dyads.equivFin.symm m)) = ∑ e ∈ dyads.attach, g e := fun g ↦
    Finset.sum_equiv dyads.equivFin.symm
      (fun _ ↦ ⟨fun _ ↦ Finset.mem_attach _ _, fun _ ↦ Finset.mem_univ _⟩) fun _ _ ↦ rfl
  rwa [hsum (fun e ↦ |chg e j - chg e k|), hsum (fun e ↦ (chg e j - chg e k) ^ 2)] at hpl

/-- Direct undirected ERGM pseudolikelihood coefficient-grouping corollary (**Proposition 4**). -/
theorem abs_sub_le_of_isMinOn_ergmNegLogPseudoLik {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} (s : SimpleGraph V → Fin p → ℝ) (G : SimpleGraph V) {lam1 lam2 : ℝ}
    (hlam2 : 0 < lam2) {θhat : Fin p → ℝ}
    (hmin : IsMinOn (fun θ ↦ -ergmLogPseudoLik s G θ + elasticNetPenalty lam1 lam2 θ)
      Set.univ θhat)
    {j k : Fin p} (hj : θhat j ≠ 0) (hk : θhat k ≠ 0)
    (hsign : coordSign (θhat j) = coordSign (θhat k)) :
    |θhat j - θhat k| ≤
        (∑ e ∈ (undirectedDyads V).attach,
          |simpleGraphChangeStat s G e.1.1 e.1.2 (ne_of_lt (mem_undirectedDyads.mp e.2)) j -
            simpleGraphChangeStat s G e.1.1 e.1.2
              (ne_of_lt (mem_undirectedDyads.mp e.2)) k|) / (2 * lam2) ∧
      (∑ e ∈ (undirectedDyads V).attach,
          |simpleGraphChangeStat s G e.1.1 e.1.2 (ne_of_lt (mem_undirectedDyads.mp e.2)) j -
            simpleGraphChangeStat s G e.1.1 e.1.2
              (ne_of_lt (mem_undirectedDyads.mp e.2)) k|) / (2 * lam2) ≤
        (Real.sqrt ((undirectedDyads V).card : ℝ) *
          Real.sqrt (∑ e ∈ (undirectedDyads V).attach,
            (simpleGraphChangeStat s G e.1.1 e.1.2 (ne_of_lt (mem_undirectedDyads.mp e.2)) j -
              simpleGraphChangeStat s G e.1.1 e.1.2
                (ne_of_lt (mem_undirectedDyads.mp e.2)) k) ^ 2)) / (2 * lam2) := by
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  exact abs_sub_le_of_isMinOn_dyads (undirectedDyads V)
    (fun e ↦ simpleGraphChangeStat s G e.1.1 e.1.2 (ne_of_lt (mem_undirectedDyads.mp e.2)))
    (fun e ↦ if G.Adj e.1.1 e.1.2 then 1 else 0)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num)
    hlam2 (fun θ ↦ ergmLogPseudoLik_neg_add_penalty_eq_plElasticNetObj s G lam1 lam2 θ)
    hmin hj hk hsign

/-- Direct directed ERGM pseudolikelihood coefficient-grouping corollary (**Proposition 4**). -/
theorem abs_sub_le_of_isMinOn_ergmNegLogPseudoLikDigraph {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} (s : {D : Digraph V // D.IsLoopless} → Fin p → ℝ)
    (D : {D : Digraph V // D.IsLoopless}) {lam1 lam2 : ℝ} (hlam2 : 0 < lam2)
    {θhat : Fin p → ℝ}
    (hmin : IsMinOn (fun θ ↦ -ergmLogPseudoLikDigraph s D θ + elasticNetPenalty lam1 lam2 θ)
      Set.univ θhat)
    {j k : Fin p} (hj : θhat j ≠ 0) (hk : θhat k ≠ 0)
    (hsign : coordSign (θhat j) = coordSign (θhat k)) :
    |θhat j - θhat k| ≤
        (∑ e ∈ (directedDyads V).attach,
          |digraphChangeStat s D e.1.1 e.1.2 (mem_directedDyads.mp e.2) j -
            digraphChangeStat s D e.1.1 e.1.2 (mem_directedDyads.mp e.2) k|) / (2 * lam2) ∧
      (∑ e ∈ (directedDyads V).attach,
          |digraphChangeStat s D e.1.1 e.1.2 (mem_directedDyads.mp e.2) j -
            digraphChangeStat s D e.1.1 e.1.2 (mem_directedDyads.mp e.2) k|) / (2 * lam2) ≤
        (Real.sqrt ((directedDyads V).card : ℝ) *
          Real.sqrt (∑ e ∈ (directedDyads V).attach,
            (digraphChangeStat s D e.1.1 e.1.2 (mem_directedDyads.mp e.2) j -
              digraphChangeStat s D e.1.1 e.1.2 (mem_directedDyads.mp e.2) k) ^ 2)) /
          (2 * lam2) := by
  let : DecidableRel D.1.Adj := Classical.decRel D.1.Adj
  exact abs_sub_le_of_isMinOn_dyads (directedDyads V)
    (fun e ↦ digraphChangeStat s D e.1.1 e.1.2 (mem_directedDyads.mp e.2))
    (fun e ↦ if D.1.Adj e.1.1 e.1.2 then 1 else 0)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num)
    hlam2 (fun θ ↦ ergmLogPseudoLikDigraph_neg_add_penalty_eq_plElasticNetObj s D lam1 lam2 θ)
    hmin hj hk hsign


/-- Identification of `statDiffRange s j k` with `sup_{u, v ∈ 𝒴} |g_{jk}(u) - g_{jk}(v)|`
(Section 4.2, eq. `D_{jk}`). -/
theorem statDiffRange_eq_sup_abs_sub {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (j k : Fin p) :
    statDiffRange s j k =
      Finset.univ.sup' Finset.univ_nonempty
        (fun q : 𝒴 × 𝒴 ↦ |(s q.1 j - s q.1 k) - (s q.2 j - s q.2 k)|) := by
  let g : 𝒴 → ℝ := fun u ↦ s u j - s u k
  obtain ⟨u_max, _, hu_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  obtain ⟨u_min, _, hu_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have hrng : statDiffRange s j k = g u_max - g u_min := by
    rw [statDiffRange_def]; exact congrArg₂ (· - ·) hu_max hu_min
  rw [hrng]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun q _ ↦ ?_)
  · exact (le_abs_self _).trans (Finset.le_sup' (fun q : 𝒴 × 𝒴 ↦ |g q.1 - g q.2|)
      (Finset.mem_univ (u_max, u_min)))
  · have h1 : g u_min ≤ g q.1 := hu_min ▸ Finset.inf'_le g (Finset.mem_univ q.1)
    have h2 : g q.1 ≤ g u_max := hu_max ▸ Finset.le_sup' g (Finset.mem_univ q.1)
    have h3 : g u_min ≤ g q.2 := hu_min ▸ Finset.inf'_le g (Finset.mem_univ q.2)
    have h4 : g q.2 ≤ g u_max := hu_max ▸ Finset.le_sup' g (Finset.mem_univ q.2)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuous_sum' {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma convexOn_logisticLoss (y₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ logisticLoss z y₀) := by
  have hdiff : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ logisticLoss t y₀) (logisticProb z - y₀) z :=
    fun z ↦ hasDerivAt_logisticLoss z y₀
  have hmono : MonotoneOn (deriv (fun t : ℝ ↦ logisticLoss t y₀)) (interior Set.univ) := by
    intro z₁ _ z₂ _ hle
    rw [(hdiff z₁).deriv, (hdiff z₂).deriv]
    have hexp : Real.exp z₁ ≤ Real.exp z₂ := Real.exp_le_exp.mpr hle
    have h1 : 0 < 1 + Real.exp z₁ := by positivity
    have h2 : 0 < 1 + Real.exp z₂ := by positivity
    have hdiff_prob : logisticProb z₂ - logisticProb z₁ =
        (Real.exp z₂ - Real.exp z₁) / ((1 + Real.exp z₁) * (1 + Real.exp z₂)) := by
      rw [logisticProb_def, logisticProb_def]; field_simp [h1.ne', h2.ne']; ring
    linarith [show 0 ≤ logisticProb z₂ - logisticProb z₁ by rw [hdiff_prob]; positivity]
  exact hmono.convexOn_of_deriv convex_univ
    (fun z _ ↦ (hdiff z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hdiff z).differentiableAt.differentiableWithinAt)

/-- Existence and uniqueness of the global minimizer of `plElasticNetObj X y lam1 lam2` for
`0 ≤ lam1` and `0 < lam2`. -/
theorem existsUnique_plElasticNetObj_min {M p : ℕ} (X : Fin M → Fin p → ℝ) (y : Fin M → ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) :
    ∃! θhat : Fin p → ℝ, IsMinOn (plElasticNetObj X y lam1 lam2) Set.univ θhat := by
  let φ : (Fin p → ℝ) → ℝ := plElasticNetObj X y lam1 lam2
  have hconv_loss : ∀ m : Fin M,
      ConvexOn ℝ Set.univ (fun θ : Fin p → ℝ ↦ logisticLoss (dotProduct (X m) θ) (y m)) :=
    fun m ↦ ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ by
      have hc := (convexOn_logisticLoss (y m)).2 (Set.mem_univ (dotProduct (X m) θ₁))
        (Set.mem_univ (dotProduct (X m) θ₂)) ha hb hab
      simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using hc⟩
  have hconv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ by
    have hsum : (∑ m : Fin M, logisticLoss (dotProduct (X m) (a • θ₁ + b • θ₂)) (y m)) ≤
        a * (∑ m : Fin M, logisticLoss (dotProduct (X m) θ₁) (y m)) +
          b * (∑ m : Fin M, logisticLoss (dotProduct (X m) θ₂) (y m)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m _ ↦
        (hconv_loss m).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂) ha hb hab
    have hpen := (convexOn_elasticNetPenalty (p := p) hlam1 hlam2.le).2
      (Set.mem_univ θ₁) (Set.mem_univ θ₂) ha hb hab
    simp only [φ, plElasticNetObj_def, smul_eq_mul] at hpen ⊢; linarith⟩
  have hcont : Continuous φ := by
    dsimp only [φ, plElasticNetObj_def]
    refine (continuous_sum' Finset.univ fun m _ ↦ ?_).add (continuous_elasticNetPenalty lam1 lam2)
    have hdot : Continuous (fun θ : Fin p → ℝ ↦ dotProduct (X m) θ) := by
      unfold dotProduct; exact continuous_sum' Finset.univ fun j _ ↦
        continuous_const.mul (continuous_apply j)
    exact ((continuous_const.add (Real.continuous_exp.comp hdot)).log
      fun θ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne').sub (continuous_const.mul hdot)
  let v : Fin p → ℝ := fun j ↦ ∑ m : Fin M, y m * X m j
  have hint_exp : Integrable (fun θ : Fin p → ℝ ↦ Real.exp (-φ θ)) := by
    have hbound_int : Integrable
        (fun θ : Fin p → ℝ ↦ ∏ j : Fin p, Real.exp (v j * θ j - lam2 * (θ j) ^ 2)) := by
      rw [MeasureTheory.volume_pi]
      refine Integrable.fintype_prod (f := fun j x ↦ Real.exp (v j * x - lam2 * x ^ 2))
        (μ := fun _ ↦ volume) fun j : Fin p ↦ ?_
      have heq : (fun x : ℝ ↦ Real.exp (v j * x - lam2 * x ^ 2)) =
          fun x : ℝ ↦ Real.exp ((v j) ^ 2 / (4 * lam2)) *
            Real.exp (-lam2 * (x - v j / (2 * lam2)) ^ 2) := by
        ext x; rw [← Real.exp_add]; congr 1; field_simp [hlam2.ne']; ring
      rw [heq]
      exact ((integrable_exp_neg_mul_sq hlam2).comp_sub_right (v j / (2 * lam2))).const_mul _
    refine hbound_int.mono' (Real.continuous_exp.comp hcont.neg).measurable.aestronglyMeasurable ?_
    filter_upwards with θ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hloss_le : ∑ m : Fin M, -logisticLoss (dotProduct (X m) θ) (y m) ≤
        ∑ j : Fin p, v j * θ j :=
      calc ∑ m : Fin M, -logisticLoss (dotProduct (X m) θ) (y m)
        _ ≤ ∑ m : Fin M, y m * dotProduct (X m) θ := Finset.sum_le_sum fun m _ ↦ by
          rw [logisticLoss_def]
          linarith [Real.log_nonneg (by linarith [Real.exp_pos (dotProduct (X m) θ)] :
            1 ≤ 1 + Real.exp (dotProduct (X m) θ))]
        _ = ∑ j : Fin p, v j * θ j := by
          simp_rw [dotProduct, Finset.mul_sum, v, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have hpen_nn : 0 ≤ lam1 * ∑ j : Fin p, |θ j| :=
      mul_nonneg hlam1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hsum_sq : ∑ j : Fin p, (v j * θ j - lam2 * (θ j) ^ 2) =
        (∑ j : Fin p, v j * θ j) - lam2 * ∑ j : Fin p, (θ j) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [φ, plElasticNetObj_def, elasticNetPenalty_def, neg_add, ← Finset.sum_neg_distrib]
    linarith
  obtain ⟨θhat, hmin⟩ := hconv.exists_isMinOn_of_integrable_exp_neg volume hint_exp
  refine ⟨θhat, hmin, fun θ' hmin' ↦ ?_⟩
  ext j; by_contra hne
  have hmid_loss : (∑ m : Fin M, logisticLoss (dotProduct (X m) ((1 / 2 : ℝ) • θhat +
      (1 / 2 : ℝ) • θ')) (y m)) ≤
      (1 / 2 : ℝ) * (∑ m : Fin M, logisticLoss (dotProduct (X m) θhat) (y m)) +
        (1 / 2 : ℝ) * (∑ m : Fin M, logisticLoss (dotProduct (X m) θ') (y m)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦ (hconv_loss m).2 (Set.mem_univ θhat) (Set.mem_univ θ')
      (by norm_num) (by norm_num) (by norm_num)
  have hmid_pen := elasticNetPenalty_midpoint_le hlam1 lam2 θhat θ'
  have hle1 : φ θhat ≤ φ ((1 / 2 : ℝ) • θhat + (1 / 2 : ℝ) • θ') := hmin (Set.mem_univ _)
  have hle2 : φ θ' ≤ φ ((1 / 2 : ℝ) • θhat + (1 / 2 : ℝ) • θ') := hmin' (Set.mem_univ _)
  have hsq_pos : 0 < ∑ k : Fin p, (θhat k - θ' k) ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))⟩
  have hdrop : 0 < (lam2 / 4) * ∑ k : Fin p, (θhat k - θ' k) ^ 2 := by positivity
  simp only [φ, plElasticNetObj_def] at hle1 hle2; linarith

/-- Non-degenerate MCEM M-step witness with `M = 2`, `p = 2`. -/
theorem exists_mcem_mstep_witness :
    ∃ (θ t : Fin 2 → Fin 2 → ℝ),
      (∀ m j, 1 < t m j) ∧ 0 < mcemSummaryA θ t ∧ 1 < mcemSummaryB t / (2 : ℝ) ∧
      ∃! r : ℝ × ℝ, r ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 ∧
        IsMaxOn (fun x : ℝ × ℝ ↦ mcemObjective 2 (mcemSummaryA θ t) (mcemSummaryB t) x.1 x.2)
          (Set.Ioi 0 ×ˢ Set.Ioi 0) r := by
  let θ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let t : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
  have ht : ∀ m j, 1 < t m j := fun _ _ ↦ by norm_num
  exact ⟨θ, t, ht, mcemSummaryA_pos (by norm_num) ht ⟨0, 0, by simp [θ]⟩,
    one_lt_mcemSummaryB_div (by norm_num) (by norm_num) ht,
    existsUnique_mcemObjective_max_of_samples (by norm_num) (by norm_num) ht
      ⟨0, 0, by simp [θ]⟩⟩

/-- Non-degenerate Bayes reporting-decision witness on `SimpleGraph (Fin 3)` with `p = 2` and
$c_{\mathrm{FP}} = 9, c_{\mathrm{FN}} = 1$. -/
theorem exists_reporting_decision_witness :
    ∃ (s : SimpleGraph (Fin 3) → Fin 2 → ℝ) (y : SimpleGraph (Fin 3))
      (lam1 lam2 δ cFP cFN : ℝ),
      s = (fun G _ ↦ edgeCountSimpleGraph G) ∧ y = ⊤ ∧
      lam1 = 1 ∧ lam2 = 1 ∧ δ = 1 / 10 ∧ cFP = 9 ∧ cFN = 1 ∧
      IsProbabilityMeasure (ergmPosteriorMeasure s y lam1 lam2) ∧
      cFP / (cFP + cFN) = (9 / 10 : ℝ) ∧
      ∀ j : Fin 2,
        (posteriorReportingRisk (ergmPosteriorMeasure s y lam1 lam2) cFP cFN δ j true <
            posteriorReportingRisk (ergmPosteriorMeasure s y lam1 lam2) cFP cFN δ j false ↔
          cFP / (cFP + cFN) < ergmPosteriorActivityProb s y lam1 lam2 δ j) := by
  let s : SimpleGraph (Fin 3) → Fin 2 → ℝ := fun G _ ↦ edgeCountSimpleGraph G
  refine ⟨s, ⊤, 1, 1, 1 / 10, 9, 1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    isProbabilityMeasure_ergmPosteriorMeasure s ⊤ zero_lt_one zero_lt_one, by norm_num, fun j ↦
      ergmPosteriorReportingRisk_true_lt_false_iff s ⊤ zero_lt_one zero_lt_one (by norm_num)
        (by norm_num) (1 / 10) j⟩

private lemma one_add_exp_one_fifth_div_two_le : (1 + Real.exp (1 / 5 : ℝ)) / 2 ≤ 9 / 8 := by
  have hneg : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  have hexp : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    rw [← neg_neg (1 / 5 : ℝ), Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hneg).trans_eq (by norm_num)
  linarith

/-- Non-degenerate pseudolikelihood coefficient-grouping witness (`M = 1, p = 2`) exhibiting a
nonzero, equal-sign, equal-coordinate minimizer. -/
theorem exists_pl_grouping_witness :
    ∃ (X : Fin 1 → Fin 2 → ℝ) (y : Fin 1 → ℝ) (lam1 lam2 : ℝ) (θhat : Fin 2 → ℝ),
      X = (fun _ _ ↦ 1) ∧ y = (fun _ ↦ 1) ∧ lam1 = 1 / 10 ∧ lam2 = 1 ∧
      IsMinOn (plElasticNetObj X y lam1 lam2) Set.univ θhat ∧
      θhat 0 ≠ 0 ∧ θhat 1 ≠ 0 ∧ coordSign (θhat 0) = coordSign (θhat 1) ∧ θhat 0 = θhat 1 := by
  let X : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let lam1 : ℝ := 1 / 10
  let lam2 : ℝ := 1
  obtain ⟨θhat, hmin, huniq⟩ := existsUnique_plElasticNetObj_min X y (by norm_num : 0 ≤ lam1)
    (by norm_num : 0 < lam2)
  let θswap : Fin 2 → ℝ := θhat ∘ Equiv.swap 0 1
  have hswap_eq : plElasticNetObj X y lam1 lam2 θswap = plElasticNetObj X y lam1 lam2 θhat := by
    simp only [plElasticNetObj_def, Fin.sum_univ_one, Fin.isValue, logisticLoss_def, dotProduct,
      Fin.sum_univ_two, elasticNetPenalty_def, θswap, X, y, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring_nf
  have hsymm : θswap = θhat := huniq θswap fun θ hθ ↦ by rw [hswap_eq]; exact hmin hθ
  have heq01 : θhat 0 = θhat 1 := by simpa [θswap] using congrFun hsymm 1
  let θtest : Fin 2 → ℝ := fun _ ↦ 1 / 10
  have hstrict : plElasticNetObj X y lam1 lam2 θtest < plElasticNetObj X y lam1 lam2 0 := by
    have h0 : plElasticNetObj X y lam1 lam2 0 = Real.log 2 := by
      simp [plElasticNetObj_def, logisticLoss_def, elasticNetPenalty_def, one_add_one_eq_two]
    have h1 : plElasticNetObj X y lam1 lam2 θtest =
        Real.log (1 + Real.exp (1 / 5 : ℝ)) - 4 / 25 := by
      simp only [plElasticNetObj_def, Fin.sum_univ_one, logisticLoss_def, dotProduct,
        Fin.sum_univ_two, elasticNetPenalty_def, θtest, X, y, lam1, lam2]
      norm_num [abs_of_pos]; ring
    rw [h0, h1, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add']
    have hdiv_pos : 0 < (1 + Real.exp (1 / 5 : ℝ)) / 2 := by positivity
    rw [← Real.log_div (by positivity) two_ne_zero, Real.log_lt_iff_lt_exp hdiv_pos]
    linarith [Real.add_one_le_exp (4 / 25 : ℝ), one_add_exp_one_fifth_div_two_le]
  have hne0 : θhat ≠ 0 := fun hz ↦ by
    have hle : plElasticNetObj X y lam1 lam2 θhat ≤ plElasticNetObj X y lam1 lam2 θtest :=
      hmin (Set.mem_univ θtest)
    rw [hz] at hle; linarith
  have hj : θhat 0 ≠ 0 :=
    fun hz ↦ hne0 (by ext i; fin_cases i <;> [exact hz; exact heq01.symm.trans hz])
  exact ⟨X, y, lam1, lam2, θhat, rfl, rfl, rfl, rfl, hmin, hj, by rwa [← heq01],
    by rw [heq01], heq01⟩

private def simpleGraphFin3Equiv : SimpleGraph (Fin 3) ≃ Bool × Bool × Bool where
  toFun G :=
    (@decide (G.Adj 0 1) (Classical.propDecidable _),
      @decide (G.Adj 0 2) (Classical.propDecidable _),
      @decide (G.Adj 1 2) (Classical.propDecidable _))
  invFun b :=
    { Adj := fun i j ↦
        (i = 0 ∧ j = 1 ∧ b.1 = true) ∨ (i = 1 ∧ j = 0 ∧ b.1 = true) ∨
        (i = 0 ∧ j = 2 ∧ b.2.1 = true) ∨ (i = 2 ∧ j = 0 ∧ b.2.1 = true) ∨
        (i = 1 ∧ j = 2 ∧ b.2.2 = true) ∨ (i = 2 ∧ j = 1 ∧ b.2.2 = true)
      symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
      loopless := ⟨fun i h ↦ by fin_cases i <;> simp_all⟩ }
  left_inv G := by
    ext ⟨a, ha⟩ ⟨b, hb⟩; dsimp only
    match a, b with
    | 0, 0 | 1, 1 | 2, 2 => simp
    | 0, 1 | 0, 2 | 1, 2 => simp [decide_eq_true_eq]
    | 1, 0 => simp [decide_eq_true_eq, G.adj_comm 1 0]
    | 2, 0 => simp [decide_eq_true_eq, G.adj_comm 2 0]
    | 2, 1 => simp [decide_eq_true_eq, G.adj_comm 2 1]
    | _ + 3, _ | _, _ + 3 => omega
  right_inv b := by rcases b with ⟨b1, b2, b3⟩; ext <;> simp

private lemma edgeCountSimpleGraph_fin3_top :
    edgeCountSimpleGraph (⊤ : SimpleGraph (Fin 3)) = 3 := by
  rw [edgeCountSimpleGraph_def, show undirectedDyads (Fin 3) = {(0, 1), (0, 2), (1, 2)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp; norm_num

private lemma edgeCountSimpleGraph_fin3_inv (b : Bool × Bool × Bool) :
    edgeCountSimpleGraph (simpleGraphFin3Equiv.symm b) =
      (if b.1 then (1 : ℝ) else 0) + (if b.2.1 then 1 else 0) + (if b.2.2 then 1 else 0) := by
  classical
  rw [edgeCountSimpleGraph_def, show undirectedDyads (Fin 3) = {(0, 1), (0, 2), (1, 2)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rcases b with ⟨b1, b2, b3⟩
  cases b1 <;> cases b2 <;> cases b3 <;> simp [simpleGraphFin3Equiv, add_assoc]

/-- Non-degenerate full-likelihood MAP coefficient-grouping witness on `SimpleGraph (Fin 3)` with
`p = 2` exhibiting a nonzero, equal-sign, equal-coordinate MAP estimator. -/
theorem exists_full_likelihood_grouping_witness :
    ∃ (s : SimpleGraph (Fin 3) → Fin 2 → ℝ) (y : SimpleGraph (Fin 3)) (lam1 lam2 : ℝ)
      (θhat : Fin 2 → ℝ),
      s = (fun G _ ↦ edgeCountSimpleGraph G) ∧ y = ⊤ ∧ lam1 = 1 / 10 ∧ lam2 = 1 ∧
      IsMinOn (ergmNegLogPost s y lam1 lam2) Set.univ θhat ∧
      IsMaxOn (ergmPosteriorDensity s y lam1 lam2) Set.univ θhat ∧
      θhat 0 ≠ 0 ∧ θhat 1 ≠ 0 ∧ coordSign (θhat 0) = coordSign (θhat 1) ∧
      2 * lam2 * (θhat 0 - θhat 1) =
        (s y 0 - s y 1) - ∑ u : SimpleGraph (Fin 3), ergmProb s θhat u * (s u 0 - s u 1) ∧
      θhat 0 = θhat 1 := by
  let s : SimpleGraph (Fin 3) → Fin 2 → ℝ := fun G _ ↦ edgeCountSimpleGraph G
  let y : SimpleGraph (Fin 3) := ⊤
  let lam1 : ℝ := 1 / 10
  let lam2 : ℝ := 1
  obtain ⟨θhat, (hmin : IsMinOn (ergmNegLogPost s y lam1 lam2) Set.univ θhat), huniq⟩ :=
    existsUnique_ergmNegLogPost_min s y (by norm_num : 0 ≤ lam1) (by norm_num : 0 < lam2)
  have hmax : IsMaxOn (ergmPosteriorDensity s y lam1 lam2) Set.univ θhat :=
    (isMaxOn_ergmPosteriorDensity_iff_isMinOn_ergmNegLogPost s y (by norm_num) (by norm_num)
      θhat).mpr hmin
  let θswap : Fin 2 → ℝ := θhat ∘ Equiv.swap 0 1
  have hdot_swap : ∀ G : SimpleGraph (Fin 3), dotProduct θswap (s G) = dotProduct θhat (s G) :=
    fun G ↦ by
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, θswap, s, Function.comp_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  have hswap_eq : ergmNegLogPost s y lam1 lam2 θswap = ergmNegLogPost s y lam1 lam2 θhat := by
    simp only [ergmNegLogPost_def, ergmPartition_def, hdot_swap, elasticNetPenalty_def,
      Fin.sum_univ_two, Fin.isValue, θswap, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]; ring_nf
  have hsymm : θswap = θhat := huniq θswap fun θ hθ ↦ by
    change ergmNegLogPost s y lam1 lam2 θswap ≤ ergmNegLogPost s y lam1 lam2 θ
    rw [hswap_eq]; exact hmin hθ
  have heq01 : θhat 0 = θhat 1 := by simpa [θswap] using congrFun hsymm 1
  let θtest : Fin 2 → ℝ := fun _ ↦ 1 / 10
  have hpart0 : ergmPartition s 0 = (2 : ℝ) ^ 3 := by
    rw [ergmPartition_def]
    simp only [zero_dotProduct, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_congr simpleGraphFin3Equiv]
    norm_num
  have hpart_test : ergmPartition s θtest = (1 + Real.exp (1 / 5 : ℝ)) ^ 3 := by
    rw [ergmPartition_def, Fintype.sum_equiv simpleGraphFin3Equiv _ (fun b ↦
      Real.exp (dotProduct θtest (s (simpleGraphFin3Equiv.symm b)))) (fun _ ↦ by simp)]
    have hterm : ∀ b : Bool × Bool × Bool,
        Real.exp (dotProduct θtest (s (simpleGraphFin3Equiv.symm b))) =
          (if b.1 then Real.exp (1 / 5 : ℝ) else 1) *
          (if b.2.1 then Real.exp (1 / 5 : ℝ) else 1) *
          (if b.2.2 then Real.exp (1 / 5 : ℝ) else 1) := fun b ↦ by
      have hdot : dotProduct θtest (s (simpleGraphFin3Equiv.symm b)) =
          (if b.1 then (1 / 5 : ℝ) else 0) + (if b.2.1 then 1 / 5 else 0) +
            (if b.2.2 then 1 / 5 else 0) := by
        simp only [dotProduct, Fin.sum_univ_two, θtest, s]; rw [edgeCountSimpleGraph_fin3_inv b]
        rcases b with ⟨b1, b2, b3⟩; cases b1 <;> cases b2 <;> cases b3 <;> norm_num
      rw [hdot, Real.exp_add, Real.exp_add]
      rcases b with ⟨b1, b2, b3⟩; cases b1 <;> cases b2 <;> cases b3 <;> simp
    simp_rw [hterm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  have hstrict : ergmNegLogPost s y lam1 lam2 θtest < ergmNegLogPost s y lam1 lam2 0 := by
    have h0 : ergmNegLogPost s y lam1 lam2 0 = 3 * Real.log 2 := by
      simp [ergmNegLogPost_def, hpart0, elasticNetPenalty_def, Real.log_pow]
    have h1 : ergmNegLogPost s y lam1 lam2 θtest =
        3 * Real.log (1 + Real.exp (1 / 5 : ℝ)) - 14 / 25 := by
      have hdot_top : dotProduct θtest (s y) = 3 / 5 := by
        simp only [dotProduct, Fin.sum_univ_two, θtest, s, y]
        rw [edgeCountSimpleGraph_fin3_top]; norm_num
      have hpen : elasticNetPenalty lam1 lam2 θtest = 1 / 25 := by
        simp only [elasticNetPenalty_def, Fin.sum_univ_two, θtest, lam1, lam2]
        norm_num [abs_of_pos]
      rw [ergmNegLogPost_def, hpart_test, hdot_top, hpen, Real.log_pow]; push_cast; ring
    rw [h0, h1, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', ← mul_sub]
    have hdiv_pos : 0 < (1 + Real.exp (1 / 5 : ℝ)) / 2 := by positivity
    rw [← Real.log_div (by positivity) two_ne_zero,
      show (3 : ℝ) * Real.log ((1 + Real.exp (1 / 5 : ℝ)) / 2) =
        ((3 : ℕ) : ℝ) * Real.log ((1 + Real.exp (1 / 5 : ℝ)) / 2) by norm_num,
      ← Real.log_pow, Real.log_lt_iff_lt_exp (pow_pos hdiv_pos 3)]
    have hpow_ub : ((1 + Real.exp (1 / 5 : ℝ)) / 2) ^ 3 ≤ (9 / 8 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hdiv_pos.le one_add_exp_one_fifth_div_two_le 3
    linarith [Real.add_one_le_exp (14 / 25 : ℝ), show (9 / 8 : ℝ) ^ 3 < 39 / 25 by norm_num]
  have hne0 : θhat ≠ 0 := fun hz ↦ by
    have hle : ergmNegLogPost s y lam1 lam2 θhat ≤ ergmNegLogPost s y lam1 lam2 θtest :=
      hmin (Set.mem_univ θtest)
    rw [hz] at hle; linarith
  have hj : θhat 0 ≠ 0 :=
    fun hz ↦ hne0 (by ext i; fin_cases i <;> [exact hz; exact heq01.symm.trans hz])
  have hk : θhat 1 ≠ 0 := by rwa [← heq01]
  exact ⟨s, y, lam1, lam2, θhat, rfl, rfl, rfl, rfl, hmin, hmax, hj, hk, by rw [heq01],
    ergmMAP_grouping_eq s y lam1 lam2 hmin hj hk (by rw [heq01]), heq01⟩

end GroupingBridgesAndWitnesses

end Papers.arxiv_2608_25280

end
