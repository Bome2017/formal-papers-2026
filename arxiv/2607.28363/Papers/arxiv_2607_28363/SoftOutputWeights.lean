module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Low-Pathwidth GRAND:
   Exact Likelihood-Ordered Enumeration for BPSK Transmission over Correlated Gaussian Noise",
   arXiv:2607.28363, https://arxiv.org/abs/2607.28363v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2607_28363.DecoderTrellis
public import Papers.arxiv_2607_28363.ModelMetric
public import TauCeti.Analysis.SpecialFunctions.Log.SumExp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Full-Space Weights, Extended-Real Log-Domain Forward Recursion, and First-Hit Correctness

Formalizes the full-space partition function `exp (Finset.univ.logSumExp (-quadMetric Q r))` and
canonical normalized weights `Finset.univ.softmax (-quadMetric Q r)`, the exact forward
sum-product trellis recursion (`prop:fullspace_weights`), the complete extended-real (`EReal` with
`⊥ = log 0 = -∞`) log-domain evaluation (`rem:log_domain_partition`), and the auxiliary
random-codebook occupancy model and exact first-hit correctness probability (`thm:single_app`) from
`arXiv:2607.28363v1` under standard Lean axioms.

## Main declarations
- `one_le_sum_exp_neg_quadMetric`, `sum_exp_neg_quadMetric_pos`,
  `quadMetric_le_iff_softmax_ge`, `uniformPosterior_candidateWord_eq_quadMetric`,
  `softmax_eq_uniformPosterior_univ`, `exists_softmax_ne_uniformPosterior`
- `forwardWeight`, `padPrefix`, `prefixBranchCostSum`, `forwardWeight_eq_sum_prefixes`,
  `sum_forwardWeight_eq_partition`, `reachableBandedStates`, `fullSpace_weights_prop`
- `erealLogSumExp`, `erealLogSumExp_empty`, `erealLogSumExp_of_forall_bot`,
  `erealLogSumExp_eq_add_log_sum_exp_sub`, `logForwardWeight`, `logForwardWeight_eq_log`,
  `log_partition_eq_erealLogSumExp_logForwardWeight`, `logCoveredMass`, `logCoveredMass_succ`,
  `expm1`, `one_sub_coveredMass_eq_neg_expm1`
- `intChoose`, `occupancyMeasure`, `occupancyEnsemblePosterior_eq_occupancyMeasure`,
  `occupancyFirstHit`, `queryTailMass`, `firstHitTermA`, `firstHitTermB`,
  `firstHit_correctness_prob`, `firstHit_correctness_prob_of_two_le`

## Source correspondence
- Full-space weights and trellis (`arXiv:2607.28363v1`): `sec:softout`, `eq:fullspace_partition`,
  `eq:fullspace_weight`, `eq:codebook_conditioned_posterior`, `eq:trellis_state_space_partition`,
  `eq:forward_initialization`, `eq:forward_partition_recursion`, `eq:trellis_partition`,
  `prop:fullspace_weights`, `eq:emitted_fullspace_weight`, `app:proof_prop_fullspace_weights`
- Extended-real log-domain evaluation (`rem:log_domain_partition`): `eq:stable_log_sum`,
  `eq:log_partition`, `eq:log_covered_mass`, `eq:stable_tail_evaluation`
- Auxiliary occupancy and first-hit correctness: `eq:occupancy_query_position_distribution`,
  `eq:uniform_random_codebook_occupancy`, `eq:fullspace_query_tail`, `thm:single_app`,
  `eq:first_hit_terms`, `eq:first_hit_correctness`, `eq:first_hit_correctness_equivalent`,
  `app:proof_thm_single_app`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_28363

open scoped BigOperators ENNReal Matrix ProbabilityTheory
open MeasureTheory ProbabilityTheory TauCeti.Probability

section FullSpaceWeights

/-- Since `W_r(0) = 0`, the full-space partition sum `∑ u, exp(-W_r(u))` is at least `1`. -/
theorem one_le_sum_exp_neg_quadMetric {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    1 ≤ ∑ u : Fin n → ZMod 2, Real.exp (- quadMetric Q r u) := by
  rw [show (1 : ℝ) = Real.exp (- quadMetric Q r 0) by simp]
  exact Finset.single_le_sum (f := fun u ↦ Real.exp (- quadMetric Q r u))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ 0)

/-- The full-space partition function `∑ u, exp(-W_r(u))` is strictly positive. -/
theorem sum_exp_neg_quadMetric_pos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    0 < ∑ u : Fin n → ZMod 2, Real.exp (- quadMetric Q r u) :=
  lt_of_lt_of_le zero_lt_one (one_le_sum_exp_neg_quadMetric Q r)

/-- Exact partition-function equality `Z_r = exp(logSumExp univ (-quadMetric Q r))`. -/
theorem exp_logSumExp_neg_quadMetric {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    Real.exp (Finset.univ.logSumExp (fun u : Fin n → ZMod 2 ↦ - quadMetric Q r u)) =
      ∑ u : Fin n → ZMod 2, Real.exp (- quadMetric Q r u) :=
  Finset.exp_logSumExp Finset.univ_nonempty (fun u ↦ - quadMetric Q r u)

/-- Nondecreasing `quadMetric` order is equivalent to nonincreasing `Finset.softmax` weight
order (`sec:softout`, `eq:fullspace_weight`). -/
theorem quadMetric_le_iff_softmax_ge {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z₁ z₂ : Fin n → ZMod 2) :
    quadMetric Q r z₁ ≤ quadMetric Q r z₂ ↔
      Finset.univ.softmax (fun u ↦ - quadMetric Q r u) z₂ ≤
        Finset.univ.softmax (fun u ↦ - quadMetric Q r u) z₁ := by
  simp_rw [Finset.softmax_apply]
  rw [div_le_div_iff_of_pos_right (sum_exp_neg_quadMetric_pos Q r), Real.exp_le_exp,
    neg_le_neg_iff]

/-- Codebook-conditioned posterior in terms of `quadMetric cov⁻¹ r`, with baseline energy `E_r(0)`
canceled (`eq:codebook_conditioned_posterior`). -/
theorem uniformPosterior_candidateWord_eq_quadMetric {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (z : Fin n → ZMod 2) :
    uniformPosterior cov r C (candidateWord (hardDecision r) z) =
      (if candidateWord (hardDecision r) z ∈ C then Real.exp (- quadMetric cov⁻¹ r z) else 0) /
        ∑ u ∈ Finset.univ.filter (fun u ↦ candidateWord (hardDecision r) u ∈ C),
          Real.exp (- quadMetric cov⁻¹ r u) := by
  let α : ℝ := ((2 * Real.pi) ^ (-(n : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2)) *
    Real.exp (- candidateEnergy cov⁻¹ r 0)
  have hα : 0 < α := mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
    (Real.rpow_pos_of_pos hcov.det_pos _)) (Real.exp_pos _)
  have hpdf : ∀ u : Fin n → ZMod 2,
      multivariateGaussianPDFReal (bpskMod (candidateWord (hardDecision r) u)) cov r =
        α * Real.exp (- quadMetric cov⁻¹ r u) := fun u ↦ by
    rw [multivariateGaussianPDFReal_eq_scale_mul_exp, ← codewordEnergy_eq_quadEnergy,
      ← candidateEnergy_eq_codewordEnergy,
      candidateEnergy_eq_zero_add_quadMetric hcov.inv.isHermitian.isSymm r u,
      neg_add, Real.exp_add]
    dsimp only [α]; ring
  rw [uniformPosterior_def]; by_cases hz : candidateWord (hardDecision r) z ∈ C
  · simp only [hz, ↓reduceIte]
    have hcard : (0 : ℝ) < 1 / (C.card : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hz⟩))
    have hsum_eq : ∑ c' ∈ C, (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c') cov r =
        ((1 / (C.card : ℝ)) * α) *
          ∑ u ∈ Finset.univ.filter (fun u ↦ candidateWord (hardDecision r) u ∈ C),
            Real.exp (- quadMetric cov⁻¹ r u) := by
      rw [← feasibleNoiseEffects_def, feasibleNoiseEffects_eq_map, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      simp only [Equiv.toEmbedding_apply, candidateWordEquiv_apply]
      have hinv := candidateWord_involutive (hardDecision r) c'
      rw [← hinv, hpdf (candidateWord (hardDecision r) c'), hinv]; ring
    rw [hpdf z, hsum_eq, show (1 / (C.card : ℝ)) * (α * Real.exp (- quadMetric cov⁻¹ r z)) =
      ((1 / (C.card : ℝ)) * α) * Real.exp (- quadMetric cov⁻¹ r z) by ring,
      mul_div_mul_left _ _ (mul_pos hcard hα).ne']
  · simp [hz]

/-- Under a uniform prior over `{0,1}^n`, `Finset.univ.softmax (-quadMetric cov⁻¹ r) z` equals the
posterior mass of `y(r) + z` (`eq:auxiliary_posterior_identity`). -/
theorem softmax_eq_uniformPosterior_univ {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    Finset.univ.softmax (fun u ↦ - quadMetric cov⁻¹ r u) z =
      uniformPosterior cov r Finset.univ (candidateWord (hardDecision r) z) := by
  rw [uniformPosterior_candidateWord_eq_quadMetric hcov r Finset.univ z, Finset.softmax_apply]
  simp

/-- Witness showing `Finset.univ.softmax (-quadMetric cov⁻¹ r)` need not equal the
codebook-conditioned posterior for a proper codebook `C ⊂ {0,1}^n`. -/
theorem exists_softmax_ne_uniformPosterior :
    ∃ (cov : Matrix (Fin 2) (Fin 2) ℝ) (r : EuclideanSpace ℝ (Fin 2))
      (C : Finset (Fin 2 → ZMod 2)) (z : Fin 2 → ZMod 2), cov.PosDef ∧ C.Nonempty ∧
      Finset.univ.softmax (fun u ↦ - quadMetric cov⁻¹ r u) z ≠
        uniformPosterior cov r C (candidateWord (hardDecision r) z) := by
  refine ⟨benchmarkPrecision⁻¹, benchmarkObs, {0}, candidateWord (hardDecision benchmarkObs) 1,
    benchmarkPrecision_posDef.inv, Finset.singleton_nonempty 0, ?_⟩
  rw [uniformPosterior_def, ite_eq_right_iff.mpr fun h ↦ False.elim ?_]
  · exact (Finset.softmax_pos Finset.univ_nonempty _ _).ne'
  · rw [candidateWord_involutive (hardDecision benchmarkObs) 1, Finset.mem_singleton] at h
    exact one_ne_zero (congrFun h 0)

/-- Forward sum-product recursion `F_i(v)` across layers `0, ..., n` (`eq:forward_initialization`,
`eq:forward_partition_recursion`). -/
noncomputable def forwardWeight {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : Fin (n + 1) → BandedState ν → ℝ :=
  Fin.induction (fun v ↦ if v = bandedInitState ν then 1 else 0)
    (fun i prev v ↦ ∑ u : BandedState ν, ∑ b : ZMod 2,
      if bandedTransition ν u b = v then
        prev u * Real.exp (- bandedBranchCost Q r ν i u b) else 0)
@[simp] theorem forwardWeight_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (v : BandedState ν) :
    forwardWeight Q r ν 0 v = if v = bandedInitState ν then 1 else 0 := by simp [forwardWeight]
@[simp] theorem forwardWeight_succ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (v : BandedState ν) :
    forwardWeight Q r ν i.succ v = ∑ u : BandedState ν, ∑ b : ZMod 2,
      if bandedTransition ν u b = v then
        forwardWeight Q r ν i.castSucc u * Real.exp (- bandedBranchCost Q r ν i u b)
      else 0 := by simp [forwardWeight]
theorem forwardWeight_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin (n + 1)) (v : BandedState ν) :
    0 ≤ forwardWeight Q r ν i v := by
  induction i using Fin.induction generalizing v with
  | zero => rw [forwardWeight_zero]; split_ifs <;> norm_num
  | succ i ih =>
    rw [forwardWeight_succ]; refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
    split_ifs; exacts [mul_nonneg (ih u) (Real.exp_pos _).le, le_rfl]

/-- Zero-extension of a length-`k` prefix `p : Fin k → ZMod 2` to `Fin n → ZMod 2`. -/
def padPrefix {n k : ℕ} (p : Fin k → ZMod 2) : Fin n → ZMod 2 :=
  fun j : Fin n ↦ if hj : (j : ℕ) < k then p ⟨j.val, hj⟩ else 0
theorem padPrefix_def {n k : ℕ} (p : Fin k → ZMod 2) :
    padPrefix (n := n) p = fun j : Fin n ↦ if hj : (j : ℕ) < k then p ⟨j.val, hj⟩ else 0 := by rfl
@[simp] theorem padPrefix_of_lt {n k : ℕ} (p : Fin k → ZMod 2) {j : Fin n} (hj : (j : ℕ) < k) :
    padPrefix (n := n) p j = p ⟨j.val, hj⟩ := by simp [padPrefix_def, hj]

/-- Cumulative trellis branch cost along a length-`i` prefix `p : Fin i → ZMod 2`. -/
noncomputable def prefixBranchCostSum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin (n + 1)) (p : Fin (i : ℕ) → ZMod 2) : ℝ :=
  ∑ ℓ : Fin (i : ℕ),
    bandedBranchCost Q r ν ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.le_of_lt_succ i.isLt)⟩
      (bandedLayerState ν (padPrefix (n := n) p) ⟨ℓ.val, lt_trans ℓ.isLt i.isLt⟩) (p ℓ)
theorem prefixBranchCostSum_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin (n + 1)) (p : Fin (i : ℕ) → ZMod 2) :
    prefixBranchCostSum Q r ν i p = ∑ ℓ : Fin (i : ℕ),
      bandedBranchCost Q r ν ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.le_of_lt_succ i.isLt)⟩
        (bandedLayerState ν (padPrefix (n := n) p) ⟨ℓ.val, lt_trans ℓ.isLt i.isLt⟩)
        (p ℓ) := by rfl

private theorem bandedLayerState_congr_lt {n : ℕ} (ν : ℕ) {i : Fin (n + 1)}
    (z₁ z₂ : Fin n → ZMod 2) (h : ∀ j : Fin n, (j : ℕ) < (i : ℕ) → z₁ j = z₂ j) :
    bandedLayerState ν z₁ i = bandedLayerState ν z₂ i := by
  ext k; rw [bandedLayerState_apply, bandedLayerState_apply, zeroPaddedBit_def, zeroPaddedBit_def]
  split_ifs with h1
  · let m := ((i : ℤ) - (ν : ℤ) + (k : ℤ)).toNat
    have hk := k.isLt; exact h ⟨m, by dsimp only [m]; omega⟩ (by dsimp only [m]; omega)
  · rfl

private def snocBitEquiv (k : ℕ) : ((Fin k → ZMod 2) × ZMod 2) ≃ (Fin (k + 1) → ZMod 2) where
  toFun x := @Fin.snoc k (fun _ ↦ ZMod 2) x.1 x.2
  invFun w := (Fin.init w, w (Fin.last k))
  left_inv x := Prod.ext (@Fin.init_snoc k (fun _ ↦ ZMod 2) x.2 x.1)
    (@Fin.snoc_last k (fun _ ↦ ZMod 2) x.2 x.1)
  right_inv w := Fin.snoc_init_self w

private theorem prefix_state_and_cost_snoc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (p : Fin (i : ℕ) → ZMod 2) (b : ZMod 2) :
    let pNext : Fin ((i : ℕ) + 1) → ZMod 2 := snocBitEquiv (i : ℕ) (p, b)
    bandedLayerState ν (padPrefix (n := n) pNext) i.succ =
        bandedTransition ν (bandedLayerState ν (padPrefix (n := n) p) i.castSucc) b ∧
      prefixBranchCostSum Q r ν i.succ pNext = prefixBranchCostSum Q r ν i.castSucc p +
        bandedBranchCost Q r ν i
          (bandedLayerState ν (padPrefix (n := n) p) i.castSucc) b := by
  intro pNext
  have hagree : ∀ j : Fin n, (j : ℕ) < (i : ℕ) →
      padPrefix (n := n) pNext j = padPrefix (n := n) p j := fun j hj ↦ by
    rw [padPrefix_of_lt _ (Nat.lt_succ_of_lt hj), padPrefix_of_lt _ hj]
    exact @Fin.snoc_castSucc (i : ℕ) (fun _ ↦ ZMod 2) b p ⟨j.val, hj⟩
  have hstate_eq : bandedLayerState ν (padPrefix (n := n) pNext) i.castSucc =
      bandedLayerState ν (padPrefix (n := n) p) i.castSucc :=
    bandedLayerState_congr_lt ν _ _ hagree
  have hzi : padPrefix (n := n) pNext i = b := by
    rw [padPrefix_of_lt _ (Nat.lt_succ_self (i : ℕ))]
    exact @Fin.snoc_last (i : ℕ) (fun _ ↦ ZMod 2) b p
  refine ⟨by rw [bandedLayerState_succ, hstate_eq, hzi], ?_⟩
  rw [prefixBranchCostSum_def, prefixBranchCostSum_def]
  change ∑ ℓ : Fin ((i : ℕ) + 1), bandedBranchCost Q r ν
    ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.le_of_lt_succ i.succ.isLt)⟩
    (bandedLayerState ν (padPrefix (n := n) pNext) ⟨ℓ.val, lt_trans ℓ.isLt i.succ.isLt⟩)
    (pNext ℓ) = _
  rw [Fin.sum_univ_castSucc]; congr 1
  · exact Finset.sum_congr rfl fun ℓ _ ↦
      congrArg₂ (bandedBranchCost Q r ν ⟨ℓ.val, lt_trans ℓ.isLt i.isLt⟩)
        (bandedLayerState_congr_lt ν _ _ fun j hj ↦ hagree j (lt_trans hj ℓ.isLt))
        (@Fin.snoc_castSucc (i : ℕ) (fun _ ↦ ZMod 2) b p ℓ)
  · rw [show (⟨(Fin.last (i : ℕ)).val,
      lt_trans (Fin.last (i : ℕ)).isLt i.succ.isLt⟩ : Fin (n + 1)) = i.castSucc by ext; simp,
      show (⟨(Fin.last (i : ℕ)).val, lt_of_lt_of_le (Fin.last (i : ℕ)).isLt
        (Nat.le_of_lt_succ i.succ.isLt)⟩ : Fin n) = i by ext; simp, hstate_eq]
    exact congrArg _ (@Fin.snoc_last (i : ℕ) (fun _ ↦ ZMod 2) b p)

/-- Exact partial-path sum characterization of `forwardWeight`. -/
theorem forwardWeight_eq_sum_prefixes {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin (n + 1)) (v : BandedState ν) :
    forwardWeight Q r ν i v = ∑ p : Fin (i : ℕ) → ZMod 2,
      if bandedLayerState ν (padPrefix (n := n) p) i = v then
        Real.exp (- prefixBranchCostSum Q r ν i p) else 0 := by
  induction i using Fin.induction generalizing v with
  | zero =>
    rw [forwardWeight_zero, Finset.sum_eq_single 0]
    · have h0 : prefixBranchCostSum Q r ν 0 0 = 0 :=
        Finset.sum_eq_zero fun ℓ _ ↦ False.elim (Nat.not_lt_zero ℓ.val ℓ.isLt)
      simp [h0, eq_comm]
    · exact fun _ _ hp ↦
        False.elim (hp (funext fun x ↦ False.elim (Nat.not_lt_zero x.val x.isLt)))
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  | succ i ih =>
    rw [forwardWeight_succ]; simp_rw [ih]
    conv_rhs => erw [← Equiv.sum_comp (snocBitEquiv (i : ℕ))]; rw [Fintype.sum_prod_type]
    let f (u : BandedState ν) (b : ZMod 2) (p : Fin (i : ℕ) → ZMod 2) : ℝ :=
      if bandedLayerState ν (padPrefix (n := n) p) i.castSucc = u ∧
          bandedTransition ν u b = v then
        Real.exp (- prefixBranchCostSum Q r ν i.castSucc p) *
          Real.exp (- bandedBranchCost Q r ν i u b) else 0
    have hlhs : (∑ u : BandedState ν, ∑ b : ZMod 2,
        if bandedTransition ν u b = v then
          (∑ p : Fin (i : ℕ) → ZMod 2,
            if bandedLayerState ν (padPrefix (n := n) p) i.castSucc = u then
              Real.exp (- prefixBranchCostSum Q r ν i.castSucc p) else 0) *
            Real.exp (- bandedBranchCost Q r ν i u b) else 0) =
        ∑ p : Fin (i : ℕ) → ZMod 2, ∑ b : ZMod 2, ∑ u : BandedState ν, f u b p :=
      calc _ = ∑ u, ∑ b, ∑ p, f u b p :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun b _ ↦ by
              by_cases hT : bandedTransition ν u b = v
              · simp only [hT, ↓reduceIte, f, and_true, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
              · simp only [hT, ↓reduceIte, f, and_false, Finset.sum_const_zero]
        _ = ∑ b, ∑ u, ∑ p, f u b p := Finset.sum_comm
        _ = ∑ b, ∑ p, ∑ u, f u b p := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ b, ∑ u, f u b p := Finset.sum_comm
    have hrhs : (∑ p : Fin (i : ℕ) → ZMod 2, ∑ b : ZMod 2,
        if bandedLayerState ν (padPrefix (n := n) (snocBitEquiv (i : ℕ) (p, b))) i.succ = v then
          Real.exp (- prefixBranchCostSum Q r ν i.succ (snocBitEquiv (i : ℕ) (p, b))) else 0) =
        ∑ p : Fin (i : ℕ) → ZMod 2, ∑ b : ZMod 2,
          if bandedTransition ν (bandedLayerState ν (padPrefix (n := n) p) i.castSucc) b = v then
            Real.exp (- prefixBranchCostSum Q r ν i.castSucc p) *
              Real.exp (- bandedBranchCost Q r ν i
                (bandedLayerState ν (padPrefix (n := n) p) i.castSucc) b) else 0 :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        obtain ⟨hs, hc⟩ := prefix_state_and_cost_snoc Q r ν i p b
        rw [hs, hc, neg_add, Real.exp_add]
    erw [hlhs]; rw [hrhs]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (bandedLayerState ν (padPrefix (n := n) p) i.castSucc)]
    · simp only [f, true_and]
    · exact fun u _ hu ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hu h.1.symm)
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Exact trellis partition-function identity (`eq:trellis_partition`) under
`Matrix.HasBandwidth Q ν`. -/
theorem sum_forwardWeight_eq_partition {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) :
    ∑ v : BandedState ν, forwardWeight Q r ν (Fin.last n) v =
      ∑ u : Fin n → ZMod 2, Real.exp (- quadMetric Q r u) := by
  simp_rw [forwardWeight_eq_sum_prefixes]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_eq_single (bandedLayerState ν (padPrefix (n := n) z) (Fin.last n))
    (fun v _ hv ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hv h.symm))
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
  simp only [↓reduceIte, prefixBranchCostSum_def,
    show padPrefix (n := n) z = z by ext j; exact padPrefix_of_lt z j.isLt]
  congr 2; exact sum_bandedBranchCost_eq_quadMetric hBW r z

/-- Reachable trellis states at layer `i : Fin (n + 1)`. -/
def reachableBandedStates (n ν : ℕ) (i : Fin (n + 1)) : Finset (BandedState ν) :=
  Finset.univ.image (fun z : Fin n → ZMod 2 ↦ bandedLayerState ν z i)
theorem reachableBandedStates_def (n ν : ℕ) (i : Fin (n + 1)) : reachableBandedStates n ν i =
    Finset.univ.image (fun z : Fin n → ZMod 2 ↦ bandedLayerState ν z i) := by rfl

/-- Exact full-space partition function, branch-update count, and normalized emitted-weight
identity (`prop:fullspace_weights`, `eq:trellis_partition`, `eq:emitted_fullspace_weight`). -/
theorem fullSpace_weights_prop {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) :
    (∑ v : BandedState ν, forwardWeight Q r ν (Fin.last n) v =
        Real.exp (Finset.univ.logSumExp (fun u : Fin n → ZMod 2 ↦ - quadMetric Q r u))) ∧
      Fintype.card (Fin n × BandedState ν × ZMod 2) = 2 * n * 2 ^ ν ∧
      (∑ i : Fin n, 2 * (reachableBandedStates n ν i.castSucc).card ≤ 2 * n * 2 ^ ν) ∧
      (∀ z : Fin n → ZMod 2,
        Finset.univ.softmax (fun u ↦ - quadMetric Q r u) z = Real.exp (- quadMetric Q r z) /
          ∑ v : BandedState ν, forwardWeight Q r ν (Fin.last n) v) := by
  have hpart : ∑ v : BandedState ν, forwardWeight Q r ν (Fin.last n) v =
      Real.exp (Finset.univ.logSumExp (fun u : Fin n → ZMod 2 ↦ - quadMetric Q r u)) :=
    (sum_forwardWeight_eq_partition hBW r).trans (exp_logSumExp_neg_quadMetric Q r).symm
  refine ⟨hpart, by rw [card_bandedAllBranches, pow_succ]; ring, ?_, fun z ↦ ?_⟩
  · calc ∑ i : Fin n, 2 * (reachableBandedStates n ν i.castSucc).card
        ≤ ∑ _i : Fin n, 2 * 2 ^ ν := Finset.sum_le_sum fun _ _ ↦
          Nat.mul_le_mul_left 2 (card_bandedState ν ▸ Finset.card_le_univ _)
      _ = 2 * n * 2 ^ ν := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
  · rw [Finset.softmax_apply, sum_forwardWeight_eq_partition hBW r]

end FullSpaceWeights

section ExtendedRealLogDomain

/-- Extended-real log-sum-exp `ENNReal.log (∑ j ∈ J, EReal.exp (a j))` implementing the
`log 0 = -∞` (`⊥`) convention for `J = ∅` or all-`⊥` entries (`rem:log_domain_partition`). -/
noncomputable def erealLogSumExp {ι : Type*} (J : Finset ι) (a : ι → EReal) : EReal :=
  ENNReal.log (∑ j ∈ J, EReal.exp (a j))
theorem erealLogSumExp_def {ι : Type*} (J : Finset ι) (a : ι → EReal) :
    erealLogSumExp J a = ENNReal.log (∑ j ∈ J, EReal.exp (a j)) := by rfl

@[simp]
theorem erealLogSumExp_empty {ι : Type*} (a : ι → EReal) :
    erealLogSumExp (∅ : Finset ι) a = ⊥ := by
  simp [erealLogSumExp_def]

theorem erealLogSumExp_of_forall_bot {ι : Type*} (J : Finset ι) (a : ι → EReal)
    (hbot : ∀ j ∈ J, a j = ⊥) : erealLogSumExp J a = ⊥ := by
  rw [erealLogSumExp_def, Finset.sum_eq_zero fun j hj ↦ by rw [hbot j hj, EReal.exp_bot],
    ENNReal.log_zero]

theorem erealLogSumExp_eq_bot_iff {ι : Type*} (J : Finset ι) (a : ι → EReal) :
    erealLogSumExp J a = ⊥ ↔ ∀ j ∈ J, a j = ⊥ := by
  rw [erealLogSumExp_def, ENNReal.log_eq_bot_iff, Finset.sum_eq_zero_iff]
  refine ⟨fun h j hj ↦ EReal.exp_eq_zero_iff.mp (h j hj), fun h j hj ↦ ?_⟩
  rw [h j hj, EReal.exp_bot]

/-- Extended-real log-sum-exp of real values `(fun j ↦ (a j : EReal))` on nonempty `J` equals
the canonical `Finset.logSumExp` (`Finset.log_sum_exp_eq_add_log_sum_exp_sub` shift identity). -/
theorem erealLogSumExp_coe {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) (a : ι → ℝ) :
    erealLogSumExp J (fun j ↦ (a j : EReal)) = (J.logSumExp a : EReal) := by
  rw [erealLogSumExp_def, Finset.logSumExp_def]
  simp_rw [EReal.exp_coe]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hJ)]

/-- Numerically stable log-sum-exp identity (`eq:stable_log_sum`) in `EReal`, handling the exact
case where some `a j ≠ ⊥` and all finite entries satisfy `a j ≠ ⊤`. -/
theorem erealLogSumExp_eq_add_log_sum_exp_sub {ι : Type*} (J : Finset ι) (a : ι → EReal)
    (hne_top : ∀ j ∈ J, a j ≠ ⊤) (hne_bot : ∃ j ∈ J, a j ≠ ⊥) :
    let Jfin := J.filter (fun j ↦ a j ≠ ⊥)
    let hJfin : Jfin.Nonempty := let ⟨j, hj, hjb⟩ := hne_bot
      ⟨j, Finset.mem_filter.mpr ⟨hj, hjb⟩⟩
    let m : ℝ := Jfin.sup' hJfin (fun j ↦ (a j).toReal)
    erealLogSumExp J a = (m : EReal) + (Real.log (∑ j ∈ J,
      if a j = ⊥ then 0 else Real.exp ((a j).toReal - m)) : EReal) := by
  intro Jfin hJfin m
  have hterm : ∀ j ∈ J, EReal.exp (a j) = ENNReal.ofReal (Real.exp m *
      if a j = ⊥ then 0 else Real.exp ((a j).toReal - m)) := fun j hj ↦ by
    by_cases hbot : a j = ⊥
    · simp [hbot]
    · have ha : a j = ((a j).toReal : EReal) := (EReal.coe_toReal (hne_top j hj) hbot).symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbot, ← Real.exp_add, add_sub_cancel,
        ← EReal.exp_coe, ← ha]
  have hSpos : 0 < ∑ j ∈ J, if a j = ⊥ then 0 else Real.exp ((a j).toReal - m) := by
    obtain ⟨j₀, hj₀, hjb₀⟩ := hne_bot
    have hnn : ∀ j ∈ J, 0 ≤ if a j = ⊥ then (0 : ℝ) else Real.exp ((a j).toReal - m) := fun j _ ↦
      by split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
    have hlt : 0 < if a j₀ = ⊥ then (0 : ℝ) else Real.exp ((a j₀).toReal - m) := by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjb₀]; exact Real.exp_pos _
    exact lt_of_lt_of_le hlt (Finset.single_le_sum hnn hj₀)
  rw [erealLogSumExp_def, Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (Real.exp_pos m).le
      (by split_ifs; exacts [le_rfl, (Real.exp_pos _).le])),
    ← Finset.mul_sum, ENNReal.log_ofReal_of_pos (mul_pos (Real.exp_pos m) hSpos),
    Real.log_mul (Real.exp_pos m).ne' hSpos.ne', Real.log_exp, EReal.coe_add]

/-- Numerically stable real log-sum-exp identity anchored directly to
`Finset.log_sum_exp_eq_add_log_sum_exp_sub` (`eq:stable_log_sum`). -/
theorem logSumExp_eq_sup'_add_log_sum_exp_sub {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (a : ι → ℝ) :
    let m := J.sup' hJ a
    J.logSumExp a = m + Real.log (∑ j ∈ J, Real.exp (a j - m)) := by
  rw [Finset.logSumExp_def]
  exact Finset.log_sum_exp_eq_add_log_sum_exp_sub J hJ a (J.sup' hJ a)

/-- Extended-real log-domain forward recursion `Λ_i(v) : EReal` (`rem:log_domain_partition`),
initializing `Λ_0(u_1) = 0`, `Λ_0(v) = ⊥` (`v ≠ u_1`), and advancing by `erealLogSumExp`. -/
noncomputable def logForwardWeight {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : Fin (n + 1) → BandedState ν → EReal :=
  Fin.induction (fun v ↦ if v = bandedInitState ν then (0 : EReal) else ⊥)
    (fun i prev v ↦ erealLogSumExp
      (Finset.univ.filter fun p : BandedState ν × ZMod 2 ↦ bandedTransition ν p.1 p.2 = v)
      fun p ↦ prev p.1 + ((- bandedBranchCost Q r ν i p.1 p.2 : ℝ) : EReal))
@[simp] theorem logForwardWeight_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (v : BandedState ν) :
    logForwardWeight Q r ν 0 v = if v = bandedInitState ν then (0 : EReal) else ⊥ := by
  simp [logForwardWeight]
@[simp] theorem logForwardWeight_succ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (v : BandedState ν) :
    logForwardWeight Q r ν i.succ v = erealLogSumExp
      (Finset.univ.filter fun p : BandedState ν × ZMod 2 ↦ bandedTransition ν p.1 p.2 = v)
      fun p ↦ logForwardWeight Q r ν i.castSucc p.1 +
        ((- bandedBranchCost Q r ν i p.1 p.2 : ℝ) : EReal) := by
  simp [logForwardWeight]

/-- Exact extended-real correspondence `Λ_i(v) = ENNReal.log (ENNReal.ofReal (F_i(v)))`
(`rem:log_domain_partition`), mapping unreachable states (`F_i(v) = 0`) to `⊥` (`-∞`) and positive
weights to `(Real.log (F_i(v)) : EReal)`. -/
theorem logForwardWeight_eq_log_forwardWeight {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin (n + 1)) (v : BandedState ν) :
    logForwardWeight Q r ν i v = ENNReal.log (ENNReal.ofReal (forwardWeight Q r ν i v)) := by
  induction i using Fin.induction generalizing v with
  | zero =>
    rw [logForwardWeight_zero, forwardWeight_zero]
    split_ifs <;> simp
  | succ i ih =>
    rw [logForwardWeight_succ, erealLogSumExp_def, forwardWeight_succ]
    congr 1
    have hexp : ∀ p : BandedState ν × ZMod 2,
        EReal.exp (logForwardWeight Q r ν i.castSucc p.1 +
          ((- bandedBranchCost Q r ν i p.1 p.2 : ℝ) : EReal)) =
          ENNReal.ofReal (forwardWeight Q r ν i.castSucc p.1 *
            Real.exp (- bandedBranchCost Q r ν i p.1 p.2)) := fun p ↦ by
      rw [ih p.1, EReal.exp_add, ENNReal.exp_log, EReal.exp_coe,
        ← ENNReal.ofReal_mul (forwardWeight_nonneg Q r ν i.castSucc p.1)]
    have hsum_eq : (∑ p ∈ Finset.univ.filter (fun p : BandedState ν × ZMod 2 ↦
        bandedTransition ν p.1 p.2 = v),
        EReal.exp (logForwardWeight Q r ν i.castSucc p.1 +
          ((- bandedBranchCost Q r ν i p.1 p.2 : ℝ) : EReal))) =
        ENNReal.ofReal (∑ u : BandedState ν, ∑ b : ZMod 2,
          if bandedTransition ν u b = v then
            forwardWeight Q r ν i.castSucc u * Real.exp (- bandedBranchCost Q r ν i u b)
          else 0) := by
      simp_rw [hexp]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦
        mul_nonneg (forwardWeight_nonneg Q r ν i.castSucc p.1) (Real.exp_pos _).le)]
      congr 1
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    exact hsum_eq

theorem logForwardWeight_eq_real {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin (n + 1)) (v : BandedState ν) :
    logForwardWeight Q r ν i v =
      if forwardWeight Q r ν i v = 0 then ⊥
      else (Real.log (forwardWeight Q r ν i v) : EReal) := by
  rw [logForwardWeight_eq_log_forwardWeight, ENNReal.log_ofReal]
  have hnn := forwardWeight_nonneg Q r ν i v
  by_cases h0 : forwardWeight Q r ν i v = 0
  · simp [h0]
  · have hpos : 0 < forwardWeight Q r ν i v := lt_of_le_of_ne hnn (Ne.symm h0)
    simp [h0, not_le.mpr hpos]

/-- Extended-real log-domain partition identity (`eq:log_partition`) under `Matrix.HasBandwidth`. -/
theorem log_partition_eq_erealLogSumExp_logForwardWeight {n ν : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hBW : Matrix.HasBandwidth Q ν)
    (r : EuclideanSpace ℝ (Fin n)) :
    (Finset.univ.logSumExp (fun u : Fin n → ZMod 2 ↦ - quadMetric Q r u) : EReal) =
      erealLogSumExp Finset.univ (logForwardWeight Q r ν (Fin.last n)) := by
  rw [erealLogSumExp_def]
  simp_rw [logForwardWeight_eq_log_forwardWeight, ENNReal.exp_log]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ forwardWeight_nonneg Q r ν (Fin.last n) v),
    sum_forwardWeight_eq_partition hBW r, Finset.logSumExp_def,
    ENNReal.log_ofReal_of_pos (sum_exp_neg_quadMetric_pos Q r)]

/-- Extended-real covered cumulative full-space mass `ℓ_q = log C_q` (`rem:log_domain_partition`),
with `ℓ_0 = ⊥` (`-∞`) and exact two-term `erealLogSumExp` recurrence (`eq:log_covered_mass`). -/
noncomputable def logCoveredMass {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (q : ℕ) : EReal :=
  ENNReal.log (ENNReal.ofReal (∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ n) ↦ (t : ℕ) < q),
    Finset.univ.softmax (fun u ↦ - quadMetric Q r u) (seq r t)))
theorem logCoveredMass_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (q : ℕ) :
    logCoveredMass Q seq r q =
      ENNReal.log (ENNReal.ofReal (∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ n) ↦ (t : ℕ) < q),
        Finset.univ.softmax (fun u ↦ - quadMetric Q r u) (seq r t))) := by rfl

@[simp]
theorem logCoveredMass_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) : logCoveredMass Q seq r 0 = ⊥ := by
  simp [logCoveredMass_def]

/-- Exact two-term log-sum-exp recurrence for `ℓ_{q+1}` (`eq:log_covered_mass`), including the
base transition from `ℓ_0 = ⊥` (`-∞`) to `ℓ_1`. -/
theorem logCoveredMass_succ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) {q : ℕ} (hq : q < 2 ^ n) :
    logCoveredMass Q seq r (q + 1) =
      erealLogSumExp Finset.univ (fun b : Bool ↦
        if b then logCoveredMass Q seq r q
        else ((- quadMetric Q r (seq r ⟨q, hq⟩) -
          Finset.univ.logSumExp (fun u ↦ - quadMetric Q r u) : ℝ) : EReal)) := by
  rw [logCoveredMass_def, erealLogSumExp_def]
  have hbool : (∑ b : Bool, EReal.exp (if b then logCoveredMass Q seq r q else
      ((- quadMetric Q r (seq r ⟨q, hq⟩) -
        Finset.univ.logSumExp (fun u ↦ - quadMetric Q r u) : ℝ) : EReal))) =
      EReal.exp (logCoveredMass Q seq r q) + EReal.exp (((- quadMetric Q r (seq r ⟨q, hq⟩) -
        Finset.univ.logSumExp (fun u ↦ - quadMetric Q r u) : ℝ) : EReal)) := by
    simp
  change ENNReal.log (ENNReal.ofReal (∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ n) ↦
    (t : ℕ) < q + 1), Finset.univ.softmax (fun u ↦ - quadMetric Q r u) (seq r t))) = _
  rw [hbool, logCoveredMass_def, ENNReal.exp_log, EReal.exp_coe, Real.exp_sub,
    exp_logSumExp_neg_quadMetric]
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ n) ↦ (t : ℕ) < q),
      Finset.univ.softmax (fun u ↦ - quadMetric Q r u) (seq r t) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.softmax_nonneg _ _ _
  have hsm_nn : 0 ≤ Real.exp (- quadMetric Q r (seq r ⟨q, hq⟩)) /
      ∑ u : Fin n → ZMod 2, Real.exp (- quadMetric Q r u) :=
    div_nonneg (Real.exp_pos _).le (sum_exp_neg_quadMetric_pos Q r).le
  rw [← ENNReal.ofReal_add hsum_nn hsm_nn]
  congr 2
  have hsplit : (Finset.univ.filter fun t : Fin (2 ^ n) ↦ (t : ℕ) < q + 1) =
      insert ⟨q, hq⟩ (Finset.univ.filter fun t : Fin (2 ^ n) ↦ (t : ℕ) < q) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm, Finset.softmax_apply]

/-- Numerically stable exponential minus one function `expm1(x) = exp(x) - 1`. -/
noncomputable def expm1 (x : ℝ) : ℝ := Real.exp x - 1
theorem expm1_def : expm1 = fun x ↦ Real.exp x - 1 := by rfl
@[simp] theorem expm1_apply (x : ℝ) : expm1 x = Real.exp x - 1 := by rfl

/-- Exact remaining-mass identity (`eq:stable_tail_evaluation`) for any `q ≤ 2 ^ n`, covering both
`q = 0` (`C_0 = 0`, `ℓ_0 = ⊥`, `1 - C_0 = 1`) and `1 ≤ q` (`0 < C_q ≤ 1`,
`1 - C_q = -expm1(min 0 (ℓ_q.toReal))`). -/
theorem one_sub_coveredMass_eq_neg_expm1 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    {r : EuclideanSpace ℝ (Fin n)} (hinj : Function.Injective (seq r)) (q : ℕ) :
    let Cq := ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ n) ↦ (t : ℕ) < q),
      Finset.univ.softmax (fun u ↦ - quadMetric Q r u) (seq r t)
    (q = 0 → Cq = 0 ∧ logCoveredMass Q seq r q = ⊥ ∧ 1 - Cq = 1) ∧
      (1 ≤ q → 0 < Cq ∧ Cq ≤ 1 ∧ logCoveredMass Q seq r q = (Real.log Cq : EReal) ∧
        1 - Cq = - expm1 (min 0 (logCoveredMass Q seq r q).toReal) ∧
        - expm1 (min 0 (logCoveredMass Q seq r q).toReal) = - expm1 (Real.log Cq)) := by
  intro Cq
  refine ⟨fun hq0 ↦ ?_, fun hq1 ↦ ?_⟩
  · subst hq0; refine ⟨by simp [Cq], logCoveredMass_zero Q seq r, by simp [Cq]⟩
  · have hpos : 0 < Cq := by
      rcases Nat.eq_zero_or_pos n with rfl | _
      · have h0 : (⟨0, by decide⟩ : Fin (2 ^ 0)) ∈
            Finset.univ.filter (fun t : Fin (2 ^ 0) ↦ (t : ℕ) < q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩
        exact lt_of_lt_of_le (Finset.softmax_pos Finset.univ_nonempty _ _)
          (Finset.single_le_sum (fun _ _ ↦ Finset.softmax_nonneg _ _ _) h0)
      · have h0 : (⟨0, pow_pos two_pos n⟩ : Fin (2 ^ n)) ∈
            Finset.univ.filter (fun t : Fin (2 ^ n) ↦ (t : ℕ) < q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩
        exact lt_of_lt_of_le (Finset.softmax_pos Finset.univ_nonempty _ _)
          (Finset.single_le_sum (fun _ _ ↦ Finset.softmax_nonneg _ _ _) h0)
    have hle1 : Cq ≤ 1 := by
      let S := Finset.univ.filter (fun t : Fin (2 ^ n) ↦ (t : ℕ) < q)
      have himg : Cq = ∑ z ∈ S.image (seq r),
          Finset.univ.softmax (fun u ↦ - quadMetric Q r u) z :=
        (Finset.sum_image (fun _ _ _ _ h ↦ hinj h)).symm
      rw [himg, ← Finset.sum_softmax Finset.univ_nonempty (fun u ↦ - quadMetric Q r u)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.softmax_nonneg _ _ _
    have hlog : logCoveredMass Q seq r q = (Real.log Cq : EReal) := by
      rw [logCoveredMass_def]; exact ENNReal.log_ofReal_of_pos hpos
    rw [hlog, EReal.toReal_coe, min_eq_right (Real.log_nonpos hpos.le hle1)]
    exact ⟨hpos, hle1, rfl, by rw [expm1_apply, Real.exp_log hpos]; ring, rfl⟩

end ExtendedRealLogDomain

section AuxiliaryOccupancyModel

/-- Integer binomial coefficient convention (`thm:single_app`): `Nat.choose a.toNat b.toNat` when
`0 ≤ b ≤ a`, and `0` otherwise. -/
def intChoose (a b : ℤ) : ℕ := if 0 ≤ b ∧ b ≤ a then Nat.choose a.toNat b.toNat else 0
theorem intChoose_def (a b : ℤ) :
    intChoose a b = if 0 ≤ b ∧ b ≤ a then Nat.choose a.toNat b.toNat else 0 := by rfl
@[simp] theorem intChoose_of_neg (a : ℤ) {b : ℤ} (hb : b < 0) : intChoose a b = 0 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hb h.1)
@[simp] theorem intChoose_of_gt {a b : ℤ} (h : a < b) : intChoose a b = 0 :=
  ite_eq_right_iff.mpr fun hab ↦ False.elim (not_le_of_gt h hab.2)
theorem intChoose_natCast (m k : ℕ) : intChoose (m : ℤ) (k : ℤ) = Nat.choose m k := by
  rw [intChoose_def]; by_cases hkm : k ≤ m
  · simp [show (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ (m : ℤ) from ⟨Int.natCast_nonneg k, by omega⟩]
  · rw [ite_eq_right_iff.mpr (by omega), Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm)]

/-- Auxiliary random-codebook occupancy measure on `(J, I) : Fin L × Finset (Fin L)`. -/
noncomputable def occupancyMeasure {L : ℕ} (w : Fin L → ℝ) (M : ℕ) :
    Measure (Fin L × Finset (Fin L)) :=
  ∑ j : Fin L, ∑ I ∈ (Finset.univ.erase j).powersetCard (M - 1),
    ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ)) • Measure.dirac (j, I)
theorem occupancyMeasure_def {L : ℕ} (w : Fin L → ℝ) (M : ℕ) : occupancyMeasure w M =
    ∑ j : Fin L, ∑ I ∈ (Finset.univ.erase j).powersetCard (M - 1),
      ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ)) • Measure.dirac (j, I) := by rfl
private theorem card_powersetCard_erase {L : ℕ} (j : Fin L) (M : ℕ) :
    ((Finset.univ.erase j).powersetCard (M - 1)).card = (L - 1).choose (M - 1) := by
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
private theorem choose_sub_one_pos {L M : ℕ} (hM1 : 1 ≤ M) (hML : M ≤ L) :
    0 < (L - 1).choose (M - 1) := Nat.choose_pos (by omega)
private theorem sum_powersetCard_erase_ofReal {L M : ℕ} (hM1 : 1 ≤ M) (hML : M ≤ L)
    (j : Fin L) (x : ℝ) : (∑ _I ∈ (Finset.univ.erase j).powersetCard (M - 1),
      ENNReal.ofReal (x / ((L - 1).choose (M - 1) : ℝ))) = ENNReal.ofReal x := by
  have hc : 0 < ((L - 1).choose (M - 1) : ℝ) := Nat.cast_pos.mpr (choose_sub_one_pos hM1 hML)
  rw [Finset.sum_const, card_powersetCard_erase, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hc.ne']

/-- Evaluation of `occupancyMeasure w M` on any event `S`. -/
theorem occupancyMeasure_apply {L : ℕ} (w : Fin L → ℝ) (M : ℕ)
    (S : Set (Fin L × Finset (Fin L))) : occupancyMeasure w M S =
      ∑ j : Fin L, ∑ I ∈ (Finset.univ.erase j).powersetCard (M - 1),
        S.indicator (fun _ ↦ ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ))) (j, I) := by
  rw [occupancyMeasure_def]; simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Measure.dirac_apply' (j, I) MeasurableSet.of_discrete]; by_cases h : (j, I) ∈ S <;> simp [h]

/-- `occupancyMeasure w M` is a probability measure when `1 ≤ M ≤ L`, `0 ≤ w`, and `∑ w = 1`. -/
theorem isProbabilityMeasure_occupancyMeasure {L M : ℕ} {w : Fin L → ℝ}
    (hM1 : 1 ≤ M) (hML : M ≤ L) (hw : ∀ t, 0 ≤ w t) (hw_sum : ∑ t, w t = 1) :
    IsProbabilityMeasure (occupancyMeasure w M) := by
  constructor; rw [occupancyMeasure_apply]; simp only [Set.indicator_univ]
  simp_rw [sum_powersetCard_erase_ofReal hM1 hML]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw j), hw_sum, ENNReal.ofReal_one]

/-- Marginal law of the transmitted query position `J = ω.1`
(`eq:occupancy_query_position_distribution`). -/
theorem occupancyMeasure_fst_eq {L M : ℕ} {w : Fin L → ℝ}
    (hM1 : 1 ≤ M) (hML : M ≤ L) (q : Fin L) :
    occupancyMeasure w M {ω | ω.1 = q} = ENNReal.ofReal (w q) := by
  rw [occupancyMeasure_apply, Finset.sum_eq_single q]
  · simp_rw [show ∀ I, ({ω : Fin L × Finset (Fin L) | ω.1 = q}).indicator
        (fun _ ↦ ENNReal.ofReal (w q / ((L - 1).choose (M - 1) : ℝ))) (q, I) =
        ENNReal.ofReal (w q / ((L - 1).choose (M - 1) : ℝ)) from
      fun I ↦ Set.indicator_of_mem (rfl : (q, I).1 = q) _]
    exact sum_powersetCard_erase_ofReal hM1 hML q (w q)
  · exact fun j _ hjq ↦ Finset.sum_eq_zero fun I _ ↦ Set.indicator_of_notMem hjq _
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ q))

/-- Conditional occupancy law (`eq:uniform_random_codebook_occupancy`). -/
theorem occupancyMeasure_cond_snd_eq {L M : ℕ} {w : Fin L → ℝ}
    (hM1 : 1 ≤ M) (hML : M ≤ L) {j : Fin L} (hwj : 0 < w j)
    {I : Finset (Fin L)} (hI : I ∈ (Finset.univ.erase j).powersetCard (M - 1)) :
    (occupancyMeasure w M)[{ω | ω.2 = I} | {ω | ω.1 = j}] =
      (((L - 1).choose (M - 1) : ℝ≥0∞))⁻¹ := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    occupancyMeasure_fst_eq (w := w) hM1 hML j]
  have hinter : occupancyMeasure w M ({ω | ω.1 = j} ∩ {ω | ω.2 = I}) =
      ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ)) := by
    rw [occupancyMeasure_apply, Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single I (fun I' _ hI' ↦ by simp [hI']) (fun h ↦ False.elim (h hI))]; simp
    · exact fun j' _ hj' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ j))
  have hc : 0 < ((L - 1).choose (M - 1) : ℝ) := Nat.cast_pos.mpr (choose_sub_one_pos hM1 hML)
  rw [hinter, div_eq_mul_inv, ENNReal.ofReal_mul hwj.le, ENNReal.ofReal_inv_of_pos hc,
    ENNReal.ofReal_natCast, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hwj).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Random-codebook ensemble posterior on pairs `(C, j)` where `C` is uniform over `M`-subsets of
`Fin L`, `j` is uniform in `C`, and `(C, j)` is weighted by `w j` and normalized. -/
noncomputable def randomCodebookPosteriorMeasure {L : ℕ} (w : Fin L → ℝ) (M : ℕ) :
    Measure (Finset (Fin L) × Fin L) :=
  let Z : ℝ := ∑ C ∈ (Finset.univ : Finset (Fin L)).powersetCard M,
    ∑ j ∈ C, (1 / ((L.choose M : ℝ) * (M : ℝ))) * w j
  ∑ C ∈ (Finset.univ : Finset (Fin L)).powersetCard M, ∑ j ∈ C,
    ENNReal.ofReal (((1 / ((L.choose M : ℝ) * (M : ℝ))) * w j) / Z) • Measure.dirac (C, j)
theorem randomCodebookPosteriorMeasure_def {L : ℕ} (w : Fin L → ℝ) (M : ℕ) :
    randomCodebookPosteriorMeasure w M =
      let Z : ℝ := ∑ C ∈ (Finset.univ : Finset (Fin L)).powersetCard M,
        ∑ j ∈ C, (1 / ((L.choose M : ℝ) * (M : ℝ))) * w j
      ∑ C ∈ (Finset.univ : Finset (Fin L)).powersetCard M, ∑ j ∈ C,
        ENNReal.ofReal (((1 / ((L.choose M : ℝ) * (M : ℝ))) * w j) / Z) •
          Measure.dirac (C, j) := by rfl
private theorem sum_powersetCard_filter_mem {α : Type*} [AddCommMonoid α] {L M : ℕ}
    (hM1 : 1 ≤ M) (j : Fin L) (g : Finset (Fin L) → α) :
    ∑ C ∈ ((Finset.univ : Finset (Fin L)).powersetCard M).filter (fun C ↦ j ∈ C), g (C.erase j) =
      ∑ I ∈ (Finset.univ.erase j).powersetCard (M - 1), g I := by
  refine Finset.sum_bij (fun C _ ↦ C.erase j) (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ heq ↦ ?_)
    (fun I hI ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hC
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase j (Finset.subset_univ C),
      by rw [Finset.card_erase_of_mem hC.2, hC.1]⟩
  · rw [← Finset.insert_erase (Finset.mem_filter.mp hC₁).2,
      ← Finset.insert_erase (Finset.mem_filter.mp hC₂).2, heq]
  · rw [Finset.mem_powersetCard] at hI
    have hj_not : j ∉ I := fun hj ↦ (Finset.notMem_erase j Finset.univ) (hI.1 hj)
    refine ⟨insert j I, ?_, Finset.erase_insert hj_not⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_insert_self, and_true]
    rw [Finset.card_insert_of_notMem hj_not, hI.2]; omega

/-- Ensemble equivalence: pushing forward `randomCodebookPosteriorMeasure w M` along
`(C, j) ↦ (j, C.erase j)` yields `occupancyMeasure w M`. -/
theorem occupancyEnsemblePosterior_eq_occupancyMeasure {L M : ℕ} {w : Fin L → ℝ}
    (hM1 : 1 ≤ M) (hML : M ≤ L) (hw_sum : ∑ t, w t = 1) :
    (randomCodebookPosteriorMeasure w M).map (fun p ↦ (p.2, p.1.erase p.2)) =
      occupancyMeasure w M := by
  let α : ℝ := 1 / ((L.choose M : ℝ) * (M : ℝ))
  let Z : ℝ := ∑ C ∈ (Finset.univ : Finset (Fin L)).powersetCard M, ∑ j ∈ C, α * w j
  have hα : 0 < α := one_div_pos.mpr
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hML)) (Nat.cast_pos.mpr (by omega)))
  have hZ_eq : Z = α * ((L - 1).choose (M - 1) : ℝ) := by
    have hswap : Z = ∑ j : Fin L,
        ∑ C ∈ ((Finset.univ : Finset (Fin L)).powersetCard M).filter (fun C ↦ j ∈ C),
          α * w j := by
      dsimp only [Z]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun C _ ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp
    have hconst : ∀ j : Fin L,
        (∑ C ∈ ((Finset.univ : Finset (Fin L)).powersetCard M).filter (fun C ↦ j ∈ C), α * w j) =
          ((L - 1).choose (M - 1) : ℝ) * (α * w j) := fun j ↦ by
      simpa [Finset.sum_const, card_powersetCard_erase, nsmul_eq_mul] using
        sum_powersetCard_filter_mem hM1 j (fun _ ↦ α * w j)
    rw [hswap]; simp_rw [hconst]; rw [← Finset.mul_sum, ← Finset.mul_sum, hw_sum]; ring
  ext S _; rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    randomCodebookPosteriorMeasure_def, occupancyMeasure_apply]
  change (∑ C ∈ (Finset.univ : Finset (Fin L)).powersetCard M, ∑ j ∈ C,
    ENNReal.ofReal ((α * w j) / Z) • Measure.dirac (C, j))
    ((fun p : Finset (Fin L) × Fin L ↦ (p.2, p.1.erase p.2)) ⁻¹' S) = _
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hlhs : (∑ C ∈ (Finset.univ : Finset (Fin L)).powersetCard M, ∑ j ∈ C,
      ENNReal.ofReal ((α * w j) / Z) *
        Measure.dirac (C, j) ((fun p : Finset (Fin L) × Fin L ↦ (p.2, p.1.erase p.2)) ⁻¹' S)) =
      ∑ j : Fin L, ∑ C ∈ ((Finset.univ : Finset (Fin L)).powersetCard M).filter (fun C ↦ j ∈ C),
        S.indicator (fun _ ↦ ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ)))
          (j, C.erase j) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← Finset.sum_filter, show Finset.univ.filter (fun j : Fin L ↦ j ∈ C) = C by ext j; simp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hZ_eq, mul_div_mul_left _ _ hα.ne', Measure.dirac_apply' (C, j) MeasurableSet.of_discrete]
    by_cases hmem : (j, C.erase j) ∈ S <;> simp [hmem]
  rw [hlhs]; exact Finset.sum_congr rfl fun j _ ↦ sum_powersetCard_filter_mem hM1 j
    (fun I ↦ S.indicator (fun _ ↦ ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ))) (j, I))

/-- First codebook-hit query index `H = min ({J} ∪ I)` in the occupancy model. -/
def occupancyFirstHit {L : ℕ} (ω : Fin L × Finset (Fin L)) : Fin L :=
  (insert ω.1 ω.2).min' (Finset.insert_nonempty ω.1 ω.2)
theorem occupancyFirstHit_def {L : ℕ} (ω : Fin L × Finset (Fin L)) :
    occupancyFirstHit ω = (insert ω.1 ω.2).min' (Finset.insert_nonempty ω.1 ω.2) := by rfl
theorem occupancyFirstHit_le_fst {L : ℕ} (ω : Fin L × Finset (Fin L)) :
    occupancyFirstHit ω ≤ ω.1 := Finset.min'_le _ ω.1 (Finset.mem_insert_self ω.1 ω.2)
theorem occupancyFirstHit_eq_fst_ae_of_M_eq_one {L : ℕ} (w : Fin L → ℝ) :
    ∀ᵐ ω ∂(occupancyMeasure w 1), occupancyFirstHit ω = ω.1 := by
  rw [ae_iff, occupancyMeasure_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun I hI ↦ ?_
  rw [Nat.sub_self, Finset.powersetCard_zero, Finset.mem_singleton] at hI; subst hI
  simp [occupancyFirstHit_def]

/-- Full-space tail mass `T_q = ∑_{t > q} w_t` after 0-indexed query position `q : Fin L`
(`eq:fullspace_query_tail`). -/
def queryTailMass {L : ℕ} (w : Fin L → ℝ) (q : Fin L) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ q < t), w t
theorem queryTailMass_def {L : ℕ} (w : Fin L → ℝ) (q : Fin L) :
    queryTailMass w q = ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ q < t), w t := by rfl
theorem queryTailMass_last {L : ℕ} (w : Fin (L + 1) → ℝ) :
    queryTailMass w (Fin.last L) = 0 :=
  Finset.sum_eq_zero fun t ht ↦
    False.elim (not_lt_of_ge (Fin.le_last t) (Finset.mem_filter.mp ht).2)
theorem queryTailMass_nonneg {L : ℕ} {w : Fin L → ℝ} (hw : ∀ t, 0 ≤ w t) (q : Fin L) :
    0 ≤ queryTailMass w q := Finset.sum_nonneg fun t _ ↦ hw t

/-- The tail mass equals `Pr{J > q}` under `occupancyMeasure w M` (`eq:fullspace_query_tail`). -/
theorem occupancyMeasure_gt_eq_queryTailMass {L M : ℕ} {w : Fin L → ℝ}
    (hM1 : 1 ≤ M) (hML : M ≤ L) (hw : ∀ t, 0 ≤ w t) (q : Fin L) :
    occupancyMeasure w M {ω | q < ω.1} = ENNReal.ofReal (queryTailMass w q) := by
  rw [occupancyMeasure_apply, queryTailMass_def,
    ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hw t), Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : q < j
  · simp only [hj, ↓reduceIte]
    simp_rw [show ∀ I, ({ω : Fin L × Finset (Fin L) | q < ω.1}).indicator
        (fun _ ↦ ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ))) (j, I) =
        ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ)) from
      fun _ ↦ Set.indicator_of_mem hj _]
    exact sum_powersetCard_erase_ofReal hM1 hML j (w j)
  · simp only [hj, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ ↦ Set.indicator_of_notMem hj _

/-- Correct first-hit term `A_q = w_q * C(L - 1 - q, M - 1)` (`eq:first_hit_terms`). -/
def firstHitTermA {L : ℕ} (w : Fin L → ℝ) (M : ℕ) (q : Fin L) : ℝ :=
  w q * (intChoose ((L : ℤ) - 1 - (q : ℤ)) ((M : ℤ) - 1) : ℝ)
theorem firstHitTermA_def {L : ℕ} (w : Fin L → ℝ) (M : ℕ) (q : Fin L) :
    firstHitTermA w M q = w q * (intChoose ((L : ℤ) - 1 - (q : ℤ)) ((M : ℤ) - 1) : ℝ) := by rfl

/-- Incorrect first-hit term `B_q = T_q * C(L - 2 - q, M - 2)` (`eq:first_hit_terms`). -/
def firstHitTermB {L : ℕ} (w : Fin L → ℝ) (M : ℕ) (q : Fin L) : ℝ :=
  queryTailMass w q * (intChoose ((L : ℤ) - 2 - (q : ℤ)) ((M : ℤ) - 2) : ℝ)
theorem firstHitTermB_def {L : ℕ} (w : Fin L → ℝ) (M : ℕ) (q : Fin L) :
    firstHitTermB w M q =
      queryTailMass w q * (intChoose ((L : ℤ) - 2 - (q : ℤ)) ((M : ℤ) - 2) : ℝ) := by rfl

private theorem card_fin_gt {L : ℕ} (q : Fin L) :
    (Finset.univ.filter (fun t : Fin L ↦ q < t)).card = L - 1 - (q : ℕ) := by
  rw [Finset.card_bij (s := Finset.univ.filter (fun t : Fin L ↦ q < t))
    (t := Finset.Ioo (q : ℕ) L) (fun t _ ↦ (t : ℕ))
    (fun t ht ↦ Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp ht).2, t.isLt⟩)
    (fun _ _ _ _ heq ↦ Fin.ext heq) fun m hm ↦ ⟨⟨m, (Finset.mem_Ioo.mp hm).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hm).1⟩, rfl⟩,
    Nat.card_Ioo]; omega

/-- Exact joint probability `Pr{H = q, J = q} = A_q / C(L - 1, M - 1)`
(`eq:correct_first_hit_probability`). -/
theorem occupancyMeasure_real_correct_firstHit {L M : ℕ} {w : Fin L → ℝ}
    (hM1 : 1 ≤ M) (hML : M ≤ L) (hw : ∀ t, 0 ≤ w t) (q : Fin L) :
    (occupancyMeasure w M).real {ω | occupancyFirstHit ω = q ∧ ω.1 = q} =
      firstHitTermA w M q / ((L - 1).choose (M - 1) : ℝ) := by
  have hc : 0 < ((L - 1).choose (M - 1) : ℝ) := Nat.cast_pos.mpr (choose_sub_one_pos hM1 hML)
  have hcard : (((Finset.univ.erase q).powersetCard (M - 1)).filter
      (fun I ↦ occupancyFirstHit (q, I) = q)).card =
      intChoose ((L : ℤ) - 1 - (q : ℤ)) ((M : ℤ) - 1) := by
    have heq_set : ((Finset.univ.erase q).powersetCard (M - 1)).filter
        (fun I ↦ occupancyFirstHit (q, I) = q) =
        (Finset.univ.filter (fun t : Fin L ↦ q < t)).powersetCard (M - 1) := by
      ext I; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      refine ⟨fun ⟨⟨hsub, hcardI⟩, hmin⟩ ↦ ⟨fun t ht ↦ lt_of_le_of_ne ?_ (hsub ht).symm, hcardI⟩,
        fun ⟨hsub, hcardI⟩ ↦ ⟨⟨fun t ht ↦ (hsub ht).ne', hcardI⟩, ?_⟩⟩
      · rw [← hmin, occupancyFirstHit_def]; exact Finset.min'_le _ t (Finset.mem_insert_of_mem ht)
      · rw [occupancyFirstHit_def]; refine le_antisymm
          (Finset.min'_le _ q (Finset.mem_insert_self q I)) (Finset.le_min' _ _ _ fun t ht ↦ ?_)
        exact (Finset.mem_insert.mp ht).elim Eq.ge fun htI ↦ (hsub htI).le
    rw [heq_set, Finset.card_powersetCard, card_fin_gt q,
      show (L : ℤ) - 1 - (q : ℤ) = ((L - 1 - (q : ℕ) : ℕ) : ℤ) by have := q.isLt; omega,
      show (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) by omega, intChoose_natCast]
  rw [Measure.real, occupancyMeasure_apply, Finset.sum_eq_single q
    (fun j _ hjq ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hjq])
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ q)))]
  simp_rw [show ∀ I, ({ω : Fin L × Finset (Fin L) | occupancyFirstHit ω = q ∧ ω.1 = q}).indicator
      (fun _ ↦ ENNReal.ofReal (w q / ((L - 1).choose (M - 1) : ℝ))) (q, I) =
      if occupancyFirstHit (q, I) = q then
        ENNReal.ofReal (w q / ((L - 1).choose (M - 1) : ℝ)) else 0 from
    fun I ↦ by simp [Set.indicator_apply]]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (div_nonneg (hw q) hc.le), firstHitTermA_def]
  ring

/-- Exact joint probability `Pr{H = q, J > q} = B_q / C(L - 1, M - 1)`
(`eq:incorrect_first_hit_probability`). -/
theorem occupancyMeasure_real_incorrect_firstHit {L M : ℕ} {w : Fin L → ℝ}
    (hM1 : 1 ≤ M) (hML : M ≤ L) (hw : ∀ t, 0 ≤ w t) (q : Fin L) :
    (occupancyMeasure w M).real {ω | occupancyFirstHit ω = q ∧ q < ω.1} =
      firstHitTermB w M q / ((L - 1).choose (M - 1) : ℝ) := by
  have hc : 0 < ((L - 1).choose (M - 1) : ℝ) := Nat.cast_pos.mpr (choose_sub_one_pos hM1 hML)
  have hcount : ∀ t : Fin L, q < t → (((Finset.univ.erase t).powersetCard (M - 1)).filter
      (fun I ↦ occupancyFirstHit (t, I) = q)).card =
      intChoose ((L : ℤ) - 2 - (q : ℤ)) ((M : ℤ) - 2) := fun t hqt ↦ by
    rcases (by omega : M = 1 ∨ 2 ≤ M) with rfl | hM2
    · rw [intChoose_of_neg _ (by omega : ((1 : ℕ) : ℤ) - 2 < 0), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]; intro I hI
      rw [Nat.sub_self, Finset.powersetCard_zero, Finset.mem_singleton] at hI; subst hI
      simp [occupancyFirstHit_def, hqt.ne']
    · let S_t : Finset (Fin L) := (Finset.univ.filter (fun u : Fin L ↦ q < u)).erase t
      have hbij : (((Finset.univ.erase t).powersetCard (M - 1)).filter
          (fun I ↦ occupancyFirstHit (t, I) = q)).card = (S_t.powersetCard (M - 2)).card := by
        refine Finset.card_bij (fun I _ ↦ I.erase q) (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
          (fun J hJ ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hI
          have hqI : q ∈ I :=
            (Finset.mem_insert.mp (hI.2 ▸ Finset.min'_mem _ _)).resolve_left hqt.ne
          refine Finset.mem_powersetCard.mpr ⟨fun u hu ↦ ?_,
            by rw [Finset.card_erase_of_mem hqI, hI.1.2]; omega⟩
          obtain ⟨hu_ne_q, hu_I⟩ := Finset.mem_erase.mp hu
          have hle : q ≤ u := hI.2 ▸ Finset.min'_le _ u (Finset.mem_insert_of_mem hu_I)
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hI.1.1 hu_I)).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, lt_of_le_of_ne hle hu_ne_q.symm⟩⟩
        · have hq₁ : q ∈ I₁ := (Finset.mem_insert.mp
            ((Finset.mem_filter.mp hI₁).2 ▸ Finset.min'_mem _ _)).resolve_left hqt.ne
          have hq₂ : q ∈ I₂ := (Finset.mem_insert.mp
            ((Finset.mem_filter.mp hI₂).2 ▸ Finset.min'_mem _ _)).resolve_left hqt.ne
          rw [← Finset.insert_erase hq₁, ← Finset.insert_erase hq₂, heq]
        · rw [Finset.mem_powersetCard] at hJ
          have hqJ0 : q ∉ J := fun h ↦
            lt_irrefl q (Finset.mem_filter.mp (Finset.mem_erase.mp (hJ.1 h)).2).2
          refine ⟨insert q J, ?_, Finset.erase_insert hqJ0⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨fun u hu ↦ ?_, by rw [Finset.card_insert_of_notMem hqJ0, hJ.2]; omega⟩, ?_⟩
          · exact (Finset.mem_insert.mp hu).elim
              (fun h ↦ h ▸ Finset.mem_erase.mpr ⟨hqt.ne, Finset.mem_univ q⟩)
              (fun huJ ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hJ.1 huJ)).1,
                Finset.mem_univ u⟩)
          · rw [occupancyFirstHit_def]; refine le_antisymm
              (Finset.min'_le _ q (Finset.mem_insert_of_mem (Finset.mem_insert_self q J)))
              (Finset.le_min' _ _ _ fun u hu ↦ ?_)
            exact (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ hqt.le) fun huqJ ↦
              (Finset.mem_insert.mp huqJ).elim Eq.ge fun huJ ↦
                (Finset.mem_filter.mp (Finset.mem_erase.mp (hJ.1 huJ)).2).2.le
      have hSt : S_t.card = L - 2 - (q : ℕ) := by
        dsimp only [S_t]; rw [Finset.card_erase_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hqt⟩), card_fin_gt q]; omega
      rw [hbij, Finset.card_powersetCard, hSt,
        show (L : ℤ) - 2 - (q : ℤ) = ((L - 2 - (q : ℕ) : ℕ) : ℤ) by
          have : (q : ℕ) < (t : ℕ) := hqt; have := t.isLt; omega,
        show (M : ℤ) - 2 = ((M - 2 : ℕ) : ℤ) by omega, intChoose_natCast]
  rw [Measure.real, occupancyMeasure_apply]
  have hterm : ∀ j : Fin L, (∑ I ∈ (Finset.univ.erase j).powersetCard (M - 1),
      ({ω : Fin L × Finset (Fin L) | occupancyFirstHit ω = q ∧ q < ω.1}).indicator
        (fun _ ↦ ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ))) (j, I)) =
      if q < j then ENNReal.ofReal (w j * (intChoose ((L : ℤ) - 2 - (q : ℤ)) ((M : ℤ) - 2) : ℝ) /
        ((L - 1).choose (M - 1) : ℝ)) else 0 := fun j ↦ by
    by_cases hqj : q < j
    · simp only [hqj, ↓reduceIte]
      simp_rw [show ∀ I,
          ({ω : Fin L × Finset (Fin L) | occupancyFirstHit ω = q ∧ q < ω.1}).indicator
          (fun _ ↦ ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ))) (j, I) =
          if occupancyFirstHit (j, I) = q then
            ENNReal.ofReal (w j / ((L - 1).choose (M - 1) : ℝ)) else 0 from
        fun I ↦ by simp [Set.indicator_apply, hqj]]
      rw [← Finset.sum_filter, Finset.sum_const, hcount j hqj, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
    · simp only [hqj, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hqj]
  have hB_nn : 0 ≤ firstHitTermB w M q := by
    rw [firstHitTermB_def]; exact mul_nonneg (queryTailMass_nonneg hw q) (Nat.cast_nonneg _)
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦
      div_nonneg (mul_nonneg (hw t) (Nat.cast_nonneg _)) hc.le),
    show (∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ q < t),
      w t * (intChoose ((L : ℤ) - 2 - (q : ℤ)) ((M : ℤ) - 2) : ℝ) /
        ((L - 1).choose (M - 1) : ℝ)) =
      firstHitTermB w M q / ((L - 1).choose (M - 1) : ℝ) by
        rw [firstHitTermB_def, queryTailMass_def, Finset.sum_mul, Finset.sum_div],
    ENNReal.toReal_ofReal (div_nonneg hB_nn hc.le)]

theorem firstHitTermA_add_B_pos {L M : ℕ} {w : Fin L → ℝ} {q : Fin L}
    (hM1 : 1 ≤ M) (hq : (q : ℕ) + M ≤ L) (hw : ∀ t, 0 < w t) :
    0 < firstHitTermA w M q + firstHitTermB w M q := by
  have hA : 0 < firstHitTermA w M q := by
    rw [firstHitTermA_def, show (L : ℤ) - 1 - (q : ℤ) = ((L - 1 - (q : ℕ) : ℕ) : ℤ) by omega,
      show (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) by omega, intChoose_natCast]
    exact mul_pos (hw q) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  linarith [show 0 ≤ firstHitTermB w M q from by
    rw [firstHitTermB_def]
    exact mul_nonneg (queryTailMass_nonneg (fun t ↦ (hw t).le) q) (Nat.cast_nonneg _)]

/-- Theorem 5 (`thm:single_app`, `eq:first_hit_correctness`): first-hit correctness probability
`Pr{J = q | H = q} = A_q / (A_q + B_q)` under the auxiliary random-codebook occupancy model. -/
theorem firstHit_correctness_prob {L M : ℕ} {w : Fin L → ℝ}
    (hM1 : 1 ≤ M) (hML : M ≤ L) {q : Fin L} (hq : (q : ℕ) + M ≤ L)
    (hw : ∀ t, 0 < w t) (hw_sum : ∑ t, w t = 1) :
    ((occupancyMeasure w M)[{ω | ω.1 = q} | {ω | occupancyFirstHit ω = q}]).toReal =
      firstHitTermA w M q / (firstHitTermA w M q + firstHitTermB w M q) := by
  have _ : IsProbabilityMeasure (occupancyMeasure w M) :=
    isProbabilityMeasure_occupancyMeasure hM1 hML (fun t ↦ (hw t).le) hw_sum
  have hc : (0 : ℝ) < ((L - 1).choose (M - 1) : ℝ) :=
    Nat.cast_pos.mpr (choose_sub_one_pos hM1 hML)
  have hA := occupancyMeasure_real_correct_firstHit (w := w) hM1 hML (fun t ↦ (hw t).le) q
  have hB := occupancyMeasure_real_incorrect_firstHit (w := w) hM1 hML (fun t ↦ (hw t).le) q
  have hpart : ({ω : Fin L × Finset (Fin L) | occupancyFirstHit ω = q} : Set _) =
      {ω | occupancyFirstHit ω = q ∧ ω.1 = q} ∪ {ω | occupancyFirstHit ω = q ∧ q < ω.1} := by
    ext ω; refine ⟨fun hH ↦ (eq_or_lt_of_le (hH ▸ occupancyFirstHit_le_fst ω)).elim
      (fun hEq ↦ Or.inl ⟨hH, hEq.symm⟩) (fun hLt ↦ Or.inr ⟨hH, hLt⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint {ω : Fin L × Finset (Fin L) | occupancyFirstHit ω = q ∧ ω.1 = q}
      {ω | occupancyFirstHit ω = q ∧ q < ω.1} :=
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ lt_irrefl q (h1 ▸ h2)
  have hH_real : (occupancyMeasure w M).real {ω | occupancyFirstHit ω = q} =
      (firstHitTermA w M q + firstHitTermB w M q) / ((L - 1).choose (M - 1) : ℝ) := by
    rw [hpart, measureReal_union hdisj MeasurableSet.of_discrete, hA, hB, add_div]
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((occupancyMeasure w M).real {ω | occupancyFirstHit ω = q})⁻¹ *
      (occupancyMeasure w M).real {ω | occupancyFirstHit ω = q ∧ ω.1 = q} = _
  rw [hH_real, hA, inv_div]; field_simp [hc.ne', (firstHitTermA_add_B_pos hM1 hq hw).ne']

/-- Equivalent closed form (`eq:first_hit_correctness_equivalent`) for `M ≥ 2` and
`q.val + M ≤ L`. -/
theorem firstHit_correctness_prob_of_two_le {L M : ℕ} {w : Fin L → ℝ}
    (hM2 : 2 ≤ M) {q : Fin L} (hq : (q : ℕ) + M ≤ L) (hw : ∀ t, 0 < w t) :
    firstHitTermA w M q / (firstHitTermA w M q + firstHitTermB w M q) =
      w q * ((L - 1 - (q : ℕ) : ℕ) : ℝ) /
        (w q * ((L - 1 - (q : ℕ) : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ) * queryTailMass w q) := by
  have hA : firstHitTermA w M q = w q * ((L - 1 - (q : ℕ)).choose (M - 1) : ℝ) := by
    rw [firstHitTermA_def, show (L : ℤ) - 1 - (q : ℤ) = ((L - 1 - (q : ℕ) : ℕ) : ℤ) by omega,
      show (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) by omega, intChoose_natCast]
  have hB : firstHitTermB w M q = queryTailMass w q * ((L - 2 - (q : ℕ)).choose (M - 2) : ℝ) := by
    rw [firstHitTermB_def, show (L : ℤ) - 2 - (q : ℤ) = ((L - 2 - (q : ℕ) : ℕ) : ℤ) by omega,
      show (M : ℤ) - 2 = ((M - 2 : ℕ) : ℤ) by omega, intChoose_natCast]
  have hbinom : ((L - 1 - (q : ℕ)).choose (M - 1) : ℝ) * ((M - 1 : ℕ) : ℝ) =
      ((L - 1 - (q : ℕ) : ℕ) : ℝ) * ((L - 2 - (q : ℕ)).choose (M - 2) : ℝ) := by
    exact_mod_cast (show (L - 1 - (q : ℕ)).choose (M - 1) * (M - 1) =
        (L - 1 - (q : ℕ)) * (L - 2 - (q : ℕ)).choose (M - 2) by
      rw [show L - 1 - (q : ℕ) = (L - 2 - (q : ℕ)) + 1 by omega,
        show M - 1 = (M - 2) + 1 by omega]
      exact (Nat.add_one_mul_choose_eq (L - 2 - (q : ℕ)) (M - 2)).symm)
  have hd2 : 0 < w q * ((L - 1 - (q : ℕ) : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ) * queryTailMass w q :=
    add_pos_of_pos_of_nonneg (mul_pos (hw q) (Nat.cast_pos.mpr (by omega)))
      (mul_nonneg (Nat.cast_nonneg _) (queryTailMass_nonneg (fun t ↦ (hw t).le) q))
  rw [div_eq_div_iff (firstHitTermA_add_B_pos (by omega) hq hw).ne' hd2.ne', hA, hB]
  linear_combination w q * queryTailMass w q * hbinom

end AuxiliaryOccupancyModel

end Papers.arxiv_2607_28363
