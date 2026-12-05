module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19405.Likelihood

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Likelihood Scaling, Resolved-Tree Log-Likelihood, and Bayesian Joint Posteriors

This module formalizes Section 2.5 (`sec:reparam`, `eq:scaling`), Section 4.1.1
(`subsubsec:estimation_setup`), Section 4.2.1 (`subsubsec:bayes_model`, `eq:full_posterior`),
and Section 5.3 (`subsec:assumptions`) of `arXiv:2606.19405v1` under standard Lean axioms:
1. Tree time rescaling `ContactTree.scaleTimes` and exact likelihood scaling laws for
   `subtreeObsDensity`, `avgNewbornSubtreeObsDensity`, `treeLikelihood`, `condTreeLikelihood`,
   and `bayesCondTreeLikelihood` with Jacobian factor `c₀ ^ (2 * T.numTips - 1)`, together
   with the Case-1 erratum refuting the printed `γ ^ n` Jacobian exponent in `sec:reparam`.
2. The five additive resolved-tree log-likelihood components (`tipDensityLogTerm`,
   `unobsExtinctionLogTerm`, `interBranchSurvivalLogTerm`, `branchRateLogTerm`,
   `rootCondLogTerm`), total log-likelihood `resolvedTreeLogLik`, exponentiation/logarithm
   equivalence with `resolvedTreeLikelihood`, and Akaike Information Criterion `aic`.
3. Bayesian discrete uniform degree prior `uniformDegreePrior`, latent branch-time feasibility
   indicator `feasibilityIndicator`, unnormalized joint posteriors `simJointPosteriorUnnorm`
   (simulation model) and `covidJointPosteriorUnnorm` (Karnataka COVID-19 specification),
   vanishing outside support, non-negativity, and strict positivity with non-vacuity witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

/-! ### 1. Tree Time Scaling and Likelihood Scaling Law (`sec:reparam`, `eq:scaling`) -/

namespace ContactTree

/-- Rescale all tip and internal branching times of a `ContactTree` by `c : ℝ` (`eq:scaling`). -/
def scaleTimes (c : ℝ) : ContactTree → ContactTree
  | .tip v j => .tip (c * v) j
  | .branch τ l r => .branch (c * τ) (l.scaleTimes c) (r.scaleTimes c)

/-- Simplification of `scaleTimes` on a single tip. -/
@[simp]
theorem scaleTimes_tip (c v : ℝ) (j : ℕ) :
    (ContactTree.tip v j).scaleTimes c = .tip (c * v) j := by
  rw [scaleTimes.eq_1]

/-- Simplification of `scaleTimes` on a branching node. -/
@[simp]
theorem scaleTimes_branch (c τ : ℝ) (l r : ContactTree) :
    (ContactTree.branch τ l r).scaleTimes c =
      .branch (c * τ) (l.scaleTimes c) (r.scaleTimes c) := by
  rw [scaleTimes.eq_2]

/-- Defining characterization of `ContactTree.scaleTimes`. -/
theorem scaleTimes_def (c : ℝ) (T : ContactTree) :
    T.scaleTimes c = match T with
      | .tip v j => .tip (c * v) j
      | .branch τ l r => .branch (c * τ) (l.scaleTimes c) (r.scaleTimes c) := by
  cases T <;> simp only [scaleTimes_tip, scaleTimes_branch]

/-- Time rescaling preserves the number of sampled tips. -/
@[simp]
theorem scaleTimes_numTips (c : ℝ) (T : ContactTree) :
    (T.scaleTimes c).numTips = T.numTips := by
  induction T with
  | tip _ _ => simp
  | branch _ _ _ ihl ihr => simp [ihl, ihr]

/-- Time rescaling preserves the number of internal branches. -/
@[simp]
theorem scaleTimes_numBranches (c : ℝ) (T : ContactTree) :
    (T.scaleTimes c).numBranches = T.numBranches := by
  induction T with
  | tip _ _ => simp
  | branch _ _ _ ihl ihr => simp [ihl, ihr]

/-- Time rescaling multiplies `rootTime` by `c`. -/
@[simp]
theorem scaleTimes_rootTime (c : ℝ) (T : ContactTree) :
    (T.scaleTimes c).rootTime = c * T.rootTime := by
  cases T <;> simp

/-- For `0 < c`, scaling tree times and ancestor time `t₀` by `c` preserves weak time ordering. -/
theorem scaleTimes_isTimeOrdered_iff {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (T : ContactTree) :
    (T.scaleTimes c).IsTimeOrdered (c * t₀) ↔ T.IsTimeOrdered t₀ := by
  induction T generalizing t₀ with
  | tip v j =>
    simp only [scaleTimes_tip, isTimeOrdered_tip_iff]
    exact ⟨fun ⟨h1, h2⟩ =>
        ⟨le_of_mul_le_mul_left h1 hc, le_of_mul_le_mul_left (by simpa using h2) hc⟩,
      fun ⟨h1, h2⟩ =>
        ⟨mul_le_mul_of_nonneg_left h1 hc.le, mul_nonpos_of_nonneg_of_nonpos hc.le h2⟩⟩
  | branch τ l r ihl ihr =>
    simp only [scaleTimes_branch, isTimeOrdered_branch_iff, ihl τ, ihr τ]
    constructor
    · rintro ⟨h1, h2, hl, hr⟩
      exact ⟨le_of_mul_le_mul_left h1 hc, le_of_mul_le_mul_left (by simpa using h2) hc, hl, hr⟩
    · rintro ⟨h1, h2, hl, hr⟩
      exact ⟨mul_le_mul_of_nonneg_left h1 hc.le, mul_nonpos_of_nonneg_of_nonpos hc.le h2, hl, hr⟩

/-- For `0 < c`, scaling tree times and ancestor time `t₀` by `c` preserves strict time ordering.
-/
theorem scaleTimes_isStrictTimeOrdered_iff {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (T : ContactTree) :
    (T.scaleTimes c).IsStrictTimeOrdered (c * t₀) ↔ T.IsStrictTimeOrdered t₀ := by
  induction T generalizing t₀ with
  | tip v j =>
    simp only [scaleTimes_tip, isStrictTimeOrdered_tip_iff]
    exact ⟨fun ⟨h1, h2⟩ =>
        ⟨lt_of_mul_lt_mul_left h1 hc.le, le_of_mul_le_mul_left (by simpa using h2) hc⟩,
      fun ⟨h1, h2⟩ =>
        ⟨mul_lt_mul_of_pos_left h1 hc, mul_nonpos_of_nonneg_of_nonpos hc.le h2⟩⟩
  | branch τ l r ihl ihr =>
    simp only [scaleTimes_branch, isStrictTimeOrdered_branch_iff, ihl τ, ihr τ]
    constructor
    · rintro ⟨h1, h2, hl, hr⟩
      exact ⟨lt_of_mul_lt_mul_left h1 hc.le, le_of_mul_le_mul_left (by simpa using h2) hc, hl, hr⟩
    · rintro ⟨h1, h2, hl, hr⟩
      exact ⟨mul_lt_mul_of_pos_left h1 hc, mul_nonpos_of_nonneg_of_nonpos hc.le h2, hl, hr⟩

/-- Time rescaling preserves `AllTipsLe k`. -/
@[simp]
theorem scaleTimes_allTipsLe_iff (c : ℝ) (k : ℕ) (T : ContactTree) :
    (T.scaleTimes c).AllTipsLe k ↔ T.AllTipsLe k := by
  induction T with
  | tip _ _ => simp
  | branch _ _ _ ihl ihr => simp [ihl, ihr]

end ContactTree

/-- Rate scaling law for `subtreeObsDensity`: scaling `(β, μ, σ)` by `c₀ > 0` rescales all tree
and evaluation times by `c₀` and multiplies the density by `c₀ ^ (2 * T.numTips - 1)`
(`eq:scaling` lifted to composite trees). -/
theorem subtreeObsDensity_scaleRates (W : DegreeDist) (θ : BranchingParams)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {t₀ : ℝ} {T : ContactTree} (hord : T.IsTimeOrdered t₀)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : -T.rootTime ≤ t) :
    subtreeObsDensity W (θ.scaleRates c₀ hc₀) T i k t =
      c₀ ^ (2 * T.numTips - 1) *
        subtreeObsDensity W θ (T.scaleTimes c₀) i k (c₀ * t) := by
  induction T generalizing t₀ k i t with
  | tip v j =>
    rw [subtreeObsDensity_tip, ContactTree.scaleTimes_tip, subtreeObsDensity_tip]
    rcases (ContactTree.isTimeOrdered_tip_iff t₀ v j).mp hord with ⟨_, hv0⟩
    have htv : -v ≤ t := by simpa [ContactTree.rootTime_tip] using ht
    rw [randomObsDensity_scaleRates W θ j hc₀ (neg_nonneg.mpr hv0) htv hk hi, mul_neg]
    simp only [ContactTree.numTips_tip, mul_one, Nat.reduceSub, pow_one]
  | branch τ l r ihl ihr =>
    rw [subtreeObsDensity_branch, ContactTree.scaleTimes_branch, subtreeObsDensity_branch]
    rcases (ContactTree.isTimeOrdered_branch_iff t₀ τ l r).mp hord with ⟨_, hτ0, hl, hr⟩
    have hs_nn : 0 ≤ -τ := neg_nonneg.mpr hτ0
    have hst : -τ ≤ t := by simpa [ContactTree.rootTime_branch] using ht
    have hl_le : -l.rootTime ≤ -τ := neg_le_neg hl.rootTime_ge
    have hr_le : -r.rootTime ≤ -τ := neg_le_neg hr.rootTime_ge
    have havg_l :
        avgNewbornSubtreeObsDensity W (θ.scaleRates c₀ hc₀) l (-τ) =
          c₀ ^ (2 * l.numTips - 1) *
            avgNewbornSubtreeObsDensity W θ (l.scaleTimes c₀) (-(c₀ * τ)) := by
      rw [avgNewbornSubtreeObsDensity_def, avgNewbornSubtreeObsDensity_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      rw [ihl hl hℓ' (Nat.zero_le ℓ) hl_le, mul_neg]
      ring
    have havg_r :
        avgNewbornSubtreeObsDensity W (θ.scaleRates c₀ hc₀) r (-τ) =
          c₀ ^ (2 * r.numTips - 1) *
            avgNewbornSubtreeObsDensity W θ (r.scaleTimes c₀) (-(c₀ * τ)) := by
      rw [avgNewbornSubtreeObsDensity_def, avgNewbornSubtreeObsDensity_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      rw [ihr hr hℓ' (Nat.zero_le ℓ) hr_le, mul_neg]
      ring
    let expNat : ℕ := 2 * (ContactTree.branch τ l r).numTips - 1
    have hexp_eq : 1 + (2 * l.numTips - 1) + (2 * r.numTips - 1) = expNat := by
      have hl_pos := l.numTips_pos
      have hr_pos := r.numTips_pos
      dsimp only [expNat]
      rw [ContactTree.numTips_branch]
      omega
    let cOrig : ℕ → ℕ → ℝ := fun i' k' =>
      θ.infRate k' i' *
        (subtreeObsDensity W θ (l.scaleTimes c₀) (i' + 1) k' (-(c₀ * τ)) *
            avgNewbornSubtreeObsDensity W θ (r.scaleTimes c₀) (-(c₀ * τ)) +
          subtreeObsDensity W θ (r.scaleTimes c₀) (i' + 1) k' (-(c₀ * τ)) *
            avgNewbornSubtreeObsDensity W θ (l.scaleTimes c₀) (-(c₀ * τ)))
    have hc_init :
        ∀ k' ≤ W.maxDeg, ∀ i' ≤ k',
          (θ.scaleRates c₀ hc₀).infRate k' i' *
              (subtreeObsDensity W (θ.scaleRates c₀ hc₀) l (i' + 1) k' (-τ) *
                  avgNewbornSubtreeObsDensity W (θ.scaleRates c₀ hc₀) r (-τ) +
                subtreeObsDensity W (θ.scaleRates c₀ hc₀) r (i' + 1) k' (-τ) *
                  avgNewbornSubtreeObsDensity W (θ.scaleRates c₀ hc₀) l (-τ)) =
            c₀ ^ expNat * cOrig i' k' := by
      intro k' hk' i' hi'
      rcases lt_or_eq_of_le hi' with hlt | rfl
      · have hl_eq := ihl hl hk' (Nat.add_one_le_of_lt hlt) hl_le
        have hr_eq := ihr hr hk' (Nat.add_one_le_of_lt hlt) hr_le
        rw [BranchingParams.scaleRates_infRate, hl_eq, hr_eq, havg_l, havg_r, mul_neg]
        have hpow : c₀ * c₀ ^ (2 * l.numTips - 1) * c₀ ^ (2 * r.numTips - 1) = c₀ ^ expNat := by
          rw [← hexp_eq, pow_add, pow_add, pow_one]
        rw [← hpow]
        dsimp only [cOrig]
        ring
      · simp only [BranchingParams.infRate_self, mul_zero, zero_mul, cOrig]
    rw [randomBranchSol_congr_init W (θ.scaleRates c₀ hc₀) hc_init hs_nn hk hi hst,
      randomBranchSol_const_mul W (θ.scaleRates c₀ hc₀) (c₀ ^ expNat) cOrig hs_nn hk hi hst,
      randomBranchSol_scaleRates W θ cOrig hc₀ hs_nn hst hk hi, mul_neg]

/-- Rate scaling law for `avgNewbornSubtreeObsDensity`. -/
theorem avgNewbornSubtreeObsDensity_scaleRates (W : DegreeDist) (θ : BranchingParams)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {t₀ : ℝ} {T : ContactTree} (hord : T.IsTimeOrdered t₀)
    {t : ℝ} (ht : -T.rootTime ≤ t) :
    avgNewbornSubtreeObsDensity W (θ.scaleRates c₀ hc₀) T t =
      c₀ ^ (2 * T.numTips - 1) *
        avgNewbornSubtreeObsDensity W θ (T.scaleTimes c₀) (c₀ * t) := by
  rw [avgNewbornSubtreeObsDensity_def, avgNewbornSubtreeObsDensity_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ' : ℓ ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  rw [subtreeObsDensity_scaleRates W θ hc₀ hord hℓ' (Nat.zero_le ℓ) ht]
  ring

/-- Unit-timescale normalization for `subtreeObsDensity`:
`D^{(i,k)}_T(t) = γ ^ (2 * T.numTips - 1) * \tilde{D}^{(i,k)}_{γ T}(γ t)`. -/
theorem subtreeObsDensity_unitRate (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} {T : ContactTree} (hord : T.IsTimeOrdered t₀)
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hi : i ≤ k) {t : ℝ} (ht : -T.rootTime ≤ t) :
    subtreeObsDensity W θ T i k t =
      θ.γ ^ (2 * T.numTips - 1) *
        subtreeObsDensity W θ.unitRate (T.scaleTimes θ.γ) i k (θ.γ * t) := by
  conv_lhs => rw [← BranchingParams.scaleRates_γ_unitRate θ]
  exact subtreeObsDensity_scaleRates W θ.unitRate θ.γ_pos hord hk hi ht

/-- Rate scaling law for `treeLikelihood` (`eq:scaling`). -/
theorem treeLikelihood_scaleRates (W : DegreeDist) (θ : BranchingParams)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {i₀ k : ℕ} {t₀ : ℝ} {T : ContactTree}
    (hord : T.IsTimeOrdered t₀) (hk : k ≤ W.maxDeg) (hi₀ : i₀ ≤ k) :
    treeLikelihood W (θ.scaleRates c₀ hc₀) i₀ k t₀ T =
      c₀ ^ (2 * T.numTips - 1) *
        treeLikelihood W θ i₀ k (c₀ * t₀) (T.scaleTimes c₀) := by
  rw [treeLikelihood_def, treeLikelihood_def,
    subtreeObsDensity_scaleRates W θ hc₀ hord hk hi₀ (neg_le_neg hord.rootTime_ge), mul_neg]

/-- Unit-timescale normalization for `treeLikelihood`:
`L(T | θ, i₀, k, t₀) = γ ^ (2 * T.numTips - 1) * L(γ T | θ.unitRate, i₀, k, γ t₀)`. -/
theorem treeLikelihood_unitRate (W : DegreeDist) (θ : BranchingParams)
    {i₀ k : ℕ} {t₀ : ℝ} {T : ContactTree}
    (hord : T.IsTimeOrdered t₀) (hk : k ≤ W.maxDeg) (hi₀ : i₀ ≤ k) :
    treeLikelihood W θ i₀ k t₀ T =
      θ.γ ^ (2 * T.numTips - 1) *
        treeLikelihood W θ.unitRate i₀ k (θ.γ * t₀) (T.scaleTimes θ.γ) := by
  conv_lhs => rw [← BranchingParams.scaleRates_γ_unitRate θ]
  exact treeLikelihood_scaleRates W θ.unitRate θ.γ_pos hord hk hi₀

/-- Rate scaling law for `condTreeLikelihood`: the root conditioning denominator
`1 - E_{(i₀, k)}(-t₀)` is invariant under simultaneous rate-and-time scaling, so the global
Jacobian factor `c₀ ^ (2 * T.numTips - 1)` pulls out cleanly. -/
theorem condTreeLikelihood_scaleRates (W : DegreeDist) (θ : BranchingParams)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {t₀ : ℝ} (πCond : ℕ → ℕ → ℝ) {T : ContactTree}
    (hord : T.IsTimeOrdered t₀) :
    condTreeLikelihood W (θ.scaleRates c₀ hc₀) t₀ πCond T =
      c₀ ^ (2 * T.numTips - 1) *
        condTreeLikelihood W θ (c₀ * t₀) πCond (T.scaleTimes c₀) := by
  have ht₀ : 0 ≤ -t₀ := neg_nonneg.mpr (hord.rootTime_ge.trans hord.rootTime_nonpos)
  rw [condTreeLikelihood_def, condTreeLikelihood_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_left_comm (c₀ ^ (2 * T.numTips - 1)) (W.w k)]
  refine congrArg (W.w k * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
  have hi₀' : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
  rw [randomUnobs_scaleRates W θ hc₀ hk' hi₀' ht₀,
    treeLikelihood_scaleRates W θ hc₀ hord hk' hi₀', mul_neg]
  ring

/-- Unit-timescale normalization for `condTreeLikelihood`. -/
theorem condTreeLikelihood_unitRate (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} (πCond : ℕ → ℕ → ℝ) {T : ContactTree} (hord : T.IsTimeOrdered t₀) :
    condTreeLikelihood W θ t₀ πCond T =
      θ.γ ^ (2 * T.numTips - 1) *
        condTreeLikelihood W θ.unitRate (θ.γ * t₀) πCond (T.scaleTimes θ.γ) := by
  conv_lhs => rw [← BranchingParams.scaleRates_γ_unitRate θ]
  exact condTreeLikelihood_scaleRates W θ.unitRate θ.γ_pos πCond hord

/-- Rate scaling law for `bayesCondTreeLikelihood`. -/
theorem bayesCondTreeLikelihood_scaleRates (W : DegreeDist) (θ : BranchingParams)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {t₀ : ℝ} (πCond : ℕ → ℕ → ℝ) {T : ContactTree}
    (hord : T.IsTimeOrdered t₀) :
    bayesCondTreeLikelihood W (θ.scaleRates c₀ hc₀) t₀ πCond T =
      c₀ ^ (2 * T.numTips - 1) *
        bayesCondTreeLikelihood W θ (c₀ * t₀) πCond (T.scaleTimes c₀) := by
  have ht₀ : 0 ≤ -t₀ := neg_nonneg.mpr (hord.rootTime_ge.trans hord.rootTime_nonpos)
  rw [bayesCondTreeLikelihood_def, bayesCondTreeLikelihood_def]
  have hnum :
      (∑ k ∈ Finset.range (W.maxDeg + 1),
          W.w k * ∑ i₀ ∈ Finset.range (k + 1),
            πCond k i₀ * treeLikelihood W (θ.scaleRates c₀ hc₀) i₀ k t₀ T) =
        c₀ ^ (2 * T.numTips - 1) *
          (∑ k ∈ Finset.range (W.maxDeg + 1),
            W.w k * ∑ i₀ ∈ Finset.range (k + 1),
              πCond k i₀ * treeLikelihood W θ i₀ k (c₀ * t₀) (T.scaleTimes c₀)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_left_comm (c₀ ^ (2 * T.numTips - 1)) (W.w k)]
    refine congrArg (W.w k * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
    have hi₀' : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
    rw [treeLikelihood_scaleRates W θ hc₀ hord hk' hi₀']
    ring
  have hden :
      (∑ k ∈ Finset.range (W.maxDeg + 1),
          W.w k * ∑ i₀ ∈ Finset.range (k + 1),
            πCond k i₀ * (1 - randomUnobs W (θ.scaleRates c₀ hc₀) i₀ k (-t₀))) =
        (∑ k ∈ Finset.range (W.maxDeg + 1),
          W.w k * ∑ i₀ ∈ Finset.range (k + 1),
            πCond k i₀ * (1 - randomUnobs W θ i₀ k (-(c₀ * t₀)))) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine congrArg (W.w k * ·) (Finset.sum_congr rfl fun i₀ hi₀ => ?_)
    have hi₀' : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
    rw [randomUnobs_scaleRates W θ hc₀ hk' hi₀' ht₀, mul_neg]
  rw [hnum, hden, mul_div_assoc]

/-- Unit-timescale normalization for `bayesCondTreeLikelihood`. -/
theorem bayesCondTreeLikelihood_unitRate (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} (πCond : ℕ → ℕ → ℝ) {T : ContactTree} (hord : T.IsTimeOrdered t₀) :
    bayesCondTreeLikelihood W θ t₀ πCond T =
      θ.γ ^ (2 * T.numTips - 1) *
        bayesCondTreeLikelihood W θ.unitRate (θ.γ * t₀) πCond (T.scaleTimes θ.γ) := by
  conv_lhs => rw [← BranchingParams.scaleRates_γ_unitRate θ]
  exact bayesCondTreeLikelihood_scaleRates W θ.unitRate θ.γ_pos πCond hord

/-- For `n ≥ 2`, `γ > 0`, and `γ ≠ 1`, the true `2 * n - 1` Jacobian exponent differs from the
printed exponent `n`. -/
theorem gamma_pow_two_mul_tips_sub_one_ne_pow_tips {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) :
    γ ^ (2 * n - 1) ≠ γ ^ n := by
  have hlt : n < 2 * n - 1 := by omega
  rcases lt_or_gt_of_ne hγ1 with hlt1 | hgt1
  · exact ne_of_lt (pow_lt_pow_right_of_lt_one₀ hγ0 hlt1 hlt)
  · exact ne_of_gt (pow_lt_pow_right₀ hgt1 hlt)

/-- Case-1 erratum refutation for the Jacobian factor `γ ^ n` stated in prose after `eq:scaling`
(`sec:reparam`): on a strictly time-ordered 2-tip tree with `γ = 2`, the true likelihood satisfies
`treeLikelihood W θ 0 2 (-2) T = θ.γ ^ 3 * treeLikelihood W θ.unitRate 0 2 (θ.γ * (-2))
(T.scaleTimes θ.γ)` with positive unit-rate likelihood, and therefore differs strictly from
`θ.γ ^ T.numTips * treeLikelihood W θ.unitRate 0 2 (θ.γ * (-2)) (T.scaleTimes θ.γ)`. -/
theorem literal_eq_scaling_gamma_pow_tips_false :
    let W := DegreeDist.deterministic 2
    let θ : BranchingParams :=
      ⟨1, 1, 1, zero_le_one, zero_le_one, zero_le_one, by norm_num⟩
    let T : ContactTree := .branch (-1) (.tip 0 0) (.tip 0 0)
    T.IsStrictTimeOrdered (-2) ∧
      θ.γ = 2 ∧
      T.numTips = 2 ∧
      treeLikelihood W θ 0 2 (-2) T =
        θ.γ ^ 3 * treeLikelihood W θ.unitRate 0 2 (θ.γ * (-2)) (T.scaleTimes θ.γ) ∧
      0 < treeLikelihood W θ.unitRate 0 2 (θ.γ * (-2)) (T.scaleTimes θ.γ) ∧
      treeLikelihood W θ 0 2 (-2) T ≠
        θ.γ ^ T.numTips *
          treeLikelihood W θ.unitRate 0 2 (θ.γ * (-2)) (T.scaleTimes θ.γ) := by
  intro W θ T
  have hord_strict : T.IsStrictTimeOrdered (-2) := by simp [T]
  have hγ_eq : θ.γ = 2 := by rw [BranchingParams.γ_def]; norm_num [θ]
  have htips : T.numTips = 2 := by simp [T]
  have hscale :
      treeLikelihood W θ 0 2 (-2) T =
        θ.γ ^ 3 * treeLikelihood W θ.unitRate 0 2 (θ.γ * (-2)) (T.scaleTimes θ.γ) := by
    have h1 := treeLikelihood_unitRate W θ hord_strict.toIsTimeOrdered
      (by rw [DegreeDist.deterministic_maxDeg] : 2 ≤ W.maxDeg) (Nat.zero_le 2)
    simpa [htips] using h1
  have hpos : 0 < treeLikelihood W θ.unitRate 0 2 (θ.γ * (-2)) (T.scaleTimes θ.γ) := by
    have hβu : 0 < θ.unitRate.β := by
      rw [BranchingParams.unitRate_def, BranchingParams.scaleRates_β]
      exact mul_pos (inv_pos.mpr θ.γ_pos) (by norm_num [θ])
    have hσu : 0 < θ.unitRate.σ := by
      rw [BranchingParams.unitRate_def, BranchingParams.scaleRates_σ]
      exact mul_pos (inv_pos.mpr θ.γ_pos) (by norm_num [θ])
    have hord_u : (T.scaleTimes θ.γ).IsStrictTimeOrdered (θ.γ * (-2)) :=
      (ContactTree.scaleTimes_isStrictTimeOrdered_iff θ.γ_pos (-2) T).mpr hord_strict
    have htips_u : (T.scaleTimes θ.γ).AllTipsLe 2 := by simp [T]
    have hdeg_u : 0 + (T.scaleTimes θ.γ).numBranches < 2 := by simp [T]
    exact treeLikelihood_pos W θ.unitRate hβu hσu hord_u
      (by rw [DegreeDist.deterministic_maxDeg]) (by simp [W]) htips_u hdeg_u
  have hne_pow : θ.γ ^ 3 ≠ θ.γ ^ T.numTips := by
    rw [htips]
    exact gamma_pow_two_mul_tips_sub_one_ne_pow_tips le_rfl θ.γ_pos (by rw [hγ_eq]; norm_num)
  have hne :
      treeLikelihood W θ 0 2 (-2) T ≠
        θ.γ ^ T.numTips * treeLikelihood W θ.unitRate 0 2 (θ.γ * (-2)) (T.scaleTimes θ.γ) := by
    rw [hscale]
    intro heq
    exact hne_pow (mul_right_cancel₀ hpos.ne' heq)
  exact ⟨hord_strict, hγ_eq, htips, hscale, hpos, hne⟩

/-! ### 2. Resolved-Tree Five-Term Log-Likelihood and AIC (`subsubsec:estimation_setup`) -/

/-- Additive tip observation density log-likelihood term `log D^{(i,k)}_j(t)` starting at
backward time `τ` (`subsubsec:estimation_setup`). -/
def tipDensityLogTerm (W : DegreeDist) (θ : BranchingParams) (j i k : ℕ) (τ t : ℝ) : ℝ :=
  Real.log (randomObsDensity W θ j τ i k t)

/-- Defining equality for `tipDensityLogTerm`. -/
theorem tipDensityLogTerm_def (W : DegreeDist) (θ : BranchingParams) (j i k : ℕ) (τ t : ℝ) :
    tipDensityLogTerm W θ j i k τ t = Real.log (randomObsDensity W θ j τ i k t) := by
  unfold tipDensityLogTerm; rfl

/-- Additive unobserved sub-clade extinction log-likelihood term `log E_{(i,k)}(δ)`
(`subsubsec:estimation_setup`). -/
def unobsExtinctionLogTerm (W : DegreeDist) (θ : BranchingParams) (i k : ℕ) (δ : ℝ) : ℝ :=
  Real.log (randomUnobs W θ i k δ)

/-- Defining equality for `unobsExtinctionLogTerm`. -/
theorem unobsExtinctionLogTerm_def (W : DegreeDist) (θ : BranchingParams) (i k : ℕ) (δ : ℝ) :
    unobsExtinctionLogTerm W θ i k δ = Real.log (randomUnobs W θ i k δ) := by
  unfold unobsExtinctionLogTerm; rfl

/-- Additive inter-branch survival log-likelihood term `-(γ + (k - i) β) δ`
(`subsubsec:estimation_setup`). -/
def interBranchSurvivalLogTerm (θ : BranchingParams) (i k : ℕ) (δ : ℝ) : ℝ :=
  -θ.exitRate k i * δ

/-- Defining equality for `interBranchSurvivalLogTerm`. -/
theorem interBranchSurvivalLogTerm_def (θ : BranchingParams) (i k : ℕ) (δ : ℝ) :
    interBranchSurvivalLogTerm θ i k δ = -θ.exitRate k i * δ := by
  unfold interBranchSurvivalLogTerm; rfl

/-- Additive branching-rate log-likelihood term `log ((k - i) β)`
(`subsubsec:estimation_setup`). -/
def branchRateLogTerm (θ : BranchingParams) (i k : ℕ) : ℝ :=
  Real.log (θ.infRate k i)

/-- Defining equality for `branchRateLogTerm`. -/
theorem branchRateLogTerm_def (θ : BranchingParams) (i k : ℕ) :
    branchRateLogTerm θ i k = Real.log (θ.infRate k i) := by
  unfold branchRateLogTerm; rfl

/-- Additive root conditioning log-likelihood term `log π_{i₀|k} - log (1 - E_{(i₀,k)}(-t₀))`
(`subsubsec:estimation_setup`). -/
def rootCondLogTerm (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ)
    (i₀ k : ℕ) (t₀ : ℝ) : ℝ :=
  Real.log (πCond k i₀) - Real.log (1 - randomUnobs W θ i₀ k (-t₀))

/-- Defining equality for `rootCondLogTerm`. -/
theorem rootCondLogTerm_def (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ)
    (i₀ k : ℕ) (t₀ : ℝ) :
    rootCondLogTerm W θ πCond i₀ k t₀ =
      Real.log (πCond k i₀) - Real.log (1 - randomUnobs W θ i₀ k (-t₀)) := by
  unfold rootCondLogTerm; rfl

/-- Resolved-tree log-likelihood decomposed into the five additive edge/node/root components
(`subsubsec:estimation_setup`), where each element of `tips` is `(j, i, τ, t)`, `unobs` is
`(i, δ)`, `survivals` is `(i, δ)`, and `branches` is `i`. -/
def resolvedTreeLogLik (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ)
    (k i₀ : ℕ) (t₀ : ℝ) (tips : List (ℕ × ℕ × ℝ × ℝ)) (unobs : List (ℕ × ℝ))
    (survivals : List (ℕ × ℝ)) (branches : List ℕ) : ℝ :=
  (tips.map fun p => tipDensityLogTerm W θ p.1 p.2.1 k p.2.2.1 p.2.2.2).sum +
    (unobs.map fun p => unobsExtinctionLogTerm W θ p.1 k p.2).sum +
    (survivals.map fun p => interBranchSurvivalLogTerm θ p.1 k p.2).sum +
    (branches.map fun i => branchRateLogTerm θ i k).sum +
    rootCondLogTerm W θ πCond i₀ k t₀

/-- Defining equality for `resolvedTreeLogLik`. -/
theorem resolvedTreeLogLik_def (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ)
    (k i₀ : ℕ) (t₀ : ℝ) (tips : List (ℕ × ℕ × ℝ × ℝ)) (unobs : List (ℕ × ℝ))
    (survivals : List (ℕ × ℝ)) (branches : List ℕ) :
    resolvedTreeLogLik W θ πCond k i₀ t₀ tips unobs survivals branches =
      (tips.map fun p => tipDensityLogTerm W θ p.1 p.2.1 k p.2.2.1 p.2.2.2).sum +
        (unobs.map fun p => unobsExtinctionLogTerm W θ p.1 k p.2).sum +
        (survivals.map fun p => interBranchSurvivalLogTerm θ p.1 k p.2).sum +
        (branches.map fun i => branchRateLogTerm θ i k).sum +
        rootCondLogTerm W θ πCond i₀ k t₀ := by
  unfold resolvedTreeLogLik; rfl

/-- Multiplicative resolved-tree likelihood matching the five additive terms of
`resolvedTreeLogLik` (`subsubsec:estimation_setup`). -/
def resolvedTreeLikelihood (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ)
    (k i₀ : ℕ) (t₀ : ℝ) (tips : List (ℕ × ℕ × ℝ × ℝ)) (unobs : List (ℕ × ℝ))
    (survivals : List (ℕ × ℝ)) (branches : List ℕ) : ℝ :=
  (tips.map fun p => randomObsDensity W θ p.1 p.2.2.1 p.2.1 k p.2.2.2).prod *
    (unobs.map fun p => randomUnobs W θ p.1 k p.2).prod *
    (survivals.map fun p => Real.exp (-θ.exitRate k p.1 * p.2)).prod *
    (branches.map fun i => θ.infRate k i).prod *
    (πCond k i₀ / (1 - randomUnobs W θ i₀ k (-t₀)))

/-- Defining equality for `resolvedTreeLikelihood`. -/
theorem resolvedTreeLikelihood_def (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ)
    (k i₀ : ℕ) (t₀ : ℝ) (tips : List (ℕ × ℕ × ℝ × ℝ)) (unobs : List (ℕ × ℝ))
    (survivals : List (ℕ × ℝ)) (branches : List ℕ) :
    resolvedTreeLikelihood W θ πCond k i₀ t₀ tips unobs survivals branches =
      (tips.map fun p => randomObsDensity W θ p.1 p.2.2.1 p.2.1 k p.2.2.2).prod *
        (unobs.map fun p => randomUnobs W θ p.1 k p.2).prod *
        (survivals.map fun p => Real.exp (-θ.exitRate k p.1 * p.2)).prod *
        (branches.map fun i => θ.infRate k i).prod *
        (πCond k i₀ / (1 - randomUnobs W θ i₀ k (-t₀))) := by
  unfold resolvedTreeLikelihood; rfl

private theorem exp_list_sum_map {α : Type*} (l : List α) (f : α → ℝ) :
    Real.exp (l.map f).sum = (l.map fun x => Real.exp (f x)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Real.exp_add, ih]

/-- Exponentiating `resolvedTreeLogLik` recovers `resolvedTreeLikelihood` under positivity of all
tip densities, unobserved extinction probabilities, branching rates, and root terms. -/
theorem exp_resolvedTreeLogLik (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ)
    {k i₀ : ℕ} {t₀ : ℝ} {tips : List (ℕ × ℕ × ℝ × ℝ)} {unobs : List (ℕ × ℝ)}
    (survivals : List (ℕ × ℝ)) {branches : List ℕ}
    (hk : k ≤ W.maxDeg) (hi₀ : i₀ ≤ k) (hβ : 0 < θ.β) (hσ : 0 < θ.σ) (ht₀ : t₀ < 0)
    (hπ : 0 < πCond k i₀)
    (htips : ∀ p ∈ tips, 0 < randomObsDensity W θ p.1 p.2.2.1 p.2.1 k p.2.2.2)
    (hunobs : ∀ p ∈ unobs, p.1 ≤ k ∧ 0 ≤ p.2)
    (hbranches : ∀ i ∈ branches, i < k) :
    Real.exp (resolvedTreeLogLik W θ πCond k i₀ t₀ tips unobs survivals branches) =
      resolvedTreeLikelihood W θ πCond k i₀ t₀ tips unobs survivals branches := by
  rw [resolvedTreeLogLik_def, resolvedTreeLikelihood_def]
  simp only [Real.exp_add, exp_list_sum_map]
  have h1 :
      (tips.map fun p => Real.exp (tipDensityLogTerm W θ p.1 p.2.1 k p.2.2.1 p.2.2.2)).prod =
        (tips.map fun p => randomObsDensity W θ p.1 p.2.2.1 p.2.1 k p.2.2.2).prod := by
    congr 1
    exact List.map_congr_left fun p hp => by
      rw [tipDensityLogTerm_def, Real.exp_log (htips p hp)]
  have h2 :
      (unobs.map fun p => Real.exp (unobsExtinctionLogTerm W θ p.1 k p.2)).prod =
        (unobs.map fun p => randomUnobs W θ p.1 k p.2).prod := by
    congr 1
    exact List.map_congr_left fun p hp => by
      rw [unobsExtinctionLogTerm_def,
        Real.exp_log (randomUnobs_pos W θ hk (hunobs p hp).1 (hunobs p hp).2)]
  have h3 :
      (survivals.map fun p => Real.exp (interBranchSurvivalLogTerm θ p.1 k p.2)).prod =
        (survivals.map fun p => Real.exp (-θ.exitRate k p.1 * p.2)).prod :=
    congrArg List.prod (List.map_congr_left fun p _ => by rw [interBranchSurvivalLogTerm_def])
  have h4 :
      (branches.map fun i => Real.exp (branchRateLogTerm θ i k)).prod =
        (branches.map fun i => θ.infRate k i).prod := by
    congr 1
    exact List.map_congr_left fun i hi => by
      have hinf_pos : 0 < θ.infRate k i := by
        rw [BranchingParams.infRate_def]
        exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hbranches i hi))) hβ
      rw [branchRateLogTerm_def, Real.exp_log hinf_pos]
  have h5 :
      Real.exp (rootCondLogTerm W θ πCond i₀ k t₀) =
        πCond k i₀ / (1 - randomUnobs W θ i₀ k (-t₀)) := by
    have hsub_pos : 0 < 1 - randomUnobs W θ i₀ k (-t₀) :=
      sub_pos.mpr (randomUnobs_lt_one W θ hk hi₀ hσ (neg_pos.mpr ht₀))
    rw [rootCondLogTerm_def, Real.exp_sub, Real.exp_log hπ, Real.exp_log hsub_pos]
  rw [h1, h2, h3, h4, h5]

/-- Positivity of `resolvedTreeLikelihood` under the hypotheses of `exp_resolvedTreeLogLik`. -/
theorem resolvedTreeLikelihood_pos (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ)
    {k i₀ : ℕ} {t₀ : ℝ} {tips : List (ℕ × ℕ × ℝ × ℝ)} {unobs : List (ℕ × ℝ)}
    (survivals : List (ℕ × ℝ)) {branches : List ℕ}
    (hk : k ≤ W.maxDeg) (hi₀ : i₀ ≤ k) (hβ : 0 < θ.β) (hσ : 0 < θ.σ) (ht₀ : t₀ < 0)
    (hπ : 0 < πCond k i₀)
    (htips : ∀ p ∈ tips, 0 < randomObsDensity W θ p.1 p.2.2.1 p.2.1 k p.2.2.2)
    (hunobs : ∀ p ∈ unobs, p.1 ≤ k ∧ 0 ≤ p.2)
    (hbranches : ∀ i ∈ branches, i < k) :
    0 < resolvedTreeLikelihood W θ πCond k i₀ t₀ tips unobs survivals branches := by
  rw [← exp_resolvedTreeLogLik W θ πCond survivals hk hi₀ hβ hσ ht₀ hπ htips hunobs hbranches]
  exact Real.exp_pos _

/-- Under positivity, `resolvedTreeLogLik` equals `Real.log (resolvedTreeLikelihood ...)`. -/
theorem resolvedTreeLogLik_eq_log (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ)
    {k i₀ : ℕ} {t₀ : ℝ} {tips : List (ℕ × ℕ × ℝ × ℝ)} {unobs : List (ℕ × ℝ)}
    (survivals : List (ℕ × ℝ)) {branches : List ℕ}
    (hk : k ≤ W.maxDeg) (hi₀ : i₀ ≤ k) (hβ : 0 < θ.β) (hσ : 0 < θ.σ) (ht₀ : t₀ < 0)
    (hπ : 0 < πCond k i₀)
    (htips : ∀ p ∈ tips, 0 < randomObsDensity W θ p.1 p.2.2.1 p.2.1 k p.2.2.2)
    (hunobs : ∀ p ∈ unobs, p.1 ≤ k ∧ 0 ≤ p.2)
    (hbranches : ∀ i ∈ branches, i < k) :
    resolvedTreeLogLik W θ πCond k i₀ t₀ tips unobs survivals branches =
      Real.log (resolvedTreeLikelihood W θ πCond k i₀ t₀ tips unobs survivals branches) := by
  rw [← exp_resolvedTreeLogLik W θ πCond survivals hk hi₀ hβ hσ ht₀ hπ htips hunobs hbranches,
    Real.log_exp]

/-- Akaike Information Criterion `AIC = 2 * n_p - 2 * ℓ` (`subsubsec:estimation_setup`). -/
def aic (np : ℕ) (logLik : ℝ) : ℝ :=
  2 * (np : ℝ) - 2 * logLik

/-- Defining equality for `aic`. -/
theorem aic_def (np : ℕ) (logLik : ℝ) :
    aic np logLik = 2 * (np : ℝ) - 2 * logLik := by
  unfold aic; rfl

/-- Evaluation of `aic` for `n_p = 2` free parameters `(R_0, k)`
(`subsubsec:estimation_setup`). -/
theorem aic_two_params (logLik : ℝ) :
    aic 2 logLik = 4 - 2 * logLik := by
  rw [aic_def]; norm_num

/-! ### 3. Bayesian Priors, Feasibility Indicator, and Joint Posteriors -/

/-- Discrete uniform prior PMF on `{1, ..., Kmax}` (`subsubsec:bayes_model`). -/
def uniformDegreePrior (Kmax k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ Kmax then (Kmax : ℝ)⁻¹ else 0

/-- Defining equality for `uniformDegreePrior`. -/
theorem uniformDegreePrior_def (Kmax k : ℕ) :
    uniformDegreePrior Kmax k = if 1 ≤ k ∧ k ≤ Kmax then (Kmax : ℝ)⁻¹ else 0 := by
  unfold uniformDegreePrior; rfl

/-- `uniformDegreePrior` is always non-negative. -/
theorem uniformDegreePrior_nonneg (Kmax k : ℕ) : 0 ≤ uniformDegreePrior Kmax k := by
  rw [uniformDegreePrior_def]
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- `uniformDegreePrior` is strictly positive on `{1, ..., Kmax}`. -/
theorem uniformDegreePrior_pos {Kmax k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Kmax) :
    0 < uniformDegreePrior Kmax k := by
  rw [uniformDegreePrior_def, ite_eq_left_iff.mpr fun h => (h ⟨hk1, hk2⟩).elim]
  exact inv_pos.mpr (Nat.cast_pos.mpr (hk1.trans hk2))

/-- `uniformDegreePrior` vanishes outside `{1, ..., Kmax}`. -/
theorem uniformDegreePrior_eq_zero_of_not {Kmax k : ℕ} (h : ¬ (1 ≤ k ∧ k ≤ Kmax)) :
    uniformDegreePrior Kmax k = 0 := by
  rw [uniformDegreePrior_def, ite_eq_right_iff.mpr fun h' => (h h').elim]

/-- Normalization: `∑ k ∈ Finset.Icc 1 Kmax, uniformDegreePrior Kmax k = 1` when `1 ≤ Kmax`. -/
theorem uniformDegreePrior_sum_one {Kmax : ℕ} (hK : 1 ≤ Kmax) :
    ∑ k ∈ Finset.Icc 1 Kmax, uniformDegreePrior Kmax k = 1 := by
  have hcongr :
      (∑ k ∈ Finset.Icc 1 Kmax, uniformDegreePrior Kmax k) =
        ∑ _k ∈ Finset.Icc 1 Kmax, (Kmax : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [uniformDegreePrior_def, ite_eq_left_iff.mpr fun h => (h (Finset.mem_Icc.mp hk)).elim]
  rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show Kmax + 1 - 1 = Kmax by omega]
  have hKne : (Kmax : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_inv_cancel₀ hKne

/-- Latent-branch-time feasibility indicator `∏_m 1[τ_m ∈ [lo_m, hi_m]]`
(`eq:full_posterior`). -/
def feasibilityIndicator {m : ℕ} (lo hi τ : Fin m → ℝ) : ℝ :=
  ∏ j : Fin m, if lo j ≤ τ j ∧ τ j ≤ hi j then 1 else 0

/-- Defining equality for `feasibilityIndicator`. -/
theorem feasibilityIndicator_def {m : ℕ} (lo hi τ : Fin m → ℝ) :
    feasibilityIndicator lo hi τ = ∏ j : Fin m, if lo j ≤ τ j ∧ τ j ≤ hi j then 1 else 0 := by
  unfold feasibilityIndicator; rfl

/-- `feasibilityIndicator` is always non-negative. -/
theorem feasibilityIndicator_nonneg {m : ℕ} (lo hi τ : Fin m → ℝ) :
    0 ≤ feasibilityIndicator lo hi τ := by
  rw [feasibilityIndicator_def]
  exact Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num

/-- `feasibilityIndicator lo hi τ = 1` if and only if every coordinate `j` satisfies
`lo j ≤ τ j ≤ hi j`. -/
theorem feasibilityIndicator_eq_one_iff {m : ℕ} (lo hi τ : Fin m → ℝ) :
    feasibilityIndicator lo hi τ = 1 ↔ ∀ j : Fin m, lo j ≤ τ j ∧ τ j ≤ hi j := by
  rw [feasibilityIndicator_def]
  constructor
  · intro hprod j
    by_contra hj
    have hzero : (∏ i : Fin m, if lo i ≤ τ i ∧ τ i ≤ hi i then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j)
        (ite_eq_right_iff.mpr fun h => (hj h).elim)
    linarith
  · intro hforall
    exact Finset.prod_eq_one fun j _ =>
      ite_eq_left_iff.mpr fun h => (h (hforall j)).elim

/-- `feasibilityIndicator` vanishes whenever some coordinate fails `lo j ≤ τ j ≤ hi j`. -/
theorem feasibilityIndicator_eq_zero_of_not {m : ℕ} {lo hi τ : Fin m → ℝ}
    (h : ¬ ∀ j : Fin m, lo j ≤ τ j ∧ τ j ≤ hi j) :
    feasibilityIndicator lo hi τ = 0 := by
  rcases not_forall.mp h with ⟨j, hj⟩
  rw [feasibilityIndicator_def]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h' => (hj h').elim)

private theorem condTreeLikelihood_nonneg_of_timeOrdered (W : DegreeDist) (θ : BranchingParams)
    {t₀ : ℝ} {πCond : ℕ → ℕ → ℝ} (hπ : ∀ k ≤ W.maxDeg, ∀ i ≤ k, 0 ≤ πCond k i)
    {T : ContactTree} (hord : T.IsTimeOrdered t₀) :
    0 ≤ condTreeLikelihood W θ t₀ πCond T := by
  have ht₀_nn : 0 ≤ -t₀ := neg_nonneg.mpr (hord.rootTime_ge.trans hord.rootTime_nonpos)
  rw [condTreeLikelihood_def]
  refine Finset.sum_nonneg fun k hk =>
    mul_nonneg (W.w_nonneg k) (Finset.sum_nonneg fun i₀ hi₀ => ?_)
  have hk_le : k ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
  exact mul_nonneg
    (div_nonneg (hπ k hk_le i₀ hi₀_le)
      (sub_nonneg.mpr (randomUnobs_le_one W θ hk_le hi₀_le ht₀_nn)))
    (treeLikelihood_nonneg W θ hord hk_le hi₀_le)

private theorem condTreeLikelihood_deterministic_nonneg (k₀ : ℕ) (θ : BranchingParams)
    {t₀ : ℝ} {πCond : ℕ → ℕ → ℝ} (hπ : ∀ i ≤ k₀, 0 ≤ πCond k₀ i)
    {T : ContactTree} (hord : T.IsTimeOrdered t₀) :
    0 ≤ condTreeLikelihood (DegreeDist.deterministic k₀) θ t₀ πCond T := by
  have ht₀_nn : 0 ≤ -t₀ := neg_nonneg.mpr (hord.rootTime_ge.trans hord.rootTime_nonpos)
  rw [condTreeLikelihood_def, DegreeDist.deterministic_maxDeg]
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases hkk : k = k₀
  · subst hkk
    rw [DegreeDist.deterministic_w_self, one_mul]
    refine Finset.sum_nonneg fun i₀ hi₀ => ?_
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
    have hk_le : k ≤ (DegreeDist.deterministic k).maxDeg := by
      rw [DegreeDist.deterministic_maxDeg]
    exact mul_nonneg
      (div_nonneg (hπ i₀ hi₀_le)
        (sub_nonneg.mpr (randomUnobs_le_one _ θ hk_le hi₀_le ht₀_nn)))
      (treeLikelihood_nonneg _ θ hord hk_le hi₀_le)
  · rw [DegreeDist.deterministic_w_of_ne k₀ k hkk, zero_mul]

/-- Positivity of `condTreeLikelihood W θ t₀ πCond T` when `0 < θ.β`, `0 < θ.σ`, `t₀ < 0`,
`πCond` is non-negative on the support, `T` is strictly time-ordered from `t₀`, and some
supported degree `k` and root state `i₀` satisfy `0 < W.w k`, `0 < πCond k i₀`, `T.AllTipsLe k`,
and `i₀ + T.numBranches < k`. -/
theorem condTreeLikelihood_pos (W : DegreeDist) (θ : BranchingParams)
    (hβ : 0 < θ.β) (hσ : 0 < θ.σ) {t₀ : ℝ} (ht₀ : t₀ < 0)
    {πCond : ℕ → ℕ → ℝ} (hπ_nn : ∀ k ≤ W.maxDeg, ∀ i ≤ k, 0 ≤ πCond k i)
    {T : ContactTree} (hord : T.IsStrictTimeOrdered t₀)
    {k i₀ : ℕ} (hk : k ≤ W.maxDeg) (hi₀ : i₀ ≤ k) (hw : 0 < W.w k)
    (hπ_pos : 0 < πCond k i₀) (htips : T.AllTipsLe k)
    (hdeg : i₀ + T.numBranches < k) :
    0 < condTreeLikelihood W θ t₀ πCond T := by
  have hk_mem : k ∈ Finset.range (W.maxDeg + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hi₀_mem : i₀ ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi₀)
  have hterm_nn : ∀ k' ∈ Finset.range (W.maxDeg + 1), ∀ i' ∈ Finset.range (k' + 1),
      0 ≤ (πCond k' i' / (1 - randomUnobs W θ i' k' (-t₀))) *
        treeLikelihood W θ i' k' t₀ T := by
    intro k' hk' i' hi'
    have hk'_le : k' ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    have hi'_le : i' ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
    have hlt : randomUnobs W θ i' k' (-t₀) < 1 :=
      randomUnobs_lt_one W θ hk'_le hi'_le hσ (neg_pos.mpr ht₀)
    exact mul_nonneg (div_nonneg (hπ_nn k' hk'_le i' hi'_le) (sub_nonneg.mpr hlt.le))
      (treeLikelihood_nonneg W θ hord.toIsTimeOrdered hk'_le hi'_le)
  have hterm_pos :
      0 < (πCond k i₀ / (1 - randomUnobs W θ i₀ k (-t₀))) *
        treeLikelihood W θ i₀ k t₀ T :=
    mul_pos
      (div_pos hπ_pos (sub_pos.mpr (randomUnobs_lt_one W θ hk hi₀ hσ (neg_pos.mpr ht₀))))
      (treeLikelihood_pos W θ hβ hσ hord hk hw htips hdeg)
  have hinner_pos :
      0 < ∑ i' ∈ Finset.range (k + 1),
        (πCond k i' / (1 - randomUnobs W θ i' k (-t₀))) *
          treeLikelihood W θ i' k t₀ T :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i' hi' => hterm_nn k hk_mem i' hi') hi₀_mem)
  rw [condTreeLikelihood_def]
  exact lt_of_lt_of_le (mul_pos hw hinner_pos)
    (Finset.single_le_sum
      (fun k' hk' => mul_nonneg (W.w_nonneg k')
        (Finset.sum_nonneg fun i' hi' => hterm_nn k' hk' i' hi'))
      hk_mem)

/-- Unnormalized Bayesian joint posterior over `(R_0, k, τ)` for the Section 4.2 simulation
study (`subsubsec:bayes_model`, `eq:full_posterior`) with fixed `(γ, p_obs)`,
`R_0 ~ LogNormal(log 5, 1)`, `k ~ Uniform{1, ..., Kmax}`, and feasibility indicators on `τ`. -/
def simJointPosteriorUnnorm (Kmax : ℕ) (γ pObs : ℝ) (hγ : 0 < γ) (hp0 : 0 ≤ pObs)
    (hp1 : pObs ≤ 1) (πCond : ℕ → ℕ → ℝ) {N m : ℕ} (t₀ : Fin N → ℝ)
    (lo hi : Fin N → Fin m → ℝ) (mkTree : Fin N → (Fin m → ℝ) → ContactTree)
    (R0 : ℝ) (k : ℕ) (τ : Fin N → Fin m → ℝ) : ℝ :=
  if h : 0 < R0 ∧ 1 ≤ k ∧ k ≤ Kmax then
    let θ := BranchingParams.ofPerDegree R0 k h.2.1 γ pObs h.1.le hγ hp0 hp1
    (∏ r : Fin N,
      condTreeLikelihood (DegreeDist.deterministic k) θ (t₀ r) πCond
          (mkTree r (τ r)) *
        feasibilityIndicator (lo r) (hi r) (τ r)) *
      r0PriorSimPDF R0 * uniformDegreePrior Kmax k
  else 0

/-- Defining characterization of `simJointPosteriorUnnorm`. -/
theorem simJointPosteriorUnnorm_def (Kmax : ℕ) (γ pObs : ℝ) (hγ : 0 < γ)
    (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) (πCond : ℕ → ℕ → ℝ) {N m : ℕ}
    (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) (R0 : ℝ) (k : ℕ)
    (τ : Fin N → Fin m → ℝ) :
    simJointPosteriorUnnorm Kmax γ pObs hγ hp0 hp1 πCond t₀ lo hi mkTree R0 k τ =
      if h : 0 < R0 ∧ 1 ≤ k ∧ k ≤ Kmax then
        let θ := BranchingParams.ofPerDegree R0 k h.2.1 γ pObs h.1.le hγ hp0 hp1
        (∏ r : Fin N,
          condTreeLikelihood (DegreeDist.deterministic k) θ (t₀ r) πCond
              (mkTree r (τ r)) *
            feasibilityIndicator (lo r) (hi r) (τ r)) *
          r0PriorSimPDF R0 * uniformDegreePrior Kmax k
      else 0 := by
  unfold simJointPosteriorUnnorm; rfl

/-- `simJointPosteriorUnnorm` is non-negative when `πCond k` is non-negative on `{0, ..., k}`
and feasible time vectors produce weakly time-ordered trees. -/
theorem simJointPosteriorUnnorm_nonneg (Kmax : ℕ) (γ pObs : ℝ) (hγ : 0 < γ)
    (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) (πCond : ℕ → ℕ → ℝ) {N m : ℕ}
    (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) (R0 : ℝ) (k : ℕ)
    (τ : Fin N → Fin m → ℝ)
    (hπ : ∀ i ≤ k, 0 ≤ πCond k i)
    (hord : ∀ r : Fin N, (∀ j : Fin m, lo r j ≤ τ r j ∧ τ r j ≤ hi r j) →
      (mkTree r (τ r)).IsTimeOrdered (t₀ r)) :
    0 ≤ simJointPosteriorUnnorm Kmax γ pObs hγ hp0 hp1 πCond t₀ lo hi mkTree R0 k τ := by
  rw [simJointPosteriorUnnorm_def]
  split_ifs with h
  · refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun r _ => ?_) (r0PriorSimPDF_nonneg R0))
      (uniformDegreePrior_nonneg Kmax k)
    by_cases hfeas : ∀ j : Fin m, lo r j ≤ τ r j ∧ τ r j ≤ hi r j
    · exact mul_nonneg
        (condTreeLikelihood_deterministic_nonneg k _ hπ (hord r hfeas))
        (feasibilityIndicator_nonneg (lo r) (hi r) (τ r))
    · rw [feasibilityIndicator_eq_zero_of_not hfeas, mul_zero]
  · exact le_rfl

/-- `simJointPosteriorUnnorm` vanishes when `R_0 ≤ 0`. -/
theorem simJointPosteriorUnnorm_eq_zero_of_nonpos_R0 (Kmax : ℕ) (γ pObs : ℝ) (hγ : 0 < γ)
    (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) (πCond : ℕ → ℕ → ℝ) {N m : ℕ}
    (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) {R0 : ℝ} (hR0 : R0 ≤ 0) (k : ℕ)
    (τ : Fin N → Fin m → ℝ) :
    simJointPosteriorUnnorm Kmax γ pObs hγ hp0 hp1 πCond t₀ lo hi mkTree R0 k τ = 0 := by
  rw [simJointPosteriorUnnorm_def]
  split_ifs with h
  · exact absurd h.1 (not_lt_of_ge hR0)
  · rfl

/-- `simJointPosteriorUnnorm` vanishes when `k ∉ {1, ..., Kmax}`. -/
theorem simJointPosteriorUnnorm_eq_zero_of_out_of_degree_bounds (Kmax : ℕ) (γ pObs : ℝ)
    (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) (πCond : ℕ → ℕ → ℝ) {N m : ℕ}
    (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) (R0 : ℝ) {k : ℕ}
    (hk : ¬ (1 ≤ k ∧ k ≤ Kmax)) (τ : Fin N → Fin m → ℝ) :
    simJointPosteriorUnnorm Kmax γ pObs hγ hp0 hp1 πCond t₀ lo hi mkTree R0 k τ = 0 := by
  rw [simJointPosteriorUnnorm_def]
  split_ifs with h
  · exact absurd h.2 hk
  · rfl

/-- `simJointPosteriorUnnorm` vanishes whenever any latent branch time vector violates its
feasibility bounds. -/
theorem simJointPosteriorUnnorm_eq_zero_of_infeasible (Kmax : ℕ) (γ pObs : ℝ) (hγ : 0 < γ)
    (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) (πCond : ℕ → ℕ → ℝ) {N m : ℕ}
    (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) (R0 : ℝ) (k : ℕ)
    {τ : Fin N → Fin m → ℝ}
    (hfeas : ¬ ∀ r : Fin N, ∀ j : Fin m, lo r j ≤ τ r j ∧ τ r j ≤ hi r j) :
    simJointPosteriorUnnorm Kmax γ pObs hγ hp0 hp1 πCond t₀ lo hi mkTree R0 k τ = 0 := by
  rw [simJointPosteriorUnnorm_def]
  split_ifs with h
  · rcases not_forall.mp hfeas with ⟨r, hr_not⟩
    have hr : feasibilityIndicator (lo r) (hi r) (τ r) = 0 :=
      feasibilityIndicator_eq_zero_of_not hr_not
    dsimp only
    refine mul_eq_zero_of_left (mul_eq_zero_of_left ?_ _) _
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hr, mul_zero])
  · rfl

/-- Strict positivity of `simJointPosteriorUnnorm` on the supported feasible domain when each
tree's conditional likelihood is positive. -/
theorem simJointPosteriorUnnorm_pos (Kmax : ℕ) (γ pObs : ℝ) (hγ : 0 < γ)
    (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) (πCond : ℕ → ℕ → ℝ) {N m : ℕ}
    (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) {R0 : ℝ} {k : ℕ}
    {τ : Fin N → Fin m → ℝ}
    (hR0 : 0 < R0) (hk1 : 1 ≤ k) (hk2 : k ≤ Kmax)
    (hfeas : ∀ r : Fin N, ∀ j : Fin m, lo r j ≤ τ r j ∧ τ r j ≤ hi r j)
    (hlik : ∀ r : Fin N, 0 < condTreeLikelihood (DegreeDist.deterministic k)
      (BranchingParams.ofPerDegree R0 k hk1 γ pObs hR0.le hγ hp0 hp1)
      (t₀ r) πCond (mkTree r (τ r))) :
    0 < simJointPosteriorUnnorm Kmax γ pObs hγ hp0 hp1 πCond t₀ lo hi mkTree R0 k τ := by
  rw [simJointPosteriorUnnorm_def]
  split_ifs with h
  · refine mul_pos (mul_pos (Finset.prod_pos fun r _ => ?_) (r0PriorSimPDF_pos hR0))
      (uniformDegreePrior_pos hk1 hk2)
    rw [(feasibilityIndicator_eq_one_iff (lo r) (hi r) (τ r)).mpr (hfeas r), mul_one]
    exact hlik r
  · exact absurd ⟨hR0, hk1, hk2⟩ h

private theorem condTreeLikelihood_deterministic_pos (k : ℕ) (θ : BranchingParams)
    (hβ : 0 < θ.β) (hσ : 0 < θ.σ) {t₀ : ℝ} (ht₀ : t₀ < 0)
    {πCond : ℕ → ℕ → ℝ} (hπ_nn : ∀ i ≤ k, 0 ≤ πCond k i)
    {T : ContactTree} (hord : T.IsStrictTimeOrdered t₀)
    {i₀ : ℕ} (hi₀ : i₀ ≤ k) (hπ_pos : 0 < πCond k i₀)
    (htips : T.AllTipsLe k) (hdeg : i₀ + T.numBranches < k) :
    0 < condTreeLikelihood (DegreeDist.deterministic k) θ t₀ πCond T := by
  have hk_le : k ≤ (DegreeDist.deterministic k).maxDeg := by rw [DegreeDist.deterministic_maxDeg]
  have hw_pos : 0 < (DegreeDist.deterministic k).w k := by simp
  have hi₀_mem : i₀ ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi₀)
  have hterm_nn : ∀ i' ∈ Finset.range (k + 1),
      0 ≤ (πCond k i' / (1 - randomUnobs (DegreeDist.deterministic k) θ i' k (-t₀))) *
        treeLikelihood (DegreeDist.deterministic k) θ i' k t₀ T := fun i' hi' => by
    have hi'_le : i' ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
    have hlt :=
      randomUnobs_lt_one (DegreeDist.deterministic k) θ hk_le hi'_le hσ (neg_pos.mpr ht₀)
    exact mul_nonneg (div_nonneg (hπ_nn i' hi'_le) (sub_nonneg.mpr hlt.le))
      (treeLikelihood_nonneg _ θ hord.toIsTimeOrdered hk_le hi'_le)
  have hterm_pos :
      0 < (πCond k i₀ / (1 - randomUnobs (DegreeDist.deterministic k) θ i₀ k (-t₀))) *
        treeLikelihood (DegreeDist.deterministic k) θ i₀ k t₀ T :=
    mul_pos
      (div_pos hπ_pos (sub_pos.mpr (randomUnobs_lt_one _ θ hk_le hi₀ hσ (neg_pos.mpr ht₀))))
      (treeLikelihood_pos _ θ hβ hσ hord hk_le hw_pos htips hdeg)
  rw [condTreeLikelihood_def, DegreeDist.deterministic_maxDeg,
    Finset.sum_eq_single k (fun k' _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h),
    DegreeDist.deterministic_w_self, one_mul]
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn hi₀_mem)

/-- Strict positivity of `simJointPosteriorUnnorm` derived directly from strict time ordering and
per-tree degree bounds. -/
theorem simJointPosteriorUnnorm_pos_of_trees (Kmax : ℕ) (γ pObs : ℝ) (hγ : 0 < γ)
    (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) (πCond : ℕ → ℕ → ℝ) {N m : ℕ}
    (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) {R0 : ℝ} {k : ℕ}
    {τ : Fin N → Fin m → ℝ}
    (hR0 : 0 < R0) (hk1 : 1 ≤ k) (hk2 : k ≤ Kmax) (hp_pos : 0 < pObs)
    (ht₀ : ∀ r : Fin N, t₀ r < 0)
    (hfeas : ∀ r : Fin N, ∀ j : Fin m, lo r j ≤ τ r j ∧ τ r j ≤ hi r j)
    (hπ_nn : ∀ i ≤ k, 0 ≤ πCond k i)
    (hord : ∀ r : Fin N, (mkTree r (τ r)).IsStrictTimeOrdered (t₀ r))
    (htips : ∀ r : Fin N, (mkTree r (τ r)).AllTipsLe k)
    (hroot : ∀ r : Fin N, ∃ i₀ ≤ k,
      0 < πCond k i₀ ∧ i₀ + (mkTree r (τ r)).numBranches < k) :
    0 < simJointPosteriorUnnorm Kmax γ pObs hγ hp0 hp1 πCond t₀ lo hi mkTree R0 k τ := by
  refine simJointPosteriorUnnorm_pos Kmax γ pObs hγ hp0 hp1 πCond t₀ lo hi mkTree hR0 hk1 hk2
    hfeas fun r => ?_
  rcases hroot r with ⟨i₀, hi₀, hπ_pos, hdeg⟩
  let θ := BranchingParams.ofPerDegree R0 k hk1 γ pObs hR0.le hγ hp0 hp1
  have hβ : 0 < θ.β := by
    rw [BranchingParams.ofPerDegree_β]
    exact div_pos (mul_pos hR0 hγ) (Nat.cast_pos.mpr hk1)
  have hσ : 0 < θ.σ := by
    rw [BranchingParams.ofPerDegree_σ]
    exact mul_pos hp_pos hγ
  exact condTreeLikelihood_deterministic_pos k θ hβ hσ (ht₀ r) hπ_nn (hord r) hi₀ hπ_pos
    (htips r) hdeg

/-- Non-vacuity witness for `simJointPosteriorUnnorm`: on a 2-tip strictly time-ordered
contact tree with feasible internal branching time `τ₀ = -1`, `R_0 = 6`, `k = 2 ≤ Kmax = 2`,
`γ = 1`, `p_obs = 1 / 2`, the unnormalized posterior is strictly positive. -/
theorem simJointPosteriorUnnorm_nonvacuous :
    0 < simJointPosteriorUnnorm 2 1 (1 / 2) one_pos (by norm_num) (by norm_num)
      (fun _ _ => 1) (fun _ : Fin 1 => (-2 : ℝ)) (fun _ _ : Fin 1 => (-3 / 2 : ℝ))
      (fun _ _ : Fin 1 => (-1 / 2 : ℝ))
      (fun _ v => .branch (v 0) (.tip 0 0) (.tip 0 0)) 6 2 (fun _ _ => -1) := by
  refine simJointPosteriorUnnorm_pos_of_trees 2 1 (1 / 2) one_pos (by norm_num) (by norm_num)
    (fun _ _ => 1) (fun _ => -2) (fun _ _ => -3 / 2) (fun _ _ => -1 / 2)
    (fun _ v => .branch (v 0) (.tip 0 0) (.tip 0 0))
    (by norm_num) (by norm_num) le_rfl (by norm_num) (fun _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => zero_le_one)
    (fun _ => by simp) (fun _ => by simp)
    (fun _ => ⟨0, Nat.zero_le 2, one_pos, by simp⟩)

/-- Unnormalized Bayesian joint posterior over `(R_0, μ_K, τ)` for the Section 5.3 Karnataka
COVID-19 specification (`subsec:assumptions`): `γ = 1`, `p_obs = 3 / 4`, `φ_K = 29 / 100`,
zero-truncated Negative Binomial degree distribution `negBinDegreeDist`,
`R_0 ~ LogNormal(log 3, 1)`, `μ_K ~ LogNormal(log 11, 0.5)`, and feasibility indicators. -/
def covidJointPosteriorUnnorm (Kmax : ℕ) (hK : 1 ≤ Kmax) (πCond : ℕ → ℕ → ℝ)
    {N m : ℕ} (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) (R0 μK : ℝ)
    (τ : Fin N → Fin m → ℝ) : ℝ :=
  if h : 0 < R0 ∧ 0 < μK then
    let W := negBinDegreeDist Kmax hK μK (29 / 100) h.2 (by norm_num)
    let hW : 0 < W.meanDeg :=
      negBinDegreeDist_meanDeg_pos Kmax hK μK (29 / 100) h.2 (by norm_num)
    let θ := BranchingParams.ofUncondR0 W R0 1 (3 / 4) hW h.1.le
      one_pos (by norm_num) (by norm_num)
    (∏ r : Fin N,
      condTreeLikelihood W θ (t₀ r) πCond (mkTree r (τ r)) *
        feasibilityIndicator (lo r) (hi r) (τ r)) *
      r0PriorCovidPDF R0 * meanDegPriorCovidPDF μK
  else 0

/-- Defining characterization of `covidJointPosteriorUnnorm`. -/
theorem covidJointPosteriorUnnorm_def (Kmax : ℕ) (hK : 1 ≤ Kmax) (πCond : ℕ → ℕ → ℝ)
    {N m : ℕ} (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) (R0 μK : ℝ)
    (τ : Fin N → Fin m → ℝ) :
    covidJointPosteriorUnnorm Kmax hK πCond t₀ lo hi mkTree R0 μK τ =
      if h : 0 < R0 ∧ 0 < μK then
        let W := negBinDegreeDist Kmax hK μK (29 / 100) h.2 (by norm_num)
        let hW : 0 < W.meanDeg :=
          negBinDegreeDist_meanDeg_pos Kmax hK μK (29 / 100) h.2 (by norm_num)
        let θ := BranchingParams.ofUncondR0 W R0 1 (3 / 4) hW h.1.le
          one_pos (by norm_num) (by norm_num)
        (∏ r : Fin N,
          condTreeLikelihood W θ (t₀ r) πCond (mkTree r (τ r)) *
            feasibilityIndicator (lo r) (hi r) (τ r)) *
          r0PriorCovidPDF R0 * meanDegPriorCovidPDF μK
      else 0 := by
  unfold covidJointPosteriorUnnorm; rfl

/-- `covidJointPosteriorUnnorm` is non-negative when `πCond` is non-negative on `{0, ..., Kmax}`
and feasible time vectors produce weakly time-ordered trees. -/
theorem covidJointPosteriorUnnorm_nonneg (Kmax : ℕ) (hK : 1 ≤ Kmax) (πCond : ℕ → ℕ → ℝ)
    {N m : ℕ} (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) (R0 μK : ℝ)
    (τ : Fin N → Fin m → ℝ)
    (hπ : ∀ k ≤ Kmax, ∀ i ≤ k, 0 ≤ πCond k i)
    (hord : ∀ r : Fin N, (∀ j : Fin m, lo r j ≤ τ r j ∧ τ r j ≤ hi r j) →
      (mkTree r (τ r)).IsTimeOrdered (t₀ r)) :
    0 ≤ covidJointPosteriorUnnorm Kmax hK πCond t₀ lo hi mkTree R0 μK τ := by
  rw [covidJointPosteriorUnnorm_def]
  split_ifs with h
  · refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun r _ => ?_) (r0PriorCovidPDF_nonneg R0))
      (meanDegPriorCovidPDF_nonneg μK)
    by_cases hfeas : ∀ j : Fin m, lo r j ≤ τ r j ∧ τ r j ≤ hi r j
    · refine mul_nonneg ?_ (feasibilityIndicator_nonneg (lo r) (hi r) (τ r))
      refine condTreeLikelihood_nonneg_of_timeOrdered _ _ (fun k hk i hi => ?_) (hord r hfeas)
      rw [negBinDegreeDist_maxDeg] at hk
      exact hπ k hk i hi
    · rw [feasibilityIndicator_eq_zero_of_not hfeas, mul_zero]
  · exact le_rfl

/-- `covidJointPosteriorUnnorm` vanishes when `R_0 ≤ 0`. -/
theorem covidJointPosteriorUnnorm_eq_zero_of_nonpos_R0 (Kmax : ℕ) (hK : 1 ≤ Kmax)
    (πCond : ℕ → ℕ → ℝ) {N m : ℕ} (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) {R0 : ℝ} (hR0 : R0 ≤ 0) (μK : ℝ)
    (τ : Fin N → Fin m → ℝ) :
    covidJointPosteriorUnnorm Kmax hK πCond t₀ lo hi mkTree R0 μK τ = 0 := by
  rw [covidJointPosteriorUnnorm_def]
  split_ifs with h
  · exact absurd h.1 (not_lt_of_ge hR0)
  · rfl

/-- `covidJointPosteriorUnnorm` vanishes when `μ_K ≤ 0`. -/
theorem covidJointPosteriorUnnorm_eq_zero_of_nonpos_meanDeg (Kmax : ℕ) (hK : 1 ≤ Kmax)
    (πCond : ℕ → ℕ → ℝ) {N m : ℕ} (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) (R0 : ℝ) {μK : ℝ} (hμ : μK ≤ 0)
    (τ : Fin N → Fin m → ℝ) :
    covidJointPosteriorUnnorm Kmax hK πCond t₀ lo hi mkTree R0 μK τ = 0 := by
  rw [covidJointPosteriorUnnorm_def]
  split_ifs with h
  · exact absurd h.2 (not_lt_of_ge hμ)
  · rfl

/-- `covidJointPosteriorUnnorm` vanishes whenever any latent branch time vector violates its
feasibility bounds. -/
theorem covidJointPosteriorUnnorm_eq_zero_of_infeasible (Kmax : ℕ) (hK : 1 ≤ Kmax)
    (πCond : ℕ → ℕ → ℝ) {N m : ℕ} (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) (R0 μK : ℝ)
    {τ : Fin N → Fin m → ℝ}
    (hfeas : ¬ ∀ r : Fin N, ∀ j : Fin m, lo r j ≤ τ r j ∧ τ r j ≤ hi r j) :
    covidJointPosteriorUnnorm Kmax hK πCond t₀ lo hi mkTree R0 μK τ = 0 := by
  rw [covidJointPosteriorUnnorm_def]
  split_ifs with h
  · rcases not_forall.mp hfeas with ⟨r, hr_not⟩
    have hr : feasibilityIndicator (lo r) (hi r) (τ r) = 0 :=
      feasibilityIndicator_eq_zero_of_not hr_not
    dsimp only
    refine mul_eq_zero_of_left (mul_eq_zero_of_left ?_ _) _
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hr, mul_zero])
  · rfl

/-- Strict positivity of `covidJointPosteriorUnnorm` on the supported feasible domain when each
tree's conditional likelihood is positive. -/
theorem covidJointPosteriorUnnorm_pos (Kmax : ℕ) (hK : 1 ≤ Kmax) (πCond : ℕ → ℕ → ℝ)
    {N m : ℕ} (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) {R0 μK : ℝ}
    {τ : Fin N → Fin m → ℝ}
    (hR0 : 0 < R0) (hμ : 0 < μK)
    (hfeas : ∀ r : Fin N, ∀ j : Fin m, lo r j ≤ τ r j ∧ τ r j ≤ hi r j)
    (hlik : ∀ r : Fin N, 0 < condTreeLikelihood
      (negBinDegreeDist Kmax hK μK (29 / 100) hμ (by norm_num))
      (BranchingParams.ofUncondR0
        (negBinDegreeDist Kmax hK μK (29 / 100) hμ (by norm_num))
        R0 1 (3 / 4)
        (negBinDegreeDist_meanDeg_pos Kmax hK μK (29 / 100) hμ (by norm_num))
        hR0.le one_pos (by norm_num) (by norm_num))
      (t₀ r) πCond (mkTree r (τ r))) :
    0 < covidJointPosteriorUnnorm Kmax hK πCond t₀ lo hi mkTree R0 μK τ := by
  rw [covidJointPosteriorUnnorm_def]
  split_ifs with h
  · refine mul_pos (mul_pos (Finset.prod_pos fun r _ => ?_) (r0PriorCovidPDF_pos hR0))
      (meanDegPriorCovidPDF_pos hμ)
    rw [(feasibilityIndicator_eq_one_iff (lo r) (hi r) (τ r)).mpr (hfeas r), mul_one]
    exact hlik r
  · exact absurd ⟨hR0, hμ⟩ h

/-- Strict positivity of `covidJointPosteriorUnnorm` derived directly from strict time ordering
and per-tree degree bounds via `condTreeLikelihood_pos`. -/
theorem covidJointPosteriorUnnorm_pos_of_trees (Kmax : ℕ) (hK : 1 ≤ Kmax)
    (πCond : ℕ → ℕ → ℝ) {N m : ℕ} (t₀ : Fin N → ℝ) (lo hi : Fin N → Fin m → ℝ)
    (mkTree : Fin N → (Fin m → ℝ) → ContactTree) {R0 μK : ℝ}
    {τ : Fin N → Fin m → ℝ}
    (hR0 : 0 < R0) (hμ : 0 < μK) (ht₀ : ∀ r : Fin N, t₀ r < 0)
    (hfeas : ∀ r : Fin N, ∀ j : Fin m, lo r j ≤ τ r j ∧ τ r j ≤ hi r j)
    (hπ_nn : ∀ k ≤ Kmax, ∀ i ≤ k, 0 ≤ πCond k i)
    (hord : ∀ r : Fin N, (mkTree r (τ r)).IsStrictTimeOrdered (t₀ r))
    (hroot : ∀ r : Fin N, ∃ k i₀, 1 ≤ k ∧ k ≤ Kmax ∧ i₀ ≤ k ∧ 0 < πCond k i₀ ∧
      (mkTree r (τ r)).AllTipsLe k ∧ i₀ + (mkTree r (τ r)).numBranches < k) :
    0 < covidJointPosteriorUnnorm Kmax hK πCond t₀ lo hi mkTree R0 μK τ := by
  refine covidJointPosteriorUnnorm_pos Kmax hK πCond t₀ lo hi mkTree hR0 hμ hfeas fun r => ?_
  let W := negBinDegreeDist Kmax hK μK (29 / 100) hμ (by norm_num)
  let hW := negBinDegreeDist_meanDeg_pos Kmax hK μK (29 / 100) hμ (by norm_num)
  let θ := BranchingParams.ofUncondR0 W R0 1 (3 / 4) hW hR0.le one_pos (by norm_num) (by norm_num)
  rcases hroot r with ⟨k, i₀, hk1, hk2, hi₀, hπ_pos, htips, hdeg⟩
  have hβ : 0 < θ.β := by
    rw [BranchingParams.ofUncondR0_β]
    exact div_pos (mul_pos hR0 one_pos) hW
  have hσ : 0 < θ.σ := by
    rw [BranchingParams.ofUncondR0_σ]
    norm_num
  have hk_le : k ≤ W.maxDeg := by rw [negBinDegreeDist_maxDeg]; exact hk2
  have hw_pos : 0 < W.w k :=
    negBinDegreeDist_w_pos Kmax hK μK (29 / 100) hμ (by norm_num) hk1 hk2
  have hπ_nn' : ∀ k' ≤ W.maxDeg, ∀ i ≤ k', 0 ≤ πCond k' i := by
    intro k' hk' i hi
    rw [negBinDegreeDist_maxDeg] at hk'
    exact hπ_nn k' hk' i hi
  exact condTreeLikelihood_pos W θ hβ hσ (ht₀ r) hπ_nn' (hord r) hk_le hi₀ hw_pos hπ_pos
    htips hdeg

/-- Non-vacuity witness for `covidJointPosteriorUnnorm`: on a 2-tip strictly time-ordered
contact tree with `Kmax = 2`, `R_0 = 3`, `μ_K = 11`, and feasible branching time `τ₀ = -1`, the
unnormalized Karnataka COVID-19 joint posterior is strictly positive. -/
theorem covidJointPosteriorUnnorm_nonvacuous :
    0 < covidJointPosteriorUnnorm 2 (by norm_num) (fun _ _ => 1)
      (fun _ : Fin 1 => (-2 : ℝ)) (fun _ _ : Fin 1 => (-3 / 2 : ℝ))
      (fun _ _ : Fin 1 => (-1 / 2 : ℝ))
      (fun _ v => .branch (v 0) (.tip 0 0) (.tip 0 0)) 3 11 (fun _ _ => -1) := by
  refine covidJointPosteriorUnnorm_pos_of_trees 2 (by norm_num) (fun _ _ => 1)
    (fun _ => -2) (fun _ _ => -3 / 2) (fun _ _ => -1 / 2)
    (fun _ v => .branch (v 0) (.tip 0 0) (.tip 0 0))
    (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ _ _ => zero_le_one)
    (fun _ => by simp)
    (fun _ => ⟨2, 0, by norm_num, le_rfl, Nat.zero_le 2, one_pos, by simp, by simp⟩)

end Papers.arxiv_2606_19405
