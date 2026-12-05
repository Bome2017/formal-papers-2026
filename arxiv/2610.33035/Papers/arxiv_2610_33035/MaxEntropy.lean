module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33035.Generation
public import PaperLib.InformationTheory.Renyi.Entropy

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Maximum-Entropy Ballot Distribution and Induced Iteration Operators

This module formalizes Appendix A (`sec:maxentropy`) and the induced distribution and matrix
iteration operators `f_R : ℳ → Δ(ℬ)` and `Φ_R = g ∘ f_R : ℳ → ℳ` from Section 8 of Duchin and
Tapp (`arXiv:2610.33035v1`).

## Main declarations

- `candidatePairsMatrix`, `distCandidatePairsMatrix`,
  `distSuccessionMatrix_eq_iff_distCandidatePairsMatrix_eq`: the candidate-pairs matrix `Y` and
  equivalence of succession-matrix and candidate-pairs constraints (`Appendix A`).
- `maxEntropyFeasible`, `existsUnique_maxEntropyDist`, `maxEntropyDist`, `maxEntropyDist_mem`,
  `isMaxOn_maxEntropyDist`, `eq_maxEntropyDist_of_isMaxOn`: existence, uniqueness, and optimality of
  the maximum-entropy ballot distribution `ν₀` (`Appendix A`).
- `lagrange_gibbs_factorization`: when `maxEntropyDist M` has full support, it factors as
  `ν₀(σ) = Z⁻¹ · w_{⋆ i₁} w_{i₁ i₂} ⋯ w_{iₗ ⋆}` for a positive matrix `W`
  (Proposition `P:lagrange`).
- `genBallotDist`, `hasPositiveMentions_genBallotDist`, `iterateSuccession`,
  `iterateSuccession_maxEntropy`: the induced ballot distribution operator `f_R` and matrix
  iteration operator `Φ_R = g ∘ f_R` (Section 8).

## Source correspondence

- Section 8 (`sec:iteration`, `f_R` and `Φ_R = g ∘ f_R`) and Appendix A (`sec:maxentropy`,
  Proposition `P:lagrange`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

open scoped ENNReal

section CandidatePairs

variable {C : Type*}

/-- The `(m + 1) × (m + 1)` candidate-pairs matrix `Y(P)` recording absolute frequencies of
immediate successions `xy` in profile `P` (Appendix A). -/
noncomputable def candidatePairsMatrix [DecidableEq C] (P : Profile C) :
    Matrix (Option C) (Option C) ℝ :=
  Matrix.of fun x y ↦ pairFreq P x y

@[simp]
lemma candidatePairsMatrix_apply [DecidableEq C] (P : Profile C) (x y : Option C) :
    candidatePairsMatrix P x y = pairFreq P x y := by
  unfold candidatePairsMatrix; rfl

/-- The `(m + 1) × (m + 1)` candidate-pairs matrix `Y(ν)` recording absolute probabilities of
immediate successions `xy` under distribution `ν` (Appendix A). -/
noncomputable def distCandidatePairsMatrix [Fintype C] [DecidableEq C] (ν : BallotDist C) :
    Matrix (Option C) (Option C) ℝ :=
  Matrix.of fun x y ↦ distPairFreq ν x y

@[simp]
lemma distCandidatePairsMatrix_apply [Fintype C] [DecidableEq C]
    (ν : BallotDist C) (x y : Option C) :
    distCandidatePairsMatrix ν x y = distPairFreq ν x y := by
  unfold distCandidatePairsMatrix; rfl

end CandidatePairs

section MaxEntropyCore

variable {C : Type*}

/-- The feasible set of positive-mention ballot distributions whose succession matrix equals `M`. -/
def maxEntropyFeasible [Fintype C] [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ) :
    Set (BallotDist C) :=
  {ν : BallotDist C | HasPositiveMentions ν ∧ distSuccessionMatrix ν = M}

@[simp]
lemma mem_maxEntropyFeasible_iff [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (ν : BallotDist C) :
    ν ∈ maxEntropyFeasible M ↔ HasPositiveMentions ν ∧ distSuccessionMatrix ν = M := by
  unfold maxEntropyFeasible; rfl

private def distToSimplex (ν : BallotDist C) : NonemptyBallot C → ℝ :=
  fun σ ↦ (ν σ).toReal

private lemma distToSimplex_injective : Function.Injective (distToSimplex (C := C)) := fun _ _ h ↦
  PMF.ext fun σ ↦ (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ σ)
    (PMF.apply_ne_top _ σ)).mp (congrFun h σ)

private def probSimplex (B : Type*) [Fintype B] : Set (B → ℝ) :=
  {p : B → ℝ | (∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1}

private lemma distToSimplex_mem_probSimplex [Fintype C] (ν : BallotDist C) :
    distToSimplex ν ∈ probSimplex (NonemptyBallot C) :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, sum_pmf_toReal_eq_one ν⟩

private lemma exists_dist_of_mem_probSimplex [Fintype C]
    {p : NonemptyBallot C → ℝ} (hp : p ∈ probSimplex (NonemptyBallot C)) :
    ∃ ν : BallotDist C, distToSimplex ν = p := by
  refine ⟨PMF.ofFintype (fun σ ↦ ENNReal.ofReal (p σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hp.1 σ), hp.2, ENNReal.ofReal_one]), ?_⟩
  ext σ; simp [distToSimplex, ENNReal.toReal_ofReal (hp.1 σ)]

private lemma isCompact_probSimplex (B : Type*) [Fintype B] : IsCompact (probSimplex B) := by
  have hsub : probSimplex B ⊆ Set.Icc (0 : B → ℝ) 1 := fun p hp ↦ ⟨hp.1, fun σ ↦ by
    rw [Pi.one_apply, ← hp.2]
    exact Finset.single_le_sum (fun τ _ ↦ hp.1 τ) (Finset.mem_univ σ)⟩
  have hclosed : IsClosed (probSimplex B) := by
    rw [show probSimplex B = (⋂ σ : B, {p : B → ℝ | 0 ≤ p σ}) ∩ {p : B → ℝ | ∑ σ : B, p σ = 1}
      by ext p; simp [probSimplex]]
    exact (isClosed_iInter fun σ ↦ isClosed_le continuous_const (continuous_apply σ)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub

private lemma convex_probSimplex (B : Type*) [Fintype B] : Convex ℝ (probSimplex B) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun σ ↦ add_nonneg (mul_nonneg ha (hp.1 σ)) (mul_nonneg hb (hq.1 σ)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2, mul_one, mul_one, hab]

private noncomputable def simplexNegMulLog [Fintype C] (p : NonemptyBallot C → ℝ) : ℝ :=
  ∑ σ : NonemptyBallot C, Real.negMulLog (p σ)

private lemma toReal_pmfShannonEntropy_eq [Fintype C] (ν : BallotDist C) :
    (InformationTheory.pmfShannonEntropy ν).toReal = simplexNegMulLog (distToSimplex ν) := by
  rw [InformationTheory.toReal_pmfShannonEntropy, InformationTheory.pmfShannonEntropyReal_def]
  simp [simplexNegMulLog, distToSimplex]

private lemma continuous_simplexNegMulLog [Fintype C] : Continuous (simplexNegMulLog (C := C)) := by
  unfold simplexNegMulLog; fun_prop

private lemma strictConcaveOn_simplexNegMulLog [Fintype C] :
    StrictConcaveOn ℝ {p : NonemptyBallot C → ℝ | ∀ σ, 0 ≤ p σ}
      (simplexNegMulLog (C := C)) := by
  refine ⟨fun p hp q hq a b ha hb _ σ ↦ add_nonneg (mul_nonneg ha (hp σ)) (mul_nonneg hb (hq σ)),
    fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  simp only [simplexNegMulLog, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.mp hpq
  refine Finset.sum_lt_sum
    (fun σ _ ↦ Real.strictConcaveOn_negMulLog.concaveOn.2 (hp σ) (hq σ) ha.le hb.le hab)
    ⟨σ₀, Finset.mem_univ σ₀, Real.strictConcaveOn_negMulLog.2 (hp σ₀) (hq σ₀) hσ₀ ha hb hab⟩

private lemma distPairFreq_pos_of_hasAdj [Fintype C] [DecidableEq C]
    {ν : BallotDist C} {σ : NonemptyBallot C} {x y : Option C}
    (hσ : 0 < (ν σ).toReal) (hadj : HasAdj σ x y) : 0 < distPairFreq ν x y := by
  rw [distPairFreq_def]
  refine lt_of_lt_of_le hσ ?_
  have hterm : (if HasAdj σ x y then (ν σ).toReal else 0) = (ν σ).toReal := by simp [hadj]
  rw [← hterm]
  exact Finset.single_le_sum
    (f := fun τ : NonemptyBallot C ↦ if HasAdj τ x y then (ν τ).toReal else 0)
    (fun τ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (Finset.mem_univ σ)

private lemma mentionDiff_closed [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} {ν₀ ν : BallotDist C}
    (h₀ : ν₀ ∈ maxEntropyFeasible M) (h : ν ∈ maxEntropyFeasible M) :
    let S := Finset.univ.filter fun i : C ↦ 0 < distMentionFreq ν i - distMentionFreq ν₀ i
    ∀ i ∈ S, M (some i) none = 0 ∧ ∀ j ∉ S, M (some i) (some j) = 0 := by
  intro S k hk
  have hment₀ := (hasPositiveMentions_iff ν₀).mp h₀.1
  have hment := (hasPositiveMentions_iff ν).mp h.1
  have hstoch₀ := isStochasticMatrix_distSuccessionMatrix h₀.1
  have hM_nn : ∀ x y, 0 ≤ M x y := fun x y ↦ h₀.2 ▸ hstoch₀.1 x y
  have hM_row : ∀ i : C, ∑ y : Option C, M (some i) y = 1 := fun i ↦ h₀.2 ▸ hstoch₀.2 (some i)
  let d : C → ℝ := fun i ↦ distMentionFreq ν i - distMentionFreq ν₀ i
  have hd_eq : ∀ j : C, d j = ∑ i : C, M (some i) (some j) * d i := fun j ↦ by
    have h1 := sum_distPairFreq_some_right ν j; have h0 := sum_distPairFreq_some_right ν₀ j
    rw [Fintype.sum_option] at h1 h0
    have hnone : distPairFreq ν none (some j) = distPairFreq ν₀ none (some j) := by
      have e1 := congrFun (congrFun h.2 none) (some j)
      have e0 := congrFun (congrFun h₀.2 none) (some j)
      simp only [distSuccessionMatrix_apply, distExtMentionFreq_none, div_one] at e1 e0
      exact e1.trans e0.symm
    have hpair : ∀ (μ : BallotDist C), (∀ i, 0 < distMentionFreq μ i) →
        distSuccessionMatrix μ = M → ∀ i,
          distPairFreq μ (some i) (some j) = M (some i) (some j) * distMentionFreq μ i := by
      intro μ hμ hm i
      have ei := congrFun (congrFun hm (some i)) (some j)
      simp only [distSuccessionMatrix_apply, distExtMentionFreq_some] at ei
      exact (div_eq_iff (hμ i).ne').mp ei
    calc
      d j = (distPairFreq ν none (some j) + ∑ i : C, distPairFreq ν (some i) (some j)) -
            (distPairFreq ν₀ none (some j) + ∑ i : C, distPairFreq ν₀ (some i) (some j)) := by
          rw [h1, h0]
      _ = ∑ i : C, M (some i) (some j) * d i := by
          rw [hnone, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hpair ν hment h.2 i, hpair ν₀ hment₀ h₀.2 i, ← mul_sub]
  have hsub_le : ∀ i : C, ∑ j ∈ S, M (some i) (some j) ≤ 1 := fun i ↦ by
    calc
      ∑ j ∈ S, M (some i) (some j) ≤ ∑ j : C, M (some i) (some j) :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ hM_nn _ _
      _ ≤ ∑ y : Option C, M (some i) y := by
        rw [Fintype.sum_option]; linarith [hM_nn (some i) none]
      _ = 1 := hM_row i
  have hsum_eq : ∑ j ∈ S, d j = ∑ i ∈ S, (∑ j ∈ S, M (some i) (some j)) * d i := by
    have hle1 : ∑ j ∈ S, d j ≤ ∑ i ∈ S, (∑ j ∈ S, M (some i) (some j)) * d i := by
      have hcomm : ∑ j ∈ S, d j = (∑ i ∈ Finset.univ \ S, (∑ j ∈ S, M (some i) (some j)) * d i) +
          ∑ i ∈ S, (∑ j ∈ S, M (some i) (some j)) * d i := by
        calc
          ∑ j ∈ S, d j = ∑ j ∈ S, ∑ i : C, M (some i) (some j) * d i :=
            Finset.sum_congr rfl fun j _ ↦ hd_eq j
          _ = ∑ i : C, (∑ j ∈ S, M (some i) (some j)) * d i := by
            rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
          _ = (∑ i ∈ Finset.univ \ S, (∑ j ∈ S, M (some i) (some j)) * d i) +
              ∑ i ∈ S, (∑ j ∈ S, M (some i) (some j)) * d i :=
            (Finset.sum_sdiff (Finset.subset_univ S)).symm
      have hnonpos : ∑ i ∈ Finset.univ \ S, (∑ j ∈ S, M (some i) (some j)) * d i ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos
          (Finset.sum_nonneg fun _ _ ↦ hM_nn _ _)
          (not_lt.mp (by simpa [S, d] using (Finset.mem_sdiff.mp hi).2))
      linarith
    exact le_antisymm hle1 (Finset.sum_le_sum fun i hi ↦
      mul_le_of_le_one_left (Finset.mem_filter.mp hi).2.le (hsub_le i))
  have hdiff_zero : ∑ i ∈ S, (1 - ∑ j ∈ S, M (some i) (some j)) * d i = 0 := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]; linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    mul_nonneg (sub_nonneg.mpr (hsub_le i)) (Finset.mem_filter.mp hi).2.le).mp hdiff_zero k hk
  have hsum_one : ∑ j ∈ S, M (some k) (some j) = 1 := by
    rcases mul_eq_zero.mp hterm_zero with h1 | h2
    · linarith
    · exact absurd h2 (Finset.mem_filter.mp hk).2.ne'
  have hrow := hM_row k
  rw [Fintype.sum_option, ← Finset.sum_sdiff (Finset.subset_univ S), hsum_one] at hrow
  have hnn : 0 ≤ ∑ j ∈ Finset.univ \ S, M (some k) (some j) :=
    Finset.sum_nonneg fun _ _ ↦ hM_nn _ _
  have hsdiff : ∑ r ∈ Finset.univ \ S, M (some k) (some r) = 0 := by
    linarith [hM_nn (some k) none]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ hM_nn _ _)] at hsdiff
  exact ⟨by linarith [hM_nn (some k) none],
    fun j hj ↦ hsdiff j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)⟩

private lemma distMentionFreq_le_of_mem_feasible [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} {ν₀ ν : BallotDist C}
    (h₀ : ν₀ ∈ maxEntropyFeasible M) (h : ν ∈ maxEntropyFeasible M) :
    ∀ i : C, distMentionFreq ν i ≤ distMentionFreq ν₀ i := by
  have hment₀ := (hasPositiveMentions_iff ν₀).mp h₀.1
  let S : Finset C := Finset.univ.filter fun i : C ↦ 0 < distMentionFreq ν i - distMentionFreq ν₀ i
  have hclosed := mentionDiff_closed h₀ h
  intro i₀
  by_contra hnot; push Not at hnot
  have hex : ∃ σ : NonemptyBallot C, i₀ ∈ σ.1 ∧ 0 < (ν₀ σ).toReal := by
    by_contra hall; push Not at hall
    have hz : distMentionFreq ν₀ i₀ = 0 := by
      rw [distMentionFreq_def]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      split_ifs with hm
      · exact le_antisymm (hall σ hm) ENNReal.toReal_nonneg
      · rfl
    linarith [hment₀ i₀]
  obtain ⟨σ, hi₀_mem, hσ_pos⟩ := hex
  obtain ⟨l₁, l₂, h_eq⟩ := List.append_of_mem hi₀_mem
  have hwalk : ∀ (l₂ l₁ : List C) (i : C), i ∈ S → σ.1 = l₁ ++ i :: l₂ → False := by
    intro l₂
    induction l₂ with
    | nil =>
      intro l₁ i hiS hσ_eq
      have hadj : HasAdj σ (some i) none := (hasAdj_some_none_iff σ i).mpr (by
        rw [hσ_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil i [])]; simp)
      have eq0 := congrFun (congrFun h₀.2 (some i)) none
      simp only [distSuccessionMatrix_apply, distExtMentionFreq_some] at eq0
      have hM_pos : 0 < M (some i) none :=
        eq0 ▸ div_pos (distPairFreq_pos_of_hasAdj hσ_pos hadj) (hment₀ i)
      linarith [(hclosed i hiS).1]
    | cons j l₂' ih =>
      intro l₁ i hiS hσ_eq
      have hadj : HasAdj σ (some i) (some j) := (hasAdj_some_some_iff σ i j).mpr ⟨l₁, l₂', hσ_eq⟩
      have eq0 := congrFun (congrFun h₀.2 (some i)) (some j)
      simp only [distSuccessionMatrix_apply, distExtMentionFreq_some] at eq0
      have hM_pos : 0 < M (some i) (some j) :=
        eq0 ▸ div_pos (distPairFreq_pos_of_hasAdj hσ_pos hadj) (hment₀ i)
      exact ih (l₁ ++ [i]) j (by by_contra hj; linarith [(hclosed i hiS).2 j hj])
        (by simpa [List.append_assoc] using hσ_eq)
  exact hwalk l₂ l₁ i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, sub_pos.mpr hnot⟩) h_eq

private lemma distExtMentionFreq_eq_of_mem_feasible [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} {ν₀ ν : BallotDist C}
    (h₀ : ν₀ ∈ maxEntropyFeasible M) (h : ν ∈ maxEntropyFeasible M) :
    distExtMentionFreq ν = distExtMentionFreq ν₀ := by
  ext x; cases x with
  | none => simp
  | some i =>
    simp only [distExtMentionFreq_some]
    exact le_antisymm (distMentionFreq_le_of_mem_feasible h₀ h i)
      (distMentionFreq_le_of_mem_feasible h h₀ i)

/-- Any two distributions in `maxEntropyFeasible M` have identical candidate mention
frequencies. -/
lemma distMentionFreq_eq_of_mem_maxEntropyFeasible [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} {ν₀ ν : BallotDist C}
    (h₀ : ν₀ ∈ maxEntropyFeasible M) (h : ν ∈ maxEntropyFeasible M) (i : C) :
    distMentionFreq ν i = distMentionFreq ν₀ i :=
  le_antisymm (distMentionFreq_le_of_mem_feasible h₀ h i)
    (distMentionFreq_le_of_mem_feasible h h₀ i)

/-- Equivalence of succession-matrix and candidate-pairs constraints (Appendix A): if `ν₀` has
positive mentions and `distSuccessionMatrix ν₀ = M`, then any `ν` with positive mentions
satisfies `distSuccessionMatrix ν = M` if and only if
`distCandidatePairsMatrix ν = distCandidatePairsMatrix ν₀`. -/
theorem distSuccessionMatrix_eq_iff_distCandidatePairsMatrix_eq [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} {ν₀ : BallotDist C}
    (hment₀ : HasPositiveMentions ν₀) (hM₀ : distSuccessionMatrix ν₀ = M)
    {ν : BallotDist C} (hment : HasPositiveMentions ν) :
    distSuccessionMatrix ν = M ↔ distCandidatePairsMatrix ν = distCandidatePairsMatrix ν₀ := by
  have hment' := (hasPositiveMentions_iff ν).mp hment
  constructor
  · intro hM
    ext x y
    simp only [distCandidatePairsMatrix_apply]
    have e1 := congrFun (congrFun hM x) y
    have e0 := congrFun (congrFun hM₀ x) y
    simp only [distSuccessionMatrix_apply] at e1 e0
    have hpos : 0 < distExtMentionFreq ν x := by cases x <;> [simp; simpa using hment' _]
    have hext : distExtMentionFreq ν x = distExtMentionFreq ν₀ x :=
      congrFun (distExtMentionFreq_eq_of_mem_feasible ⟨hment₀, hM₀⟩ ⟨hment, hM⟩) x
    rw [(div_eq_iff hpos.ne').mp e1, hext, (div_eq_iff (hext ▸ hpos).ne').mp e0]
  · intro hY
    have hment_eq : ∀ i : C, distMentionFreq ν i = distMentionFreq ν₀ i := by
      intro i
      rw [← sum_distPairFreq_some_left ν i, ← sum_distPairFreq_some_left ν₀ i]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simpa using congrFun (congrFun hY (some i)) y
    ext x y
    simp only [distSuccessionMatrix_apply]
    have hy : distPairFreq ν x y = distPairFreq ν₀ x y := by
      simpa using congrFun (congrFun hY x) y
    have hext : distExtMentionFreq ν x = distExtMentionFreq ν₀ x := by
      cases x <;> simp [hment_eq]
    rw [hy, hext]
    simpa [distSuccessionMatrix_apply] using congrFun (congrFun hM₀ x) y

private def adjConstraintSet [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (ν₀ : BallotDist C) : Set (NonemptyBallot C → ℝ) :=
  probSimplex (NonemptyBallot C) ∩
    ⋂ (x : Option C) (y : Option C),
      {p | (∑ σ : NonemptyBallot C, if HasAdj σ x y then p σ else 0) =
        M x y * distExtMentionFreq ν₀ x}

private lemma mem_maxEntropyFeasible_iff_mem_adjConstraintSet [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} {ν₀ : BallotDist C} (hν₀ : ν₀ ∈ maxEntropyFeasible M)
    (ν : BallotDist C) :
    ν ∈ maxEntropyFeasible M ↔ distToSimplex ν ∈ adjConstraintSet M ν₀ := by
  have hment₀ := (hasPositiveMentions_iff ν₀).mp hν₀.1
  have hM_row : ∀ i : C, ∑ y : Option C, M (some i) y = 1 :=
    fun i ↦ hν₀.2 ▸ (isStochasticMatrix_distSuccessionMatrix hν₀.1).2 (some i)
  have hL_pair : ∀ μ : BallotDist C, ∀ x y,
      (∑ σ : NonemptyBallot C, if HasAdj σ x y then distToSimplex μ σ else 0) =
        distPairFreq μ x y :=
    fun μ x y ↦ by simp [distToSimplex, distPairFreq_def]
  constructor
  · intro hν
    have hment := (hasPositiveMentions_iff ν).mp hν.1
    refine ⟨distToSimplex_mem_probSimplex ν, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro x y
    have hxy := congrFun (congrFun hν.2 x) y
    simp only [distSuccessionMatrix_apply] at hxy
    have hpos : 0 < distExtMentionFreq ν x := by cases x <;> [simp; simpa using hment _]
    rw [hL_pair, (div_eq_iff hpos.ne').mp hxy, distExtMentionFreq_eq_of_mem_feasible hν₀ hν]
  · rintro ⟨_, hlin⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hlin
    have hment_eq : ∀ i : C, distMentionFreq ν i = distMentionFreq ν₀ i := fun i ↦ by
      rw [← sum_distPairFreq_some_left ν i]
      simp_rw [show ∀ y : Option C,
          distPairFreq ν (some i) y = M (some i) y * distMentionFreq ν₀ i
        from fun y ↦ by simpa [hL_pair] using hlin (some i) y, ← Finset.sum_mul, hM_row i,
        one_mul]
    have hment : ∀ i : C, 0 < distMentionFreq ν i := fun i ↦ hment_eq i ▸ hment₀ i
    refine ⟨(hasPositiveMentions_iff ν).mpr hment, ?_⟩
    ext x y
    simp only [distSuccessionMatrix_apply]
    have hpos : 0 < distExtMentionFreq ν x := by cases x <;> [simp; simpa using hment _]
    have hext : distExtMentionFreq ν x = distExtMentionFreq ν₀ x := by
      cases x <;> simp [hment_eq]
    rw [← hL_pair ν x y]
    exact (div_eq_iff hpos.ne').mpr (by rw [hext]; exact hlin x y)

/-- When `maxEntropyFeasible M` is nonempty, there exists a unique distribution in
`maxEntropyFeasible M` maximizing discrete Shannon entropy. -/
theorem existsUnique_maxEntropyDist [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hne : (maxEntropyFeasible M).Nonempty) :
    ∃! ν : BallotDist C, ν ∈ maxEntropyFeasible M ∧
      IsMaxOn (fun μ ↦ (InformationTheory.pmfShannonEntropy μ).toReal)
        (maxEntropyFeasible M) ν := by
  obtain ⟨ν₀, hν₀⟩ := hne
  let S_vec : Set (NonemptyBallot C → ℝ) := adjConstraintSet M ν₀
  have himg_eq := mem_maxEntropyFeasible_iff_mem_adjConstraintSet hν₀
  have hS_compact : IsCompact S_vec := by
    refine IsCompact.inter_right (isCompact_probSimplex (NonemptyBallot C))
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq ?_ continuous_const)
    rw [show (fun p : NonemptyBallot C → ℝ ↦
        ∑ σ : NonemptyBallot C, if HasAdj σ x y then p σ else 0) =
      fun p ↦ ∑ σ : NonemptyBallot C, (if HasAdj σ x y then (1 : ℝ) else 0) * p σ by
      ext p; simp]
    fun_prop
  have hS_convex : Convex ℝ S_vec := by
    refine (convex_probSimplex (NonemptyBallot C)).inter
      (convex_iInter fun x ↦ convex_iInter fun y ↦ fun p hp q hq a b _ _ hab ↦ ?_)
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
    have hsplit : (∑ σ : NonemptyBallot C, if HasAdj σ x y then a * p σ + b * q σ else 0) =
        a * (∑ σ : NonemptyBallot C, if HasAdj σ x y then p σ else 0) +
          b * (∑ σ : NonemptyBallot C, if HasAdj σ x y then q σ else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> ring
    rw [hsplit, hp, hq]; linear_combination (M x y * distExtMentionFreq ν₀ x) * hab
  obtain ⟨p_star, hp_star_mem, hp_star_max⟩ := hS_compact.exists_isMaxOn
    ⟨distToSimplex ν₀, (himg_eq ν₀).mp hν₀⟩ continuous_simplexNegMulLog.continuousOn
  obtain ⟨ν_star, hν_star_eq⟩ := exists_dist_of_mem_probSimplex hp_star_mem.1
  have hν_star_mem : ν_star ∈ maxEntropyFeasible M :=
    (himg_eq ν_star).mpr (hν_star_eq ▸ hp_star_mem)
  have hν_star_max : IsMaxOn (fun μ ↦ (InformationTheory.pmfShannonEntropy μ).toReal)
      (maxEntropyFeasible M) ν_star := fun μ hμ ↦ by
    simp only [Set.mem_ofPred_eq]
    rw [toReal_pmfShannonEntropy_eq, toReal_pmfShannonEntropy_eq, hν_star_eq]
    exact hp_star_max ((himg_eq μ).mp hμ)
  refine ⟨ν_star, ⟨hν_star_mem, hν_star_max⟩, fun ν ⟨hν_mem, hν_max⟩ ↦ ?_⟩
  apply distToSimplex_injective; rw [hν_star_eq]; by_contra hne_p
  have hp_mem : distToSimplex ν ∈ S_vec := (himg_eq ν).mp hν_mem
  have hmid_mem : ((1 / 2 : ℝ) • distToSimplex ν + (1 / 2 : ℝ) • p_star) ∈ S_vec :=
    hS_convex hp_mem hp_star_mem (by norm_num) (by norm_num) (by norm_num)
  have hsc := strictConcaveOn_simplexNegMulLog.2 hp_mem.1.1 hp_star_mem.1.1 hne_p
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul] at hsc
  have h1 : simplexNegMulLog (distToSimplex ν) ≤ simplexNegMulLog p_star := hp_star_max hp_mem
  have h2 : simplexNegMulLog p_star ≤ simplexNegMulLog (distToSimplex ν) := by
    have hle := hν_max hν_star_mem
    simp only [Set.mem_ofPred_eq] at hle
    rwa [toReal_pmfShannonEntropy_eq, toReal_pmfShannonEntropy_eq, hν_star_eq] at hle
  have hmid_le : simplexNegMulLog ((1 / 2 : ℝ) • distToSimplex ν + (1 / 2 : ℝ) • p_star) ≤
      simplexNegMulLog p_star := hp_star_max hmid_mem
  linarith

private instance instNonemptyBallot [Nonempty C] : Nonempty (NonemptyBallot C) :=
  ⟨bulletBallot (Classical.arbitrary C)⟩

/-- The maximum-entropy ballot distribution in `maxEntropyFeasible M` when `maxEntropyFeasible M`
is nonempty, falling back to the uniform distribution on ballots otherwise. -/
noncomputable def maxEntropyDist [Fintype C] [DecidableEq C] [Nonempty C]
    (M : Matrix (Option C) (Option C) ℝ) : BallotDist C := by
  classical
  exact if h : (maxEntropyFeasible M).Nonempty then
    Classical.choose (existsUnique_maxEntropyDist h)
  else @PMF.uniformFintype (NonemptyBallot C) _ instNonemptyBallot

/-- When `maxEntropyFeasible M` is nonempty, `maxEntropyDist M` lies in `maxEntropyFeasible M`. -/
theorem maxEntropyDist_mem [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hne : (maxEntropyFeasible M).Nonempty) :
    maxEntropyDist M ∈ maxEntropyFeasible M := by
  classical
  unfold maxEntropyDist; rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (Classical.choose_spec (existsUnique_maxEntropyDist hne)).1.1

/-- When `maxEntropyFeasible M` is nonempty, `maxEntropyDist M` maximizes discrete Shannon
entropy over `maxEntropyFeasible M`. -/
theorem isMaxOn_maxEntropyDist [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hne : (maxEntropyFeasible M).Nonempty) :
    IsMaxOn (fun μ ↦ (InformationTheory.pmfShannonEntropy μ).toReal)
      (maxEntropyFeasible M) (maxEntropyDist M) := by
  classical
  unfold maxEntropyDist; rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (Classical.choose_spec (existsUnique_maxEntropyDist hne)).1.2

/-- Any feasible distribution maximizing discrete Shannon entropy equals `maxEntropyDist M`. -/
theorem eq_maxEntropyDist_of_isMaxOn [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} {ν : BallotDist C}
    (hν : ν ∈ maxEntropyFeasible M)
    (hmax : IsMaxOn (fun μ ↦ (InformationTheory.pmfShannonEntropy μ).toReal)
      (maxEntropyFeasible M) ν) : ν = maxEntropyDist M := by
  classical
  have hne : (maxEntropyFeasible M).Nonempty := ⟨ν, hν⟩
  have huniq := (Classical.choose_spec (existsUnique_maxEntropyDist hne)).2 ν ⟨hν, hmax⟩
  unfold maxEntropyDist; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact huniq

private lemma sum_hasAdj_indicator_eq [Fintype C] [DecidableEq C]
    (α : Option C → Option C → ℝ) (σ : NonemptyBallot C) :
    (∑ x : Option C, ∑ y : Option C, if HasAdj σ x y then α x y else 0) =
      α none (some ((rawWalkOfBallot σ).2 0)) +
      (∑ t : Fin (rawWalkOfBallot σ).1,
        α (some ((rawWalkOfBallot σ).2 t.castSucc)) (some ((rawWalkOfBallot σ).2 t.succ))) +
      α (some ((rawWalkOfBallot σ).2 ⟨(rawWalkOfBallot σ).1,
        Nat.lt_succ_self (rawWalkOfBallot σ).1⟩)) none := by
  have hpair : (∑ x : Option C, ∑ y : Option C, if HasAdj σ x y then α x y else 0) =
      ∑ p : Option C × Option C, if HasAdj σ p.1 p.2 then α p.1 p.2 else 0 :=
    (Fintype.sum_prod_type (f := fun p : Option C × Option C ↦
      if HasAdj σ p.1 p.2 then α p.1 p.2 else 0)).symm
  rw [hpair]
  have hpos : 0 < σ.1.length := List.length_pos_iff.mpr σ.2.2
  have hfst : (rawWalkOfBallot σ).1 = σ.1.length - 1 := rawWalkOfBallot_fst σ
  have hlen : (rawWalkOfBallot σ).1 + 1 = σ.1.length := by omega
  have h0_eq : (rawWalkOfBallot σ).2 0 = σ.1[0]'hpos := by
    simp [rawWalkOfBallot_snd]
  have hlast_eq : (rawWalkOfBallot σ).2 ⟨(rawWalkOfBallot σ).1,
      Nat.lt_succ_self (rawWalkOfBallot σ).1⟩ = σ.1[σ.1.length - 1]'(by omega) := by
    simp [rawWalkOfBallot_snd]
  let idxSet : Finset (Option C × Option C) :=
    insert (none, some ((rawWalkOfBallot σ).2 0))
      (insert (some ((rawWalkOfBallot σ).2 ⟨(rawWalkOfBallot σ).1,
        Nat.lt_succ_self (rawWalkOfBallot σ).1⟩), none)
        (Finset.univ.image fun t : Fin (rawWalkOfBallot σ).1 ↦
          (some ((rawWalkOfBallot σ).2 t.castSucc), some ((rawWalkOfBallot σ).2 t.succ))))
  have hmem_iff : ∀ p : Option C × Option C, p ∈ idxSet ↔ HasAdj σ p.1 p.2 := by
    rintro ⟨x, y⟩
    simp only [idxSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    cases x with
    | none =>
      cases y with
      | none => simp [not_hasAdj_none_none]
      | some j =>
        rw [hasAdj_none_some_iff, h0_eq]
        constructor
        · rintro (h | h | ⟨t, ht, _⟩)
          · injection h.2 with hj0
            rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff]
            exact ⟨hpos, hj0.symm⟩
          · cases h.1
          · cases ht
        · intro hj
          left
          refine ⟨rfl, ?_⟩
          rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hj
          obtain ⟨_, hval⟩ := hj
          exact congrArg some hval.symm
    | some i =>
      cases y with
      | none =>
        rw [hasAdj_some_none_iff, hlast_eq]
        constructor
        · rintro (h | h | ⟨t, _, ht⟩)
          · cases h.1
          · injection h.1 with hi0
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff]
            exact ⟨by omega, hi0.symm⟩
          · cases ht
        · intro hi
          right; left
          refine ⟨?_, rfl⟩
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hi
          obtain ⟨_, hval⟩ := hi
          exact congrArg some hval.symm
      | some j =>
        rw [hasAdj_some_some_iff]
        constructor
        · rintro (h | h | ⟨t, ht1, ht2⟩)
          · cases h.1
          · cases h.2
          · injection ht1 with hi; injection ht2 with hj
            rw [← hi, ← hj]
            simp only [rawWalkOfBallot_snd, Fin.val_castSucc, Fin.val_succ]
            refine ⟨σ.1.take t.1, σ.1.drop (t.1 + 2), ?_⟩
            have ht2_le : t.1 + 2 ≤ σ.1.length := by omega
            calc
              σ.1 = σ.1.take (t.1 + 2) ++ σ.1.drop (t.1 + 2) := (List.take_append_drop _ _).symm
              _ = σ.1.take (t.1 + 1) ++ [σ.1[t.1 + 1]'(by omega)] ++ σ.1.drop (t.1 + 2) := by
                  rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
              _ = σ.1.take t.1 ++ σ.1[t.1]'(by omega) :: σ.1[t.1 + 1]'(by omega) ::
                    σ.1.drop (t.1 + 2) := by
                  rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
                    List.append_assoc, List.singleton_append, List.append_assoc,
                    List.singleton_append]
        · rintro ⟨l₁, l₂, hl⟩
          right; right
          have hl1_lt : l₁.length < (rawWalkOfBallot σ).1 := by
            have hlen_eq := congrArg List.length hl
            simp only [List.length_append, List.length_cons] at hlen_eq
            omega
          refine ⟨⟨l₁.length, hl1_lt⟩, ?_, ?_⟩
          · congr 1
            simp only [rawWalkOfBallot_snd, Fin.val_castSucc]
            simp [hl]
          · congr 1
            simp only [rawWalkOfBallot_snd, Fin.val_succ]
            have : l₁.length + 1 = (l₁ ++ [i]).length := by simp
            simp [hl]
  have hsum_idx : (∑ p : Option C × Option C, if HasAdj σ p.1 p.2 then α p.1 p.2 else 0) =
      ∑ p ∈ idxSet, α p.1 p.2 := by
    rw [← Finset.sum_subset (Finset.subset_univ idxSet) (fun p _ hp ↦ by
      have hnot : ¬ HasAdj σ p.1 p.2 := fun h ↦ hp ((hmem_iff p).mpr h)
      simp [hnot])]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [(hmem_iff p).mp hp]
  rw [hsum_idx]
  have hnot1 : (none, some ((rawWalkOfBallot σ).2 0)) ∉
      insert (some ((rawWalkOfBallot σ).2 ⟨(rawWalkOfBallot σ).1,
        Nat.lt_succ_self (rawWalkOfBallot σ).1⟩), none)
        (Finset.univ.image fun t : Fin (rawWalkOfBallot σ).1 ↦
          (some ((rawWalkOfBallot σ).2 t.castSucc), some ((rawWalkOfBallot σ).2 t.succ))) := by
    simp
  have hnot2 : (some ((rawWalkOfBallot σ).2 ⟨(rawWalkOfBallot σ).1,
      Nat.lt_succ_self (rawWalkOfBallot σ).1⟩), none) ∉
      Finset.univ.image fun t : Fin (rawWalkOfBallot σ).1 ↦
        (some ((rawWalkOfBallot σ).2 t.castSucc), some ((rawWalkOfBallot σ).2 t.succ)) := by
    simp
  rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_image]
  · ring
  · intro t₁ _ t₂ _ heq
    have h1 := congrArg Prod.fst heq
    injection h1 with h2
    simp only [rawWalkOfBallot_snd, Fin.val_castSucc] at h2
    have h_inj := (List.nodup_iff_injective_getElem.mp σ.2.1)
      (a₁ := ⟨t₁.1, by omega⟩) (a₂ := ⟨t₂.1, by omega⟩) h2
    ext; exact Fin.mk.inj h_inj

/-- **Proposition `P:lagrange`** (Appendix A, `sec:maxentropy`): if `ν₀ = maxEntropyDist M` has full
support (`0 < ν₀ σ` for every ballot `σ`), then there exist a positive constant `Z > 0` and an
`(m + 1) × (m + 1)` matrix `W` with strictly positive entries such that for every ballot
`σ = (A_{i₁}, …, A_{iₗ})`, `ℙ_{ν₀}(σ) = Z⁻¹ · w_{⋆ i₁} w_{i₁ i₂} ⋯ w_{iₗ ⋆}`. -/
theorem lagrange_gibbs_factorization [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hne : (maxEntropyFeasible M).Nonempty)
    (hsupp : ∀ σ : NonemptyBallot C, 0 < maxEntropyDist M σ) :
    ∃ (Z : ℝ) (W : Matrix (Option C) (Option C) ℝ),
      0 < Z ∧ (∀ x y, 0 < W x y) ∧
        ∀ σ : NonemptyBallot C,
          (maxEntropyDist M σ).toReal = Z⁻¹ * rawWalkWeight W (rawWalkOfBallot σ) := by
  let B := NonemptyBallot C
  let ν₀ := maxEntropyDist M
  have hν₀_mem : ν₀ ∈ maxEntropyFeasible M := maxEntropyDist_mem hne
  have hν₀_max : IsMaxOn (fun μ ↦ (InformationTheory.pmfShannonEntropy μ).toReal)
      (maxEntropyFeasible M) ν₀ := isMaxOn_maxEntropyDist hne
  let p : B → ℝ := distToSimplex ν₀
  have hp_pos : ∀ σ : B, 0 < p σ := fun σ ↦
    ENNReal.toReal_pos (hsupp σ).ne' (PMF.apply_ne_top ν₀ σ)
  let Y := ℝ × (Option C × Option C → ℝ)
  let A₀ : (B → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ σ : B, v σ
      map_add' := fun u v ↦ Finset.sum_add_distrib
      map_smul' := fun c v ↦ by simp [Finset.mul_sum] }
  let A₁ : (B → ℝ) →ₗ[ℝ] (Option C × Option C → ℝ) :=
    { toFun := fun v xy ↦ ∑ σ : B, if HasAdj σ xy.1 xy.2 then v σ else 0
      map_add' := fun u v ↦ funext fun xy ↦ by
        simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ funext fun xy ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> ring }
  let A : (B → ℝ) →ₗ[ℝ] Y := A₀.prod A₁
  let φ : (B → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ σ : B, (-Real.log (p σ) - 1) * v σ
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ by ring }
  have hker : LinearMap.ker A ≤ LinearMap.ker φ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hv_sum : ∑ σ : B, v σ = 0 := congrArg Prod.fst hv
    have hv_adj : ∀ x y, (∑ σ : B, if HasAdj σ x y then v σ else 0) = 0 :=
      fun x y ↦ congrFun (congrArg Prod.snd hv) (x, y)
    have huniv_ne : (Finset.univ : Finset (NonemptyBallot C)).Nonempty := Finset.univ_nonempty
    let δ : ℝ := (Finset.univ : Finset (NonemptyBallot C)).inf' huniv_ne
      fun σ ↦ p σ / (|v σ| + 1)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff huniv_ne).mpr fun σ _ ↦
      div_pos (hp_pos σ) (by positivity)
    have hp_mem : p ∈ adjConstraintSet M ν₀ :=
      (mem_maxEntropyFeasible_iff_mem_adjConstraintSet hν₀_mem ν₀).mp hν₀_mem
    let g : ℝ → ℝ := fun t ↦ simplexNegMulLog (p + t • v)
    have hg_max : IsLocalMax g 0 := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) fun t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hpt_pos : ∀ σ : B, 0 < (p + t • v) σ := fun σ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hle : δ ≤ p σ / (|v σ| + 1) :=
          Finset.inf'_le (f := fun τ : NonemptyBallot C ↦ p τ / (|v τ| + 1)) (Finset.mem_univ σ)
        have hlt : |t| < p σ / (|v σ| + 1) := lt_of_lt_of_le ht hle
        have hmul : |t| * (|v σ| + 1) < p σ := (lt_div_iff₀ (by positivity)).mp hlt
        have habs : |t * v σ| ≤ |t| * |v σ| := (abs_mul t (v σ)).le
        have habs' : |t| * |v σ| ≤ |t| * |v σ| + |t| := by linarith [abs_nonneg t]
        have habs'' : |t| * |v σ| ≤ |t| * (|v σ| + 1) := by linarith
        linarith [(abs_lt.mp (lt_of_le_of_lt (habs.trans habs'') hmul)).1]
      have hpt_simp : p + t • v ∈ probSimplex B := by
        refine ⟨fun σ ↦ (hpt_pos σ).le, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, add_zero]
        exact hp_mem.1.2
      have hpt_set : p + t • v ∈ adjConstraintSet M ν₀ := by
        refine ⟨hpt_simp, ?_⟩
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro x y
        have hbase := hp_mem.2
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hbase
        have hsplit : (∑ σ : B, if HasAdj σ x y then (p + t • v) σ else 0) =
            (∑ σ : B, if HasAdj σ x y then p σ else 0) +
              t * (∑ σ : B, if HasAdj σ x y then v σ else 0) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> ring
        rw [hsplit, hv_adj x y, mul_zero, add_zero]
        exact hbase x y
      obtain ⟨μ, hμ_eq⟩ := exists_dist_of_mem_probSimplex hpt_simp
      have hμ_mem : μ ∈ maxEntropyFeasible M :=
        (mem_maxEntropyFeasible_iff_mem_adjConstraintSet hν₀_mem μ).mpr (hμ_eq ▸ hpt_set)
      have hle := hν₀_max hμ_mem
      simp only [Set.mem_ofPred_eq] at hle
      rw [toReal_pmfShannonEntropy_eq, toReal_pmfShannonEntropy_eq, hμ_eq] at hle
      simpa [g] using hle
    have hg_deriv : HasDerivAt g (φ v) 0 := by
      have hterm : ∀ σ ∈ (Finset.univ : Finset (NonemptyBallot C)),
          HasDerivAt (fun t : ℝ ↦ Real.negMulLog ((p + t • v) σ))
            ((-Real.log (p σ) - 1) * v σ) 0 := fun σ _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ p σ + t * v σ) (v σ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v σ)).const_add (p σ)
        have hcomp : HasDerivAt (fun t : ℝ ↦ Real.negMulLog (p σ + t * v σ))
            ((-Real.log (p σ) - 1) * v σ) 0 :=
          (Real.hasDerivAt_negMulLog (hp_pos σ).ne').comp_of_eq (0 : ℝ) hlin (by simp)
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcomp
      have hsum_d := HasDerivAt.fun_sum hterm
      simpa [g, simplexNegMulLog, φ] using hsum_d
    exact hg_max.hasDerivAt_eq_zero hg_deriv
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range A)
  let proj : Y →ₗ[ℝ] LinearMap.range A := Submodule.projectionOnto (LinearMap.range A) Q hQ
  let ψ : Y →ₗ[ℝ] ℝ :=
    ((LinearMap.ker A).liftQ φ hker).comp
      ((A.quotKerEquivRange.symm.toLinearMap).comp proj)
  have hψA : ∀ v : B → ℝ, ψ (A v) = φ v := fun v ↦ by
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hproj : proj (A v) = ⟨A v, ⟨v, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_left hQ ⟨A v, ⟨v, rfl⟩⟩
    rw [hproj]
    have hq : A.quotKerEquivRange.symm ⟨A v, ⟨v, rfl⟩⟩ = Submodule.Quotient.mk v :=
      A.quotKerEquivRange.symm_apply_apply (Submodule.Quotient.mk v)
    rw [hq, Submodule.liftQ_apply]
  let α₀ : ℝ := ψ (1, 0)
  let α : Option C → Option C → ℝ := fun x y ↦ ψ (0, Pi.single (x, y) 1)
  have hlog_eq : ∀ σ : B,
      -Real.log (p σ) - 1 =
        α₀ + ∑ x : Option C, ∑ y : Option C, if HasAdj σ x y then α x y else 0 := by
    intro σ
    have h1 := hψA (Pi.single σ 1)
    have hφ1 : φ (Pi.single σ 1) = -Real.log (p σ) - 1 := by
      simp [φ, Pi.single_apply]
    have hA1 : A (Pi.single σ 1) =
        (1, 0) + ∑ xy : Option C × Option C,
          if HasAdj σ xy.1 xy.2 then (0, Pi.single xy 1) else 0 := by
      have hA0 : A₀ (Pi.single σ 1) = 1 := by simp [A₀, Pi.single_apply]
      have hA_snd : A₁ (Pi.single σ 1) =
          ∑ xy : Option C × Option C, if HasAdj σ xy.1 xy.2 then Pi.single xy 1 else 0 := by
        ext xy
        simp only [A₁, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.single_apply]
        rw [Finset.sum_eq_single σ]
        · by_cases hadj : HasAdj σ xy.1 xy.2
          · simp only [hadj, ↓reduceIte]
            symm
            rw [Finset.sum_eq_single xy]
            · simp [hadj]
            · intro xy' _ hxy'
              split_ifs <;> simp [hxy']
            · intro hmem; exact absurd (Finset.mem_univ xy) hmem
          · simp only [hadj, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun xy' _ ↦ ?_
            by_cases hxy' : xy' = xy
            · subst hxy'; simp [hadj]
            · split_ifs <;> simp [hxy']
        · intro τ _ hτ
          simp [hτ]
        · intro hmem; exact absurd (Finset.mem_univ σ) hmem
      have hsum_prod : (∑ xy : Option C × Option C,
          if HasAdj σ xy.1 xy.2 then (0, Pi.single xy 1) else (0 : Y)) =
          (0, ∑ xy : Option C × Option C, if HasAdj σ xy.1 xy.2 then Pi.single xy 1 else 0) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          exact Finset.sum_eq_zero fun xy _ ↦ by split_ifs <;> rfl
        · rw [Prod.snd_sum]
          exact Finset.sum_congr rfl fun xy _ ↦ by split_ifs <;> rfl
      change (A₀ (Pi.single σ 1), A₁ (Pi.single σ 1)) = _
      rw [hA0, hA_snd, hsum_prod, Prod.mk_add_mk, add_zero, zero_add]
    rw [hA1, map_add, map_sum] at h1
    rw [← hφ1, ← h1]
    congr 1
    rw [← Fintype.sum_prod_type (f := fun xy : Option C × Option C ↦
      if HasAdj σ xy.1 xy.2 then α xy.1 xy.2 else 0)]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    split_ifs <;> simp [α]
  refine ⟨Real.exp (1 + α₀), Matrix.of (fun x y ↦ Real.exp (-α x y)),
    Real.exp_pos _, fun x y ↦ Real.exp_pos _, fun σ ↦ ?_⟩
  have hp_eq : p σ = Real.exp (-1 - α₀ -
      ∑ x : Option C, ∑ y : Option C, if HasAdj σ x y then α x y else 0) := by
    have hl := hlog_eq σ
    have harg : (-1 - α₀ -
        ∑ x : Option C, ∑ y : Option C, if HasAdj σ x y then α x y else 0) =
        Real.log (p σ) := by linarith
    rw [harg, Real.exp_log (hp_pos σ)]
  change p σ = _
  rw [hp_eq, sum_hasAdj_indicator_eq α σ, rawWalkWeight_def]
  simp only [Matrix.of_apply, sub_eq_add_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_sum,
    Finset.sum_neg_distrib]
  congr 1
  ring

end MaxEntropyCore

section InducedOperators

variable {C : Type*}

private noncomputable def mkBallotDist [Fintype C] [Nonempty C]
    (p : NonemptyBallot C → ℝ) : BallotDist C := by
  classical
  exact if h : (∀ σ, 0 ≤ p σ) ∧ ∑ σ : NonemptyBallot C, p σ = 1 then
    PMF.ofFintype (fun σ ↦ ENNReal.ofReal (p σ))
      (by rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ h.1 σ), h.2, ENNReal.ofReal_one])
  else @PMF.uniformFintype (NonemptyBallot C) _ instNonemptyBallot

private lemma mkBallotDist_toReal [Fintype C] [Nonempty C]
    {p : NonemptyBallot C → ℝ} (hnn : ∀ σ, 0 ≤ p σ)
    (hsum : ∑ σ : NonemptyBallot C, p σ = 1) (σ : NonemptyBallot C) :
    (mkBallotDist p σ).toReal = p σ := by
  classical
  unfold mkBallotDist
  rw [dite_eq_left_of_eq_true (eq_true ⟨hnn, hsum⟩), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (hnn σ)]

private lemma mkBallotDist_toReal_of_zero [Fintype C] [Nonempty C]
    {p : NonemptyBallot C → ℝ} (hnn : ∀ σ, 0 ≤ p σ) {τ : NonemptyBallot C}
    (hτ : (mkBallotDist p τ).toReal = 0) (σ : NonemptyBallot C) :
    (mkBallotDist p σ).toReal = p σ := by
  classical
  by_cases hsum : ∑ μ : NonemptyBallot C, p μ = 1
  · exact mkBallotDist_toReal hnn hsum σ
  · exfalso
    have hnot : ¬ ((∀ μ, 0 ≤ p μ) ∧ ∑ μ : NonemptyBallot C, p μ = 1) := fun h ↦ hsum h.2
    have hval : (mkBallotDist p τ).toReal =
        ((Fintype.card (NonemptyBallot C) : ℝ≥0∞)⁻¹).toReal := by
      unfold mkBallotDist
      rw [dite_eq_right_of_eq_false (eq_false hnot), PMF.uniformFintype_apply]
    rw [hτ, ENNReal.toReal_inv, ENNReal.toReal_natCast, eq_comm, inv_eq_zero,
      Nat.cast_eq_zero] at hval
    exact @Fintype.card_ne_zero (NonemptyBallot C) _ instNonemptyBallot hval

/-- The induced ballot distribution `f_R(M) ∈ Δ(ℬ)` for generation rule `R` and matrix `M`. -/
noncomputable def genBallotDist [Fintype C] [DecidableEq C] [Nonempty C]
    (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) : BallotDist C :=
  match R with
  | .reject => mkBallotDist (rejectBallotProb M)
  | .terminate => mkBallotDist (terminateBallotProb M)
  | .keepFirst => mkBallotDist (keepFirstBallotProb M)
  | .lerw => mkBallotDist (lerwBallotProb M)
  | .sarw => mkBallotDist (sarwBallotProb M)
  | .maxEntropy => maxEntropyDist M

lemma genBallotDist_reject_toReal [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y) (htwo : IsTwoSided M)
    (σ : NonemptyBallot C) : (genBallotDist .reject M σ).toReal = rejectBallotProb M σ :=
  mkBallotDist_toReal (rejectBallotProb_nonneg hM) (sum_rejectBallotProb_eq_one hM htwo) σ

lemma genBallotDist_reject_toReal_of_sum_eq_one [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y)
    (hsum : ∑ τ : NonemptyBallot C, rejectBallotProb M τ = 1) (σ : NonemptyBallot C) :
    (genBallotDist .reject M σ).toReal = rejectBallotProb M σ :=
  mkBallotDist_toReal (rejectBallotProb_nonneg hM) hsum σ

lemma genBallotDist_terminate_toReal [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hstar : M none none = 0) (σ : NonemptyBallot C) :
    (genBallotDist .terminate M σ).toReal = terminateBallotProb M σ :=
  mkBallotDist_toReal (terminateBallotProb_nonneg hstoch.1)
    (sum_terminateBallotProb_eq_one hstoch htwo hstar) σ

/-- Evaluation of `genBallotDist .terminate M` when `terminateBallotProb M` sums to `1`. -/
lemma genBallotDist_terminate_toReal_of_sum_eq_one [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y)
    (hsum : ∑ τ : NonemptyBallot C, terminateBallotProb M τ = 1) (σ : NonemptyBallot C) :
    (genBallotDist .terminate M σ).toReal = terminateBallotProb M σ :=
  mkBallotDist_toReal (terminateBallotProb_nonneg hM) hsum σ

/-- Evaluation of `genBallotDist .terminate M` whenever it vanishes at some ballot `τ`. -/
lemma genBallotDist_terminate_toReal_of_zero [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y) {τ : NonemptyBallot C}
    (hτ : (genBallotDist .terminate M τ).toReal = 0) (σ : NonemptyBallot C) :
    (genBallotDist .terminate M σ).toReal = terminateBallotProb M σ :=
  mkBallotDist_toReal_of_zero (terminateBallotProb_nonneg hM) hτ σ

lemma genBallotDist_keepFirst_toReal [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hstar : M none none = 0) (σ : NonemptyBallot C) :
    (genBallotDist .keepFirst M σ).toReal = keepFirstBallotProb M σ :=
  mkBallotDist_toReal (keepFirstBallotProb_nonneg hstoch.1)
    (sum_keepFirstBallotProb_eq_one hstoch htwo hstar) σ

/-- Evaluation of `genBallotDist .keepFirst M` when `keepFirstBallotProb M` sums to `1`. -/
lemma genBallotDist_keepFirst_toReal_of_sum_eq_one [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y)
    (hsum : ∑ τ : NonemptyBallot C, keepFirstBallotProb M τ = 1) (σ : NonemptyBallot C) :
    (genBallotDist .keepFirst M σ).toReal = keepFirstBallotProb M σ :=
  mkBallotDist_toReal (keepFirstBallotProb_nonneg hM) hsum σ

/-- Evaluation of `genBallotDist .keepFirst M` whenever it vanishes at some ballot `τ`. -/
lemma genBallotDist_keepFirst_toReal_of_zero [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y) {τ : NonemptyBallot C}
    (hτ : (genBallotDist .keepFirst M τ).toReal = 0) (σ : NonemptyBallot C) :
    (genBallotDist .keepFirst M σ).toReal = keepFirstBallotProb M σ :=
  mkBallotDist_toReal_of_zero (keepFirstBallotProb_nonneg hM) hτ σ

lemma genBallotDist_lerw_toReal [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hstar : M none none = 0) (σ : NonemptyBallot C) :
    (genBallotDist .lerw M σ).toReal = lerwBallotProb M σ :=
  mkBallotDist_toReal (lerwBallotProb_nonneg hstoch.1)
    (sum_lerwBallotProb_eq_one hstoch htwo hstar) σ

/-- Evaluation of `genBallotDist .lerw M` when `lerwBallotProb M` sums to `1`. -/
lemma genBallotDist_lerw_toReal_of_sum_eq_one [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y)
    (hsum : ∑ τ : NonemptyBallot C, lerwBallotProb M τ = 1) (σ : NonemptyBallot C) :
    (genBallotDist .lerw M σ).toReal = lerwBallotProb M σ :=
  mkBallotDist_toReal (lerwBallotProb_nonneg hM) hsum σ

/-- Evaluation of `genBallotDist .lerw M` whenever it vanishes at some ballot `τ`. -/
lemma genBallotDist_lerw_toReal_of_zero [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y) {τ : NonemptyBallot C}
    (hτ : (genBallotDist .lerw M τ).toReal = 0) (σ : NonemptyBallot C) :
    (genBallotDist .lerw M σ).toReal = lerwBallotProb M σ :=
  mkBallotDist_toReal_of_zero (lerwBallotProb_nonneg hM) hτ σ

lemma genBallotDist_sarw_toReal [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (σ : NonemptyBallot C) :
    (genBallotDist .sarw M σ).toReal = sarwBallotProb M σ :=
  mkBallotDist_toReal (sarwBallotProb_nonneg hstoch.1) (sum_sarwBallotProb_eq_one hstoch hstar) σ

@[simp]
lemma genBallotDist_maxEntropy [Fintype C] [DecidableEq C] [Nonempty C]
    (M : Matrix (Option C) (Option C) ℝ) : genBallotDist .maxEntropy M = maxEntropyDist M := by
  unfold genBallotDist; rfl

/-- The weight of any raw walk `w₀` is at most the total weight of its fiber `φ⁻¹(φ w₀)` under
any row-stochastic matrix `M`. -/
lemma rawWalkWeight_le_tsum_fiber [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (φ : RawWalk C → NonemptyBallot C) (w₀ : RawWalk C) :
    rawWalkWeight M w₀ ≤ ∑' w : RawWalk C, if φ w = φ w₀ then rawWalkWeight M w else 0 := by
  have hsum := summable_rawWalkWeight_fiber_of_stochastic hstoch φ (φ w₀)
  have hterm : (if φ w₀ = φ w₀ then rawWalkWeight M w₀ else 0) = rawWalkWeight M w₀ :=
    ite_eq_left rfl
  rw [← hterm]
  exact hsum.le_tsum w₀ fun w _ ↦ by
    split_ifs <;> [exact rawWalkWeight_nonneg hstoch.1 w; exact le_rfl]

private lemma pos_of_fiber_bullet [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (φ : RawWalk C → NonemptyBallot C) (i : C)
    (hφ : φ (rawWalkOfBallot (bulletBallot i)) = bulletBallot i) :
    0 < ∑' w : RawWalk C, if φ w = bulletBallot i then rawWalkWeight M w else 0 := by
  have htwo' := (isTwoSided_iff M).mp htwo
  have hw : 0 < rawWalkWeight M (rawWalkOfBallot (bulletBallot i)) := by
    rw [rawWalkWeight_bulletBallot]; exact mul_pos (htwo'.1 i) (htwo'.2 i)
  have hle := rawWalkWeight_le_tsum_fiber hstoch φ (rawWalkOfBallot (bulletBallot i))
  rw [hφ] at hle; exact lt_of_lt_of_le hw hle

/-- For every non-`maxEntropy` rule and every row-stochastic two-sided matrix with
`M none none = 0`, `genBallotDist R M` satisfies `HasPositiveMentions`. -/
theorem hasPositiveMentions_genBallotDist [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : R ≠ .maxEntropy)
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hstar : M none none = 0) :
    HasPositiveMentions (genBallotDist R M) := by
  rw [hasPositiveMentions_iff]
  intro i
  have htwo' := (isTwoSided_iff M).mp htwo
  have hbullet_pos : 0 < (genBallotDist R M (bulletBallot i)).toReal := by
    cases R with
    | maxEntropy => exact absurd rfl hR
    | reject =>
      rw [genBallotDist_reject_toReal hstoch.1 htwo, rejectBallotProb_def,
        rawWalkWeight_bulletBallot]
      exact div_pos (mul_pos (htwo'.1 i) (htwo'.2 i)) (validBallotSum_pos hstoch.1 htwo)
    | terminate =>
      rw [genBallotDist_terminate_toReal hstoch htwo hstar, terminateBallotProb_def]
      exact pos_of_fiber_bullet hstoch htwo terminateWalk i
        (by ext1; simp [terminatePrefix_def, bulletBallot_val])
    | keepFirst =>
      rw [genBallotDist_keepFirst_toReal hstoch htwo hstar, keepFirstBallotProb_def]
      exact pos_of_fiber_bullet hstoch htwo keepFirstWalk i
        (by ext1; simp [keepFirstList_def, bulletBallot_val])
    | lerw =>
      rw [genBallotDist_lerw_toReal hstoch htwo hstar, lerwBallotProb_def]
      exact pos_of_fiber_bullet hstoch htwo lerwWalk i
        (by ext1; simp [bulletBallot_val])
    | sarw =>
      rw [genBallotDist_sarw_toReal hstoch hstar]
      have hrow0 := hstoch.2 none; rw [Fintype.sum_option, hstar, zero_add] at hrow0
      have hm0 : sarwAvailMass M none ∅ = 1 := by simp [sarwAvailMass_def, hstar, hrow0]
      have hm1 : 0 < sarwAvailMass M (some i) (insert i ∅) := by
        rw [sarwAvailMass_def]
        have hnn : 0 ≤ ∑ c ∈ Finset.univ \ insert i ∅, M (some i) (some c) :=
          Finset.sum_nonneg fun c _ ↦ hstoch.1 (some i) (some c)
        linarith [htwo'.2 i]
      simp only [sarwBallotProb_def, bulletBallot_val, sarwAux_cons, sarwAux_nil,
        Finset.notMem_empty, ↓reduceIte, hm0, div_one, hm1.ne']
      exact mul_pos (htwo'.1 i) (div_pos (htwo'.2 i) hm1)
  rw [distMentionFreq_def]
  refine lt_of_lt_of_le hbullet_pos ?_
  have hterm : (if i ∈ (bulletBallot i).1 then (genBallotDist R M (bulletBallot i)).toReal else 0) =
      (genBallotDist R M (bulletBallot i)).toReal := by simp [bulletBallot_val]
  rw [← hterm]
  exact Finset.single_le_sum
    (f := fun σ : NonemptyBallot C ↦ if i ∈ σ.1 then (genBallotDist R M σ).toReal else 0)
    (fun σ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (Finset.mem_univ (bulletBallot i))

/-- The succession-matrix iteration operator `Φ_R = g ∘ f_R`. -/
noncomputable def iterateSuccession [Fintype C] [DecidableEq C] [Nonempty C]
    (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) :
    Matrix (Option C) (Option C) ℝ :=
  distSuccessionMatrix (genBallotDist R M)

/-- Definitional unfolding of `iterateSuccession`. -/
lemma iterateSuccession_def [Fintype C] [DecidableEq C] [Nonempty C]
    (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) :
    iterateSuccession R M = distSuccessionMatrix (genBallotDist R M) := by
  unfold iterateSuccession; rfl

/-- When `maxEntropyFeasible M` is nonempty, `Φ_maxEntropy` fixes `M`. -/
lemma iterateSuccession_maxEntropy [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hne : (maxEntropyFeasible M).Nonempty) :
    iterateSuccession .maxEntropy M = M := by
  rw [iterateSuccession_def, genBallotDist_maxEntropy]; exact (maxEntropyDist_mem hne).2

end InducedOperators

end Papers.arxiv_2610_33035

end
