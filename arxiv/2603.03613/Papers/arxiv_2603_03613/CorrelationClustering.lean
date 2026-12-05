module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Sroka, "Empirical Evaluation of No
   Free Lunch Violations in Permutation-Based Optimization", arXiv:2603.03613 (v1),
   https://arxiv.org/abs/2603.03613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03613.SearchFramework
public import PaperLib.Statistics.Multivariate.PCA
public import PaperLib.Statistics.Clustering.SingleLinkage
public import PaperLib.Statistics.Clustering.Standardization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pairwise Algorithm Correlations, $S_4$-Equivariance, and Hierarchical Clustering

Formalization of Section 5 and Figures 2–3 (`probaf.pdf` and `WydajnoscAlgoFcja1.pdf`) of Grzegorz
Sroka, *Empirical Evaluation of No Free Lunch Violations in Permutation-Based Optimization*
(`arXiv:2603.03613v1`), proved under standard Lean axioms:

- **Pairwise Pearson correlation matrix (`algoCorrMatrix`)**: built directly from
  `ProbabilityTheory.empiricalCorrelation` applied to the 24 normalized performance profiles
  `perfProfile i j = efficiencyScore i j`. Every algorithm's integer score vector
  `j ↦ 4 - stepCount i j` sums to `34` and has squared centered norm `4 * 71 = 284`, reducing
  every entry `algoCorrMatrix i j` to an exact rational `algoCorrNum i j / 71` with numerator in
  `{71, 67, 63, 55, 51, 39, 31, 27, 23, 19, 15, 11, 7}` (proving symmetry, unit diagonal, all
  highlighted pairs in Section 5, and the complete first row of Figure 2).
- **$S_4$-equivariance and identical row multisets**: transitive right $S_4$-action `algoAct` on
  `Fin 24` paired with `prepAct` on `Fin 16`, proving `stepCount_equivariant` and
  `efficiencyScore_equivariant` and deducing via
  `ProbabilityTheory.empiricalCorrelation_multiset_eq_of_equivariant` that all 24 rows of
  `algoCorrMatrix` and `efficiencyScore` share identical multisets
  (`algoCorrMatrix_row_multiset_eq`, `efficiencyScore_row_multiset_eq`).
- **Row-mean-centered performance and single-linkage clustering**: `rowCenteredPerf` via
  `ProbabilityTheory.centerVec`, vanishing identically on $f_1$ and $f_{16}$ and summing to zero on
  every function; `algoProfileVec` in `EuclideanSpace ℝ (Fin 16)` with exact squared Euclidean
  dissimilarity `dist (algoProfileVec i₁) (algoProfileVec i₂) ^ 2 = algoSqDistNum i₁ i₂ / 9`; and
  multi-scale single-linkage clustering (`ProbabilityTheory.singleLinkPartition`,
  `ProbabilityTheory.singleLinkCount`) across thresholds `δ = 0` (`24` clusters), `δ = 1 / 2` (`12`
  adjacent-transposition pairs), `δ = 2 / 3` (`4` first-coordinate clusters separating `a₁, a₂, a₃`
  from `a₂₄`), and `δ = 3` (`1` merged cluster).

## Main declarations

- `Papers.arxiv_2603_03613.perfProfile`, `Papers.arxiv_2603_03613.algoCorrMatrix`
- `Papers.arxiv_2603_03613.rawPerfInt`, `Papers.arxiv_2603_03613.algoCorrNum`
- `Papers.arxiv_2603_03613.sum_rawPerf_eq_thirtyFour`,
  `Papers.arxiv_2603_03613.sum_sq_centeredPerf_eq`,
  `Papers.arxiv_2603_03613.algoCorrMatrix_eq_int_div_71`,
  `Papers.arxiv_2603_03613.algoCorrMatrix_isSymm`,
  `Papers.arxiv_2603_03613.algoCorrMatrix_diag`,
  `Papers.arxiv_2603_03613.algoCorrMatrix_witnesses`,
  `Papers.arxiv_2603_03613.algoCorrMatrix_first_row`
- `Papers.arxiv_2603_03613.algoAct`, `Papers.arxiv_2603_03613.prepAct`,
  `Papers.arxiv_2603_03613.stepCount_equivariant`,
  `Papers.arxiv_2603_03613.efficiencyScore_equivariant`,
  `Papers.arxiv_2603_03613.algoCorrMatrix_row_multiset_eq`,
  `Papers.arxiv_2603_03613.efficiencyScore_row_multiset_eq`
- `Papers.arxiv_2603_03613.rowCenteredPerf`, `Papers.arxiv_2603_03613.algoProfileVec`,
  `Papers.arxiv_2603_03613.algoProfileDist`, `Papers.arxiv_2603_03613.algoSqDistNum`,
  `Papers.arxiv_2603_03613.sq_algoProfileDist_eq_int_div`,
  `Papers.arxiv_2603_03613.isClusterPartition_algoSingleLink`,
  `Papers.arxiv_2603_03613.algoSingleLink_scales`

## Source correspondence

Anchored to `NFLTG.Sroka_03.03.2026r..tex`: Section 5 (`fig:2`,
`fig:3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03613

/-! ### Section 5.1: Pairwise Pearson Correlation Matrix (Figure 2) -/

section CorrelationMatrix

/-- Normalized performance profile $j \mapsto E_{a_{i+1}, f_{j+1}}$ of algorithm $a_{i+1}$
(`i : Fin 24`) across the 16 binary test functions $f_1, \dots, f_{16}$. -/
noncomputable def perfProfile (i : Fin 24) (j : Fin 16) : ℝ :=
  efficiencyScore i j

/-- Unfolding of `perfProfile`. -/
theorem perfProfile_def (i : Fin 24) :
    perfProfile i = fun j ↦ efficiencyScore i j := rfl

/-- Pointwise evaluation of `perfProfile`. -/
@[simp, grind =]
theorem perfProfile_apply (i : Fin 24) (j : Fin 16) :
    perfProfile i j = efficiencyScore i j := rfl

/-- Pairwise Pearson correlation matrix $R_{i, j} = \rho(E_{a_{i+1}, \cdot}, E_{a_{j+1}, \cdot})$
between the 24 permutation algorithms (Figure 2, `probaf.pdf`). -/
noncomputable def algoCorrMatrix : Matrix (Fin 24) (Fin 24) ℝ :=
  Matrix.of fun i j ↦ ProbabilityTheory.empiricalCorrelation (perfProfile i) (perfProfile j)

/-- Unfolding of `algoCorrMatrix`. -/
theorem algoCorrMatrix_def :
    algoCorrMatrix = Matrix.of fun i j ↦
      ProbabilityTheory.empiricalCorrelation (perfProfile i) (perfProfile j) := rfl

/-- Entrywise evaluation of `algoCorrMatrix`. -/
@[simp, grind =]
theorem algoCorrMatrix_apply (i j : Fin 24) :
    algoCorrMatrix i j =
      ProbabilityTheory.empiricalCorrelation (perfProfile i) (perfProfile j) := rfl

/-- Integer numerator `4 - s_{i, j} ∈ {0, 1, 2, 3}` of the normalized efficiency score for
algorithm $a_{i+1}$ on preparation function $f_{j+1}$. -/
def rawPerfInt (i : Fin 24) (j : Fin 16) : ℤ :=
  (4 : ℤ) - (Optimization.firstHitStep (prepFun j ∘ permAlgo i) 0 : ℤ)

/-- Unfolding of `rawPerfInt`. -/
theorem rawPerfInt_def (i : Fin 24) (j : Fin 16) :
    rawPerfInt i j =
      (4 : ℤ) - (Optimization.firstHitStep (prepFun j ∘ permAlgo i) 0 : ℤ) := rfl

/-- Bridge equating `rawPerfInt i j` with `(4 : ℤ) - (stepCount i j : ℤ)`. -/
@[simp, grind =]
theorem rawPerfInt_eq (i : Fin 24) (j : Fin 16) :
    rawPerfInt i j = (4 : ℤ) - (stepCount i j : ℤ) := by
  rw [rawPerfInt_def, stepCount_eq_firstHitStep]

/-- Real-cast bridge equating `(rawPerfInt i j : ℝ)` with `(4 : ℝ) - (stepCount i j : ℝ)`. -/
theorem rawPerfInt_cast_real (i : Fin 24) (j : Fin 16) :
    (rawPerfInt i j : ℝ) = (4 : ℝ) - (stepCount i j : ℝ) := by
  rw [rawPerfInt_eq]
  push_cast
  rfl

/-- Exact integer correlation numerator `(16 * ∑ j, (4 - s_{i, j})(4 - s_{k, j}) - 34^2) / 4`
between algorithms $a_{i+1}$ and $a_{k+1}$. -/
def algoCorrNum (i k : Fin 24) : ℤ :=
  (16 * (∑ j : Fin 16, rawPerfInt i j * rawPerfInt k j) - 34 * 34) / 4

/-- Unfolding of `algoCorrNum`. -/
theorem algoCorrNum_def (i k : Fin 24) :
    algoCorrNum i k =
      (16 * (∑ j : Fin 16, rawPerfInt i j * rawPerfInt k j) - 34 * 34) / 4 := rfl

private def rawPerfTable : List (List ℤ) :=
  (List.finRange 24).map fun i ↦ (List.finRange 16).map fun j ↦ rawPerfInt i j

private def rawPerfFast (i : Fin 24) (j : Fin 16) : ℤ :=
  (rawPerfTable.getD i.1 []).getD j.1 0

private theorem rawPerfInt_eq_fast (i : Fin 24) (j : Fin 16) :
    rawPerfInt i j = rawPerfFast i j := by
  decide +revert

private theorem algoCorrNum_eq_fast (i k : Fin 24) :
    algoCorrNum i k =
      (16 * (∑ j : Fin 16, rawPerfFast i j * rawPerfFast k j) - 34 * 34) / 4 := by
  simp_rw [algoCorrNum_def, rawPerfInt_eq_fast]

private theorem sum_rawPerfInt_eq (i : Fin 24) :
    ∑ j : Fin 16, rawPerfInt i j = 34 := by
  simp_rw [rawPerfInt_eq_fast]
  decide +revert

/-- Every algorithm's integer performance vector `j ↦ 4 - stepCount i j` sums to `34`. -/
theorem sum_rawPerf_eq_thirtyFour (i : Fin 24) :
    ∑ j : Fin 16, ((4 : ℤ) - (stepCount i j : ℤ)) = 34 := by
  simp_rw [← rawPerfInt_eq]
  exact sum_rawPerfInt_eq i

private theorem sum_sq_centeredPerfInt_eq (i : Fin 24) :
    (∑ j : Fin 16, (16 * rawPerfInt i j - 34) ^ 2 = 64 * 71) ∧
      (16 * (∑ j : Fin 16, rawPerfInt i j ^ 2) - 34 ^ 2 = 4 * 71) := by
  simp_rw [rawPerfInt_eq_fast]
  decide +revert

/-- Centered integer performance identity: for every algorithm $a_{i+1}$, the numerator vector
`j ↦ 16 * (4 - stepCount i j) - 34` has squared sum `64 * 71`, and the rescaled centered norm
`16 * ∑ j, (4 - stepCount i j)^2 - 34^2` equals `4 * 71 = 284`. -/
theorem sum_sq_centeredPerf_eq (i : Fin 24) :
    (∑ j : Fin 16, (16 * ((4 : ℤ) - (stepCount i j : ℤ)) - 34) ^ 2 = 64 * 71) ∧
      (16 * (∑ j : Fin 16, ((4 : ℤ) - (stepCount i j : ℤ)) ^ 2) - 34 ^ 2 = 4 * 71) := by
  simp_rw [← rawPerfInt_eq]
  exact sum_sq_centeredPerfInt_eq i

/-- Real-valued centered norm identity: `16 * ∑ j, centerVec (j ↦ 4 - stepCount i j) j ^ 2 = 284`
(`= 4 * 71`) for every algorithm $a_{i+1}$. -/
theorem sum_sq_centerVec_rawPerf_eq (i : Fin 24) :
    (16 : ℝ) * ∑ j : Fin 16,
      ProbabilityTheory.centerVec (fun k : Fin 16 ↦ (4 : ℝ) - (stepCount i k : ℝ)) j ^ 2 =
      284 := by
  have hsum : ∑ k : Fin 16, (rawPerfInt i k : ℝ) = 34 := by
    have h := congrArg (Int.cast (R := ℝ)) (sum_rawPerfInt_eq i)
    push_cast at h
    exact h
  have hmean : ProbabilityTheory.sampleMean (fun k : Fin 16 ↦ (4 : ℝ) - (stepCount i k : ℝ)) =
      34 / 16 := by
    simp_rw [← rawPerfInt_cast_real]
    rw [ProbabilityTheory.sampleMean_apply, hsum, Fintype.card_fin]
    norm_num
  have hsq : ∑ j : Fin 16,
      ProbabilityTheory.centerVec (fun k : Fin 16 ↦ (4 : ℝ) - (stepCount i k : ℝ)) j ^ 2 =
      ((∑ j : Fin 16, (16 * rawPerfInt i j - 34) ^ 2 : ℤ) : ℝ) / 256 := by
    have hpt : ∀ j : Fin 16,
        ProbabilityTheory.centerVec (fun k : Fin 16 ↦ (4 : ℝ) - (stepCount i k : ℝ)) j ^ 2 =
          (((16 * rawPerfInt i j - 34) ^ 2 : ℤ) : ℝ) / 256 := fun j ↦ by
      rw [ProbabilityTheory.centerVec_apply, hmean, ← rawPerfInt_cast_real]
      push_cast
      ring
    simp_rw [hpt, ← Finset.sum_div]
    push_cast
    rfl
  rw [hsq, (sum_sq_centeredPerfInt_eq i).1]
  norm_num

private theorem centered_inner_eq_64_mul (i k : Fin 24) :
    ∑ j : Fin 16,
      (16 * rawPerfInt i j - 34) * (16 * rawPerfInt k j - 34) = 64 * algoCorrNum i k := by
  simp_rw [algoCorrNum_eq_fast, rawPerfInt_eq_fast]
  decide +revert

/-- Exact divisibility by `4` of the rescaled integer inner product
`16 * ∑ j, (4 - stepCount i j)(4 - stepCount k j) - 34^2`. -/
theorem centered_inner_div_four_eq (i k : Fin 24) :
    16 * (∑ j : Fin 16, ((4 : ℤ) - (stepCount i j : ℤ)) * ((4 : ℤ) - (stepCount k j : ℤ))) -
      34 * 34 = 4 * algoCorrNum i k := by
  simp_rw [← rawPerfInt_eq, algoCorrNum_eq_fast, rawPerfInt_eq_fast]
  decide +revert

private theorem algoCorrNum_diag (i : Fin 24) : algoCorrNum i i = 71 := by
  simp_rw [algoCorrNum_eq_fast]
  decide +revert

/-- Every entry of `algoCorrMatrix` is an exact rational `algoCorrNum i j / 71`, where
`algoCorrNum i j` is the centered integer inner product divided by `4`. -/
theorem algoCorrMatrix_eq_int_div_71 (i j : Fin 24) :
    algoCorrMatrix i j = (algoCorrNum i j : ℝ) / 71 := by
  let x : Fin 24 → Fin 16 → ℝ := fun r k ↦ (rawPerfInt r k : ℝ)
  have hprof : ∀ r : Fin 24, perfProfile r = fun k ↦ (1 / 3 : ℝ) * x r k := fun r ↦ by
    ext k
    rw [perfProfile_apply, efficiencyScore_eq, ← rawPerfInt_cast_real]
    dsimp only [x]
    ring
  rw [algoCorrMatrix_apply, hprof i, hprof j,
    ProbabilityTheory.empiricalCorrelation_const_mul_pos_left (by norm_num),
    ProbabilityTheory.empiricalCorrelation_const_mul_pos_right (by norm_num),
    ProbabilityTheory.empiricalCorrelation_def]
  have hcov : ∀ a b : Fin 24,
      ProbabilityTheory.sampleCovariance (x a) (x b) = (algoCorrNum a b : ℝ) / 64 := by
    intro a b
    have hsum_a : ∑ k : Fin 16, x a k = 34 := by
      have h := congrArg (Int.cast (R := ℝ)) (sum_rawPerfInt_eq a)
      push_cast at h
      exact h
    have hsum_b : ∑ k : Fin 16, x b k = 34 := by
      have h := congrArg (Int.cast (R := ℝ)) (sum_rawPerfInt_eq b)
      push_cast at h
      exact h
    have hmean_a : ProbabilityTheory.sampleMean (x a) = 34 / 16 := by
      rw [ProbabilityTheory.sampleMean_apply, hsum_a, Fintype.card_fin]
      norm_num
    have hmean_b : ProbabilityTheory.sampleMean (x b) = 34 / 16 := by
      rw [ProbabilityTheory.sampleMean_apply, hsum_b, Fintype.card_fin]
      norm_num
    rw [ProbabilityTheory.sampleCovariance_eq_sum_centerVec, Fintype.card_fin]
    have hterm : ∀ k : Fin 16,
        ProbabilityTheory.centerVec (x a) k * ProbabilityTheory.centerVec (x b) k =
          (((16 * rawPerfInt a k - 34) * (16 * rawPerfInt b k - 34) : ℤ) : ℝ) / 256 :=
      fun k ↦ by
        rw [ProbabilityTheory.centerVec_apply, ProbabilityTheory.centerVec_apply, hmean_a, hmean_b]
        dsimp only [x]
        push_cast
        ring
    simp_rw [hterm, ← Finset.sum_div]
    have hdot : (∑ k : Fin 16,
        (((16 * rawPerfInt a k - 34) * (16 * rawPerfInt b k - 34) : ℤ) : ℝ)) =
        ((64 * algoCorrNum a b : ℤ) : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) (centered_inner_eq_64_mul a b)
      push_cast at h ⊢
      exact h
    rw [hdot]
    push_cast
    ring
  have hvar : ∀ a : Fin 24, ProbabilityTheory.sampleVariance (x a) = 71 / 64 := fun a ↦ by
    rw [← ProbabilityTheory.sampleCovariance_self, hcov a a, algoCorrNum_diag a]
    norm_num
  have hstd : ProbabilityTheory.sampleStdDev (x i) * ProbabilityTheory.sampleStdDev (x j) =
      71 / 64 := by
    rw [ProbabilityTheory.sampleStdDev_def, ProbabilityTheory.sampleStdDev_def,
      hvar i, hvar j, Real.mul_self_sqrt (by norm_num)]
  rw [hcov i j, hstd]
  ring

/-- Every numerator `algoCorrNum i j` lies in the 13-element set
`{71, 67, 63, 55, 51, 39, 31, 27, 23, 19, 15, 11, 7}` of Figure 2. -/
theorem algoCorrNum_mem_values (i j : Fin 24) :
    algoCorrNum i j ∈
      ({71, 67, 63, 55, 51, 39, 31, 27, 23, 19, 15, 11, 7} : Finset ℤ) := by
  simp_rw [algoCorrNum_eq_fast]
  decide +revert

/-- Symmetry of the pairwise algorithm correlation matrix `algoCorrMatrix`. -/
theorem algoCorrMatrix_isSymm : algoCorrMatrix.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, algoCorrMatrix_apply,
    ProbabilityTheory.empiricalCorrelation_comm]

/-- Unit diagonal of the pairwise algorithm correlation matrix: `algoCorrMatrix i i = 1`. -/
theorem algoCorrMatrix_diag (i : Fin 24) : algoCorrMatrix i i = 1 := by
  rw [algoCorrMatrix_eq_int_div_71, algoCorrNum_diag i]
  norm_num

/-- Verification of all pairwise correlation witnesses highlighted in Section 5 (`a₁` vs `a₂`,
`a₃` vs `a₇`, `a₁₂` vs `a₁₆`, `a₅` vs `a₉`, `a₁₀` vs `a₁₄`, and `a₁` vs `a₂₄`). -/
theorem algoCorrMatrix_witnesses :
    algoCorrMatrix 0 1 = 67 / 71 ∧
      algoCorrMatrix 2 6 = 39 / 71 ∧
      algoCorrMatrix 11 15 = 39 / 71 ∧
      algoCorrMatrix 4 8 = 15 / 71 ∧
      algoCorrMatrix 9 13 = 23 / 71 ∧
      algoCorrMatrix 0 23 = 7 / 71 := by
  have h01 : algoCorrNum 0 1 = 67 := by simp_rw [algoCorrNum_eq_fast]; decide
  have h26 : algoCorrNum 2 6 = 39 := by simp_rw [algoCorrNum_eq_fast]; decide
  have h1115 : algoCorrNum 11 15 = 39 := by simp_rw [algoCorrNum_eq_fast]; decide
  have h48 : algoCorrNum 4 8 = 15 := by simp_rw [algoCorrNum_eq_fast]; decide
  have h913 : algoCorrNum 9 13 = 23 := by simp_rw [algoCorrNum_eq_fast]; decide
  have h023 : algoCorrNum 0 23 = 7 := by simp_rw [algoCorrNum_eq_fast]; decide
  simp only [algoCorrMatrix_eq_int_div_71, h01, h26, h1115, h48, h913, h023]
  norm_num

/-- Complete first row of Figure 2 (`probaf.pdf`): `algoCorrMatrix 0 j * 71` across all 24
permutation algorithms. -/
theorem algoCorrMatrix_first_row (j : Fin 24) :
    algoCorrMatrix 0 j * 71 =
      (![71, 67, 63, 55, 55, 51, 55, 51, 39, 27, 31, 23,
         39, 31, 31, 19, 15, 11, 27, 23, 11, 19, 11, 7] : Fin 24 → ℝ) j := by
  have hrow : ∀ k : Fin 24, algoCorrNum 0 k =
      (![71, 67, 63, 55, 55, 51, 55, 51, 39, 27, 31, 23,
         39, 31, 31, 19, 15, 11, 27, 23, 11, 19, 11, 7] : Fin 24 → ℤ) k := by
    simp_rw [algoCorrNum_eq_fast]
    decide
  rw [algoCorrMatrix_eq_int_div_71, hrow j]
  fin_cases j <;> norm_num

end CorrelationMatrix

/-! ### Section 5.2: $S_4$-Equivariance and Identical Row Multisets -/

section EquivariantRowMultisets

/-- Transitive right $S_4$-action on the 24 permutation algorithms induced by
`permAlgo i ↦ σ⁻¹ * permAlgo i`. -/
noncomputable def algoAct (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 24) :=
  permAlgoEquiv.trans ((Equiv.mulLeft σ⁻¹).trans permAlgoEquiv.symm)

/-- Unfolding of `algoAct`. -/
theorem algoAct_def (σ : Equiv.Perm (Fin 4)) :
    algoAct σ = permAlgoEquiv.trans ((Equiv.mulLeft σ⁻¹).trans permAlgoEquiv.symm) := rfl

/-- Underlying permutation identity `permAlgo (algoAct σ i) = σ⁻¹ * permAlgo i`. -/
@[simp, grind =]
theorem permAlgo_algoAct (σ : Equiv.Perm (Fin 4)) (i : Fin 24) :
    permAlgo (algoAct σ i) = σ⁻¹ * permAlgo i := by
  rw [← permAlgoEquiv_apply, algoAct_def]
  simp

/-- Transitivity of `algoAct` on `Fin 24`: any algorithm $a_{i_1+1}$ is mapped to any $a_{i_2+1}$
by `σ = permAlgo i₁ * (permAlgo i₂)⁻¹`. -/
theorem algoAct_transitive (i₁ i₂ : Fin 24) :
    ∃ σ : Equiv.Perm (Fin 4), algoAct σ i₁ = i₂ := by
  refine ⟨permAlgo i₁ * (permAlgo i₂)⁻¹, ?_⟩
  apply permAlgo_injective
  rw [permAlgo_algoAct, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Induced $S_4$-action on the 16 binary preparation functions given by
`prepFun j ↦ prepFun j ∘ σ`. -/
def prepAct (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 16) :=
  let binaryPerm : Equiv.Perm (Fin 4 → Fin 2) :=
    { toFun := fun f x ↦ f (σ x)
      invFun := fun f x ↦ f (σ⁻¹ x)
      left_inv := fun f ↦ funext fun x ↦ by simp
      right_inv := fun f ↦ funext fun x ↦ by simp }
  prepFunEquiv.trans (binaryPerm.trans prepFunEquiv.symm)

/-- Unfolding of `prepAct`. -/
theorem prepAct_def (σ : Equiv.Perm (Fin 4)) :
    prepAct σ =
      prepFunEquiv.trans
        (({ toFun := fun f x ↦ f (σ x)
            invFun := fun f x ↦ f (σ⁻¹ x)
            left_inv := fun f ↦ funext fun x ↦ by simp
            right_inv := fun f ↦ funext fun x ↦ by simp } :
          Equiv.Perm (Fin 4 → Fin 2)).trans
          prepFunEquiv.symm) := rfl

/-- Pointwise evaluation `prepFun (prepAct σ j) = prepFun j ∘ σ`. -/
@[simp, grind =]
theorem prepFun_prepAct (σ : Equiv.Perm (Fin 4)) (j : Fin 16) :
    prepFun (prepAct σ j) = prepFun j ∘ σ := by
  rw [← prepFunEquiv_apply, prepAct_def]
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.apply_symm_apply, prepFunEquiv_apply]
  rfl

/-- $S_4$-equivariance of first-zero hitting steps:
`stepCount (algoAct σ i) (prepAct σ j) = stepCount i j`. -/
theorem stepCount_equivariant (σ : Equiv.Perm (Fin 4)) (i : Fin 24) (j : Fin 16) :
    stepCount (algoAct σ i) (prepAct σ j) = stepCount i j := by
  rw [stepCount_eq_firstHitStep, stepCount_eq_firstHitStep]
  have hcomp : prepFun (prepAct σ j) ∘ permAlgo (algoAct σ i) = prepFun j ∘ permAlgo i := by
    ext t
    simp
  rw [hcomp]

/-- $S_4$-equivariance of normalized efficiency scores:
`efficiencyScore (algoAct σ i) (prepAct σ j) = efficiencyScore i j`. -/
theorem efficiencyScore_equivariant (σ : Equiv.Perm (Fin 4)) (i : Fin 24) (j : Fin 16) :
    efficiencyScore (algoAct σ i) (prepAct σ j) = efficiencyScore i j := by
  rw [efficiencyScore_eq, efficiencyScore_eq, stepCount_equivariant]

/-- Every pair of algorithms `i₁, i₂ : Fin 24` has the exact same multiset of pairwise Pearson
correlation coefficients across the 24 algorithms (Section 5, explaining why `a₁₉, a₂₁, a₂₃` share
the exact sorted correlation distribution of `a₃, a₄`). -/
theorem algoCorrMatrix_row_multiset_eq (i₁ i₂ : Fin 24) :
    (Finset.univ.val.map fun j ↦ algoCorrMatrix i₁ j) =
      (Finset.univ.val.map fun j ↦ algoCorrMatrix i₂ j) := by
  obtain ⟨σ, rfl⟩ := algoAct_transitive i₁ i₂
  let X : Fin 16 → Fin 24 → ℝ := fun j i ↦ perfProfile i j
  have hX : ∀ (j : Fin 16) (i : Fin 24),
      X (prepAct σ j) (algoAct σ i) = X j i :=
    fun j i ↦ efficiencyScore_equivariant σ i j
  exact (ProbabilityTheory.empiricalCorrelation_multiset_eq_of_equivariant
    X (prepAct σ) (algoAct σ) hX i₁).symm

/-- Every pair of algorithms `i₁, i₂ : Fin 24` has the exact same multiset of normalized efficiency
scores across the 16 test functions (Section 5, explaining why `a₁₂` and `a₃` share the exact same
sorted efficiency profile). -/
theorem efficiencyScore_row_multiset_eq (i₁ i₂ : Fin 24) :
    (Finset.univ.val.map fun j ↦ efficiencyScore i₁ j) =
      (Finset.univ.val.map fun j ↦ efficiencyScore i₂ j) := by
  obtain ⟨σ, rfl⟩ := algoAct_transitive i₁ i₂
  have huniv : Finset.univ.val.map (prepAct σ) = (Finset.univ : Finset (Fin 16)).val :=
    congrArg Finset.val (Finset.map_univ_equiv (prepAct σ))
  conv_rhs => rw [← huniv, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  exact (efficiencyScore_equivariant σ i₁ j).symm

/-- Explicit Section 5 multiset witnesses: `a₁₉, a₂₁, a₂₃` match `a₃, a₄` in correlation row
multiset, and `a₁₂` matches `a₃` in efficiency-score multiset. -/
theorem section5_multiset_witnesses :
    (Finset.univ.val.map fun j ↦ algoCorrMatrix 18 j) =
      (Finset.univ.val.map fun j ↦ algoCorrMatrix 2 j) ∧
    (Finset.univ.val.map fun j ↦ algoCorrMatrix 20 j) =
      (Finset.univ.val.map fun j ↦ algoCorrMatrix 3 j) ∧
    (Finset.univ.val.map fun j ↦ algoCorrMatrix 22 j) =
      (Finset.univ.val.map fun j ↦ algoCorrMatrix 2 j) ∧
    (Finset.univ.val.map fun j ↦ efficiencyScore 11 j) =
      (Finset.univ.val.map fun j ↦ efficiencyScore 2 j) :=
  ⟨algoCorrMatrix_row_multiset_eq 18 2,
   algoCorrMatrix_row_multiset_eq 20 3,
   algoCorrMatrix_row_multiset_eq 22 2,
   efficiencyScore_row_multiset_eq 11 2⟩

end EquivariantRowMultisets

/-! ### Section 5.3: Row-Mean-Centered Performance and Single-Linkage Clustering (Figure 3) -/

section HierarchicalClustering

/-- Row-mean-centered normalized performance deviation
$E_{a_{i+1}, f_{j+1}} - \bar{E}_{\cdot, f_{j+1}}$ displayed in the heatmap of Figure 3
(`WydajnoscAlgoFcja1.pdf`). -/
noncomputable def rowCenteredPerf (j : Fin 16) (i : Fin 24) : ℝ :=
  ProbabilityTheory.centerVec (fun k : Fin 24 ↦ efficiencyScore k j) i

/-- Unfolding of `rowCenteredPerf`. -/
theorem rowCenteredPerf_def (j : Fin 16) :
    rowCenteredPerf j =
      ProbabilityTheory.centerVec (fun k : Fin 24 ↦ efficiencyScore k j) := rfl

/-- Pointwise evaluation of `rowCenteredPerf`. -/
@[simp, grind =]
theorem rowCenteredPerf_apply (j : Fin 16) (i : Fin 24) :
    rowCenteredPerf j i =
      ProbabilityTheory.centerVec (fun k : Fin 24 ↦ efficiencyScore k j) i := rfl

/-- On the constant-zero function $f_1$ (`j = 0`), every algorithm achieves efficiency `1`, so the
row-centered deviation vanishes identically. -/
theorem rowCenteredPerf_zero_eq_zero (i : Fin 24) : rowCenteredPerf 0 i = 0 := by
  have hconst : (fun k : Fin 24 ↦ efficiencyScore k 0) = fun _ ↦ (1 : ℝ) := by
    ext k
    exact (table3_table4_row_witnesses k).2.1
  rw [rowCenteredPerf_def, hconst, ProbabilityTheory.centerVec_const, Pi.zero_apply]

/-- On the constant-one function $f_{16}$ (`j = 15`), every algorithm achieves efficiency `0`, so
the row-centered deviation vanishes identically. -/
theorem rowCenteredPerf_fifteen_eq_zero (i : Fin 24) : rowCenteredPerf 15 i = 0 := by
  have hconst : (fun k : Fin 24 ↦ efficiencyScore k 15) = fun _ ↦ (0 : ℝ) := by
    ext k
    exact (table3_table4_row_witnesses k).2.2.2.1
  rw [rowCenteredPerf_def, hconst, ProbabilityTheory.centerVec_const, Pi.zero_apply]

/-- For every test function $f_{j+1}$, the row-centered performance deviations sum to zero across
all 24 algorithms. -/
theorem sum_rowCenteredPerf_eq_zero (j : Fin 16) :
    ∑ i : Fin 24, rowCenteredPerf j i = 0 :=
  ProbabilityTheory.sum_centerVec (fun k : Fin 24 ↦ efficiencyScore k j)

/-- Row-mean-centered performance vector of algorithm $a_{i+1}$ in `EuclideanSpace ℝ (Fin 16)`. -/
noncomputable def algoProfileVec (i : Fin 24) : EuclideanSpace ℝ (Fin 16) :=
  (WithLp.equiv 2 (Fin 16 → ℝ)).symm (fun j ↦ rowCenteredPerf j i)

/-- Unfolding of `algoProfileVec`. -/
theorem algoProfileVec_def (i : Fin 24) :
    algoProfileVec i = (WithLp.equiv 2 (Fin 16 → ℝ)).symm (fun j ↦ rowCenteredPerf j i) := rfl

/-- Coordinate evaluation of `algoProfileVec`. -/
@[simp, grind =]
theorem algoProfileVec_apply (i : Fin 24) (j : Fin 16) :
    algoProfileVec i j = rowCenteredPerf j i := rfl

/-- Euclidean profile dissimilarity between algorithms $a_{i_1+1}$ and $a_{i_2+1}$ on
row-mean-centered performance vectors. -/
noncomputable def algoProfileDist (i₁ i₂ : Fin 24) : ℝ :=
  dist (algoProfileVec i₁) (algoProfileVec i₂)

/-- Unfolding of `algoProfileDist`. -/
theorem algoProfileDist_def (i₁ i₂ : Fin 24) :
    algoProfileDist i₁ i₂ = dist (algoProfileVec i₁) (algoProfileVec i₂) := rfl

/-- Symmetry of `algoProfileDist`. -/
theorem algoProfileDist_symm (i₁ i₂ : Fin 24) :
    algoProfileDist i₁ i₂ = algoProfileDist i₂ i₁ :=
  dist_comm _ _

/-- Exact integer numerator `∑ j, (s_{i₂, j} - s_{i₁, j})^2` of
`9 * dist (algoProfileVec i₁) (algoProfileVec i₂) ^ 2`. -/
def algoSqDistNum (i₁ i₂ : Fin 24) : ℤ :=
  ∑ j : Fin 16, (rawPerfInt i₁ j - rawPerfInt i₂ j) ^ 2

/-- Unfolding of `algoSqDistNum`. -/
theorem algoSqDistNum_def (i₁ i₂ : Fin 24) :
    algoSqDistNum i₁ i₂ = ∑ j : Fin 16, (rawPerfInt i₁ j - rawPerfInt i₂ j) ^ 2 := rfl

/-- Step-count difference formula for `algoSqDistNum`. -/
theorem algoSqDistNum_eq_stepCount_diff (i₁ i₂ : Fin 24) :
    algoSqDistNum i₁ i₂ =
      ∑ j : Fin 16, ((stepCount i₂ j : ℤ) - (stepCount i₁ j : ℤ)) ^ 2 := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rawPerfInt_eq, rawPerfInt_eq]
  ring

private theorem algoSqDistNum_eq_fast (i₁ i₂ : Fin 24) :
    algoSqDistNum i₁ i₂ = ∑ j : Fin 16, (rawPerfFast i₁ j - rawPerfFast i₂ j) ^ 2 := by
  simp_rw [algoSqDistNum_def, rawPerfInt_eq_fast]

/-- Exact squared Euclidean distance formula
`dist (algoProfileVec i₁) (algoProfileVec i₂) ^ 2 = (algoSqDistNum i₁ i₂ : ℝ) / 9`. -/
theorem sq_algoProfileDist_eq_int_div (i₁ i₂ : Fin 24) :
    dist (algoProfileVec i₁) (algoProfileVec i₂) ^ 2 = (algoSqDistNum i₁ i₂ : ℝ) / 9 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [algoProfileVec_apply, Real.dist_eq, sq_abs]
  have hterm : ∀ j : Fin 16,
      (rowCenteredPerf j i₁ - rowCenteredPerf j i₂) ^ 2 =
        ((rawPerfInt i₁ j - rawPerfInt i₂ j : ℤ) : ℝ) ^ 2 / 9 := fun j ↦ by
    rw [rowCenteredPerf_apply, rowCenteredPerf_apply,
      ProbabilityTheory.centerVec_apply, ProbabilityTheory.centerVec_apply,
      sub_sub_sub_cancel_right, efficiencyScore_eq, efficiencyScore_eq,
      ← rawPerfInt_cast_real, ← rawPerfInt_cast_real]
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_div, algoSqDistNum_def]
  push_cast
  rfl

/-- Exact pairwise distance witnesses: `dist (a₁, a₂)^2 = 2 / 9`, `dist (a₁, a₃)^2 = 4 / 9`,
`dist (a₁, a₂₄)^2 = 32 / 9`, minimum nonzero squared distance `2 / 9`, and maximum squared
distance `32 / 9`. -/
theorem algoProfileDist_witnesses :
    dist (algoProfileVec 0) (algoProfileVec 1) ^ 2 = 2 / 9 ∧
      dist (algoProfileVec 0) (algoProfileVec 2) ^ 2 = 4 / 9 ∧
      dist (algoProfileVec 0) (algoProfileVec 23) ^ 2 = 32 / 9 ∧
      (∀ i₁ i₂ : Fin 24, i₁ ≠ i₂ → 2 / 9 ≤ dist (algoProfileVec i₁) (algoProfileVec i₂) ^ 2) ∧
      (∀ i₁ i₂ : Fin 24, dist (algoProfileVec i₁) (algoProfileVec i₂) ^ 2 ≤ 32 / 9) := by
  have h01 : algoSqDistNum 0 1 = 2 := by simp_rw [algoSqDistNum_eq_fast]; decide
  have h02 : algoSqDistNum 0 2 = 4 := by simp_rw [algoSqDistNum_eq_fast]; decide
  have h023 : algoSqDistNum 0 23 = 32 := by simp_rw [algoSqDistNum_eq_fast]; decide
  have hmin : ∀ i₁ i₂ : Fin 24, i₁ ≠ i₂ → 2 ≤ algoSqDistNum i₁ i₂ := by
    simp_rw [algoSqDistNum_eq_fast]; decide
  have hmax : ∀ i₁ i₂ : Fin 24, algoSqDistNum i₁ i₂ ≤ 32 := by
    simp_rw [algoSqDistNum_eq_fast]; decide
  refine ⟨?_, ?_, ?_, fun i₁ i₂ hne ↦ ?_, fun i₁ i₂ ↦ ?_⟩
  · rw [sq_algoProfileDist_eq_int_div, h01]; norm_num
  · rw [sq_algoProfileDist_eq_int_div, h02]; norm_num
  · rw [sq_algoProfileDist_eq_int_div, h023]; norm_num
  · rw [sq_algoProfileDist_eq_int_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmin i₁ i₂ hne) (by norm_num)
  · rw [sq_algoProfileDist_eq_int_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmax i₁ i₂) (by norm_num)

/-- At every threshold `δ : ℝ`, single-linkage clustering on `Finset.univ : Finset (Fin 24)`
under `algoProfileDist` forms a valid `ProbabilityTheory.IsClusterPartition`. -/
theorem isClusterPartition_algoSingleLink (δ : ℝ) :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin 24))
      (ProbabilityTheory.singleLinkPartition Finset.univ algoProfileDist δ) id :=
  ProbabilityTheory.isClusterPartition_singleLinkPartition fun x _ y _ ↦ algoProfileDist_symm x y

private lemma algoProfileDist_le_iff_sq_le {δ : ℝ} (hδ : 0 ≤ δ) (i₁ i₂ : Fin 24) :
    algoProfileDist i₁ i₂ ≤ δ ↔ (algoSqDistNum i₁ i₂ : ℝ) ≤ 9 * δ ^ 2 := by
  rw [algoProfileDist_def, ← sq_le_sq₀ dist_nonneg hδ, sq_algoProfileDist_eq_int_div,
    div_le_iff₀ (by norm_num)]
  ring_nf

private lemma algoSqDistNum_le_two_iff (i₁ i₂ : Fin 24) :
    algoSqDistNum i₁ i₂ ≤ 2 ↔ i₁.1 / 2 = i₂.1 / 2 := by
  simp_rw [algoSqDistNum_eq_fast]
  decide +revert

private lemma singleLinkStep_half_iff (i₁ i₂ : Fin 24) :
    ProbabilityTheory.SingleLinkStep Finset.univ algoProfileDist (1 / 2) i₁ i₂ ↔
      i₁.1 / 2 = i₂.1 / 2 := by
  rw [ProbabilityTheory.singleLinkStep_iff]
  have hle0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [Finset.mem_univ, true_and, algoProfileDist_le_iff_sq_le hle0]
  have hreal : (algoSqDistNum i₁ i₂ : ℝ) ≤ 9 * (1 / 2 : ℝ) ^ 2 ↔ algoSqDistNum i₁ i₂ ≤ 2 := by
    constructor
    · intro h
      have hlt : (algoSqDistNum i₁ i₂ : ℝ) < (3 : ℤ) := by norm_num at h ⊢; linarith
      exact Int.lt_add_one_iff.mp (Int.cast_lt.mp hlt)
    · intro h
      have hr : (algoSqDistNum i₁ i₂ : ℝ) ≤ 2 := by exact_mod_cast h
      norm_num
      linarith
  exact hreal.trans (algoSqDistNum_le_two_iff i₁ i₂)

private lemma singleLinkRel_half_iff (i₁ i₂ : Fin 24) :
    ProbabilityTheory.SingleLinkRel Finset.univ algoProfileDist (1 / 2) i₁ i₂ ↔
      i₁.1 / 2 = i₂.1 / 2 := by
  rw [ProbabilityTheory.singleLinkRel_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | @tail b c _ hbc ih => exact ih.trans ((singleLinkStep_half_iff b c).mp hbc)
  · intro h
    exact Relation.ReflTransGen.single ((singleLinkStep_half_iff i₁ i₂).mpr h)

private lemma singleLinkStep_twoThirds_iff (i₁ i₂ : Fin 24) :
    ProbabilityTheory.SingleLinkStep Finset.univ algoProfileDist (2 / 3) i₁ i₂ ↔
      algoSqDistNum i₁ i₂ ≤ 4 := by
  rw [ProbabilityTheory.singleLinkStep_iff]
  have hle0 : (0 : ℝ) ≤ 2 / 3 := by norm_num
  simp only [Finset.mem_univ, true_and, algoProfileDist_le_iff_sq_le hle0]
  have h9 : (9 : ℝ) * (2 / 3 : ℝ) ^ 2 = (4 : ℤ) := by norm_num
  rw [h9, Int.cast_le]

private def blockBase (a : Fin 24) : Fin 24 :=
  ⟨(a.1 / 6) * 6, by omega⟩

private def blockStep1 (a : Fin 24) : Fin 24 :=
  if a.1 < 18 then
    ⟨(a.1 / 6) * 6 + (if 2 ≤ a.1 % 6 then 2 else 0), by split_ifs <;> omega⟩
  else
    ⟨if a.1 ≤ 19 then 18 else 21, by split_ifs <;> omega⟩

private def blockStep2 (a : Fin 24) : Fin 24 :=
  if a.1 < 18 then
    ⟨(a.1 / 6) * 6 + (if 3 ≤ a.1 % 6 then 3 else if 2 ≤ a.1 % 6 then 2 else 0), by
      split_ifs <;> omega⟩
  else
    ⟨if a.1 ≤ 19 then 18 else if a.1 = 21 then 21 else 20, by split_ifs <;> omega⟩

private def blockStep3 (a : Fin 24) : Fin 24 :=
  if a.1 < 18 then
    ⟨(a.1 / 6) * 6 +
        (if 4 ≤ a.1 % 6 then 5 else if 3 ≤ a.1 % 6 then 3 else if 2 ≤ a.1 % 6 then 2 else 0),
      by split_ifs <;> omega⟩
  else
    ⟨if a.1 ≤ 19 then 18 else if a.1 = 21 then 21 else if a.1 = 20 then 20 else 23, by
      split_ifs <;> omega⟩

private lemma algoSqDistNum_symm (a b : Fin 24) : algoSqDistNum a b = algoSqDistNum b a := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma singleLinkRel_twoThirds_iff (i₁ i₂ : Fin 24) :
    ProbabilityTheory.SingleLinkRel Finset.univ algoProfileDist (2 / 3) i₁ i₂ ↔
      i₁.1 / 6 = i₂.1 / 6 := by
  have hfwd : ∀ a b : Fin 24, algoSqDistNum a b ≤ 4 → a.1 / 6 = b.1 / 6 := by
    simp_rw [algoSqDistNum_eq_fast]
    decide
  have hchain : ∀ a : Fin 24,
      algoSqDistNum (blockBase a) (blockStep1 a) ≤ 4 ∧
        algoSqDistNum (blockStep1 a) (blockStep2 a) ≤ 4 ∧
        algoSqDistNum (blockStep2 a) (blockStep3 a) ≤ 4 ∧
        algoSqDistNum (blockStep3 a) a ≤ 4 := by
    simp_rw [algoSqDistNum_eq_fast]
    decide
  have hrel_base : ∀ a : Fin 24,
      Relation.ReflTransGen
        (ProbabilityTheory.SingleLinkStep Finset.univ algoProfileDist (2 / 3))
        (blockBase a) a := fun a ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hchain a
    exact (((Relation.ReflTransGen.single ((singleLinkStep_twoThirds_iff _ _).mpr h1)).trans
      (Relation.ReflTransGen.single ((singleLinkStep_twoThirds_iff _ _).mpr h2))).trans
      (Relation.ReflTransGen.single ((singleLinkStep_twoThirds_iff _ _).mpr h3))).trans
      (Relation.ReflTransGen.single ((singleLinkStep_twoThirds_iff _ _).mpr h4))
  have hrel_to_base : ∀ a : Fin 24,
      Relation.ReflTransGen
        (ProbabilityTheory.SingleLinkStep Finset.univ algoProfileDist (2 / 3))
        a (blockBase a) := fun a ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hchain a
    rw [algoSqDistNum_symm] at h1 h2 h3 h4
    exact (((Relation.ReflTransGen.single ((singleLinkStep_twoThirds_iff _ _).mpr h4)).trans
      (Relation.ReflTransGen.single ((singleLinkStep_twoThirds_iff _ _).mpr h3))).trans
      (Relation.ReflTransGen.single ((singleLinkStep_twoThirds_iff _ _).mpr h2))).trans
      (Relation.ReflTransGen.single ((singleLinkStep_twoThirds_iff _ _).mpr h1))
  rw [ProbabilityTheory.singleLinkRel_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | @tail b c _ hbc ih =>
      exact ih.trans (hfwd b c ((singleLinkStep_twoThirds_iff b c).mp hbc))
  · intro h
    have hbase : blockBase i₁ = blockBase i₂ := Fin.ext (by simp [blockBase, h])
    exact (hrel_to_base i₁).trans (hbase ▸ hrel_base i₂)

private lemma singleLinkCount_eq_of_rel_iff {d : Fin 24 → Fin 24 → ℝ} {δ : ℝ}
    (f : Fin 24 → ℕ)
    (hrel : ∀ i k : Fin 24, ProbabilityTheory.SingleLinkRel Finset.univ d δ i k ↔ f i = f k) :
    ProbabilityTheory.singleLinkCount Finset.univ d δ =
      (Finset.univ.image
        (fun i : Fin 24 ↦ Finset.univ.filter (fun k : Fin 24 ↦ f i = f k))).card := by
  classical
  have hcl : ∀ i : Fin 24,
      ProbabilityTheory.singleLinkCluster Finset.univ d δ i =
        Finset.univ.filter (fun k : Fin 24 ↦ f i = f k) := fun i ↦ by
    ext k
    rw [ProbabilityTheory.mem_singleLinkCluster, hrel i k, Finset.mem_filter]
    simp
  have hpart : ProbabilityTheory.singleLinkPartition Finset.univ d δ =
      Finset.univ.image (fun i : Fin 24 ↦ Finset.univ.filter (fun k : Fin 24 ↦ f i = f k)) := by
    ext C
    simp only [ProbabilityTheory.mem_singleLinkPartition, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (hcl i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, hcl i⟩
  rw [ProbabilityTheory.singleLinkCount_apply, hpart]

/-- Exact multi-scale single-linkage hierarchical clustering of the 24 permutation algorithms under
`algoProfileDist` (Figure 3, `WydajnoscAlgoFcja1.pdf`):
- At `δ = 0`: `24` singleton clusters.
- At `δ = 1 / 2`: `12` adjacent-transposition pair clusters `{a₁, a₂}, ..., {a₂₃, a₂₄}`
  (`a₂` merges with `a₁`, while `a₃` remains separate).
- At `δ = 2 / 3`: `4` first-coordinate clusters of size 6 (`a₂` and `a₃` belong to `a₁`'s cluster,
  while `a₂₄` is strictly separated).
- At `δ = 3`: `1` single merged cluster. -/
theorem algoSingleLink_scales :
    ProbabilityTheory.singleLinkCount Finset.univ algoProfileDist 0 = 24 ∧
      ProbabilityTheory.singleLinkCount Finset.univ algoProfileDist (1 / 2) = 12 ∧
      (1 : Fin 24) ∈ ProbabilityTheory.singleLinkCluster Finset.univ algoProfileDist (1 / 2) 0 ∧
      (2 : Fin 24) ∉ ProbabilityTheory.singleLinkCluster Finset.univ algoProfileDist (1 / 2) 0 ∧
      (1 : Fin 24) ∈ ProbabilityTheory.singleLinkCluster Finset.univ algoProfileDist (2 / 3) 0 ∧
      (2 : Fin 24) ∈ ProbabilityTheory.singleLinkCluster Finset.univ algoProfileDist (2 / 3) 0 ∧
      (23 : Fin 24) ∉ ProbabilityTheory.singleLinkCluster Finset.univ algoProfileDist (2 / 3) 0 ∧
      ProbabilityTheory.singleLinkCount Finset.univ algoProfileDist (2 / 3) = 4 ∧
      ProbabilityTheory.singleLinkCount Finset.univ algoProfileDist 3 = 1 := by
  have h0 : ProbabilityTheory.singleLinkCount Finset.univ algoProfileDist 0 = 24 := by
    rw [ProbabilityTheory.singleLinkCount_eq_card, Finset.card_fin]
    intro x _ y _ hne
    by_contra! hle
    rw [algoProfileDist_def] at hle
    have hsq : dist (algoProfileVec x) (algoProfileVec y) ^ 2 ≤ 0 := by
      nlinarith [dist_nonneg (x := algoProfileVec x) (y := algoProfileVec y)]
    linarith [algoProfileDist_witnesses.2.2.2.1 x y hne]
  have h12_card :
      (Finset.univ.image
        (fun i : Fin 24 ↦ Finset.univ.filter (fun k : Fin 24 ↦ i.1 / 2 = k.1 / 2))).card = 12 := by
    decide
  have h4_card :
      (Finset.univ.image
        (fun i : Fin 24 ↦ Finset.univ.filter (fun k : Fin 24 ↦ i.1 / 6 = k.1 / 6))).card = 4 := by
    decide
  have h3 : ProbabilityTheory.singleLinkCount Finset.univ algoProfileDist 3 = 1 := by
    refine ProbabilityTheory.singleLinkCount_eq_one Finset.univ_nonempty fun x _ y _ ↦ ?_
    rw [algoProfileDist_le_iff_sq_le (by norm_num : (0 : ℝ) ≤ 3)]
    have hle : (algoSqDistNum x y : ℝ) ≤ 32 := by
      have hmax : ∀ a b : Fin 24, algoSqDistNum a b ≤ 32 := by
        simp_rw [algoSqDistNum_eq_fast]
        decide
      exact_mod_cast hmax x y
    linarith
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h3⟩
  · exact (singleLinkCount_eq_of_rel_iff (fun i ↦ i.1 / 2) singleLinkRel_half_iff).trans h12_card
  · rw [ProbabilityTheory.mem_singleLinkCluster, singleLinkRel_half_iff]
    decide
  · rw [ProbabilityTheory.mem_singleLinkCluster, singleLinkRel_half_iff]
    decide
  · rw [ProbabilityTheory.mem_singleLinkCluster, singleLinkRel_twoThirds_iff]
    decide
  · rw [ProbabilityTheory.mem_singleLinkCluster, singleLinkRel_twoThirds_iff]
    decide
  · rw [ProbabilityTheory.mem_singleLinkCluster, singleLinkRel_twoThirds_iff]
    decide
  · exact (singleLinkCount_eq_of_rel_iff (fun i ↦ i.1 / 6) singleLinkRel_twoThirds_iff).trans
      h4_card

end HierarchicalClustering

end Papers.arxiv_2603_03613
