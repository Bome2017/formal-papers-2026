module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Del Gaudio, Manos Chatzakis,
   Gayathiri Ravendirane, Botao Peng, Themis Palpanas, "DaiSy: A Library for Scalable Data
   Series Similarity Search", arXiv:2603.27719, https://arxiv.org/abs/2603.27719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27719.DataSeries
public import Papers.arxiv_2603_27719.DTW
public import Papers.arxiv_2603_27719.ISAX
public import Papers.arxiv_2603_27719.Search

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Witnesses and Sharpness Benchmarks

This module provides unconditional, non-degenerate, multi-dimensional (`n = 4`, `w = 2`,
`s = 2`) concrete witnesses demonstrating joint hypothesis satisfiability and strict separation
across all main definitions and theorems in `Papers.arxiv_2603_27719`:

- Non-constant z-normalization (`mean = 0`, `stdDev = 1`) and early abandoning (`none` when
  `bsf < l2Sq`).
- Strict iSAX lower-bound chain `0 < isaxQueryDistSq (coarse) < isaxQueryDistSq (fine) < l2Sq`
  under hierarchical cardinality refinement (`c = 2` to `c = 4`).
- Strict DTW warping separation `0 < lbKeoghSq ≤ bandDtwSq < l2Sq` on shifted-peak series.
- Multi-branch `IsISAXIndexTree` non-vacuity and exact top-`2` similarity search over a
  3-element collection.
-/

public section

namespace Papers.arxiv_2603_27719

private def mkSeries4 (a b c d : ℝ) : DataSeries 4 :=
  WithLp.toLp 2 fun i : Fin 4 ↦
    match i.1 with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d

private theorem mkSeries4_apply (a b c d : ℝ) (i : Fin 4) :
    mkSeries4 a b c d i =
      match i.1 with
      | 0 => a
      | 1 => b
      | 2 => c
      | _ => d :=
  rfl

/-- Concrete non-constant 4D series `[0, 2, 0, 2]` (mean `1`, standard deviation `1`). -/
public def sampleOscillating : DataSeries 4 :=
  mkSeries4 0 2 0 2

/-- Concrete 4D query series `[-3, -3, -3, -3]` (PAA `[-3, -3]`). -/
public def sampleQuery : DataSeries 4 :=
  constSeries 4 (-3)

/-- Concrete 4D far series `[3, 5, 3, 5]` (PAA `[4, 4]`). -/
public def sampleFar : DataSeries 4 :=
  mkSeries4 3 5 3 5

/-- Concrete 4D near series `[-2, -2, -2, -2]` (PAA `[-2, -2]`). -/
public def sampleNear : DataSeries 4 :=
  constSeries 4 (-2)

/-- Concrete 4D shifted-peak series `[0, 0, 3, 0]` for DTW separation. -/
public def samplePeakLate : DataSeries 4 :=
  mkSeries4 0 0 3 0

/-- Concrete 4D shifted-peak series `[0, 2, 0, 0]` for DTW separation. -/
public def samplePeakEarly : DataSeries 4 :=
  mkSeries4 0 2 0 0

/-- Trivial 1-region root breakpoints (`(-∞, +∞)`). -/
public def bpOne : Breakpoints 1 where
  cardPos := by decide
  cut := fun i ↦ Fin.elim0 i
  strictMono := fun i ↦ Fin.elim0 i

/-- Coarse 2-region breakpoints splitting `ℝ` at `0`: `(-∞, 0)` and `[0, +∞)`. -/
public def bpTwo : Breakpoints 2 where
  cardPos := by decide
  cut := fun _ ↦ 0
  strictMono := by
    intro a b hab
    have ha : a.1 = 0 := by omega
    have hb : b.1 = 0 := by omega
    omega

/-- Refined 4-region breakpoints with cut points `-2 < 0 < 2`. -/
public def bpFour : Breakpoints 4 where
  cardPos := by decide
  cut := fun i : Fin 3 ↦
    match i.1 with
    | 0 => -2
    | 1 => 0
    | _ => 2
  strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- Root iSAX summary covering all 2-segment PAA vectors (`c = 1` per segment). -/
public def wordRoot : ISAXWord 2 where
  card := fun _ ↦ 1
  breakpoints := fun _ ↦ bpOne
  symbol := fun _ ↦ ⟨0, by decide⟩

/-- Coarse iSAX summary `[0, +∞) × [0, +∞)` (`c = 2` per segment). -/
public def wordCoarsePos : ISAXWord 2 where
  card := fun _ ↦ 2
  breakpoints := fun _ ↦ bpTwo
  symbol := fun _ ↦ ⟨1, by decide⟩

/-- Refined iSAX summary `[2, +∞) × [2, +∞)` (`c = 4` per segment). -/
public def wordFineHigh : ISAXWord 2 where
  card := fun _ ↦ 4
  breakpoints := fun _ ↦ bpFour
  symbol := fun _ ↦ ⟨3, by decide⟩

/-- Coarse iSAX summary `(-∞, 0) × (-∞, 0)` (`c = 2` per segment). -/
public def wordCoarseNeg : ISAXWord 2 where
  card := fun _ ↦ 2
  breakpoints := fun _ ↦ bpTwo
  symbol := fun _ ↦ ⟨0, by decide⟩

private theorem wordCoarsePos_lo (j : Fin 2) :
    (wordCoarsePos.breakpoints j).regionLo (wordCoarsePos.symbol j) = some 0 := by
  change bpTwo.regionLo ⟨1, by decide⟩ = some 0
  rw [bpTwo.regionLo_of_pos (by decide)]
  rfl

private theorem wordCoarsePos_hi (j : Fin 2) :
    (wordCoarsePos.breakpoints j).regionHi (wordCoarsePos.symbol j) = none := by
  change bpTwo.regionHi ⟨1, by decide⟩ = none
  exact bpTwo.regionHi_last rfl

private theorem wordFineHigh_lo (j : Fin 2) :
    (wordFineHigh.breakpoints j).regionLo (wordFineHigh.symbol j) = some 2 := by
  change bpFour.regionLo ⟨3, by decide⟩ = some 2
  rw [bpFour.regionLo_of_pos (by decide)]
  rfl

private theorem wordFineHigh_hi (j : Fin 2) :
    (wordFineHigh.breakpoints j).regionHi (wordFineHigh.symbol j) = none := by
  change bpFour.regionHi ⟨3, by decide⟩ = none
  exact bpFour.regionHi_last rfl

private theorem wordCoarseNeg_lo (j : Fin 2) :
    (wordCoarseNeg.breakpoints j).regionLo (wordCoarseNeg.symbol j) = none := by
  change bpTwo.regionLo ⟨0, bpTwo.cardPos⟩ = none
  exact bpTwo.regionLo_zero

private theorem wordCoarseNeg_hi (j : Fin 2) :
    (wordCoarseNeg.breakpoints j).regionHi (wordCoarseNeg.symbol j) = some 0 := by
  change bpTwo.regionHi ⟨0, by decide⟩ = some 0
  rw [bpTwo.regionHi_of_lt (by decide)]
  rfl

private theorem wordRoot_lo (j : Fin 2) :
    (wordRoot.breakpoints j).regionLo (wordRoot.symbol j) = none := by
  change bpOne.regionLo ⟨0, bpOne.cardPos⟩ = none
  exact bpOne.regionLo_zero

private theorem wordRoot_hi (j : Fin 2) :
    (wordRoot.breakpoints j).regionHi (wordRoot.symbol j) = none := by
  change bpOne.regionHi ⟨0, by decide⟩ = none
  exact bpOne.regionHi_last rfl

/-- Unconditional witness that `sampleOscillating` has strictly positive standard deviation `1`,
and its z-normalization has mean `0` and standard deviation `1`. -/
public theorem witness_zNormalize_nondegenerate :
    0 < seriesStdDev sampleOscillating ∧
    seriesMean (zNormalize sampleOscillating) = 0 ∧
    seriesStdDev (zNormalize sampleOscillating) = 1 := by
  have hmean : seriesMean sampleOscillating = 1 := by
    rw [seriesMean_eq_sum_div]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sampleOscillating, mkSeries4_apply]
    norm_num
  have hvar : seriesVariance sampleOscillating = 1 := by
    rw [seriesVariance_eq_sum_div, hmean]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sampleOscillating, mkSeries4_apply]
    norm_num
  have hσ : seriesStdDev sampleOscillating = 1 := by
    rw [seriesStdDev_eq_sqrt, hvar, Real.sqrt_one]
  have hpos : 0 < seriesStdDev sampleOscillating := by rw [hσ]; norm_num
  exact ⟨hpos, seriesMean_zNormalize (by decide) hpos, seriesStdDev_zNormalize (by decide) hpos⟩

/-- Unconditional witness of strict hierarchical iSAX refinement (`c = 2` to `c = 4`) and
strict lower-bound chain `0 < 36 < 100 < 200` on `sampleQuery` vs `sampleFar`. -/
public theorem witness_isax_refinement_strict :
    wordFineHigh.Refines wordCoarsePos ∧
    wordFineHigh.ContainsSeries (w := 2) (s := 2) sampleFar ∧
    wordCoarsePos.ContainsSeries (w := 2) (s := 2) sampleFar ∧
    0 < isaxQueryDistSq 2 (paa (w := 2) (s := 2) sampleQuery) wordCoarsePos ∧
    isaxQueryDistSq 2 (paa (w := 2) (s := 2) sampleQuery) wordCoarsePos <
      isaxQueryDistSq 2 (paa (w := 2) (s := 2) sampleQuery) wordFineHigh ∧
    isaxQueryDistSq 2 (paa (w := 2) (s := 2) sampleQuery) wordFineHigh <
      l2Sq sampleQuery sampleFar := by
  have href : wordFineHigh.Refines wordCoarsePos := by
    refine ISAXWord.refines_of_bounds ?_ ?_
    · intro j a ha
      rw [wordCoarsePos_lo j] at ha
      cases ha
      exact ⟨2, wordFineHigh_lo j, by norm_num⟩
    · intro j b hb
      rw [wordCoarsePos_hi j] at hb
      cases hb
  have hpaa_far : ∀ j : Fin 2, paa (w := 2) (s := 2) sampleFar j = 4 := by
    intro j
    rw [paa_apply_idx]
    fin_cases j <;>
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sampleFar, mkSeries4_apply] <;>
      norm_num
  have hpaa_query : ∀ j : Fin 2, paa (w := 2) (s := 2) sampleQuery j = -3 := by
    intro j
    rw [paa_apply_idx]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sampleQuery, constSeries_apply]
    norm_num
  have hmem_fine : wordFineHigh.ContainsSeries (w := 2) (s := 2) sampleFar := by
    refine ISAXWord.containsSeries_of_bounds ?_ ?_
    · intro j a ha
      rw [hpaa_far j]
      rw [wordFineHigh_lo j] at ha
      cases ha
      norm_num
    · intro j b hb
      rw [wordFineHigh_hi j] at hb
      cases hb
  have hmem_coarse : wordCoarsePos.ContainsSeries (w := 2) (s := 2) sampleFar :=
    href.containsSeries hmem_fine
  have hdist_coarse :
      isaxQueryDistSq 2 (paa (w := 2) (s := 2) sampleQuery) wordCoarsePos = 36 := by
    rw [isaxQueryDistSq_eq_sum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hpaa_query, wordCoarsePos_lo,
      wordCoarsePos_hi, pointToIntervalDist_some_none]
    norm_num
  have hdist_fine :
      isaxQueryDistSq 2 (paa (w := 2) (s := 2) sampleQuery) wordFineHigh = 100 := by
    rw [isaxQueryDistSq_eq_sum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hpaa_query, wordFineHigh_lo,
      wordFineHigh_hi, pointToIntervalDist_some_none]
    norm_num
  have hl2 : l2Sq sampleQuery sampleFar = 200 := by
    rw [l2Sq_eq_sum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sampleQuery, constSeries_apply,
      sampleFar, mkSeries4_apply]
    norm_num
  refine ⟨href, hmem_fine, hmem_coarse, ?_, ?_, ?_⟩ <;> linarith

/-- Unconditional witness of early-abandoning exact pruning (`l2SqEarlyAbandon = none` at
threshold `100 < 200`). -/
public theorem witness_earlyAbandon_prunes :
    l2SqEarlyAbandon sampleQuery sampleFar 100 = none := by
  rw [l2SqEarlyAbandon_eq_none_iff, l2Sq_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sampleQuery, constSeries_apply,
    sampleFar, mkSeries4_apply]
  norm_num

private def witnessWarpingPath : WarpingPath 4 4 (by decide) (by decide) where
  cells := [(0, 0), (1, 0), (2, 1), (3, 2), (3, 3)]
  nonempty := List.cons_ne_nil _ _
  head_eq := rfl
  last_eq := rfl
  chain :=
    IsWarpingChain.cons (isWarpingStep_vert rfl rfl)
      (IsWarpingChain.cons (isWarpingStep_diag rfl rfl)
        (IsWarpingChain.cons (isWarpingStep_diag rfl rfl)
          (IsWarpingChain.cons (isWarpingStep_horiz rfl rfl)
            (IsWarpingChain.singleton _))))

/-- Unconditional witness of strict DTW warping separation: `0 < lbKeoghSq ≤ bandDtwSq ≤ 1`
while `l2Sq = 13`. -/
public theorem witness_dtw_strict_separation :
    0 < lbKeoghSq samplePeakLate samplePeakEarly 1 ∧
    lbKeoghSq samplePeakLate samplePeakEarly 1 ≤
      bandDtwSq (by decide) samplePeakLate samplePeakEarly 1 ∧
    bandDtwSq (by decide) samplePeakLate samplePeakEarly 1 <
      l2Sq samplePeakLate samplePeakEarly := by
  have hband : InWarpingBand 1 witnessWarpingPath := by
    refine inWarpingBand_of_forall fun c hc ↦ ?_
    unfold witnessWarpingPath at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hcost : pathCost samplePeakLate samplePeakEarly witnessWarpingPath = 1 := by
    rw [pathCost_eq_sum]
    simp only [witnessWarpingPath, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      samplePeakLate, samplePeakEarly, mkSeries4_apply]
    norm_num
  have hband_le : bandDtwSq (by decide) samplePeakLate samplePeakEarly 1 ≤ 1 := by
    rw [← hcost]
    exact bandDtwSq_le_pathCost (by decide) samplePeakLate samplePeakEarly 1 hband
  have hl2 : l2Sq samplePeakLate samplePeakEarly = 13 := by
    rw [l2Sq_eq_sum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, samplePeakLate, samplePeakEarly,
      mkSeries4_apply]
    norm_num
  have hterm2_pos : 1 ≤ lbKeoghTerm samplePeakLate samplePeakEarly 1 ⟨2, by decide⟩ := by
    have hupper : bandUpper samplePeakEarly 1 ⟨2, by decide⟩ ≤ 2 := by
      refine bandUpper_le samplePeakEarly 1 ⟨2, by decide⟩ fun j _ ↦ ?_
      fin_cases j <;>
        simp only [samplePeakEarly, mkSeries4_apply] <;>
        norm_num
    have hval : samplePeakLate ⟨2, by decide⟩ = 3 := by
      simp [samplePeakLate, mkSeries4_apply]
    have hgt : bandUpper samplePeakEarly 1 ⟨2, by decide⟩ < samplePeakLate ⟨2, by decide⟩ := by
      linarith
    rw [lbKeoghTerm_of_gt_upper samplePeakLate samplePeakEarly 1 ⟨2, by decide⟩ hgt, hval]
    have h1 : 1 ≤ 3 - bandUpper samplePeakEarly 1 ⟨2, by decide⟩ := by linarith
    nlinarith
  have hlb_pos : 0 < lbKeoghSq samplePeakLate samplePeakEarly 1 := by
    have hle := lbKeoghTerm_le_lbKeoghSq samplePeakLate samplePeakEarly 1 ⟨2, by decide⟩
    linarith
  exact ⟨hlb_pos, lbKeoghSq_le_bandDtwSq (by decide) samplePeakLate samplePeakEarly 1,
    by linarith⟩

/-- Concrete 2-branch hierarchical iSAX index tree holding 3 distinct 4D series. -/
public def sampleISAXTree : IndexTree (DataSeries 4) (ISAXWord 2) :=
  .node wordRoot
    [ .leaf wordCoarseNeg [sampleQuery, sampleNear],
      .leaf wordFineHigh [sampleFar] ]

/-- Unconditional non-vacuity witness for `IsISAXIndexTree` and end-to-end exact top-`2`
similarity search over `sampleISAXTree` (a 3-element collection with `k = 2 < 3`). -/
public theorem witness_isaxIndexTree_exactTop2 :
    IsISAXIndexTree (w := 2) (s := 2) sampleISAXTree ∧
    sampleISAXTree.toList.length = 3 ∧
    IsExactTopK l2Dist sampleQuery sampleISAXTree.toList 2
      (prunedTreeSearch l2Sq (fun Q word ↦ isaxQueryDistSq 2 (paa (w := 2) (s := 2) Q) word)
        sampleQuery 2 sampleISAXTree) := by
  have hroot : ∀ S : DataSeries 4, wordRoot.ContainsSeries (w := 2) (s := 2) S := by
    intro S
    refine ISAXWord.containsSeries_of_bounds ?_ ?_
    · intro j a ha
      rw [wordRoot_lo j] at ha
      cases ha
    · intro j b hb
      rw [wordRoot_hi j] at hb
      cases hb
  have hneg_q : wordCoarseNeg.ContainsSeries (w := 2) (s := 2) sampleQuery := by
    have hpaa : ∀ j : Fin 2, paa (w := 2) (s := 2) sampleQuery j = -3 := by
      intro j
      rw [paa_apply_idx]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sampleQuery, constSeries_apply]
      norm_num
    refine ISAXWord.containsSeries_of_bounds ?_ ?_
    · intro j a ha
      rw [wordCoarseNeg_lo j] at ha
      cases ha
    · intro j b hb
      rw [hpaa j]
      rw [wordCoarseNeg_hi j] at hb
      cases hb
      norm_num
  have hneg_near : wordCoarseNeg.ContainsSeries (w := 2) (s := 2) sampleNear := by
    have hpaa : ∀ j : Fin 2, paa (w := 2) (s := 2) sampleNear j = -2 := by
      intro j
      rw [paa_apply_idx]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sampleNear, constSeries_apply]
      norm_num
    refine ISAXWord.containsSeries_of_bounds ?_ ?_
    · intro j a ha
      rw [wordCoarseNeg_lo j] at ha
      cases ha
    · intro j b hb
      rw [hpaa j]
      rw [wordCoarseNeg_hi j] at hb
      cases hb
      norm_num
  have hfar : wordFineHigh.ContainsSeries (w := 2) (s := 2) sampleFar :=
    witness_isax_refinement_strict.2.1
  have htree : IsISAXIndexTree (w := 2) (s := 2) sampleISAXTree := by
    refine isISAXIndexTree_node wordRoot _ (fun x _ ↦ hroot x) ?_
    refine isISAXIndexTreeChildren_cons ?_ (isISAXIndexTreeChildren_cons ?_
      isISAXIndexTreeChildren_nil)
    · refine isISAXIndexTree_leaf wordCoarseNeg _ fun x hx ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hneg_q
      · exact hneg_near
    · refine isISAXIndexTree_leaf wordFineHigh _ fun x hx ↦ ?_
      simp only [List.mem_singleton] at hx
      subst hx
      exact hfar
  have hlen : sampleISAXTree.toList.length = 3 := by
    simp [sampleISAXTree]
  refine ⟨htree, hlen, isaxIndexTree_isExactTopK (w := 2) (s := 2) sampleQuery 2 htree⟩

end Papers.arxiv_2603_27719
