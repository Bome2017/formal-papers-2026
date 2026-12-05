module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Jinlong Tang, Guoce Xin, Chen
   Zhang, "Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions",
   arXiv:2608.02085, https://arxiv.org/abs/2608.02085. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02085.TwoParameterFamily
public import Papers.arxiv_2608_02085.PellSeq
public import Mathlib.Data.Set.Finite.Basic

/-!
# Infinite Negative-Pell Counterexample Family and Base Example `(2, 13)`

This module formalizes Theorem 1.4 and Section 5 (
and the base example `(u_0, M_0) = (2, 13)`) of Feihu Liu, Jinlong Tang, Guoce Xin, and Chen
Zhang, *Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **Infinite counterexample family (`counterexample_minPeriodZ_eq`,
   `counterexample_bswPredictedPeriod_eq`, `infinitely_many_cancellations`,
   `exists_infinite_counterexamples`)**: combining the two-parameter cancellation criterion from
   `TwoParameterFamily` with the negative-Pell parameter sequence `(counterexampleU r,
   counterexampleM r)` from `PellSeq` proves that infinitely many pairs `(u, M)` with `u > 0`
   and odd `M ≥ 3` yield period collapse `per(c_0) = M < 2 * M = p_0`.
2. **Disproof of `BeckSamWoodsConjecture` (`not_beckSamWoodsConjecture`)**: immediate refutation
   of the Beck–Sam–Woods minimum period conjecture.
3. **Explicit base example `(2, 13)` (`baseCounterexample_divMultiplicity`,
   `baseCounterexample_neg_one_coeff`, `baseCounterexample_primitive_13`,
   `baseCounterexample_period_collapse`)**: explicit verification of divisor multiplicities
   `b_1 = 7, b_2 = 4, b_{13} = 1`, vanishing of `γ_{-1, 0}` at the order-`4` pole `-1`,
   nonvanishing of `γ_{η, 0}` at primitive `13`-th roots of unity, and period collapse
   `per(c_0) = 13` versus `p_0 = 26`.

## Main declarations

* `Papers.arxiv_2608_02085.counterexample_minPeriodZ_eq`,
  `Papers.arxiv_2608_02085.counterexample_bswPredictedPeriod_eq`,
  `Papers.arxiv_2608_02085.infinitely_many_cancellations`: Section 5 infinite cancellation
  family.
* `Papers.arxiv_2608_02085.exists_infinite_counterexamples`,
  `Papers.arxiv_2608_02085.not_beckSamWoodsConjecture`: Theorem 1.4 infinite counterexample
  family and disproof of `BeckSamWoodsConjecture`.
* `Papers.arxiv_2608_02085.baseCounterexample_divMultiplicity`,
  `Papers.arxiv_2608_02085.baseCounterexample_neg_one_coeff`,
  `Papers.arxiv_2608_02085.baseCounterexample_primitive_13`,
  `Papers.arxiv_2608_02085.baseCounterexample_period_collapse`: explicit verification of the
  base counterexample `(u_0, M_0) = (2, 13)`.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex`:
* Theorem 1.4:
  `exists_infinite_counterexamples`, `not_beckSamWoodsConjecture`.
* Section 5, ,
  : `counterexample_minPeriodZ_eq`,
  `counterexample_bswPredictedPeriod_eq`, `infinitely_many_cancellations`.
* Section 5, base example `(u_0, M_0) = (2, 13)` (lines 984–1024):
  `baseCounterexample_divMultiplicity`, `baseCounterexample_neg_one_coeff`,
  `baseCounterexample_primitive_13`, `baseCounterexample_period_collapse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02085

/-! ### Infinite counterexample family -/

/-- For each index `r : ℕ`, the minimal period of the constant-term quasi-polynomial coefficient
`c_0(k)` for `twoParamList (counterexampleU r) (counterexampleM r)` equals `counterexampleM r`. -/
theorem counterexample_minPeriodZ_eq (r : ℕ) :
    minPeriodZ (restrictedPartitionCoeff
      (twoParamList (counterexampleU r) (counterexampleM r)) 0) = counterexampleM r :=
  (minPeriodZ_twoParamList_zero_eq_of_sq_eq (counterexampleU r) (three_le_counterexampleM r)
    (odd_counterexampleM r) (counterexample_sq_eq r)).1

/-- For each index `r : ℕ`, the Beck–Sam–Woods predicted period of `c_0(k)` for
`twoParamList (counterexampleU r) (counterexampleM r)` equals `2 * counterexampleM r`. -/
theorem counterexample_bswPredictedPeriod_eq (r : ℕ) :
    bswPredictedPeriod (twoParamList (counterexampleU r) (counterexampleM r)) 0 =
      2 * counterexampleM r :=
  bswPredictedPeriod_twoParamList_zero (odd_counterexampleM r) (counterexampleU r)

/-- Infinite negative-Pell cancellation family: every pair
`(counterexampleU r, counterexampleM r)` satisfies `0 < u_r`, `3 ≤ M_r`, `Odd M_r`, the quadratic
cancellation equation, and period collapse `per(c_0) = M_r` vs. `p_0 = 2 * M_r`, yielding
infinitely many distinct counterexample pairs. -/
theorem infinitely_many_cancellations :
    (∀ r : ℕ, 0 < counterexampleU r ∧ 3 ≤ counterexampleM r ∧ Odd (counterexampleM r) ∧
        (8 + counterexampleU r + counterexampleM r) ^ 2 =
          16 + 3 * counterexampleU r + 3 * counterexampleM r ^ 2 ∧
        minPeriodZ (restrictedPartitionCoeff
          (twoParamList (counterexampleU r) (counterexampleM r)) 0) = counterexampleM r ∧
        bswPredictedPeriod (twoParamList (counterexampleU r) (counterexampleM r)) 0 =
          2 * counterexampleM r) ∧
      Set.Infinite {p : ℕ × ℕ | 0 < p.1 ∧ 3 ≤ p.2 ∧ Odd p.2 ∧
        minPeriodZ (restrictedPartitionCoeff (twoParamList p.1 p.2) 0) = p.2 ∧
        bswPredictedPeriod (twoParamList p.1 p.2) 0 = 2 * p.2} := by
  refine ⟨fun r ↦ ⟨counterexampleU_pos r, three_le_counterexampleM r, odd_counterexampleM r,
    counterexample_sq_eq r, counterexample_minPeriodZ_eq r,
    counterexample_bswPredictedPeriod_eq r⟩, ?_⟩
  exact Set.infinite_of_injective_forall_mem counterexamplePair_injective fun r ↦
    ⟨counterexampleU_pos r, three_le_counterexampleM r, odd_counterexampleM r,
      counterexample_minPeriodZ_eq r, counterexample_bswPredictedPeriod_eq r⟩

/-- Infinite family of counterexamples to `BeckSamWoodsConjecture`: there exist infinitely many
pairs `(u, M)` with `0 < u`, `3 ≤ M`, and `Odd M` such that the restricted partition generating
function equals `(1 - x ^ 2)⁻¹ ^ 4 * (1 - x)⁻¹ ^ u * (1 - x ^ M)⁻¹`, the partition function
expands as `∑ j ∈ Finset.range (u + 5), c_j(k) * k ^ j`, `c_0` has minimal period `M`, and the
predicted period is `2 * M`. -/
theorem exists_infinite_counterexamples :
    Set.Infinite {p : ℕ × ℕ | 0 < p.1 ∧ 3 ≤ p.2 ∧ Odd p.2 ∧
      (∀ x : ℂ, restrictedPartitionGenFun (twoParamList p.1 p.2) x =
        (1 - x ^ 2)⁻¹ ^ 4 * (1 - x)⁻¹ ^ p.1 * (1 - x ^ p.2)⁻¹) ∧
      (∀ k : ℕ, (restrictedPartition (twoParamList p.1 p.2) k : ℂ) =
        ∑ j ∈ Finset.range (p.1 + 5),
          restrictedPartitionCoeff (twoParamList p.1 p.2) j k * (k : ℂ) ^ j) ∧
      minPeriodZ (restrictedPartitionCoeff (twoParamList p.1 p.2) 0) = p.2 ∧
      bswPredictedPeriod (twoParamList p.1 p.2) 0 = 2 * p.2} := by
  refine infinitely_many_cancellations.2.mono ?_
  rintro ⟨u, M⟩ ⟨hu, hM, hModd, hper, hpred⟩
  have hMpos : 0 < M := by omega
  refine ⟨hu, hM, hModd, fun x ↦ restrictedPartitionGenFun_twoParamList u M x, fun k ↦ ?_,
    hper, hpred⟩
  rw [← twoParamList_length u M]
  exact restrictedPartition_eq_sum_restrictedPartitionCoeff
    (twoParamList_pos hMpos u) (twoParamList_ne_nil u M) k

/-- Disproof of `BeckSamWoodsConjecture` from the counterexample family. -/
theorem not_beckSamWoodsConjecture : ¬ BeckSamWoodsConjecture :=
  not_beckSamWoodsConjecture_of_twoParam_solution (counterexampleU 0)
    (three_le_counterexampleM 0) (odd_counterexampleM 0) (counterexample_sq_eq 0)

/-! ### Explicit base example `(u_0, M_0) = (2, 13)` -/

/-- Divisor multiplicities of `twoParamList 2 13 = [2, 2, 2, 2, 1, 1, 13]`: `b_1 = 7`, `b_2 = 4`,
`b_13 = 1`, and `0 < b_m` implies `m = 1`, `m = 2`, or `m = 13`. -/
theorem baseCounterexample_divMultiplicity :
    divMultiplicity (twoParamList 2 13) 1 = 7 ∧
      divMultiplicity (twoParamList 2 13) 2 = 4 ∧
      divMultiplicity (twoParamList 2 13) 13 = 1 ∧
      ∀ m : ℕ, 0 < divMultiplicity (twoParamList 2 13) m → m = 1 ∨ m = 2 ∨ m = 13 := by
  refine ⟨divMultiplicity_twoParamList_one 2 13,
    divMultiplicity_twoParamList_neg_one_order (by decide : Odd 13) 2,
    divMultiplicity_twoParamList_M (by norm_num) 2, fun m hm ↦ ?_⟩
  obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff (twoParamList 2 13) m).mp hm
  simp only [twoParamList_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl
  · rcases (by decide : Nat.Prime 2).eq_one_or_self_of_dvd m hmx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl (Nat.dvd_one.mp hmx)
  · rcases (by decide : Nat.Prime 13).eq_one_or_self_of_dvd m hmx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

/-- For the base counterexample `(2, 13)`, `-1` is a pole of order `4` of the generating function
and its `j = 0` local Fourier coefficient vanishes (`γ_{-1, 0} = 0`). -/
theorem baseCounterexample_neg_one_coeff :
    meromorphicOrderAt (restrictedPartitionGenFun (twoParamList 2 13)) (-1) = -4 ∧
      localFourierCoeff (twoParamList 2 13) (-1) 0 = 0 :=
  ⟨meromorphicOrderAt_twoParamList_neg_one (by decide : Odd 13) 2,
    (localFourierCoeff_twoParamList_neg_one_eq_zero_iff 2 (by decide : Odd 13)).mpr (by norm_num)⟩

/-- For any primitive `13`-th root of unity `η : ℂ`, `η` is a simple pole of
`restrictedPartitionGenFun (twoParamList 2 13)` with nonzero `j = 0` local Fourier coefficient
`((13 : ℂ) * (1 - η ^ 2) ^ 4 * (1 - η) ^ 2)⁻¹`. -/
theorem baseCounterexample_primitive_13 {η : ℂ} (hη : IsPrimitiveRoot η 13) :
    meromorphicOrderAt (restrictedPartitionGenFun (twoParamList 2 13)) η = -1 ∧
      localFourierCoeff (twoParamList 2 13) η 0 =
        ((13 : ℂ) * (1 - η ^ 2) ^ 4 * (1 - η) ^ 2)⁻¹ ∧
      localFourierCoeff (twoParamList 2 13) η 0 ≠ 0 := by
  have hprim := localFourierCoeff_twoParamList_of_isPrimitiveRoot (by norm_num) 2 hη
  refine ⟨meromorphicOrderAt_twoParamList_of_isPrimitiveRoot (by norm_num) 2 hη, ?_, hprim.2⟩
  simpa using hprim.1

/-- Period collapse for the base counterexample `(2, 13)`: the minimal period of `c_0(k)` is
`13`, whereas the Beck–Sam–Woods predicted period is `26`. -/
theorem baseCounterexample_period_collapse :
    minPeriodZ (restrictedPartitionCoeff (twoParamList 2 13) 0) = 13 ∧
      bswPredictedPeriod (twoParamList 2 13) 0 = 26 :=
  ⟨by simpa using counterexample_minPeriodZ_eq 0,
    by simpa using counterexample_bswPredictedPeriod_eq 0⟩

end Papers.arxiv_2608_02085
