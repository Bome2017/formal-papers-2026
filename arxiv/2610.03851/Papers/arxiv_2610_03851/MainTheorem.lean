module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "An Improved Upper Bound for
   Recovering Pairs", arXiv:2610.03851, https://arxiv.org/abs/2610.03851. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03851.RecoveringEntropy
public import Papers.arxiv_2610_03851.CancellativeReduction
public import Papers.arxiv_2610_03851.PointwiseBound

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Convex-Combination Criterion, Main Recovering-Pair Upper Bound, and Growth Rates

This module completes the formalization of Simone Costa's upper bound for recovering pairs
(`arXiv:2610.03851`) by combining the two-parameter recovering-pair entropy inequality from
`Papers.arxiv_2610_03851.RecoveringEntropy`, the direct cancellative-pair entropy inequality and
minimal-counterexample coordinate-marginal restriction from
`Papers.arxiv_2610_03851.CancellativeReduction` (using the unconditional Fang–Huang
cancellative-pair upper bound `Finset.fangHuang_four_pow_mul_card_mul_le_nine_pow` proved under
standard Lean axioms in `PaperLib.Combinatorics.SetFamily.FangHuang`), and the certified
pointwise bound on the marginal domain from `Papers.arxiv_2610_03851.PointwiseBound`.

## Main declarations

* **Convex-combination criterion (`section ConvexCombinationCriterion`)**:
  * `Papers.arxiv_2610_03851.card_mul_le_pow_of_convex_comb_le_fin`: minimal-counterexample
    induction proving `(#𝒜 : ℝ) * (#ℬ : ℝ) ≤ rho ^ n` for every nonempty recovering pair on
    `Fin n` whenever a convex combination of `qBound` and `wBound` is at most `Real.logb 2 rho`
    on `marginalDomain rho`.
  * `Papers.arxiv_2610_03851.card_mul_le_pow_of_convex_comb_le`: general finite-ground-type
    formulation `(#𝒜 : ℝ) * (#ℬ : ℝ) ≤ rho ^ Fintype.card α` for nonempty recovering pairs on an
    arbitrary `Fintype α`.
* **Main upper bound and asymptotic growth rates (`section MainUpperBound`)**:
  * `Papers.arxiv_2610_03851.costa_convex_comb_le_logb_muConst`,
    `Papers.arxiv_2610_03851.recovering_card_mul_le_muConst_pow`,
    `Papers.arxiv_2610_03851.recovering_card_mul_le_costa_pow`,
    `Papers.arxiv_2610_03851.recovering_card_mul_le_costa_pow_fin`: Costa's upper bound
    `(#𝒜 : ℝ) * (#ℬ : ℝ) ≤ (223949 / 100000 : ℝ) ^ Fintype.card α` for nonempty recovering pairs.
  * `Papers.arxiv_2610_03851.recovering_pow_mul_card_mul_le_costa_pow`,
    `Papers.arxiv_2610_03851.recovering_card_mul_lt_nine_div_four_pow`: cleared-denominator
    natural-number form for arbitrary (possibly empty) recovering pairs and strict separation below
    `(9 / 4) ^ Fintype.card α` for nonempty ground sets.
  * `Papers.arxiv_2610_03851.pow_mul_maxRecoveringPairProd_le_costa_pow`,
    `Papers.arxiv_2610_03851.maxRecoveringPairProd_le_costa_pow`,
    `Papers.arxiv_2610_03851.recoveringGrowthRate_le_costa`,
    `Papers.arxiv_2610_03851.recoveringGrowthRate_lt_nine_div_four`,
    `Papers.arxiv_2610_03851.recoveringGrowthRate_mem_Icc`: extremal product and Fekete
    growth-rate bounds establishing `2 ≤ Finset.recoveringGrowthRate ≤ 223949 / 100000 < 9 / 4`.
* **Intended-domain witnesses (`section IntendedDomainWitnesses`)**:
  * `Papers.arxiv_2610_03851.card_disjointLeftFamily_of_le`,
    `Papers.arxiv_2610_03851.card_disjointRightFamily_of_le`,
    `Papers.arxiv_2610_03851.disjointHalves_recovering_witness`: arbitrary-dimension multi-set
    recovering pairs (`1 ≤ k < n`) proved under standard Lean axioms, together with Costa's upper
    bound on their product `2 ^ n`.
  * `Papers.arxiv_2610_03851.overlappingThreeLeft`,
    `Papers.arxiv_2610_03851.overlappingThreeRight`,
    `Papers.arxiv_2610_03851.overlappingFourLeft`,
    `Papers.arxiv_2610_03851.overlappingFourRight`,
    `Papers.arxiv_2610_03851.isRecoveringPair_overlappingThree`,
    `Papers.arxiv_2610_03851.isRecoveringPair_overlappingFour`,
    `Papers.arxiv_2610_03851.margProb_overlappingThree_mem_marginalDomain`,
    `Papers.arxiv_2610_03851.margProb_overlappingFour_mem_marginalDomain`,
    `Papers.arxiv_2610_03851.costa_criterion_joint_witness_overlappingFour`: concrete
    non-disjoint-support multi-set recovering pairs on `Fin 3` (marginals `1 / 2`) and `Fin 4`
    (size `3 × 3`, marginals `1 / 3`) whose coordinate marginals all lie strictly inside
    `marginalDomain muConst`.

## Source correspondence

In `recovering_pairs_arxiv_v23.tex`:
* Section 1:
  `recovering_card_mul_le_costa_pow`, `recovering_card_mul_le_costa_pow_fin`,
  `recovering_pow_mul_card_mul_le_costa_pow`, `maxRecoveringPairProd_le_costa_pow`,
  `recoveringGrowthRate_le_costa`, `recoveringGrowthRate_lt_nine_div_four`.
* Section 4.2 (, , `\eqref{eq:criterion}`):
  `card_mul_le_pow_of_convex_comb_le_fin`, `card_mul_le_pow_of_convex_comb_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset
open Set

namespace Papers.arxiv_2610_03851

/-! ### 1. Convex-Combination Criterion for Recovering-Pair Upper Bounds -/

section ConvexCombinationCriterion

/-- **Convex-combination upper-bound criterion on `Fin n`**: if `1 < rho`, nonnegative weights
`ω₀` and `ω : Fin s → ℝ` sum to `1`, parameters `0 ≤ lam j ≤ tau j ≤ 1` are given for each `j`,
and `ω₀ * qBound x y + ∑ j, ω j * wBound (lam j) (tau j) x y ≤ Real.logb 2 rho` holds for all
`(x, y) ∈ marginalDomain rho`, then every recovering pair `(𝒜, ℬ)` of nonempty families of subsets
of `Fin n` satisfies `(#𝒜 : ℝ) * (#ℬ : ℝ) ≤ rho ^ n`. -/
theorem card_mul_le_pow_of_convex_comb_le_fin {rho : ℝ} (hrho : 1 < rho) {s : ℕ}
    {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀) {ω lam tau : Fin s → ℝ} (hω : ∀ j, 0 ≤ ω j)
    (hsum : ω₀ + ∑ j : Fin s, ω j = 1) (hlam : ∀ j, 0 ≤ lam j)
    (htau : ∀ j, lam j ≤ tau j) (htau1 : ∀ j, tau j ≤ 1)
    (hcrit : ∀ x y : ℝ, (x, y) ∈ marginalDomain rho →
      ω₀ * qBound x y + ∑ j : Fin s, ω j * wBound (lam j) (tau j) x y ≤ Real.logb 2 rho)
    {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ rho ^ n := by
  classical
  by_contra hnot
  have hex : ∃ m : ℕ, ∃ 𝒞 𝒟 : Finset (Finset (Fin m)),
      𝒞.Nonempty ∧ 𝒟.Nonempty ∧ Finset.IsRecoveringPair 𝒞 𝒟 ∧
        rho ^ m < (#𝒞 : ℝ) * (#𝒟 : ℝ) :=
    ⟨n, 𝒜, ℬ, h𝒜, hℬ, hrec, lt_of_not_ge hnot⟩
  let m₀ : ℕ := Nat.find hex
  obtain ⟨𝒞, 𝒟, h𝒞, h𝒟, hrec₀, hgt⟩ := Nat.find_spec hex
  have hmin : ∀ m < m₀, ∀ 𝒞' 𝒟' : Finset (Finset (Fin m)),
      𝒞'.Nonempty → 𝒟'.Nonempty → Finset.IsRecoveringPair 𝒞' 𝒟' →
        (#𝒞' : ℝ) * (#𝒟' : ℝ) ≤ rho ^ m := by
    intro m hm 𝒞' 𝒟' h𝒞' h𝒟' hrec'
    by_contra hnot'
    exact Nat.find_min hex hm ⟨𝒞', 𝒟', h𝒞', h𝒟', hrec', lt_of_not_ge hnot'⟩
  have hmem : ∀ i : Fin m₀, (margProb 𝒞 i, margProb 𝒟 i) ∈ marginalDomain rho :=
    margProb_mem_marginalDomain_of_minimal_counterexample hrho h𝒞 h𝒟 hrec₀ hgt hmin
  let T : ℝ := (#𝒞 : ℝ) * (#𝒟 : ℝ)
  have hQ : ω₀ * Real.logb 2 T ≤ ω₀ * ∑ i : Fin m₀, qBound (margProb 𝒞 i) (margProb 𝒟 i) :=
    mul_le_mul_of_nonneg_left (logb_card_mul_le_sum_qBound h𝒞 h𝒟 hrec₀) hω₀
  have hW : (∑ j : Fin s, ω j) * Real.logb 2 T ≤
      ∑ j : Fin s, ω j * ∑ i : Fin m₀, wBound (lam j) (tau j) (margProb 𝒞 i) (margProb 𝒟 i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left
        (logb_card_mul_le_sum_wBound h𝒞 h𝒟 hrec₀ (hlam j) (htau j) (htau1 j)) (hω j)
  have hcomb : Real.logb 2 T ≤ ∑ i : Fin m₀,
      (ω₀ * qBound (margProb 𝒞 i) (margProb 𝒟 i) +
        ∑ j : Fin s, ω j * wBound (lam j) (tau j) (margProb 𝒞 i) (margProb 𝒟 i)) := by
    calc Real.logb 2 T
        = (ω₀ + ∑ j : Fin s, ω j) * Real.logb 2 T := by rw [hsum, one_mul]
      _ = ω₀ * Real.logb 2 T + (∑ j : Fin s, ω j) * Real.logb 2 T := add_mul _ _ _
      _ ≤ ω₀ * (∑ i : Fin m₀, qBound (margProb 𝒞 i) (margProb 𝒟 i)) +
            ∑ j : Fin s, ω j *
              ∑ i : Fin m₀, wBound (lam j) (tau j) (margProb 𝒞 i) (margProb 𝒟 i) :=
          add_le_add hQ hW
      _ = ∑ i : Fin m₀,
            (ω₀ * qBound (margProb 𝒞 i) (margProb 𝒟 i) +
              ∑ j : Fin s, ω j * wBound (lam j) (tau j) (margProb 𝒞 i) (margProb 𝒟 i)) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have hlog_le : Real.logb 2 T ≤ Real.logb 2 (rho ^ m₀) := by
    calc Real.logb 2 T
        ≤ ∑ i : Fin m₀,
            (ω₀ * qBound (margProb 𝒞 i) (margProb 𝒟 i) +
              ∑ j : Fin s, ω j * wBound (lam j) (tau j) (margProb 𝒞 i) (margProb 𝒟 i)) := hcomb
      _ ≤ ∑ _i : Fin m₀, Real.logb 2 rho :=
          Finset.sum_le_sum fun i _ ↦ hcrit (margProb 𝒞 i) (margProb 𝒟 i) (hmem i)
      _ = (m₀ : ℝ) * Real.logb 2 rho := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.logb 2 (rho ^ m₀) := (Real.logb_pow 2 rho m₀).symm
  have hpow_pos : 0 < rho ^ m₀ := pow_pos (zero_lt_one.trans hrho) m₀
  have hT_pos : 0 < T := hpow_pos.trans hgt
  have hlog_lt : Real.logb 2 (rho ^ m₀) < Real.logb 2 T :=
    (Real.logb_lt_logb_iff one_lt_two hpow_pos hT_pos).mpr hgt
  linarith

/-- **Convex-combination upper-bound criterion on arbitrary finite ground sets**: under the same
convex-combination hypotheses on `marginalDomain rho` (`1 < rho`), every recovering pair `(𝒜, ℬ)`
of nonempty families of subsets of a finite ground type `α` satisfies
`(#𝒜 : ℝ) * (#ℬ : ℝ) ≤ rho ^ Fintype.card α`. -/
theorem card_mul_le_pow_of_convex_comb_le {α : Type*} [Fintype α] [DecidableEq α]
    {rho : ℝ} (hrho : 1 < rho) {s : ℕ} {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀)
    {ω lam tau : Fin s → ℝ} (hω : ∀ j, 0 ≤ ω j) (hsum : ω₀ + ∑ j : Fin s, ω j = 1)
    (hlam : ∀ j, 0 ≤ lam j) (htau : ∀ j, lam j ≤ tau j) (htau1 : ∀ j, tau j ≤ 1)
    (hcrit : ∀ x y : ℝ, (x, y) ∈ marginalDomain rho →
      ω₀ * qBound x y + ∑ j : Fin s, ω j * wBound (lam j) (tau j) x y ≤ Real.logb 2 rho)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ rho ^ Fintype.card α := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hfin := card_mul_le_pow_of_convex_comb_le_fin hrho hω₀ hω hsum hlam htau htau1 hcrit
    h𝒜.map hℬ.map (hrec.map_equiv e)
  simpa only [Finset.card_map] using hfin

end ConvexCombinationCriterion

/-! ### 2. Main Recovering-Pair Upper Bound and Growth-Rate Consequences -/

section MainUpperBound

/-- Pointwise criterion verification for Costa's six-weight convex combination in terms of the
explicit linear combination `ω₀ * qBound x y + ∑ j, ω j * wBound (lam j) (tau j) x y`. -/
theorem costa_convex_comb_le_logb_muConst {x y : ℝ} (hxy : (x, y) ∈ marginalDomain muConst) :
    costaWeight0 * qBound x y +
      ∑ j : Fin 5, costaWeight j * wBound (costaLambda j) (costaTau j) x y ≤
        Real.logb 2 muConst := by
  rw [← gCombined_def]
  exact gCombined_le_logb_muConst hxy

/-- **Costa's upper bound for recovering pairs** in terms of `muConst`: every recovering pair
`(𝒜, ℬ)` of nonempty families of subsets of a finite ground type `α` satisfies
`(#𝒜 : ℝ) * (#ℬ : ℝ) ≤ muConst ^ Fintype.card α`. -/
theorem recovering_card_mul_le_muConst_pow {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ muConst ^ Fintype.card α :=
  card_mul_le_pow_of_convex_comb_le one_lt_muConst costaWeight0_pos.le
    (fun j ↦ (costaWeight_pos j).le) costaWeight0_add_sum_costaWeight
    costaLambda_nonneg costaLambda_le_costaTau costaTau_le_one
    (fun _ _ hxy ↦ costa_convex_comb_le_logb_muConst hxy) h𝒜 hℬ hrec

/-- **Main upper bound for recovering pairs**: every recovering pair `(𝒜, ℬ)` of nonempty families
of subsets of a finite ground type `α` satisfies
`(#𝒜 : ℝ) * (#ℬ : ℝ) ≤ (223949 / 100000 : ℝ) ^ Fintype.card α`. -/
theorem recovering_card_mul_le_costa_pow {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ (223949 / 100000 : ℝ) ^ Fintype.card α := by
  rw [← muConst_def]
  exact recovering_card_mul_le_muConst_pow h𝒜 hℬ hrec

/-- Specialization of `recovering_card_mul_le_costa_pow` to nonempty families on `Fin n`:
`(#𝒜 : ℝ) * (#ℬ : ℝ) ≤ (223949 / 100000 : ℝ) ^ n`. -/
theorem recovering_card_mul_le_costa_pow_fin {n : ℕ}
    {𝒜 ℬ : Finset (Finset (Fin n))} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ (223949 / 100000 : ℝ) ^ n := by
  simpa only [Fintype.card_fin] using recovering_card_mul_le_costa_pow h𝒜 hℬ hrec

/-- Exact natural-number form of Costa's recovering-pair bound for arbitrary (possibly empty)
recovering pairs `(𝒜, ℬ)` on a finite ground type `α`:
`100000 ^ Fintype.card α * (#𝒜 * #ℬ) ≤ 223949 ^ Fintype.card α`. -/
theorem recovering_pow_mul_card_mul_le_costa_pow {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    100000 ^ Fintype.card α * (#𝒜 * #ℬ) ≤ 223949 ^ Fintype.card α := by
  by_cases h𝒜 : 𝒜.Nonempty
  · by_cases hℬ : ℬ.Nonempty
    · have hreal := recovering_card_mul_le_costa_pow h𝒜 hℬ hrec
      rw [div_pow] at hreal
      have hmul : (100000 : ℝ) ^ Fintype.card α * ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤
          (223949 : ℝ) ^ Fintype.card α :=
        (le_div_iff₀' (by positivity)).mp hreal
      exact_mod_cast hmul
    · rw [Finset.not_nonempty_iff_eq_empty.mp hℬ, Finset.card_empty, mul_zero, mul_zero]
      exact Nat.zero_le _
  · rw [Finset.not_nonempty_iff_eq_empty.mp h𝒜, Finset.card_empty, zero_mul, mul_zero]
    exact Nat.zero_le _

/-- Strict separation below the `(9 / 4) ^ |α|` cancellative threshold: on any nonempty finite
ground type `α`, every recovering pair `(𝒜, ℬ)` satisfies
`(#𝒜 : ℝ) * (#ℬ : ℝ) < (9 / 4 : ℝ) ^ Fintype.card α`. -/
theorem recovering_card_mul_lt_nine_div_four_pow {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {𝒜 ℬ : Finset (Finset α)} (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    (#𝒜 : ℝ) * (#ℬ : ℝ) < (9 / 4 : ℝ) ^ Fintype.card α := by
  have hnat : (100000 : ℝ) ^ Fintype.card α * ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤
      (223949 : ℝ) ^ Fintype.card α := by
    exact_mod_cast recovering_pow_mul_card_mul_le_costa_pow hrec
  have hle : (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ (223949 / 100000 : ℝ) ^ Fintype.card α := by
    rw [div_pow]
    exact (le_div_iff₀' (by positivity)).mpr hnat
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have hpow_lt : (223949 / 100000 : ℝ) ^ Fintype.card α < (9 / 4 : ℝ) ^ Fintype.card α :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) hpos.ne'
  exact hle.trans_lt hpow_lt

/-- Exact integer bound on the extremal recovering-pair product:
`100000 ^ n * Finset.maxRecoveringPairProd n ≤ 223949 ^ n` for every `n : ℕ`. -/
theorem pow_mul_maxRecoveringPairProd_le_costa_pow (n : ℕ) :
    100000 ^ n * Finset.maxRecoveringPairProd n ≤ 223949 ^ n := by
  obtain ⟨𝒜, ℬ, hrec, hcard⟩ := Finset.exists_isRecoveringPair_card_mul_eq n
  have h := recovering_pow_mul_card_mul_le_costa_pow hrec
  rwa [Fintype.card_fin, hcard] at h

/-- Real-valued bound on the extremal recovering-pair product:
`(Finset.maxRecoveringPairProd n : ℝ) ≤ (223949 / 100000 : ℝ) ^ n` for every `n : ℕ`. -/
theorem maxRecoveringPairProd_le_costa_pow (n : ℕ) :
    (Finset.maxRecoveringPairProd n : ℝ) ≤ (223949 / 100000 : ℝ) ^ n := by
  have hnat : (100000 : ℝ) ^ n * (Finset.maxRecoveringPairProd n : ℝ) ≤ (223949 : ℝ) ^ n := by
    exact_mod_cast pow_mul_maxRecoveringPairProd_le_costa_pow n
  rw [div_pow]
  exact (le_div_iff₀' (by positivity)).mpr hnat

/-- Upper bound on the asymptotic Fekete growth rate of recovering pairs:
`Finset.recoveringGrowthRate ≤ 223949 / 100000`. -/
theorem recoveringGrowthRate_le_costa : Finset.recoveringGrowthRate ≤ 223949 / 100000 := by
  rw [Finset.recoveringGrowthRate_def]
  refine ciSup_le fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hpow : (Finset.maxRecoveringPairProd n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹) ≤
      ((223949 / 100000 : ℝ) ^ (n : ℕ)) ^ (((n : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (maxRecoveringPairProd_le_costa_pow n)
      (inv_nonneg.mpr hn_pos.le)
  rwa [← Real.rpow_natCast (223949 / 100000 : ℝ) (n : ℕ), ← Real.rpow_mul (by norm_num),
    mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at hpow

/-- Strict exponential separation between the recovering-pair growth rate and the cancellative-pair
threshold `9 / 4 = 2.25`: `Finset.recoveringGrowthRate < 9 / 4`. -/
theorem recoveringGrowthRate_lt_nine_div_four : Finset.recoveringGrowthRate < 9 / 4 :=
  recoveringGrowthRate_le_costa.trans_lt (by norm_num)

/-- Two-sided enclosure `2 ≤ Finset.recoveringGrowthRate ≤ 223949 / 100000` for the recovering-pair
Fekete growth rate. -/
theorem recoveringGrowthRate_mem_Icc :
    Finset.recoveringGrowthRate ∈ Set.Icc (2 : ℝ) (223949 / 100000) :=
  ⟨Finset.two_le_recoveringGrowthRate, recoveringGrowthRate_le_costa⟩

end MainUpperBound

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

section IntendedDomainWitnesses

private lemma card_filter_lt_fin_of_le {k n : ℕ} (hkn : k ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) = k := by
  let emb : Fin k ↪ Fin n := ⟨fun j ↦ ⟨j.1, j.2.trans_le hkn⟩, fun a b h ↦
    Fin.ext (Fin.mk.inj h)⟩
  have himg : (Finset.univ : Finset (Fin k)).map emb =
      Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
  rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma isRecoveringPair_of_bounded {α : Type*} [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)}
    (h₁ : ∀ A₁ ∈ 𝒜, ∀ A₂ ∈ 𝒜, ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, A₁ \ B₁ = A₂ \ B₂ → A₁ = A₂)
    (h₂ : ∀ A₁ ∈ 𝒜, ∀ A₂ ∈ 𝒜, ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ \ A₁ = B₂ \ A₂ → B₁ = B₂) :
    Finset.IsRecoveringPair 𝒜 ℬ :=
  Finset.isRecoveringPair_iff.mpr
    ⟨fun _ _ hA₁ hA₂ _ _ hB₁ hB₂ ↦ h₁ _ hA₁ _ hA₂ _ hB₁ _ hB₂,
     fun _ _ hA₁ hA₂ _ _ hB₁ hB₂ ↦ h₂ _ hA₁ _ hA₂ _ hB₁ _ hB₂⟩

/-- Exact cardinality `#(Finset.disjointLeftFamily k n) = 2 ^ k` whenever `k ≤ n`, proved in Lean
with standard axioms. -/
theorem card_disjointLeftFamily_of_le {k n : ℕ} (hkn : k ≤ n) :
    #(Finset.disjointLeftFamily k n) = 2 ^ k := by
  rw [Finset.disjointLeftFamily_def, Finset.card_powerset, card_filter_lt_fin_of_le hkn]

/-- Exact cardinality `#(Finset.disjointRightFamily k n) = 2 ^ (n - k)` whenever `k ≤ n`, proved in
standard Lean axioms. -/
theorem card_disjointRightFamily_of_le {k n : ℕ} (hkn : k ≤ n) :
    #(Finset.disjointRightFamily k n) = 2 ^ (n - k) := by
  have hprod := Finset.card_mul_disjointLeftFamily_disjointRightFamily k n
  rw [card_disjointLeftFamily_of_le hkn] at hprod
  have hrhs : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [hrhs] at hprod
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) hprod

/-- Arbitrary-dimension intended-domain witness: for every `1 ≤ k` and `k < n` (hence `2 ≤ n`),
`Finset.disjointLeftFamily k n` and `Finset.disjointRightFamily k n` are multi-set families
(`2 ≤ #𝒜`, `2 ≤ #ℬ`) forming a nonempty recovering pair on `Fin n` with `#𝒜 * #ℬ = 2 ^ n` and
satisfying `(#𝒜 : ℝ) * (#ℬ : ℝ) ≤ (223949 / 100000 : ℝ) ^ n` purely in Lean with standard
axioms. -/
theorem disjointHalves_recovering_witness {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (Finset.disjointLeftFamily k n).Nonempty ∧
      (Finset.disjointRightFamily k n).Nonempty ∧
      2 ≤ #(Finset.disjointLeftFamily k n) ∧
      2 ≤ #(Finset.disjointRightFamily k n) ∧
      Finset.IsRecoveringPair (Finset.disjointLeftFamily k n) (Finset.disjointRightFamily k n) ∧
      #(Finset.disjointLeftFamily k n) * #(Finset.disjointRightFamily k n) = 2 ^ n ∧
      ((#(Finset.disjointLeftFamily k n) : ℝ) *
        (#(Finset.disjointRightFamily k n) : ℝ)) ≤ (223949 / 100000 : ℝ) ^ n := by
  have hL : 2 ≤ #(Finset.disjointLeftFamily k n) := by
    rw [card_disjointLeftFamily_of_le hkn.le]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk)
  have hR : 2 ≤ #(Finset.disjointRightFamily k n) := by
    rw [card_disjointRightFamily_of_le hkn.le]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hprod := Finset.card_mul_disjointLeftFamily_disjointRightFamily k n
  have hle : ((#(Finset.disjointLeftFamily k n) : ℝ) *
      (#(Finset.disjointRightFamily k n) : ℝ)) ≤ (223949 / 100000 : ℝ) ^ n := by
    have hcast : ((#(Finset.disjointLeftFamily k n) : ℝ) *
        (#(Finset.disjointRightFamily k n) : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast hprod
    rw [hcast]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  exact ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hL, hR,
    Finset.isRecoveringPair_disjointLeftFamily_disjointRightFamily k n, hprod, hle⟩

/-- Left family `{{0}, {1, 2}}` of an overlapping, non-disjoint-support recovering pair on
`Fin 3`. -/
def overlappingThreeLeft : Finset (Finset (Fin 3)) :=
  {{0}, {1, 2}}

/-- Definitional unfolding of `overlappingThreeLeft`. -/
theorem overlappingThreeLeft_def :
    overlappingThreeLeft = ({{0}, {1, 2}} : Finset (Finset (Fin 3))) := by rfl

/-- Membership characterization for `overlappingThreeLeft`. -/
@[simp, grind =] theorem mem_overlappingThreeLeft {A : Finset (Fin 3)} :
    A ∈ overlappingThreeLeft ↔ A = {0} ∨ A = {1, 2} := by
  simp [overlappingThreeLeft_def]

/-- Exact cardinality `#overlappingThreeLeft = 2`. -/
@[simp, grind =] theorem card_overlappingThreeLeft : #overlappingThreeLeft = 2 := by
  rw [overlappingThreeLeft_def]
  decide

/-- Right family `{{1}, {0, 2}}` of an overlapping, non-disjoint-support recovering pair on
`Fin 3`. -/
def overlappingThreeRight : Finset (Finset (Fin 3)) :=
  {{1}, {0, 2}}

/-- Definitional unfolding of `overlappingThreeRight`. -/
theorem overlappingThreeRight_def :
    overlappingThreeRight = ({{1}, {0, 2}} : Finset (Finset (Fin 3))) := by rfl

/-- Membership characterization for `overlappingThreeRight`. -/
@[simp, grind =] theorem mem_overlappingThreeRight {B : Finset (Fin 3)} :
    B ∈ overlappingThreeRight ↔ B = {1} ∨ B = {0, 2} := by
  simp [overlappingThreeRight_def]

/-- Exact cardinality `#overlappingThreeRight = 2`. -/
@[simp, grind =] theorem card_overlappingThreeRight : #overlappingThreeRight = 2 := by
  rw [overlappingThreeRight_def]
  decide

/-- `(overlappingThreeLeft, overlappingThreeRight)` is a recovering pair on `Fin 3` with
overlapping coordinate supports (not a disjoint-support partition), proved in Lean with standard
axioms. -/
theorem isRecoveringPair_overlappingThree :
    Finset.IsRecoveringPair overlappingThreeLeft overlappingThreeRight := by
  rw [overlappingThreeLeft_def, overlappingThreeRight_def]
  exact isRecoveringPair_of_bounded (by decide) (by decide)

/-- Every coordinate marginal of `overlappingThreeLeft` and `overlappingThreeRight` equals `1 / 2`
and therefore lies strictly inside `marginalDomain muConst`. -/
theorem margProb_overlappingThree_mem_marginalDomain (i : Fin 3) :
    margProb overlappingThreeLeft i = 1 / 2 ∧
      margProb overlappingThreeRight i = 1 / 2 ∧
      (margProb overlappingThreeLeft i, margProb overlappingThreeRight i) ∈
        marginalDomain muConst := by
  have hL : #(overlappingThreeLeft.filter (i ∈ ·)) = 1 := by
    rw [overlappingThreeLeft_def]
    revert i
    decide
  have hR : #(overlappingThreeRight.filter (i ∈ ·)) = 1 := by
    rw [overlappingThreeRight_def]
    revert i
    decide
  have ha : margProb overlappingThreeLeft i = 1 / 2 := by
    rw [margProb_def, hL, card_overlappingThreeLeft]
    norm_num
  have hb : margProb overlappingThreeRight i = 1 / 2 := by
    rw [margProb_def, hR, card_overlappingThreeRight]
    norm_num
  refine ⟨ha, hb, ?_⟩
  rw [mem_marginalDomain, muConst_def, ha, hb]
  norm_num

/-- Left `3`-set family `{∅, {0, 1}, {2, 3}}` of an overlapping recovering pair on `Fin 4` with
non-half marginals `1 / 3` on every coordinate. -/
def overlappingFourLeft : Finset (Finset (Fin 4)) :=
  {∅, {0, 1}, {2, 3}}

/-- Definitional unfolding of `overlappingFourLeft`. -/
theorem overlappingFourLeft_def :
    overlappingFourLeft = ({∅, {0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by rfl

/-- Membership characterization for `overlappingFourLeft`. -/
@[simp, grind =] theorem mem_overlappingFourLeft {A : Finset (Fin 4)} :
    A ∈ overlappingFourLeft ↔ A = ∅ ∨ A = {0, 1} ∨ A = {2, 3} := by
  simp [overlappingFourLeft_def]

/-- Exact cardinality `#overlappingFourLeft = 3`. -/
@[simp, grind =] theorem card_overlappingFourLeft : #overlappingFourLeft = 3 := by
  rw [overlappingFourLeft_def]
  decide

/-- Right `3`-set family `{∅, {1, 2}, {0, 3}}` of an overlapping recovering pair on `Fin 4` with
non-half marginals `1 / 3` on every coordinate. -/
def overlappingFourRight : Finset (Finset (Fin 4)) :=
  {∅, {1, 2}, {0, 3}}

/-- Definitional unfolding of `overlappingFourRight`. -/
theorem overlappingFourRight_def :
    overlappingFourRight = ({∅, {1, 2}, {0, 3}} : Finset (Finset (Fin 4))) := by rfl

/-- Membership characterization for `overlappingFourRight`. -/
@[simp, grind =] theorem mem_overlappingFourRight {B : Finset (Fin 4)} :
    B ∈ overlappingFourRight ↔ B = ∅ ∨ B = {1, 2} ∨ B = {0, 3} := by
  simp [overlappingFourRight_def]

/-- Exact cardinality `#overlappingFourRight = 3` (hence product `9 > 2 ^ 3`). -/
@[simp, grind =] theorem card_overlappingFourRight : #overlappingFourRight = 3 := by
  rw [overlappingFourRight_def]
  decide

/-- `(overlappingFourLeft, overlappingFourRight)` is a genuine `3 × 3` overlapping recovering pair
on `Fin 4`, proved under standard Lean axioms. -/
theorem isRecoveringPair_overlappingFour :
    Finset.IsRecoveringPair overlappingFourLeft overlappingFourRight := by
  rw [overlappingFourLeft_def, overlappingFourRight_def]
  exact isRecoveringPair_of_bounded (by decide) (by decide)

/-- Every coordinate marginal of `(overlappingFourLeft, overlappingFourRight)` on `Fin 4` equals
`1 / 3` and satisfies `max(a_i, 1 - a_i) * max(b_i, 1 - b_i) = 4 / 9 < muConst⁻¹`, so every
coordinate pair `(a_i, b_i)` lies strictly inside `marginalDomain muConst` away from `{0, 1/2, 1}`
(proved under standard Lean axioms). -/
theorem margProb_overlappingFour_mem_marginalDomain (i : Fin 4) :
    margProb overlappingFourLeft i = 1 / 3 ∧
      margProb overlappingFourRight i = 1 / 3 ∧
      max (margProb overlappingFourLeft i) (1 - margProb overlappingFourLeft i) *
          max (margProb overlappingFourRight i) (1 - margProb overlappingFourRight i) <
        muConst⁻¹ ∧
      (margProb overlappingFourLeft i, margProb overlappingFourRight i) ∈
        marginalDomain muConst := by
  have hL : #(overlappingFourLeft.filter (i ∈ ·)) = 1 := by
    rw [overlappingFourLeft_def]
    revert i
    decide
  have hR : #(overlappingFourRight.filter (i ∈ ·)) = 1 := by
    rw [overlappingFourRight_def]
    revert i
    decide
  have ha : margProb overlappingFourLeft i = 1 / 3 := by
    rw [margProb_def, hL, card_overlappingFourLeft]
    norm_num
  have hb : margProb overlappingFourRight i = 1 / 3 := by
    rw [margProb_def, hR, card_overlappingFourRight]
    norm_num
  have hstrict :
      max (margProb overlappingFourLeft i) (1 - margProb overlappingFourLeft i) *
          max (margProb overlappingFourRight i) (1 - margProb overlappingFourRight i) <
        muConst⁻¹ := by
    rw [ha, hb, muConst_def]
    norm_num
  refine ⟨ha, hb, hstrict, ?_⟩
  rw [mem_marginalDomain, ha, hb]
  exact ⟨by norm_num, by norm_num, by rw [muConst_def]; norm_num⟩

/-- Joint intended-domain non-vacuity theorem for Costa's convex-combination criterion and the
`Fin 4` overlapping recovering pair `(overlappingFourLeft, overlappingFourRight)`:
1. Costa's parameter tuple `(muConst, costaWeight0, costaWeight, costaLambda, costaTau)` jointly
   satisfies every hypothesis of `card_mul_le_pow_of_convex_comb_le`;
2. `(overlappingFourLeft, overlappingFourRight)` is a nonempty `3 × 3` recovering pair on `Fin 4`
   with non-disjoint supports (`∃ A ∈ 𝒜, ∃ B ∈ ℬ, (A ∩ B).Nonempty`);
3. Every coordinate marginal pair `(a_i, b_i) = (1 / 3, 1 / 3)` lies strictly inside
   `marginalDomain muConst` and satisfies `gCombined a_i b_i ≤ Real.logb 2 muConst`; and
4. `(#overlappingFourLeft : ℝ) * (#overlappingFourRight : ℝ) = 9 ≤ (223949 / 100000 : ℝ) ^ 4`. -/
theorem costa_criterion_joint_witness_overlappingFour :
    1 < muConst ∧
      0 < costaWeight0 ∧
      (∀ j : Fin 5, 0 < costaWeight j) ∧
      costaWeight0 + ∑ j : Fin 5, costaWeight j = 1 ∧
      (∀ j : Fin 5, 0 ≤ costaLambda j ∧ costaLambda j ≤ costaTau j ∧ costaTau j ≤ 1) ∧
      overlappingFourLeft.Nonempty ∧
      overlappingFourRight.Nonempty ∧
      #overlappingFourLeft = 3 ∧
      #overlappingFourRight = 3 ∧
      Finset.IsRecoveringPair overlappingFourLeft overlappingFourRight ∧
      (∃ A ∈ overlappingFourLeft, ∃ B ∈ overlappingFourRight, (A ∩ B).Nonempty) ∧
      (∀ i : Fin 4,
        (margProb overlappingFourLeft i, margProb overlappingFourRight i) ∈
          marginalDomain muConst ∧
        gCombined (margProb overlappingFourLeft i) (margProb overlappingFourRight i) ≤
          Real.logb 2 muConst) ∧
      (#overlappingFourLeft : ℝ) * (#overlappingFourRight : ℝ) ≤
        (223949 / 100000 : ℝ) ^ 4 := by
  have hneL : overlappingFourLeft.Nonempty :=
    Finset.card_pos.mp (by rw [card_overlappingFourLeft]; decide)
  have hneR : overlappingFourRight.Nonempty :=
    Finset.card_pos.mp (by rw [card_overlappingFourRight]; decide)
  have hoverlap : ∃ A ∈ overlappingFourLeft, ∃ B ∈ overlappingFourRight, (A ∩ B).Nonempty := by
    refine ⟨{0, 1}, ?_, {1, 2}, ?_, ⟨1, ?_⟩⟩
    · rw [overlappingFourLeft_def]; decide
    · rw [overlappingFourRight_def]; decide
    · decide
  refine ⟨one_lt_muConst, costaWeight0_pos, costaWeight_pos, costaWeight0_add_sum_costaWeight,
    fun j ↦ ⟨costaLambda_nonneg j, costaLambda_le_costaTau j, costaTau_le_one j⟩,
    hneL, hneR, card_overlappingFourLeft, card_overlappingFourRight,
    isRecoveringPair_overlappingFour, hoverlap,
    fun i ↦ ⟨(margProb_overlappingFour_mem_marginalDomain i).2.2.2,
      gCombined_le_logb_muConst (margProb_overlappingFour_mem_marginalDomain i).2.2.2⟩,
    recovering_card_mul_le_costa_pow_fin hneL hneR isRecoveringPair_overlappingFour⟩

end IntendedDomainWitnesses

end Papers.arxiv_2610_03851

end
