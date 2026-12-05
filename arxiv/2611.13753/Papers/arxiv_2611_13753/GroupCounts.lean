module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Papers.arxiv_2611_13753.LocalSylow
public import Papers.arxiv_2611_13753.Truncation

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2611_13753.KubiliusModel
import Papers.arxiv_2611_13753.KubiliusSieve
import Papers.arxiv_2611_13753.PrimeSums

/-!
# Group-Count L2 Comparisons (`lem:groups`)

Formalizes Lemma `lem:groups` (`eq:elementaryLtwo` and the `W`, `C`, `C_σ` L² error bounds) from
`arXiv:2611.13753v1`, comparing `nonCyclicSylowCount`, `commonTotientDedekindPrimes`,
`commonTotientSigmaPrimes`, and `elemAbelianSylowCount` against the arithmetic occupancy counts
`occupancyCount` and truncated vector `truncArithCoordVec` under `unifIntMeasure x`, using
standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ArithmeticFunction

namespace ProbabilityTheory

open ArithmeticFunction

section SquarefullHelpers

private lemma tsum_prime_one_div_sq_lt_top :
    Summable (fun q : ℕ ↦ if q.Prime then (1 / (q : ℝ) ^ 2) else 0) := by
  have hS : Summable (fun q : ℕ ↦ 1 / (q : ℝ) ^ 2) := by
    simp [one_div]
  exact Summable.of_nonneg_of_le (f := fun q : ℕ ↦ 1 / (q : ℝ) ^ 2)
    (fun _ ↦ by split_ifs <;> positivity)
    (fun q ↦ by
      split_ifs
      · exact le_rfl
      · exact div_nonneg zero_le_one (sq_nonneg (q : ℝ))) hS

theorem integral_sq_squarefullPrimeCount_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∫ n, (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ) ^ 2
        ∂unifIntMeasure x ≤ C := by
  set S2 : ℝ := ∑' q : ℕ, if q.Prime then (1 / (q : ℝ) ^ 2) else 0
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  refine ⟨2 * S2 + 2 * S2 ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 ≤ x := by linarith
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by exact_mod_cast hx1))
  have hdiv_fl : x / (⌊x⌋₊ : ℝ) ≤ 2 := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx1)
    rw [div_le_iff₀ hfl_pos]; linarith
  let P2 : Finset ℕ := Nat.primesLE ⌊x⌋₊
  have hP2_pr : ∀ q ∈ P2, q.Prime := fun q hq ↦ (Nat.mem_primesLE.mp hq).2
  have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊,
      (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ) ≤
        ∑ q ∈ P2, if q ^ 2 ∣ n then (1 : ℝ) else 0 := fun n hn ↦ by
    have hn_le : n ≤ ⌊x⌋₊ := (mem_Icc.mp hn).2
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hsub : (Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n) ⊆
        P2.filter (fun q ↦ q ^ 2 ∣ n) := fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqP, hqd⟩
      have hqp := (Nat.mem_primesLE.mp hqP).2
      have hq_le : q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
        ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hqd)
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq_le.trans hn_le, hqp⟩, hqd⟩
    calc (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ)
        ≤ ((P2.filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ = ∑ q ∈ P2, if q ^ 2 ∣ n then (1 : ℝ) else 0 := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hS2_bd : (∑ q ∈ P2, (1 / (q : ℝ) ^ 2)) ≤ S2 := by
    calc (∑ q ∈ P2, (1 / (q : ℝ) ^ 2))
        = ∑ q ∈ P2, (if q.Prime then 1 / (q : ℝ) ^ 2 else 0) :=
          sum_congr rfl fun q hq ↦ by simp [hP2_pr q hq]
      _ ≤ S2 := tsum_prime_one_div_sq_lt_top.sum_le_tsum P2
          fun _ _ ↦ by split_ifs <;> positivity
  have hsplit : ∀ n : ℕ, (∑ q ∈ P2, if q ^ 2 ∣ n then (1 : ℝ) else 0) ^ 2 =
      (∑ q ∈ P2, if q ^ 2 ∣ n then (1 : ℝ) else 0) +
        ∑ q ∈ P2, ∑ ℓ ∈ P2.erase q,
          if q ^ 2 * ℓ ^ 2 ∣ n then (1 : ℝ) else 0 := fun n ↦ by
    rw [sq, sum_mul]
    have h1 : (∑ q ∈ P2, (if q ^ 2 ∣ n then (1 : ℝ) else 0) *
          ∑ ℓ ∈ P2, if ℓ ^ 2 ∣ n then (1 : ℝ) else 0) =
        ∑ q ∈ P2, ((if q ^ 2 ∣ n then (1 : ℝ) else 0) +
          ∑ ℓ ∈ P2.erase q, if q ^ 2 * ℓ ^ 2 ∣ n then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun q hq ↦ ?_
      rw [mul_sum, ← add_sum_erase P2 _ hq]
      congr 1
      · split_ifs <;> norm_num
      · refine sum_congr rfl fun ℓ hℓ ↦ ?_
        have hne : q ≠ ℓ := (ne_of_mem_erase hℓ).symm
        have hcop : Nat.Coprime (q ^ 2) (ℓ ^ 2) :=
          ((Nat.coprime_primes (hP2_pr q hq)
            (hP2_pr ℓ (mem_of_mem_erase hℓ))).mpr hne).pow 2 2
        by_cases hq2 : q ^ 2 ∣ n <;> by_cases hℓ2 : ℓ ^ 2 ∣ n
        · simp [hq2, hℓ2, hcop.mul_dvd_of_dvd_of_dvd hq2 hℓ2]
        · have : ¬ q ^ 2 * ℓ ^ 2 ∣ n := fun h ↦ hℓ2 ((dvd_mul_left _ _).trans h)
          simp [hq2, hℓ2, this]
        · have : ¬ q ^ 2 * ℓ ^ 2 ∣ n := fun h ↦ hq2 ((dvd_mul_right _ _).trans h)
          simp [hq2, hℓ2, this]
        · have : ¬ q ^ 2 * ℓ ^ 2 ∣ n := fun h ↦ hq2 ((dvd_mul_right _ _).trans h)
          simp [hq2, hℓ2, this]
    rw [h1, sum_add_distrib]
  have hdiag : (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ q ∈ P2, if q ^ 2 ∣ n then (1 : ℝ) else 0) /
      (⌊x⌋₊ : ℝ) ≤ 2 * S2 := by
    rw [sum_comm]
    have hs : (∑ q ∈ P2, ∑ n ∈ Icc 1 ⌊x⌋₊, if q ^ 2 ∣ n then (1 : ℝ) else 0) ≤
        x * ∑ q ∈ P2, (1 / (q : ℝ) ^ 2) := by
      rw [mul_sum]; refine sum_le_sum fun q hq ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hcard := Nat.card_filter_dvd_Icc_le
        (Nat.succ_le_of_lt (pow_pos (hP2_pr q hq).pos 2)) hx0
      exact hcard.trans_eq (by push_cast; ring)
    calc (∑ q ∈ P2, ∑ n ∈ Icc 1 ⌊x⌋₊,
            if q ^ 2 ∣ n then (1 : ℝ) else 0) / (⌊x⌋₊ : ℝ)
        ≤ (x / (⌊x⌋₊ : ℝ)) * ∑ q ∈ P2, (1 / (q : ℝ) ^ 2) := by
          rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right hs hfl_pos.le
      _ ≤ 2 * S2 :=
          mul_le_mul hdiv_fl hS2_bd (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hoff : (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ q ∈ P2, ∑ ℓ ∈ P2.erase q,
        if q ^ 2 * ℓ ^ 2 ∣ n then (1 : ℝ) else 0) / (⌊x⌋₊ : ℝ) ≤
      2 * S2 ^ 2 := by
    rw [sum_comm]
    have hcomm : (∑ q ∈ P2, ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ ℓ ∈ P2.erase q,
          if q ^ 2 * ℓ ^ 2 ∣ n then (1 : ℝ) else 0) =
        ∑ q ∈ P2, ∑ ℓ ∈ P2.erase q, ∑ n ∈ Icc 1 ⌊x⌋₊,
          if q ^ 2 * ℓ ^ 2 ∣ n then (1 : ℝ) else 0 :=
      sum_congr rfl fun _ _ ↦ sum_comm
    rw [hcomm]
    have hs : (∑ q ∈ P2, ∑ ℓ ∈ P2.erase q, ∑ n ∈ Icc 1 ⌊x⌋₊,
          if q ^ 2 * ℓ ^ 2 ∣ n then (1 : ℝ) else 0) ≤
        x * (∑ q ∈ P2, (1 / (q : ℝ) ^ 2)) ^ 2 := by
      calc (∑ q ∈ P2, ∑ ℓ ∈ P2.erase q, ∑ n ∈ Icc 1 ⌊x⌋₊,
              if q ^ 2 * ℓ ^ 2 ∣ n then (1 : ℝ) else 0)
          ≤ ∑ q ∈ P2, ∑ ℓ ∈ P2.erase q,
              x * ((1 / (q : ℝ) ^ 2) * (1 / (ℓ : ℝ) ^ 2)) := by
            refine sum_le_sum fun q hq ↦ sum_le_sum fun ℓ hℓ ↦ ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
            have hq2_pos : 0 < q ^ 2 := pow_pos (hP2_pr q hq).pos 2
            have hℓ2_pos : 0 < ℓ ^ 2 := pow_pos (hP2_pr ℓ (mem_of_mem_erase hℓ)).pos 2
            have hcard := Nat.card_filter_dvd_Icc_le
              (Nat.succ_le_of_lt (mul_pos hq2_pos hℓ2_pos)) hx0
            exact hcard.trans_eq (by push_cast; ring)
        _ ≤ ∑ q ∈ P2, ∑ ℓ ∈ P2, x * ((1 / (q : ℝ) ^ 2) * (1 / (ℓ : ℝ) ^ 2)) :=
            sum_le_sum fun q _ ↦ sum_le_sum_of_subset_of_nonneg (erase_subset q P2)
              fun _ _ _ ↦ by positivity
        _ = x * (∑ q ∈ P2, (1 / (q : ℝ) ^ 2)) ^ 2 := by
            rw [sq, sum_mul, mul_sum]; simp_rw [mul_sum]
    calc (∑ q ∈ P2, ∑ ℓ ∈ P2.erase q, ∑ n ∈ Icc 1 ⌊x⌋₊,
            if q ^ 2 * ℓ ^ 2 ∣ n then (1 : ℝ) else 0) / (⌊x⌋₊ : ℝ)
        ≤ (x / (⌊x⌋₊ : ℝ)) * (∑ q ∈ P2, (1 / (q : ℝ) ^ 2)) ^ 2 := by
          rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right hs hfl_pos.le
      _ ≤ 2 * S2 ^ 2 :=
          mul_le_mul hdiv_fl (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hS2_bd 2)
            (sq_nonneg _) (by positivity)
  rw [integral_unifIntMeasure hx1]
  have hsum_sq : (∑ n ∈ Icc 1 ⌊x⌋₊,
        (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ) ^ 2) /
      (⌊x⌋₊ : ℝ) ≤ 2 * S2 + 2 * S2 ^ 2 := by
    have hle1 : (∑ n ∈ Icc 1 ⌊x⌋₊,
        (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ) ^ 2) ≤
        ∑ n ∈ Icc 1 ⌊x⌋₊, (∑ q ∈ P2, if q ^ 2 ∣ n then (1 : ℝ) else 0) ^ 2 :=
      sum_le_sum fun n hn ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hpt n hn) 2
    have hsplit_sum :
        (∑ n ∈ Icc 1 ⌊x⌋₊, (∑ q ∈ P2, if q ^ 2 ∣ n then (1 : ℝ) else 0) ^ 2) =
        (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ q ∈ P2, if q ^ 2 ∣ n then (1 : ℝ) else 0) +
          ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ q ∈ P2, ∑ ℓ ∈ P2.erase q,
            if q ^ 2 * ℓ ^ 2 ∣ n then (1 : ℝ) else 0 := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun n _ ↦ hsplit n
    calc (∑ n ∈ Icc 1 ⌊x⌋₊,
            (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ) ^ 2) /
          (⌊x⌋₊ : ℝ)
        ≤ (∑ n ∈ Icc 1 ⌊x⌋₊,
            (∑ q ∈ P2, if q ^ 2 ∣ n then (1 : ℝ) else 0) ^ 2) / (⌊x⌋₊ : ℝ) :=
          div_le_div_of_nonneg_right hle1 hfl_pos.le
      _ = _ := by rw [hsplit_sum, add_div]
      _ ≤ 2 * S2 + 2 * S2 ^ 2 := add_le_add hdiag hoff
  linarith

end SquarefullHelpers

section WandC

/-- First part of Lemma `lem:groups`: `W(n) - C_2(n)` has bounded `L^2(P_x)` norm. -/
theorem integral_sq_nonCyclicSylow_sub_occupancy_le (K : ℕ) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∫ n, ((nonCyclicSylowCount n : ℝ) -
        occupancyCount K (Sum.inl ⟨0, hK⟩) n) ^ 2 ∂unifIntMeasure x ≤ C := by
  obtain ⟨C₀, hC₀, hsq⟩ := integral_sq_squarefullPrimeCount_le
  refine ⟨2 * 4 + 2 * C₀ + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsq] with x hx1 hsq_x
  have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊,
      ((nonCyclicSylowCount n : ℝ) - occupancyCount K (Sum.inl ⟨0, hK⟩) n) ^ 2 ≤
        2 * (2 : ℝ) ^ 2 +
          2 * (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ) ^ 2 :=
    fun n hn ↦ by
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have htot_pos : 0 < n.totient := Nat.totient_pos.mpr hn1
      have hcar_dvd : carmichael n ∣ n.totient := carmichael_dvd_totient n
      have hdiv_pos : 0 < n.totient / carmichael n :=
        Nat.div_pos (Nat.le_of_dvd htot_pos hcar_dvd)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero htot_pos.ne' hcar_dvd))
      let A := (n.totient / carmichael n).primeFactors
      let B := (Nat.primesLE (n + 1)).filter
        (fun q ↦ 5 ≤ q ∧ 2 ≤ posClassWitnessCount q n)
      let E23 : Finset ℕ := {2, 3}
      let E2 := (Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)
      have hA_sub : A ⊆ B ∪ (E23 ∪ E2) := fun q hq ↦ by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqdvd := Nat.dvd_of_mem_primeFactors hq
        have hq_tot : q ∣ n.totient := hqdvd.trans (Nat.div_dvd_of_dvd hcar_dvd)
        have hqn : q ≤ n := (Nat.le_of_dvd htot_pos hq_tot).trans (Nat.totient_le n)
        have hqP : q ∈ Nat.primesLE (n + 1) := Nat.mem_primesLE.mpr ⟨by omega, hqp⟩
        by_cases hq5 : 5 ≤ q
        · have hq2 : q ≠ 2 := by omega
          have h2w := (prime_dvd_totient_div_carmichael_iff hn1 hqp hq2).mp hqdvd
          by_cases hq2d : q ^ 2 ∣ n
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hqP, hq2d⟩))
          · simp only [hq2d, ↓reduceIte, add_zero] at h2w
            exact mem_union_left _ (mem_filter.mpr ⟨hqP, hq5, h2w⟩)
        · have hq23 : q = 2 ∨ q = 3 := by
            have := hqp.two_le
            interval_cases q
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hqp (by decide)
          rcases hq23 with rfl | rfl
          · exact mem_union_right _ (mem_union_left _ (by simp [E23]))
          · exact mem_union_right _ (mem_union_left _ (by simp [E23]))
      have hB_sub : B ⊆ A ∪ E23 := fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hqP, hq5, h2w⟩
        have hqp := (Nat.mem_primesLE.mp hqP).2
        have hqdvd := (prime_dvd_totient_div_carmichael_iff hn1 hqp (by omega)).mpr (by omega)
        exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, hdiv_pos.ne'⟩)
      have hA_eq : nonCyclicSylowCount n = A.card := by
        rw [nonCyclicSylowCount_def, cardDistinctFactors_eq_card_primeFactors]
      have hB_eq : occupancyCount K (Sum.inl ⟨0, hK⟩) n = B.card := by
        rw [occupancyCount_def]
        simp only [occupancyIndicator_inl, zero_add, sum_boole, Nat.cast_id]
        congr 1; ext q; simp only [B, mem_filter]; tauto
      have hAB1 : (A.card : ℝ) ≤ (B.card : ℝ) + (E23.card : ℝ) + (E2.card : ℝ) := by
        have h1 : A.card ≤ (B ∪ (E23 ∪ E2)).card := card_le_card hA_sub
        have h2 : (B ∪ (E23 ∪ E2)).card ≤ B.card + E23.card + E2.card := by
          have := (card_union_le B (E23 ∪ E2)).trans
            (Nat.add_le_add_left (card_union_le E23 E2) _)
          omega
        exact_mod_cast h1.trans h2
      have hBA1 : (B.card : ℝ) ≤ (A.card : ℝ) + (E23.card : ℝ) := by
        exact_mod_cast (card_le_card hB_sub).trans (card_union_le _ _)
      have hE23 : (E23.card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
      have habs : |(nonCyclicSylowCount n : ℝ) - occupancyCount K (Sum.inl ⟨0, hK⟩) n| ≤
          2 + (E2.card : ℝ) := by
        rw [hA_eq, hB_eq, abs_sub_le_iff]
        have hE2nn : (0 : ℝ) ≤ E2.card := Nat.cast_nonneg _
        constructor <;> linarith
      calc ((nonCyclicSylowCount n : ℝ) - occupancyCount K (Sum.inl ⟨0, hK⟩) n) ^ 2
          = |(nonCyclicSylowCount n : ℝ) - occupancyCount K (Sum.inl ⟨0, hK⟩) n| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (2 + (E2.card : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ 2 * (2 : ℝ) ^ 2 + 2 * (E2.card : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (2 - (E2.card : ℝ))]
  have hint_le : ∫ n, ((nonCyclicSylowCount n : ℝ) -
        occupancyCount K (Sum.inl ⟨0, hK⟩) n) ^ 2 ∂unifIntMeasure x ≤
      ∫ n, (2 * (2 : ℝ) ^ 2 +
        2 * (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ) ^ 2)
        ∂unifIntMeasure x := by
    rw [integral_unifIntMeasure hx1, integral_unifIntMeasure hx1]
    exact div_le_div_of_nonneg_right (sum_le_sum hpt) (by positivity)
  rw [integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul] at hint_le
  linarith

/-- Second part of Lemma `lem:groups`: `C(n) - C_∩(n)` has bounded `L^2(P_x)` norm. -/
theorem integral_sq_commonTotientDedekind_sub_occupancy_le (K : ℕ) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∫ n, ((commonTotientDedekindPrimes n : ℝ) -
        occupancyCount K (Sum.inr ()) n) ^ 2 ∂unifIntMeasure x ≤ C := by
  obtain ⟨C₀, hC₀, hsq⟩ := integral_sq_squarefullPrimeCount_le
  refine ⟨2 * 4 + 2 * C₀ + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsq] with x hx1 hsq_x
  have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊,
      ((commonTotientDedekindPrimes n : ℝ) - occupancyCount K (Sum.inr ()) n) ^ 2 ≤
        2 * (2 : ℝ) ^ 2 +
          2 * (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ) ^ 2 :=
    fun n hn ↦ by
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have htot_pos : 0 < n.totient := Nat.totient_pos.mpr hn1
      have hgcd_pos : 0 < Nat.gcd n.totient (dedekindPsi n) := Nat.gcd_pos_of_pos_left _ htot_pos
      let A := (Nat.gcd n.totient (dedekindPsi n)).primeFactors
      let B := (Nat.primesLE (n + 1)).filter
        (fun q ↦ 5 ≤ q ∧ 1 ≤ posClassWitnessCount q n ∧ 1 ≤ negClassWitnessCount q n)
      let E23 : Finset ℕ := {2, 3}
      let E2 := (Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)
      have hA_sub : A ⊆ B ∪ (E23 ∪ E2) := fun q hq ↦ by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqdvd := Nat.dvd_of_mem_primeFactors hq
        have hq_tot : q ∣ n.totient := hqdvd.trans (Nat.gcd_dvd_left _ _)
        have hqn : q ≤ n := (Nat.le_of_dvd htot_pos hq_tot).trans (Nat.totient_le n)
        have hqP : q ∈ Nat.primesLE (n + 1) := Nat.mem_primesLE.mpr ⟨by omega, hqp⟩
        by_cases hq5 : 5 ≤ q
        · rcases (prime_dvd_gcd_totient_dedekindPsi_iff hn1 hqp).mp hqdvd with hq2 | h2w
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hqP, hq2⟩))
          · exact mem_union_left _ (mem_filter.mpr ⟨hqP, hq5, h2w⟩)
        · have hq23 : q = 2 ∨ q = 3 := by
            have := hqp.two_le
            interval_cases q
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hqp (by decide)
          rcases hq23 with rfl | rfl
          · exact mem_union_right _ (mem_union_left _ (by simp [E23]))
          · exact mem_union_right _ (mem_union_left _ (by simp [E23]))
      have hB_sub : B ⊆ A ∪ E23 := fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hqP, _, h2w⟩
        have hqp := (Nat.mem_primesLE.mp hqP).2
        have hqdvd := (prime_dvd_gcd_totient_dedekindPsi_iff hn1 hqp).mpr (Or.inr h2w)
        exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, hgcd_pos.ne'⟩)
      have hA_eq : commonTotientDedekindPrimes n = A.card := by
        rw [commonTotientDedekindPrimes_def, cardDistinctFactors_eq_card_primeFactors]
      have hB_eq : occupancyCount K (Sum.inr ()) n = B.card := by
        rw [occupancyCount_def]
        simp only [occupancyIndicator_inr, sum_boole, Nat.cast_id]
        congr 1; ext q; simp only [B, mem_filter]; tauto
      have hAB1 : (A.card : ℝ) ≤ (B.card : ℝ) + (E23.card : ℝ) + (E2.card : ℝ) := by
        have h1 : A.card ≤ (B ∪ (E23 ∪ E2)).card := card_le_card hA_sub
        have h2 : (B ∪ (E23 ∪ E2)).card ≤ B.card + E23.card + E2.card := by
          have := (card_union_le B (E23 ∪ E2)).trans
            (Nat.add_le_add_left (card_union_le E23 E2) _)
          omega
        exact_mod_cast h1.trans h2
      have hBA1 : (B.card : ℝ) ≤ (A.card : ℝ) + (E23.card : ℝ) := by
        exact_mod_cast (card_le_card hB_sub).trans (card_union_le _ _)
      have hE23 : (E23.card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
      have habs : |(commonTotientDedekindPrimes n : ℝ) - occupancyCount K (Sum.inr ()) n| ≤
          2 + (E2.card : ℝ) := by
        rw [hA_eq, hB_eq, abs_sub_le_iff]
        have hE2nn : (0 : ℝ) ≤ E2.card := Nat.cast_nonneg _
        constructor <;> linarith
      calc ((commonTotientDedekindPrimes n : ℝ) - occupancyCount K (Sum.inr ()) n) ^ 2
          = |(commonTotientDedekindPrimes n : ℝ) - occupancyCount K (Sum.inr ()) n| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (2 + (E2.card : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ 2 * (2 : ℝ) ^ 2 + 2 * (E2.card : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (2 - (E2.card : ℝ))]
  have hint_le : ∫ n, ((commonTotientDedekindPrimes n : ℝ) -
        occupancyCount K (Sum.inr ()) n) ^ 2 ∂unifIntMeasure x ≤
      ∫ n, (2 * (2 : ℝ) ^ 2 +
        2 * (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ) ^ 2)
        ∂unifIntMeasure x := by
    rw [integral_unifIntMeasure hx1, integral_unifIntMeasure hx1]
    exact div_le_div_of_nonneg_right (sum_le_sum hpt) (by positivity)
  rw [integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul] at hint_le
  linarith

end WandC

section SigmaComparison

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_apply, hp.divisors, sum_pair hp.ne_one.symm]
  simp [add_comm]

private lemma dedekindPsi_eq_sigma_of_squarefree {m : ℕ} (hm0 : m ≠ 0)
    (hm_sf : ∀ p ∈ m.primeFactors, m.factorization p = 1) :
    dedekindPsi m = sigma 1 m := by
  rw [isMultiplicative_dedekindPsi.multiplicative_factorization dedekindPsi hm0,
    isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm0]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  dsimp only
  rw [hm_sf p hp, pow_one, dedekindPsi_apply_prime hpp, sigma_one_prime hpp]

private lemma card_primeFactors_le_log_div {k : ℕ} (hk : 1 ≤ k) :
    (k.primeFactors.card : ℝ) ≤ Real.log k / Real.log 2 := by
  have hk0 : k ≠ 0 := by omega
  have hpow : 2 ^ k.primeFactors.card ≤ k := by
    calc 2 ^ k.primeFactors.card
        = ∏ _p ∈ k.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hfe : 1 ≤ k.factorization p :=
            hpp.factorization_pos_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hp)
          exact hpp.two_le.trans (Nat.le_self_pow (by omega) p)
      _ = k := Nat.prod_factorization_pow_eq_self hk0
  have hlog : (k.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog

private lemma dedekindPsi_le_sq {s : ℕ} (hs : 1 ≤ s) : dedekindPsi s ≤ s ^ 2 := by
  have hs0 : s ≠ 0 := by omega
  rw [isMultiplicative_dedekindPsi.multiplicative_factorization dedekindPsi hs0,
    Finsupp.prod, Nat.support_factorization]
  have hsq : s ^ 2 = ∏ p ∈ s.primeFactors, p ^ (2 * s.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs0, Finsupp.prod,
      Nat.support_factorization, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm]
  rw [hsq]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ s.factorization p :=
    hpp.factorization_pos_of_dvd hs0 (Nat.dvd_of_mem_primeFactors hp)
  rw [dedekindPsi_apply_prime_pow hpp he]
  have hle_e : p ^ (s.factorization p - 1) ≤ p ^ s.factorization p :=
    Nat.pow_le_pow_right hpp.pos (Nat.sub_le _ _)
  have h2_le : 2 ≤ p ^ s.factorization p :=
    hpp.two_le.trans (Nat.le_self_pow (by omega) p)
  calc p ^ s.factorization p + p ^ (s.factorization p - 1)
      ≤ p ^ s.factorization p + p ^ s.factorization p := Nat.add_le_add_left hle_e _
    _ = 2 * p ^ s.factorization p := by ring
    _ ≤ p ^ s.factorization p * p ^ s.factorization p := Nat.mul_le_mul_right _ h2_le
    _ = p ^ (2 * s.factorization p) := by rw [← pow_add, two_mul]

private lemma sigma_one_le_four_mul_sq {s : ℕ} (hs : 1 ≤ s) : sigma 1 s ≤ 4 * s ^ 2 := by
  rw [sigma_apply]
  have hsub : s.divisors ⊆ range (s + 1) := fun d hd ↦
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hs (Nat.dvd_of_mem_divisors hd)))
  calc (∑ d ∈ s.divisors, d ^ 1)
      ≤ ∑ d ∈ range (s + 1), d := by
        simpa using sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    _ ≤ (s + 1) * (s + 1) := by
        simpa [card_range, smul_eq_mul] using
          sum_le_card_nsmul (range (s + 1)) id (s + 1) fun d hd ↦ (mem_range.mp hd).le
    _ ≤ 4 * s ^ 2 := by nlinarith

private lemma squarefull_factorization_pow {s : ℕ} (hs : 1 ≤ s)
    (hsf : ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ s = a ^ 2 * b ^ 3 := by
  have hs0 : s ≠ 0 := by omega
  let b := ∏ p ∈ s.primeFactors.filter (fun p ↦ Odd (s.factorization p)), p
  let a := ∏ p ∈ s.primeFactors,
    p ^ ((s.factorization p - (if Odd (s.factorization p) then 3 else 0)) / 2)
  refine ⟨a, b, Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _,
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos, ?_⟩
  have hb3 : b ^ 3 = ∏ p ∈ s.primeFactors,
      p ^ (if Odd (s.factorization p) then 3 else 0) := by
    rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not s.primeFactors
      (fun p ↦ Odd (s.factorization p))]
    have h1 : (∏ p ∈ s.primeFactors.filter (fun p ↦ Odd (s.factorization p)),
          p ^ (if Odd (s.factorization p) then 3 else 0)) =
        ∏ p ∈ s.primeFactors.filter (fun p ↦ Odd (s.factorization p)), p ^ 3 :=
      Finset.prod_congr rfl fun p hp ↦ by simp [(mem_filter.mp hp).2]
    have h2 : (∏ p ∈ s.primeFactors.filter (fun p ↦ ¬ Odd (s.factorization p)),
          p ^ (if Odd (s.factorization p) then 3 else 0)) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by simp [(mem_filter.mp hp).2]
    rw [h1, h2, mul_one]
  have ha2 : a ^ 2 = ∏ p ∈ s.primeFactors,
      p ^ (2 * ((s.factorization p - (if Odd (s.factorization p) then 3 else 0)) / 2)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm]
  rw [ha2, hb3, ← Finset.prod_mul_distrib]
  conv_lhs =>
    rw [← Nat.prod_factorization_pow_eq_self hs0, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [← pow_add]
  congr 1
  have hge2 := hsf p hp
  by_cases hodd : Odd (s.factorization p)
  · simp only [hodd, ↓reduceIte]
    have hge3 : 3 ≤ s.factorization p := by rcases hodd with ⟨k, hk⟩; omega
    have hev : Even (s.factorization p - 3) := by
      rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    obtain ⟨m, hm⟩ := hev
    omega
  · simp only [hodd, ↓reduceIte, Nat.sub_zero, add_zero]
    have hev : Even (s.factorization p) := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, hm⟩ := hev
    omega

/-- Last part of Lemma `lem:groups`: `C(n) - C_σ(n)` has bounded `L^2(P_x)` norm. -/
theorem integral_sq_commonTotientDedekind_sub_sigma_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∫ n, ((commonTotientDedekindPrimes n : ℝ) -
        commonTotientSigmaPrimes n) ^ 2 ∂unifIntMeasure x ≤ C := by
  have hsum_a : Summable (fun a : ℕ ↦ (a : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa [one_div] using (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  have hsum_b : Summable (fun b : ℕ ↦ (b : ℝ) ^ (-(9 / 4 : ℝ))) := by
    simpa [one_div] using (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 9 / 4))
  set Sa : ℝ := ∑' a : ℕ, (a : ℝ) ^ (-(3 / 2 : ℝ))
  set Sb : ℝ := ∑' b : ℕ, (b : ℝ) ^ (-(9 / 4 : ℝ))
  let C₀ : ℝ := 2 * (Real.log 4 + 16) / Real.log 2
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨2 * C₀ ^ 2 * Sa * Sb + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 ≤ x := by linarith
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by exact_mod_cast hx1))
  have hdiv_fl : x / (⌊x⌋₊ : ℝ) ≤ 2 := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx1)
    rw [div_le_iff₀ hfl_pos]; linarith
  have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊,
      ((commonTotientDedekindPrimes n : ℝ) - commonTotientSigmaPrimes n) ^ 2 ≤
        C₀ ^ 2 * ∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊,
          if a ^ 2 * b ^ 3 ∣ n then ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) else 0 :=
    fun n hn ↦ by
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hn_le : n ≤ ⌊x⌋₊ := (mem_Icc.mp hn).2
      have hn0 : n ≠ 0 := by omega
      let S := n.primeFactors.filter (fun p ↦ 2 ≤ n.factorization p)
      let s := ∏ p ∈ S, p ^ n.factorization p
      let m := n / s
      have hs_pos : 1 ≤ s := Finset.prod_pos fun p hp ↦
        pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have hs_dvd : s ∣ n := by
        have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p ^ n.factorization p)
          (filter_subset (fun p ↦ 2 ≤ n.factorization p) n.primeFactors)
        rwa [← Nat.support_factorization, ← Finsupp.prod,
          Nat.prod_factorization_pow_eq_self hn0] at h1
      have hms : m * s = n := Nat.div_mul_cancel hs_dvd
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ hn0 (by rw [← hms, hm0, zero_mul])
      have hm0 : m ≠ 0 := by omega
      have hs0 : s ≠ 0 := by omega
      have hs_fac : ∀ p : ℕ, s.factorization p = if p ∈ S then n.factorization p else 0 :=
        fun p ↦ by
          have hsum_app : ∀ (T : Finset ℕ) (g : ℕ → ℕ →₀ ℕ),
              (∑ r ∈ T, g r) p = ∑ r ∈ T, g r p := fun T g ↦ by
            induction T using Finset.induction_on with
            | empty => simp
            | @insert r T hrt ih => simp [Finset.sum_insert hrt]
          dsimp [s]
          rw [Nat.factorization_prod fun r hr ↦
            pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).ne_zero,
            hsum_app]
          simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          by_cases hpS : p ∈ S
          · simp only [hpS, ↓reduceIte]
            rw [Finset.sum_eq_single p]
            · have hpp := Nat.prime_of_mem_primeFactors (mem_filter.mp hpS).1
              rw [hpp.factorization_self, mul_one]
            · intro r hr hrp
              have hrp_pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
              rw [hrp_pr.factorization, Finsupp.single_apply,
                ite_eq_right_iff.mpr fun h ↦ absurd h hrp, mul_zero]
            · intro hp_abs; exact absurd hpS hp_abs
          · simp only [hpS, ↓reduceIte]
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hrp_pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
            have hrp : r ≠ p := fun h ↦ hpS (h ▸ hr)
            rw [hrp_pr.factorization, Finsupp.single_apply,
              ite_eq_right_iff.mpr fun h ↦ absurd h hrp, mul_zero]
      have hm_fac : ∀ p : ℕ, m.factorization p = if p ∈ S then 0 else n.factorization p :=
        fun p ↦ by
          have hn_fac : n.factorization p = m.factorization p + s.factorization p := by
            rw [← hms, Nat.factorization_mul hm0 hs0, Finsupp.add_apply]
          rw [hs_fac p] at hn_fac
          split_ifs at hn_fac ⊢ <;> omega
      have hcop : Nat.Coprime m s := by
        by_contra hnc
        obtain ⟨p, hpp, hpm, hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
        have h1 : 1 ≤ m.factorization p := hpp.factorization_pos_of_dvd hm0 hpm
        have h2 : 1 ≤ s.factorization p := hpp.factorization_pos_of_dvd hs0 hps
        rw [hm_fac p] at h1; rw [hs_fac p] at h2
        split_ifs at h1 h2 <;> omega
      have hm_sf : ∀ p ∈ m.primeFactors, m.factorization p = 1 := fun p hp ↦ by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpm := Nat.dvd_of_mem_primeFactors hp
        have hp_n : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hpp, hpm.trans (Dvd.intro s hms), hn0⟩
        have h1 : 1 ≤ m.factorization p := hpp.factorization_pos_of_dvd hm0 hpm
        rw [hm_fac p] at h1
        have hp_notS : p ∉ S := fun hpS ↦ by simp [hpS] at h1
        have hlt2 : n.factorization p < 2 := by
          by_contra hge2; push Not at hge2
          exact hp_notS (mem_filter.mpr ⟨hp_n, hge2⟩)
        have hm_eq : m.factorization p = n.factorization p := by simp [hm_fac p, hp_notS]
        have hnpos : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn0
          (hpm.trans (Dvd.intro s hms))
        omega
      have hsf_s : ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p := fun p hp ↦ by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hps := Nat.dvd_of_mem_primeFactors hp
        have h1 : 1 ≤ s.factorization p := hpp.factorization_pos_of_dvd hs0 hps
        rw [hs_fac p] at h1
        have hpS : p ∈ S := by by_contra hnot; simp [hnot] at h1
        have hge2 := (mem_filter.mp hpS).2
        simpa [hs_fac p, hpS] using hge2
      have hpsi_eq := isMultiplicative_dedekindPsi.map_mul_of_coprime hcop
      have hsig_eq := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
      have hms_eq : dedekindPsi m = sigma 1 m :=
        dedekindPsi_eq_sigma_of_squarefree hm0 hm_sf
      rw [hms] at hpsi_eq hsig_eq
      have hpsi_s_pos : 0 < dedekindPsi s := by
        rw [isMultiplicative_dedekindPsi.multiplicative_factorization dedekindPsi hs0,
          Finsupp.prod, Nat.support_factorization]
        refine Finset.prod_pos fun p hp ↦ ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have he := hpp.factorization_pos_of_dvd hs0 (Nat.dvd_of_mem_primeFactors hp)
        rw [dedekindPsi_apply_prime_pow hpp he]
        exact Nat.add_pos_left (pow_pos hpp.pos _) _
      have hsig_s_pos : 0 < sigma 1 s := by
        rw [sigma_apply]
        exact Finset.sum_pos (fun d hd ↦ pow_pos (Nat.pos_of_ne_zero
          (ne_zero_of_dvd_ne_zero hs0 (Nat.dvd_of_mem_divisors hd))) 1)
          ⟨1, Nat.one_mem_divisors.mpr hs0⟩
      have htot_pos : 0 < n.totient := Nat.totient_pos.mpr hn1
      have hgcd1_pos : 0 < Nat.gcd n.totient (dedekindPsi n) :=
        Nat.gcd_pos_of_pos_left _ htot_pos
      have hgcd2_pos : 0 < Nat.gcd n.totient (sigma 1 n) :=
        Nat.gcd_pos_of_pos_left _ htot_pos
      let A := (Nat.gcd n.totient (dedekindPsi n)).primeFactors
      let B := (Nat.gcd n.totient (sigma 1 n)).primeFactors
      have hA_sub : A ⊆ B ∪ (dedekindPsi s).primeFactors := fun q hq ↦ by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqdvd := Nat.dvd_of_mem_primeFactors hq
        have hqt : q ∣ n.totient := hqdvd.trans (Nat.gcd_dvd_left _ _)
        have hqpsi : q ∣ dedekindPsi n := hqdvd.trans (Nat.gcd_dvd_right _ _)
        by_cases hqsig : q ∣ sigma 1 n
        · exact mem_union_left _ (Nat.mem_primeFactors.mpr
            ⟨hqp, Nat.dvd_gcd hqt hqsig, hgcd2_pos.ne'⟩)
        · rw [hpsi_eq] at hqpsi
          rw [hsig_eq, ← hms_eq] at hqsig
          rcases hqp.dvd_mul.mp hqpsi with hqm | hqs
          · exact False.elim (hqsig (dvd_mul_of_dvd_left hqm _))
          · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hqp, hqs, hpsi_s_pos.ne'⟩)
      have hB_sub : B ⊆ A ∪ (sigma 1 s).primeFactors := fun q hq ↦ by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqdvd := Nat.dvd_of_mem_primeFactors hq
        have hqt : q ∣ n.totient := hqdvd.trans (Nat.gcd_dvd_left _ _)
        have hqsig : q ∣ sigma 1 n := hqdvd.trans (Nat.gcd_dvd_right _ _)
        by_cases hqpsi : q ∣ dedekindPsi n
        · exact mem_union_left _ (Nat.mem_primeFactors.mpr
            ⟨hqp, Nat.dvd_gcd hqt hqpsi, hgcd1_pos.ne'⟩)
        · rw [hsig_eq] at hqsig
          rw [hpsi_eq, hms_eq] at hqpsi
          rcases hqp.dvd_mul.mp hqsig with hqm | hqs
          · exact False.elim (hqpsi (dvd_mul_of_dvd_left hqm _))
          · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hqp, hqs, hsig_s_pos.ne'⟩)
      have hdiff_le : |(commonTotientDedekindPrimes n : ℝ) - commonTotientSigmaPrimes n| ≤
          ((dedekindPsi s).primeFactors.card : ℝ) + ((sigma 1 s).primeFactors.card : ℝ) := by
        rw [commonTotientDedekindPrimes_def, commonTotientSigmaPrimes_def,
          cardDistinctFactors_eq_card_primeFactors, cardDistinctFactors_eq_card_primeFactors,
          abs_sub_le_iff]
        have h1 : (A.card : ℝ) ≤
            (B.card : ℝ) + ((dedekindPsi s).primeFactors.card : ℝ) := by
          exact_mod_cast (card_le_card hA_sub).trans (card_union_le _ _)
        have h2 : (B.card : ℝ) ≤ (A.card : ℝ) + ((sigma 1 s).primeFactors.card : ℝ) := by
          exact_mod_cast (card_le_card hB_sub).trans (card_union_le _ _)
        have hnn1 : (0 : ℝ) ≤ (dedekindPsi s).primeFactors.card := Nat.cast_nonneg _
        have hnn2 : (0 : ℝ) ≤ (sigma 1 s).primeFactors.card := Nat.cast_nonneg _
        constructor <;> linarith
      have hs_real_pos : (1 : ℝ) ≤ s := by exact_mod_cast hs_pos
      have hlog_s_le : Real.log (s : ℝ) ≤ 8 * (s : ℝ) ^ (1 / 8 : ℝ) := by
        have hu : 0 < (s : ℝ) ^ (1 / 8 : ℝ) := by positivity
        have h1 : Real.log ((s : ℝ) ^ (1 / 8 : ℝ)) ≤ (s : ℝ) ^ (1 / 8 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hu
        rw [Real.log_rpow (by linarith)] at h1
        linarith
      have hbd1 : ((dedekindPsi s).primeFactors.card : ℝ) ≤
          (Real.log 4 + 16 * (s : ℝ) ^ (1 / 8 : ℝ)) / Real.log 2 := by
        have h1 := card_primeFactors_le_log_div hpsi_s_pos
        have h2 : Real.log (dedekindPsi s : ℝ) ≤ Real.log (4 * (s : ℝ) ^ 2) :=
          Real.log_le_log (by exact_mod_cast hpsi_s_pos)
            (by exact_mod_cast (dedekindPsi_le_sq hs_pos).trans (by nlinarith))
        have h3 : Real.log (4 * (s : ℝ) ^ 2) = Real.log 4 + 2 * Real.log (s : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
        exact h1.trans (div_le_div_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le)
      have hbd2 : ((sigma 1 s).primeFactors.card : ℝ) ≤
          (Real.log 4 + 16 * (s : ℝ) ^ (1 / 8 : ℝ)) / Real.log 2 := by
        have h1 := card_primeFactors_le_log_div hsig_s_pos
        have h2 : Real.log (sigma 1 s : ℝ) ≤ Real.log (4 * (s : ℝ) ^ 2) :=
          Real.log_le_log (by exact_mod_cast hsig_s_pos)
            (by exact_mod_cast sigma_one_le_four_mul_sq hs_pos)
        have h3 : Real.log (4 * (s : ℝ) ^ 2) = Real.log 4 + 2 * Real.log (s : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
        exact h1.trans (div_le_div_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le)
      have hs18 : (1 : ℝ) ≤ (s : ℝ) ^ (1 / 8 : ℝ) :=
        Real.one_le_rpow hs_real_pos (by norm_num)
      have habs_s : |(commonTotientDedekindPrimes n : ℝ) - commonTotientSigmaPrimes n| ≤
          C₀ * (s : ℝ) ^ (1 / 8 : ℝ) := by
        have hsum_bd : ((dedekindPsi s).primeFactors.card : ℝ) +
              ((sigma 1 s).primeFactors.card : ℝ) ≤
            2 * (Real.log 4 + 16 * (s : ℝ) ^ (1 / 8 : ℝ)) / Real.log 2 := by
          rw [show 2 * (Real.log 4 + 16 * (s : ℝ) ^ (1 / 8 : ℝ)) / Real.log 2 =
            (Real.log 4 + 16 * (s : ℝ) ^ (1 / 8 : ℝ)) / Real.log 2 +
            (Real.log 4 + 16 * (s : ℝ) ^ (1 / 8 : ℝ)) / Real.log 2 by ring]
          exact add_le_add hbd1 hbd2
        have hnum : Real.log 4 + 16 * (s : ℝ) ^ (1 / 8 : ℝ) ≤
            (Real.log 4 + 16) * (s : ℝ) ^ (1 / 8 : ℝ) := by
          have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
          nlinarith
        have hden := Real.log_pos one_lt_two
        have hdiv : 2 * (Real.log 4 + 16 * (s : ℝ) ^ (1 / 8 : ℝ)) / Real.log 2 ≤
            C₀ * (s : ℝ) ^ (1 / 8 : ℝ) := by
          dsimp [C₀]
          rw [show 2 * (Real.log 4 + 16) / Real.log 2 * (s : ℝ) ^ (1 / 8 : ℝ) =
            2 * ((Real.log 4 + 16) * (s : ℝ) ^ (1 / 8 : ℝ)) / Real.log 2 by ring]
          exact div_le_div_of_nonneg_right (by linarith) hden.le
        exact hdiff_le.trans (hsum_bd.trans hdiv)
      have hsq_s : ((commonTotientDedekindPrimes n : ℝ) - commonTotientSigmaPrimes n) ^ 2 ≤
          C₀ ^ 2 * (s : ℝ) ^ (1 / 4 : ℝ) := by
        calc ((commonTotientDedekindPrimes n : ℝ) - commonTotientSigmaPrimes n) ^ 2
            = |(commonTotientDedekindPrimes n : ℝ) - commonTotientSigmaPrimes n| ^ 2 :=
              (sq_abs _).symm
          _ ≤ (C₀ * (s : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs_s 2
          _ = C₀ ^ 2 * ((s : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
          _ = C₀ ^ 2 * (s : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast ((s : ℝ) ^ (1 / 8 : ℝ)) 2,
                ← Real.rpow_mul (by positivity)]
              norm_num
      obtain ⟨a, b, ha1, hb1, hs_ab⟩ := squarefull_factorization_pow hs_pos hsf_s
      have hs_le_n : s ≤ n := Nat.le_of_dvd hn1 hs_dvd
      have ha_le : a ≤ ⌊x⌋₊ := by
        have h1 : a ≤ a ^ 2 := Nat.le_self_pow (by decide) a
        have h2 : a ^ 2 ≤ s := by rw [hs_ab]; exact Nat.le_mul_of_pos_right _ (pow_pos hb1 3)
        exact h1.trans (h2.trans (hs_le_n.trans hn_le))
      have hb_le : b ≤ ⌊x⌋₊ := by
        have h1 : b ≤ b ^ 3 := Nat.le_self_pow (by decide) b
        have h2 : b ^ 3 ≤ s := by
          rw [hs_ab, mul_comm]; exact Nat.le_mul_of_pos_right _ (pow_pos ha1 2)
        exact h1.trans (h2.trans (hs_le_n.trans hn_le))
      have hab_dvd : a ^ 2 * b ^ 3 ∣ n := hs_ab ▸ hs_dvd
      let f : ℕ → ℕ → ℝ := fun a' b' ↦
        if a' ^ 2 * b' ^ 3 ∣ n then ((a' ^ 2 * b' ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) else 0
      have h1 : f a b ≤ ∑ b' ∈ Icc 1 ⌊x⌋₊, f a b' :=
        single_le_sum (fun _ _ ↦ by dsimp [f]; split_ifs <;> positivity)
          (mem_Icc.mpr ⟨hb1, hb_le⟩)
      have h2 : (∑ b' ∈ Icc 1 ⌊x⌋₊, f a b') ≤
          ∑ a' ∈ Icc 1 ⌊x⌋₊, ∑ b' ∈ Icc 1 ⌊x⌋₊, f a' b' :=
        single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> positivity)
          (mem_Icc.mpr ⟨ha1, ha_le⟩)
      have hfab : f a b = (s : ℝ) ^ (1 / 4 : ℝ) := by
        dsimp [f]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab_dvd h), ← hs_ab]
      exact hsq_s.trans (mul_le_mul_of_nonneg_left (hfab ▸ h1.trans h2) (sq_nonneg _))
  rw [integral_unifIntMeasure hx1]
  have hsum_ab :
      (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊,
        if a ^ 2 * b ^ 3 ∣ n then ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) else 0) /
      (⌊x⌋₊ : ℝ) ≤ 2 * Sa * Sb := by
    rw [sum_comm]
    have hcomm :
        (∑ a ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊,
          if a ^ 2 * b ^ 3 ∣ n then ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) else 0) =
        ∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ Icc 1 ⌊x⌋₊,
          if a ^ 2 * b ^ 3 ∣ n then ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) else 0 :=
      sum_congr rfl fun _ _ ↦ sum_comm
    rw [hcomm]
    have hs : (∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ Icc 1 ⌊x⌋₊,
          if a ^ 2 * b ^ 3 ∣ n then ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) else 0) ≤
        x * Sa * Sb := by
      calc (∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ Icc 1 ⌊x⌋₊,
              if a ^ 2 * b ^ 3 ∣ n then ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) else 0)
          ≤ ∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊,
              x * ((a : ℝ) ^ (-(3 / 2 : ℝ)) * (b : ℝ) ^ (-(9 / 4 : ℝ))) := by
            refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ ?_
            have ha1 := (mem_Icc.mp ha).1
            have hb1 := (mem_Icc.mp hb).1
            have ha_pos : (0 : ℝ) < a := by positivity
            have hb_pos : (0 : ℝ) < b := by positivity
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            have hcard := Nat.card_filter_dvd_Icc_le
              (Nat.succ_le_of_lt (mul_pos (pow_pos ha1 2) (pow_pos hb1 3))) hx0
            have heq :
                ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / ((a ^ 2 * b ^ 3 : ℕ) : ℝ) =
                (a : ℝ) ^ (-(3 / 2 : ℝ)) * (b : ℝ) ^ (-(9 / 4 : ℝ)) := by
              have hcast : ((a ^ 2 * b ^ 3 : ℕ) : ℝ) = (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by
                push_cast; ring
              rw [hcast, Real.mul_rpow (by positivity) (by positivity)]
              simp_rw [← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_natCast (b : ℝ) 3]
              rw [← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hb_pos.le,
                mul_div_mul_comm, ← Real.rpow_sub ha_pos, ← Real.rpow_sub hb_pos]
              norm_num
            calc (((Icc 1 ⌊x⌋₊).filter (a ^ 2 * b ^ 3 ∣ ·)).card : ℝ) *
                  ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
                ≤ (x / ((a ^ 2 * b ^ 3 : ℕ) : ℝ)) *
                    ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = x * (((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) /
                    ((a ^ 2 * b ^ 3 : ℕ) : ℝ)) := by ring
              _ = x * ((a : ℝ) ^ (-(3 / 2 : ℝ)) * (b : ℝ) ^ (-(9 / 4 : ℝ))) := by rw [heq]
        _ = x * (∑ a ∈ Icc 1 ⌊x⌋₊, (a : ℝ) ^ (-(3 / 2 : ℝ))) *
              (∑ b ∈ Icc 1 ⌊x⌋₊, (b : ℝ) ^ (-(9 / 4 : ℝ))) := by
            rw [mul_assoc, sum_mul_sum, mul_sum]; simp_rw [mul_sum]
        _ ≤ x * Sa * Sb := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (hsum_a.sum_le_tsum (Icc 1 ⌊x⌋₊) fun _ _ ↦ by positivity) hx0)
              (hsum_b.sum_le_tsum (Icc 1 ⌊x⌋₊) fun _ _ ↦ by positivity)
              (sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg hx0 (tsum_nonneg fun _ ↦ by
                positivity))
    calc (∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ Icc 1 ⌊x⌋₊,
            if a ^ 2 * b ^ 3 ∣ n then ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) else 0) /
          (⌊x⌋₊ : ℝ)
        ≤ (x * Sa * Sb) / (⌊x⌋₊ : ℝ) := div_le_div_of_nonneg_right hs hfl_pos.le
      _ = (x / (⌊x⌋₊ : ℝ)) * (Sa * Sb) := by ring
      _ ≤ 2 * (Sa * Sb) := mul_le_mul_of_nonneg_right hdiv_fl
          (mul_nonneg (tsum_nonneg fun _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity))
      _ = 2 * Sa * Sb := by ring
  calc (∑ n ∈ Icc 1 ⌊x⌋₊,
          ((commonTotientDedekindPrimes n : ℝ) - commonTotientSigmaPrimes n) ^ 2) /
        (⌊x⌋₊ : ℝ)
      ≤ (∑ n ∈ Icc 1 ⌊x⌋₊,
            C₀ ^ 2 * ∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊,
            if a ^ 2 * b ^ 3 ∣ n then ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
            else 0) /
          (⌊x⌋₊ : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hpt) hfl_pos.le
    _ = C₀ ^ 2 *
          ((∑ n ∈ Icc 1 ⌊x⌋₊, ∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊,
            if a ^ 2 * b ^ 3 ∣ n then ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) else 0) /
          (⌊x⌋₊ : ℝ)) := by rw [← mul_sum, mul_div_assoc]
    _ ≤ C₀ ^ 2 * (2 * Sa * Sb) := mul_le_mul_of_nonneg_left hsum_ab (sq_nonneg _)
    _ ≤ 2 * C₀ ^ 2 * Sa * Sb + 1 := by linarith

end SigmaComparison

end ProbabilityTheory
