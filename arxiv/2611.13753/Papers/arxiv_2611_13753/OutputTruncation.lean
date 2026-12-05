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
public import Papers.arxiv_2611_13753.PrimeSums

import Mathlib.Tactic

/-!
# Output-Prime Truncation Estimates for Occupancy Counts

Helper module for Lemma `lem:trunc` of `arXiv:2611.13753v1`, establishing first- and
second-moment bounds on the output-prime tail $\mathcal{C}_h(n) - \mathcal{C}_h(n; \infty, Q(x))$
under the uniform integer measure $\mathbb{P}_x$, under standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ArithmeticFunction.omega

namespace ProbabilityTheory
open ArithmeticFunction

private lemma sum_sq_cube_le_sum_sq_mul_sum_pow_four {α : Type*} (s : Finset α)
    (a : α → ℝ) (ha : ∀ n ∈ s, 0 ≤ a n) :
    (∑ n ∈ s, a n ^ 2) ^ 3 ≤ (∑ n ∈ s, a n) ^ 2 * (∑ n ∈ s, a n ^ 4) := by
  have hs2_nn : 0 ≤ ∑ n ∈ s, a n ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hs2_nn with hs2_zero | hs2_pos
  · rw [← hs2_zero, zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ pow_nonneg (ha _ ‹_›) 4)
  have hcs1 : (∑ n ∈ s, a n ^ 2) ^ 2 ≤ (∑ n ∈ s, a n) * (∑ n ∈ s, a n ^ 3) := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun n ↦ √(a n)) (fun n ↦ a n * √(a n))
    have hl : (∑ n ∈ s, √(a n) * (a n * √(a n))) = ∑ n ∈ s, a n ^ 2 := by
      refine sum_congr rfl fun n hn ↦ ?_
      calc √(a n) * (a n * √(a n)) = a n * (√(a n) * √(a n)) := by ring
        _ = a n * a n := by rw [Real.mul_self_sqrt (ha n hn)]
        _ = a n ^ 2 := (sq _).symm
    have hr1 : (∑ n ∈ s, √(a n) ^ 2) = ∑ n ∈ s, a n :=
      sum_congr rfl fun n hn ↦ Real.sq_sqrt (ha n hn)
    have hr2 : (∑ n ∈ s, (a n * √(a n)) ^ 2) = ∑ n ∈ s, a n ^ 3 := by
      refine sum_congr rfl fun n hn ↦ ?_
      rw [mul_pow, Real.sq_sqrt (ha n hn)]; ring
    rwa [hl, hr1, hr2] at h
  have hcs2 : (∑ n ∈ s, a n ^ 3) ^ 2 ≤ (∑ n ∈ s, a n ^ 2) * (∑ n ∈ s, a n ^ 4) := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun n ↦ a n) (fun n ↦ a n ^ 2)
    have hl : (∑ n ∈ s, a n * a n ^ 2) = ∑ n ∈ s, a n ^ 3 :=
      sum_congr rfl fun _ _ ↦ by ring
    have hr2 : (∑ n ∈ s, (a n ^ 2) ^ 2) = ∑ n ∈ s, a n ^ 4 :=
      sum_congr rfl fun _ _ ↦ by ring
    rwa [hl, hr2] at h
  have h4 : (∑ n ∈ s, a n ^ 2) ^ 4 ≤
      (∑ n ∈ s, a n) ^ 2 * (∑ n ∈ s, a n ^ 2) * (∑ n ∈ s, a n ^ 4) := by
    calc (∑ n ∈ s, a n ^ 2) ^ 4
        = ((∑ n ∈ s, a n ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ n ∈ s, a n) * (∑ n ∈ s, a n ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = (∑ n ∈ s, a n) ^ 2 * (∑ n ∈ s, a n ^ 3) ^ 2 := mul_pow _ _ 2
      _ ≤ (∑ n ∈ s, a n) ^ 2 * ((∑ n ∈ s, a n ^ 2) * (∑ n ∈ s, a n ^ 4)) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = (∑ n ∈ s, a n) ^ 2 * (∑ n ∈ s, a n ^ 2) * (∑ n ∈ s, a n ^ 4) := by ring
  exact (mul_le_mul_iff_left₀ hs2_pos).mp (by calc
    (∑ n ∈ s, a n ^ 2) ^ 3 * (∑ n ∈ s, a n ^ 2) = (∑ n ∈ s, a n ^ 2) ^ 4 := by ring
    _ ≤ (∑ n ∈ s, a n) ^ 2 * (∑ n ∈ s, a n ^ 2) * (∑ n ∈ s, a n ^ 4) := h4
    _ = ((∑ n ∈ s, a n) ^ 2 * (∑ n ∈ s, a n ^ 4)) * (∑ n ∈ s, a n ^ 2) := by ring)

private lemma rpow_mean_sq_le_mean_one_four {α : Type*} (s : Finset α)
    (a : α → ℝ) (ha : ∀ n ∈ s, 0 ≤ a n) {N : ℝ} (hN : 0 < N) :
    (∑ n ∈ s, a n ^ 2) / N ≤
      ((∑ n ∈ s, a n) / N) ^ (2 / 3 : ℝ) * ((∑ n ∈ s, a n ^ 4) / N) ^ (1 / 3 : ℝ) := by
  have h1 : 0 ≤ (∑ n ∈ s, a n) / N := div_nonneg (sum_nonneg ha) hN.le
  have h2 : 0 ≤ (∑ n ∈ s, a n ^ 2) / N :=
    div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) hN.le
  have h4 : 0 ≤ (∑ n ∈ s, a n ^ 4) / N :=
    div_nonneg (sum_nonneg fun n hn ↦ pow_nonneg (ha n hn) 4) hN.le
  have hcube : ((∑ n ∈ s, a n ^ 2) / N) ^ 3 ≤
      ((∑ n ∈ s, a n) / N) ^ 2 * ((∑ n ∈ s, a n ^ 4) / N) := by
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_succ]
    exact div_le_div_of_nonneg_right
      (sum_sq_cube_le_sum_sq_mul_sum_pow_four s a ha) (pow_pos hN 3).le
  have hrp := Real.rpow_le_rpow (pow_nonneg h2 3) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h313 : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
  have h213 : ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 := by norm_num
  rw [← Real.rpow_natCast ((∑ n ∈ s, a n ^ 2) / N) 3, ← Real.rpow_mul h2, h313, Real.rpow_one,
    Real.mul_rpow (pow_nonneg h1 2) h4, ← Real.rpow_natCast ((∑ n ∈ s, a n) / N) 2,
    ← Real.rpow_mul h1, h213] at hrp
  exact hrp

lemma occupancyIndicator_eq_zero_of_lt {K : ℕ} (h : Fin K ⊕ Unit) {q n : ℕ}
    (hq : n + 2 ≤ q) : occupancyIndicator h q n = 0 := by
  have h0 : posClassWitnessCount q n = 0 := posClassWitnessCount_eq_zero_of_lt hq
  cases h with
  | inl i => rw [occupancyIndicator_inl, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
  | inr _ => rw [occupancyIndicator_inr, ite_eq_right_iff.mpr (fun _ ↦ by omega)]

lemma occupancyIndicator_le_one {K : ℕ} (h : Fin K ⊕ Unit) (q n : ℕ) :
    occupancyIndicator h q n ≤ 1 := by
  cases h with
  | inl i => rw [occupancyIndicator_inl]; split_ifs <;> omega
  | inr _ => rw [occupancyIndicator_inr]; split_ifs <;> omega

lemma outputTruncOccupancyCount_le_occupancyCount {K : ℕ} (Q : ℝ) (h : Fin K ⊕ Unit)
    (n : ℕ) : outputTruncOccupancyCount K Q h n ≤ occupancyCount K h n := by
  rw [outputTruncOccupancyCount_def, occupancyCount_def]
  have hsub : ((Nat.primesLE ⌊Q⌋₊).filter (5 ≤ ·)).filter (fun q : ℕ ↦ q ≤ n + 1) ⊆
      (Nat.primesLE (n + 1)).filter (5 ≤ ·) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hq1, hqn⟩
    rcases mem_filter.mp hq1 with ⟨hqP, hq5⟩
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqn, (Nat.mem_primesLE.mp hqP).2⟩, hq5⟩
  rw [← sum_filter_add_sum_filter_not ((Nat.primesLE ⌊Q⌋₊).filter (5 ≤ ·))
    (fun q : ℕ ↦ q ≤ n + 1)]
  have hzero : ∑ q ∈ ((Nat.primesLE ⌊Q⌋₊).filter (5 ≤ ·)).filter (fun q : ℕ ↦ ¬ q ≤ n + 1),
      occupancyIndicator h q n = 0 :=
    sum_eq_zero fun q hq ↦
      occupancyIndicator_eq_zero_of_lt h (by have := (mem_filter.mp hq).2; omega)
  rw [hzero, add_zero]
  exact sum_le_sum_of_subset hsub

private lemma occupancyCount_sub_outputTrunc_eq {K : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) (h : Fin K ⊕ Unit)
    (n : ℕ) :
    occupancyCount K h n - outputTruncOccupancyCount K Q h n =
      ∑ q ∈ (Nat.primesLE (n + 1)).filter (fun q : ℕ ↦ 5 ≤ q ∧ Q < (q : ℝ)),
        occupancyIndicator h q n := by
  have hfilt : (Nat.primesLE (n + 1)).filter (5 ≤ ·) =
      ((Nat.primesLE (n + 1)).filter (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) ≤ Q)) ∪
        ((Nat.primesLE (n + 1)).filter (fun q : ℕ ↦ 5 ≤ q ∧ Q < (q : ℝ))) := by
    ext q; simp only [mem_union, mem_filter]; constructor
    · rintro ⟨hq, hq5⟩
      rcases le_or_gt (q : ℝ) Q with h1 | h2
      · exact Or.inl ⟨hq, hq5, h1⟩
      · exact Or.inr ⟨hq, hq5, h2⟩
    · rintro (⟨hq, hq5, _⟩ | ⟨hq, hq5, _⟩) <;> exact ⟨hq, hq5⟩
  have hdisj : Disjoint
      ((Nat.primesLE (n + 1)).filter (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) ≤ Q))
      ((Nat.primesLE (n + 1)).filter (fun q : ℕ ↦ 5 ≤ q ∧ Q < (q : ℝ))) := by
    rw [disjoint_left]; intro q h1 h2
    linarith [(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2]
  have hout : outputTruncOccupancyCount K Q h n =
      ∑ q ∈ (Nat.primesLE (n + 1)).filter (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) ≤ Q),
        occupancyIndicator h q n := by
    rw [outputTruncOccupancyCount_def]
    have hsplit : (Nat.primesLE ⌊Q⌋₊).filter (5 ≤ ·) =
        ((Nat.primesLE ⌊Q⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ q ≤ n + 1)) ∪
          ((Nat.primesLE ⌊Q⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ ¬ q ≤ n + 1)) := by
      ext q; simp only [mem_union, mem_filter]; tauto
    have hdisj2 : Disjoint
        ((Nat.primesLE ⌊Q⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ q ≤ n + 1))
        ((Nat.primesLE ⌊Q⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ ¬ q ≤ n + 1)) := by
      rw [disjoint_left]; intro q h1 h2
      exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    have hzero : ∑ q ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ ¬ q ≤ n + 1),
        occupancyIndicator h q n = 0 :=
      sum_eq_zero fun q hq ↦
        occupancyIndicator_eq_zero_of_lt h (by have := (mem_filter.mp hq).2.2; omega)
    rw [hsplit, sum_union hdisj2, hzero, add_zero]
    congr 1; ext q
    simp only [mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hQ]
    tauto
  rw [occupancyCount_def, hfilt, sum_union hdisj, hout, Nat.add_sub_cancel_left]

private lemma occupancyCount_sub_outputTrunc_le_omega_totient {K : ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
    (h : Fin K ⊕ Unit) {n : ℕ} (hn : n ≠ 0) :
    occupancyCount K h n - outputTruncOccupancyCount K Q h n ≤ ω n.totient := by
  rw [occupancyCount_sub_outputTrunc_eq hQ h n, cardDistinctFactors_eq_card_primeFactors]
  let Qrem := (Nat.primesLE (n + 1)).filter (fun q : ℕ ↦ 5 ≤ q ∧ Q < (q : ℝ))
  have hsub : Qrem.filter (fun q : ℕ ↦ occupancyIndicator h q n ≠ 0) ⊆ n.totient.primeFactors := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hq1, hne⟩
    have hqp : q.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hq1).1).2
    have hpos_ge : 1 ≤ posClassWitnessCount q n := by
      cases h with
      | inl i =>
        rw [occupancyIndicator_inl] at hne
        split_ifs at hne with hi
        · omega
        · exact absurd rfl hne
      | inr _ =>
        rw [occupancyIndicator_inr] at hne
        split_ifs at hne with hi
        · exact hi.1
        · exact absurd rfl hne
    rw [posClassWitnessCount_def] at hpos_ge
    obtain ⟨p, hp⟩ := Finset.card_pos.mp
      (by omega : 0 < (n.primeFactors.filter (· ≡ 1 [MOD q])).card)
    rcases mem_filter.mp hp with ⟨hpn, hmod⟩
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hqdvd : q ∣ p - 1 := (Nat.modEq_iff_dvd' hpp.one_le).mp hmod.symm
    have hqt : q ∣ n.totient := (Nat.prime_dvd_totient_iff hn hqp).mpr (Or.inr ⟨p, hpn, hqdvd⟩)
    exact Nat.mem_primeFactors.mpr
      ⟨hqp, hqt, (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'⟩
  calc ∑ q ∈ Qrem, occupancyIndicator h q n
      = ∑ q ∈ Qrem.filter (fun q : ℕ ↦ occupancyIndicator h q n ≠ 0),
          occupancyIndicator h q n := (sum_filter_ne_zero Qrem).symm
    _ ≤ ∑ _q ∈ Qrem.filter (fun q : ℕ ↦ occupancyIndicator h q n ≠ 0), 1 :=
        sum_le_sum fun q _ ↦ occupancyIndicator_le_one h q n
    _ = (Qrem.filter (fun q : ℕ ↦ occupancyIndicator h q n ≠ 0)).card := by simp
    _ ≤ n.totient.primeFactors.card := card_le_card hsub

private lemma prod_two_primes_dvd_of_occupancyIndicator {K : ℕ} (h : Fin K ⊕ Unit) {q n : ℕ}
    (hq5 : 5 ≤ q) (h1 : occupancyIndicator h q n = 1) :
    let a : ℤ := match h with | Sum.inl _ => 1 | Sum.inr () => -1
    ∃ p₁ ∈ n.primeFactors, ∃ p₂ ∈ n.primeFactors,
      p₁ ≠ p₂ ∧ (p₁ : ℤ) ≡ 1 [ZMOD (q : ℤ)] ∧ (p₂ : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
        p₁ * p₂ ∣ n := by
  intro a
  cases h with
  | inl i =>
    rw [occupancyIndicator_inl] at h1
    have hge : 2 ≤ posClassWitnessCount q n := by
      split_ifs at h1 with hi
      omega
    have hlt : 1 < (n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])).card := by
      change 1 < posClassWitnessCount q n; omega
    rcases one_lt_card.mp hlt with ⟨p₁, hp₁, p₂, hp₂, hne⟩
    rcases mem_filter.mp hp₁ with ⟨hp₁n, hmod₁⟩
    rcases mem_filter.mp hp₂ with ⟨hp₂n, hmod₂⟩
    have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁n)
      (Nat.prime_of_mem_primeFactors hp₂n)).mpr hne
    exact ⟨p₁, hp₁n, p₂, hp₂n, hne, Int.natCast_modEq_iff.mpr hmod₁,
      Int.natCast_modEq_iff.mpr hmod₂,
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp₁n)
        (Nat.dvd_of_mem_primeFactors hp₂n)⟩
  | inr _ =>
    rw [occupancyIndicator_inr] at h1
    have hge : 1 ≤ posClassWitnessCount q n ∧ 1 ≤ negClassWitnessCount q n := by
      split_ifs at h1 with hi
      exact hi
    obtain ⟨p₁, hp₁⟩ := card_pos.mp hge.1
    obtain ⟨p₂, hp₂⟩ := card_pos.mp hge.2
    rcases mem_filter.mp hp₁ with ⟨hp₁n, hmod₁⟩
    rcases mem_filter.mp hp₂ with ⟨hp₂n, hmod₂⟩
    have hne : p₁ ≠ p₂ := by
      intro heq; subst heq
      have h12 : (1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] :=
        (Int.natCast_modEq_iff.mpr hmod₁).symm.trans hmod₂
      have hdvd : (q : ℤ) ∣ 2 := by
        simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp h12.symm
      have hqn : q ∣ 2 := Int.natCast_dvd_natCast.mp hdvd
      have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hqn
      omega
    have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁n)
      (Nat.prime_of_mem_primeFactors hp₂n)).mpr hne
    exact ⟨p₁, hp₁n, p₂, hp₂n, hne, Int.natCast_modEq_iff.mpr hmod₁, hmod₂,
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp₁n)
        (Nat.dvd_of_mem_primeFactors hp₂n)⟩

/-- Output-prime first-moment truncation bound (`eq:outmean`). -/
theorem integral_occupancyCount_sub_outputTrunc_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (K : ℕ) (h : Fin K ⊕ Unit),
      ∫ n, ((occupancyCount K h n : ℝ) - outputTruncOccupancyCount K (cutoffQ x) h n)
          ∂unifIntMeasure x ≤
        C / ((Real.iterLog 2 x) ^ 3 * Real.iterLog 3 x) := by
  obtain ⟨C₁, hC₁, hAP⟩ := reciprocalPrimeClassSum_le_all
  let C : ℝ := 128 * C₁ ^ 2 * Real.log 4 / 5 + 1
  refine ⟨C, by positivity, ?_⟩
  have hexp1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (Real.exp 1),
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1] with x hx3 hl2 hl3
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hl2_pos : 0 < Real.iterLog 2 x := lt_of_lt_of_le (Real.exp_pos 1) hl2
  have hQ_gt : Real.exp 1 < cutoffQ x := by
    rw [cutoffQ_def]
    have h1 : Real.exp 1 < (Real.iterLog 2 x) ^ 2 := by nlinarith [hexp1, hl2]
    exact h1.trans_le (pow_le_pow_right₀ (by linarith) (by omega))
  have hQ_pos : 0 ≤ cutoffQ x := (Real.exp_pos 1).le.trans hQ_gt.le
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx1)
  have hdiv_fl : x / (⌊x⌋₊ : ℝ) ≤ 2 := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx1)
    rw [div_le_iff₀ hfl_pos]; linarith
  have hlog3x : 1 + Real.log (Real.log (3 * x)) ≤ 2 * Real.iterLog 2 x := by
    have hexpx : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have hlogx : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexpx
    have hlog3_le : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx3
    have hx_ne : x ≠ 0 := by linarith
    have hll : Real.log (Real.log (3 * x)) ≤ Real.log 2 + Real.iterLog 2 x := by
      have hl3x : Real.log (3 * x) = Real.log 3 + Real.log x := Real.log_mul (by norm_num) hx_ne
      have hle := Real.log_le_log (Real.log_pos (by linarith : 1 < 3 * x))
        (by linarith : Real.log (3 * x) ≤ 2 * Real.log x)
      rwa [Real.log_mul two_ne_zero (by linarith), ← Real.iterLog_two] at hle
    have h2l2 : 2 ≤ Real.iterLog 2 x := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith [Real.log_two_le_one]
  have hlogQ : Real.log (cutoffQ x) = 5 * Real.iterLog 3 x := by
    rw [cutoffQ_def, Real.log_pow, Real.iterLog_three, Real.iterLog_succ]
    norm_num
  intro K h
  let Qset := (Nat.primesLE (⌊x⌋₊ + 1)).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffQ x < (q : ℝ))
  have hsub_sum : ∀ n ∈ Icc 1 ⌊x⌋₊,
      ((occupancyCount K h n : ℝ) - outputTruncOccupancyCount K (cutoffQ x) h n) ≤
        ∑ q ∈ Qset, (occupancyIndicator h q n : ℝ) := by
    intro n hn
    have hle := outputTruncOccupancyCount_le_occupancyCount (cutoffQ x) h n
    rw [← Nat.cast_sub hle, occupancyCount_sub_outputTrunc_eq hQ_pos h n, Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
      (Nat.primesLE_mono (Nat.add_le_add_right (mem_Icc.mp hn).2 1))) fun _ _ _ ↦ by positivity
  rw [integral_unifIntMeasure hx1]
  have h1 : (∑ n ∈ Icc 1 ⌊x⌋₊,
      ((occupancyCount K h n : ℝ) - outputTruncOccupancyCount K (cutoffQ x) h n)) / (⌊x⌋₊ : ℝ) ≤
      (∑ q ∈ Qset, ∑ n ∈ Icc 1 ⌊x⌋₊, (occupancyIndicator h q n : ℝ)) / (⌊x⌋₊ : ℝ) := by
    rw [Finset.sum_comm]
    exact div_le_div_of_nonneg_right (sum_le_sum hsub_sum) hfl_pos.le
  let a : ℤ := match h with | Sum.inl _ => 1 | Sum.inr () => -1
  have ha : a = 1 ∨ a = -1 := by cases h <;> simp [a]
  have hq_bd : ∀ q ∈ Qset,
      (∑ n ∈ Icc 1 ⌊x⌋₊, (occupancyIndicator h q n : ℝ)) / (⌊x⌋₊ : ℝ) ≤
        32 * C₁ ^ 2 * (Real.iterLog 2 x) ^ 2 / (q : ℝ) ^ 2 := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hq_le, hq5, _⟩
    have hqp : q.Prime := (Nat.mem_primesLE.mp hq_le).2
    have hqp_pos : (0 : ℝ) < q := by positivity
    have htot_ge : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
      have : (5 : ℝ) ≤ q := by exact_mod_cast hq5
      linarith
    have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqp.pos
    have hAP1 := hAP q (by omega) 1 (Or.inl rfl) x hx3
    have hAPa := hAP q (by omega) a ha x hx3
    have hnum : C₁ * (1 + Real.log (Real.log (3 * x))) ≤ 2 * C₁ * Real.iterLog 2 x := by
      nlinarith [hC₁, hlog3x]
    have hL1 : reciprocalPrimeClassSum q 1 x ≤ 4 * C₁ * Real.iterLog 2 x / (q : ℝ) := by
      have h := (hAP1.trans (div_le_div_of_nonneg_right hnum htot_pos.le)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) htot_ge)
      linarith [show 2 * C₁ * Real.iterLog 2 x / ((q : ℝ) / 2) =
        4 * C₁ * Real.iterLog 2 x / (q : ℝ) by ring]
    have hLa : reciprocalPrimeClassSum q a x ≤ 4 * C₁ * Real.iterLog 2 x / (q : ℝ) := by
      have h := (hAPa.trans (div_le_div_of_nonneg_right hnum htot_pos.le)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) htot_ge)
      linarith [show 2 * C₁ * Real.iterLog 2 x / ((q : ℝ) / 2) =
        4 * C₁ * Real.iterLog 2 x / (q : ℝ) by ring]
    have hL1_nn : 0 ≤ reciprocalPrimeClassSum q 1 x := sum_nonneg fun _ _ ↦ by positivity
    have hLa_nn : 0 ≤ reciprocalPrimeClassSum q a x := sum_nonneg fun _ _ ↦ by positivity
    have hterm_ind : ∀ n ∈ Icc 1 ⌊x⌋₊, (occupancyIndicator h q n : ℝ) ≤
        ∑ p₁ ∈ Nat.primesMod q 1 x, ∑ p₂ ∈ Nat.primesMod q a x,
          if p₁ * p₂ ∣ n then (1 : ℝ) else 0 := by
      intro n hn
      have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hx0)
      rcases eq_or_lt_of_le (Nat.zero_le (occupancyIndicator h q n)) with h0 | hpos
      · rw [← h0, Nat.cast_zero]
        exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      · have h1eq : occupancyIndicator h q n = 1 :=
          le_antisymm (occupancyIndicator_le_one h q n) hpos
        obtain ⟨p₁, hp₁n, p₂, hp₂n, _, hmod₁, hmod₂, hdvd⟩ :=
          prod_two_primes_dvd_of_occupancyIndicator h hq5 h1eq
        have hmod₂' : (p₂ : ℤ) ≡ a [ZMOD (q : ℤ)] := by
          cases h <;> simpa [a] using hmod₂
        have hp₁_le : (p₁ : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp hn).1
          (Nat.dvd_of_mem_primeFactors hp₁n))).trans hn_le
        have hp₂_le : (p₂ : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp hn).1
          (Nat.dvd_of_mem_primeFactors hp₂n))).trans hn_le
        rw [h1eq, Nat.cast_one]
        let f (r₁ r₂ : ℕ) : ℝ := if r₁ * r₂ ∣ n then 1 else 0
        have hf1 : f p₁ p₂ = 1 := by simp [f, hdvd]
        have hsing1 : f p₁ p₂ ≤ ∑ r₂ ∈ Nat.primesMod q a x, f p₁ r₂ :=
          single_le_sum (fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num)
            (Nat.mem_primesMod_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp₂n, hp₂_le, hmod₂'⟩)
        have hsing2 : (∑ r₂ ∈ Nat.primesMod q a x, f p₁ r₂) ≤
            ∑ r₁ ∈ Nat.primesMod q 1 x, ∑ r₂ ∈ Nat.primesMod q a x, f r₁ r₂ :=
          single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num)
            (Nat.mem_primesMod_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp₁n, hp₁_le, hmod₁⟩)
        calc (1 : ℝ) = f p₁ p₂ := hf1.symm
          _ ≤ ∑ r₁ ∈ Nat.primesMod q 1 x, ∑ r₂ ∈ Nat.primesMod q a x, f r₁ r₂ :=
              hsing1.trans hsing2
    have hs1 : (∑ n ∈ Icc 1 ⌊x⌋₊, (occupancyIndicator h q n : ℝ)) ≤
        x * reciprocalPrimeClassSum q 1 x * reciprocalPrimeClassSum q a x := by
      calc (∑ n ∈ Icc 1 ⌊x⌋₊, (occupancyIndicator h q n : ℝ))
          ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p₁ ∈ Nat.primesMod q 1 x, ∑ p₂ ∈ Nat.primesMod q a x,
              if p₁ * p₂ ∣ n then (1 : ℝ) else 0 := sum_le_sum hterm_ind
        _ = ∑ p₁ ∈ Nat.primesMod q 1 x, ∑ p₂ ∈ Nat.primesMod q a x,
              (((Icc 1 ⌊x⌋₊).filter (fun n ↦ p₁ * p₂ ∣ n)).card : ℝ) := by
            rw [sum_comm]; refine sum_congr rfl fun p₁ _ ↦ ?_
            rw [sum_comm]; refine sum_congr rfl fun p₂ _ ↦ ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ p₁ ∈ Nat.primesMod q 1 x, ∑ p₂ ∈ Nat.primesMod q a x,
              x / ((p₁ : ℝ) * (p₂ : ℝ)) := by
            refine sum_le_sum fun p₁ hp₁ ↦ sum_le_sum fun p₂ hp₂ ↦ ?_
            have hp₁_pos := (Nat.mem_primesMod_iff.mp hp₁).1.pos
            have hp₂_pos := (Nat.mem_primesMod_iff.mp hp₂).1.pos
            simpa [Nat.cast_mul] using
              Nat.card_filter_dvd_Icc_le (Nat.succ_le_of_lt (mul_pos hp₁_pos hp₂_pos)) hx0
        _ = x * reciprocalPrimeClassSum q 1 x * reciprocalPrimeClassSum q a x := by
            rw [reciprocalPrimeClassSum_def, reciprocalPrimeClassSum_def, mul_assoc, sum_mul,
              mul_sum]
            simp_rw [mul_sum]
            refine sum_congr rfl fun p₁ _ ↦ sum_congr rfl fun p₂ _ ↦ by ring
    calc (∑ n ∈ Icc 1 ⌊x⌋₊, (occupancyIndicator h q n : ℝ)) / (⌊x⌋₊ : ℝ)
        ≤ (x * reciprocalPrimeClassSum q 1 x * reciprocalPrimeClassSum q a x) / (⌊x⌋₊ : ℝ) :=
          div_le_div_of_nonneg_right hs1 hfl_pos.le
      _ = (x / (⌊x⌋₊ : ℝ)) * (reciprocalPrimeClassSum q 1 x * reciprocalPrimeClassSum q a x) := by
          ring
      _ ≤ 2 * ((4 * C₁ * Real.iterLog 2 x / (q : ℝ)) *
            (4 * C₁ * Real.iterLog 2 x / (q : ℝ))) := by gcongr
      _ = 32 * C₁ ^ 2 * (Real.iterLog 2 x) ^ 2 / (q : ℝ) ^ 2 := by ring
  have htail := EulerProduct.tsum_prime_gt_one_div_sq_le hQ_gt
  have hQset_sum : (∑ q ∈ Qset, (1 / (q : ℝ) ^ 2)) ≤
      4 * Real.log 4 / (cutoffQ x * Real.log (cutoffQ x)) := by
    calc (∑ q ∈ Qset, (1 / (q : ℝ) ^ 2))
        = ∑ q ∈ Qset, if q.Prime ∧ cutoffQ x < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0 := by
          refine sum_congr rfl fun q hq ↦ ?_
          rcases mem_filter.mp hq with ⟨hq1, _, hq2⟩
          simp [(Nat.mem_primesLE.mp hq1).2, hq2]
      _ ≤ ∑' q : ℕ, if q.Prime ∧ cutoffQ x < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0 :=
          (EulerProduct.summable_prime_gt_one_div_sq (cutoffQ x)).sum_le_tsum Qset
            fun _ _ ↦ by split_ifs <;> positivity
      _ ≤ 4 * Real.log 4 / (cutoffQ x * Real.log (cutoffQ x)) := htail
  calc (∑ n ∈ Icc 1 ⌊x⌋₊,
          ((occupancyCount K h n : ℝ) - outputTruncOccupancyCount K (cutoffQ x) h n)) /
        (⌊x⌋₊ : ℝ)
      ≤ ∑ q ∈ Qset, (∑ n ∈ Icc 1 ⌊x⌋₊, (occupancyIndicator h q n : ℝ)) / (⌊x⌋₊ : ℝ) := by
        simpa [sum_div] using h1
    _ ≤ ∑ q ∈ Qset, 32 * C₁ ^ 2 * (Real.iterLog 2 x) ^ 2 / (q : ℝ) ^ 2 := sum_le_sum hq_bd
    _ = 32 * C₁ ^ 2 * (Real.iterLog 2 x) ^ 2 * ∑ q ∈ Qset, (1 / (q : ℝ) ^ 2) := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 32 * C₁ ^ 2 * (Real.iterLog 2 x) ^ 2 *
          (4 * Real.log 4 / (cutoffQ x * Real.log (cutoffQ x))) := by gcongr
    _ = (128 * C₁ ^ 2 * Real.log 4 / 5) / ((Real.iterLog 2 x) ^ 3 * Real.iterLog 3 x) := by
        rw [hlogQ, cutoffQ_def]
        have hl3_ne : Real.iterLog 3 x ≠ 0 := by linarith
        field_simp [hl2_pos.ne', hl3_ne]
        ring
    _ ≤ C / ((Real.iterLog 2 x) ^ 3 * Real.iterLog 3 x) := by
        have hden : 0 < (Real.iterLog 2 x) ^ 3 * Real.iterLog 3 x := by positivity
        exact div_le_div_of_nonneg_right (by dsimp [C]; linarith) hden.le

/-- Output-prime second-moment truncation bound (`eq:outsecond`). -/
theorem integral_sq_occupancyCount_sub_outputTrunc_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (K : ℕ) (h : Fin K ⊕ Unit),
      ∫ n, ((occupancyCount K h n : ℝ) - outputTruncOccupancyCount K (cutoffQ x) h n) ^ 2
          ∂unifIntMeasure x ≤
        C * (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ) := by
  obtain ⟨C₁, hC₁, hmean⟩ := integral_occupancyCount_sub_outputTrunc_le
  obtain ⟨C₄, hC₄, hmom4⟩ := integral_omega_totient_pow_four_le
  refine ⟨C₁ ^ (2 / 3 : ℝ) * C₄ ^ (1 / 3 : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmean, hmom4,
    (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hx1 h1 hm4 hl2 hl3
  have hQ_nn : 0 ≤ cutoffQ x := pow_nonneg hl2.le 5
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx1)
  intro K h
  let a : ℕ → ℝ := fun n ↦
    (occupancyCount K h n : ℝ) - outputTruncOccupancyCount K (cutoffQ x) h n
  have ha_nn : ∀ n ∈ Icc 1 ⌊x⌋₊, 0 ≤ a n := fun n _ ↦ by
    dsimp [a]
    exact sub_nonneg.mpr
      (by exact_mod_cast outputTruncOccupancyCount_le_occupancyCount (cutoffQ x) h n)
  have ha4_le : (∑ n ∈ Icc 1 ⌊x⌋₊, a n ^ 4) / (⌊x⌋₊ : ℝ) ≤ C₄ * (Real.iterLog 2 x) ^ 8 := by
    have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊, a n ^ 4 ≤ (ω n.totient : ℝ) ^ 4 := fun n hn ↦ by
      have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (mem_Icc.mp hn).1
      have hle := occupancyCount_sub_outputTrunc_le_omega_totient hQ_nn h hn0 (Q := cutoffQ x)
      have hle_cast : a n ≤ (ω n.totient : ℝ) := by
        dsimp [a]
        rw [← Nat.cast_sub (outputTruncOccupancyCount_le_occupancyCount (cutoffQ x) h n)]
        exact_mod_cast hle
      exact pow_le_pow_left₀ (ha_nn n hn) hle_cast 4
    have hsum_le : (∑ n ∈ Icc 1 ⌊x⌋₊, a n ^ 4) / (⌊x⌋₊ : ℝ) ≤
        ∫ n, (ω n.totient : ℝ) ^ 4 ∂unifIntMeasure x := by
      rw [integral_unifIntMeasure hx1]
      exact div_le_div_of_nonneg_right (sum_le_sum hpt) hfl_pos.le
    exact hsum_le.trans hm4
  have h1_bd : (∑ n ∈ Icc 1 ⌊x⌋₊, a n) / (⌊x⌋₊ : ℝ) ≤
      C₁ / ((Real.iterLog 2 x) ^ 3 * Real.iterLog 3 x) := by
    rw [← integral_unifIntMeasure hx1]; exact h1 K h
  have hrp := rpow_mean_sq_le_mean_one_four (Icc 1 ⌊x⌋₊) a ha_nn hfl_pos
  have hrp1 : ((∑ n ∈ Icc 1 ⌊x⌋₊, a n) / (⌊x⌋₊ : ℝ)) ^ (2 / 3 : ℝ) ≤
      (C₁ / ((Real.iterLog 2 x) ^ 3 * Real.iterLog 3 x)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (div_nonneg (sum_nonneg ha_nn) hfl_pos.le) h1_bd (by norm_num)
  have hrp4 : ((∑ n ∈ Icc 1 ⌊x⌋₊, a n ^ 4) / (⌊x⌋₊ : ℝ)) ^ (1 / 3 : ℝ) ≤
      (C₄ * (Real.iterLog 2 x) ^ 8) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (div_nonneg (sum_nonneg fun n hn ↦ pow_nonneg (ha_nn n hn) 4) hfl_pos.le)
      ha4_le (by norm_num)
  rw [integral_unifIntMeasure hx1]
  calc (∑ n ∈ Icc 1 ⌊x⌋₊, a n ^ 2) / (⌊x⌋₊ : ℝ)
      ≤ ((∑ n ∈ Icc 1 ⌊x⌋₊, a n) / (⌊x⌋₊ : ℝ)) ^ (2 / 3 : ℝ) *
          ((∑ n ∈ Icc 1 ⌊x⌋₊, a n ^ 4) / (⌊x⌋₊ : ℝ)) ^ (1 / 3 : ℝ) := hrp
    _ ≤ (C₁ / ((Real.iterLog 2 x) ^ 3 * Real.iterLog 3 x)) ^ (2 / 3 : ℝ) *
          (C₄ * (Real.iterLog 2 x) ^ 8) ^ (1 / 3 : ℝ) :=
        mul_le_mul hrp1 hrp4 (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by positivity) _)
    _ = C₁ ^ (2 / 3 : ℝ) * C₄ ^ (1 / 3 : ℝ) *
          (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ) := by
        rw [Real.div_rpow hC₁.le (by positivity), Real.mul_rpow (by positivity) hl3.le,
          Real.mul_rpow hC₄.le (by positivity), Real.div_rpow hl2.le hl3.le,
          ← Real.rpow_natCast (Real.iterLog 2 x) 3, ← Real.rpow_mul hl2.le,
          ← Real.rpow_natCast (Real.iterLog 2 x) 8, ← Real.rpow_mul hl2.le]
        have hl2_eq : (Real.iterLog 2 x) ^ (((8 : ℕ) : ℝ) * (1 / 3 : ℝ)) =
            (Real.iterLog 2 x) ^ (((3 : ℕ) : ℝ) * (2 / 3 : ℝ)) *
              (Real.iterLog 2 x) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hl2]; congr 1; norm_num
        rw [hl2_eq]
        have hne : (Real.iterLog 2 x) ^ (((3 : ℕ) : ℝ) * (2 / 3 : ℝ)) ≠ 0 :=
          (Real.rpow_pos_of_pos hl2 _).ne'
        field_simp [hne]

end ProbabilityTheory

end
