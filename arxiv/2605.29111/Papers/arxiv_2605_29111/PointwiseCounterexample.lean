module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a conjecture of
   Goldmakher", arXiv:2605.29111, https://arxiv.org/abs/2605.29111. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29111.Defs

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2605_29111.PeakEstimate
import Papers.arxiv_2605_29111.PlancherelBounds
import Papers.arxiv_2605_29111.PrimeSumEstimate

/-!
# Pointwise Counterexample at Every Large Scale

Proof of the finite-scale counterexample theorem (`thm:counter`) from Section 1 and Section 4 of
Alexander P. Mangerel, *"On a conjecture of Goldmakher"* (`arXiv:2605.29111`), establishing at
every sufficiently large scale $x \ge x_0(C)$ the existence of a unimodular completely
multiplicative function $f \in \mathcal{F}$ violating Goldmakher's bound both in pretentious
distance form and in prime real-part exponential form:

* `Papers.arxiv_2605_29111.exists_counterexample_at_every_scale`: for every $C > 0$, there exists
  $x_0 \ge 1$ such that for every $x \ge x_0$, there is a unimodular $f \in \mathcal{F}$ with
  $\|L_f(x)\| \ge C(1 + (\log x) e^{-\mathbb{D}(f, 1; x)^2})$.
* `Papers.arxiv_2605_29111.exists_avgPartialSum_counterexample_at_every_scale`: companion bound at
  every scale $x \ge x_0(C)$ giving $\|L_f(x)\| \ge C(1 + e^{\mathcal{R}_f(x)})$ and
  $\|\tilde{M}_{1 \ast f}(x)\| \ge C(1 + e^{\mathcal{R}_f(x)})$.

All results in this module are proved under standard Lean axioms by combining the $L^1$ Mellin
integral lower bound at an auxiliary scale $Z = \exp(\log x / (16 \log \log x))$ with large-prime
phase alignment across dyadic-logarithmic blocks in $(x / e^{N + 1}, x / e]$.

## Main declarations

* `Papers.arxiv_2605_29111.exists_counterexample_at_every_scale`
* `Papers.arxiv_2605_29111.exists_avgPartialSum_counterexample_at_every_scale`

## Source correspondence

Corresponds to Section 1 and Section 4 of `GoldConjV3.tex`:
* `thm:counter`: `Papers.arxiv_2605_29111.exists_counterexample_at_every_scale`,
  `Papers.arxiv_2605_29111.exists_avgPartialSum_counterexample_at_every_scale`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_29111

open Complex Finset MeasureTheory
open scoped BigOperators

/-! ### Elementary Analytic Helpers and Large-Prime Phase Alignment -/

private lemma log_le_inv_mul_rpow {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    Real.log u ≤ (1 / ε) * u ^ ε := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ε)
  rw [Real.log_rpow hu] at h1
  rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith

private lemma le_rpow_of_rpow_inv_le {a b ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (h : a ^ (1 / ε) ≤ b) : a ≤ b ^ ε := by
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hε.le
  rwa [← Real.rpow_mul ha, one_div_mul_cancel hε.ne', Real.rpow_one] at h2

private lemma le_rpow_inv_of_pow_le {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : n ≠ 0)
    (h : a ^ n ≤ b) : a ≤ b ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h2 := Real.rpow_le_rpow (pow_nonneg ha n) h (one_div_pos.mpr hn_pos).le
  rwa [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hn_pos.ne',
    Real.rpow_one] at h2

private lemma norm_le_add_norm_sub (a b : ℂ) : ‖a‖ ≤ ‖b‖ + ‖a - b‖ :=
  (congrArg norm (by ring : a = b + (a - b))).trans_le (norm_add_le b (a - b))

private lemma norm_le_add_norm_sub' (a b : ℂ) : ‖a‖ ≤ ‖b‖ + ‖b - a‖ :=
  (congrArg norm (by ring : a = b - (b - a))).trans_le (norm_sub_le b (b - a))

private noncomputable def alignPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

private lemma norm_alignPhase (z : ℂ) : ‖alignPhase z‖ = 1 := by
  dsimp only [alignPhase]
  split_ifs with hz
  · exact norm_one
  · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

private lemma alignPhase_mul_self (z : ℂ) : alignPhase z * z = (‖z‖ : ℂ) := by
  dsimp only [alignPhase]
  split_ifs with hz
  · simp [hz]
  · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hnz]

private lemma eq_of_eq_on_prime_divisors {f₁ f₂ : ArithmeticFunction ℂ}
    (hf₁ : IsOneBoundedCompMult f₁) (hf₂ : IsOneBoundedCompMult f₂) {n : ℕ} (hn : n ≠ 0)
    (heq : ∀ p : ℕ, p.Prime → p ∣ n → f₁ p = f₂ p) : f₁ n = f₂ n := by
  rw [hf₁.1.isMultiplicative.multiplicative_factorization f₁ hn,
    hf₂.1.isMultiplicative.multiplicative_factorization f₂ hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  dsimp only
  have hp_mem : p ∈ n.primeFactors := Nat.support_factorization n ▸ hp
  rw [hf₁.1.map_pow, hf₂.1.map_pow,
    heq p (Nat.prime_of_mem_primeFactors hp_mem) (Nat.dvd_of_mem_primeFactors hp_mem)]

private lemma logPartialSum_phaseFlip_sub_eq {h : ArithmeticFunction ℂ}
    (hh : IsOneBoundedCompMult h) {x : ℝ} (hx : 4 ≤ x) :
    let P₁ : ℝ := Real.sqrt x
    let u : ℕ → ℂ := fun p ↦ alignPhase (logPartialSum h (x / (p : ℝ)))
    let fPos : ArithmeticFunction ℂ := ofPrimes (fun p ↦ if (p : ℝ) ≤ P₁ then h p else u p)
    let fNeg : ArithmeticFunction ℂ := ofPrimes (fun p ↦ if (p : ℝ) ≤ P₁ then h p else -u p)
    logPartialSum fPos x - logPartialSum fNeg x =
      ((2 * ∑ p ∈ Pretentious.primesInRange P₁ x,
        ‖logPartialSum h (x / (p : ℝ))‖ / (p : ℝ) : ℝ) : ℂ) := by
  intro P₁ u fPos fNeg
  classical
  have hx_pos : 0 < x := by linarith
  have hP₁_pos : 0 < P₁ := Real.sqrt_pos.mpr hx_pos
  have hP₁_sq : P₁ * P₁ = x := Real.mul_self_sqrt hx_pos.le
  have hfPos : IsOneBoundedCompMult fPos := isOneBoundedCompMult_ofPrimes fun p _ ↦ by
    split_ifs <;> [exact hh.2 p; exact (norm_alignPhase _).le]
  have hfNeg : IsOneBoundedCompMult fNeg := isOneBoundedCompMult_ofPrimes fun p _ ↦ by
    split_ifs <;> [exact hh.2 p; exact (norm_neg _).trans_le (norm_alignPhase _).le]
  have hsmall_eq : ∀ {m : ℕ}, m ≠ 0 → (∀ q : ℕ, q.Prime → q ∣ m → (q : ℝ) ≤ P₁) →
      fPos m = h m ∧ fNeg m = h m := fun {m} hm0 hq_le ↦
    ⟨eq_of_eq_on_prime_divisors hfPos hh hm0 fun q hqp hqm ↦ by
      rw [ofPrimes_prime _ hqp, ite_eq_left_iff.mpr fun hc ↦ absurd (hq_le q hqp hqm) hc],
     eq_of_eq_on_prime_divisors hfNeg hh hm0 fun q hqp hqm ↦ by
      rw [ofPrimes_prime _ hqp, ite_eq_left_iff.mpr fun hc ↦ absurd (hq_le q hqp hqm) hc]⟩
  let S_large := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ P₁ < (p : ℝ) ∧ p ∣ n)
  let S_sigma := (Pretentious.primesInRange P₁ x).sigma (fun p : ℕ ↦ Finset.Icc 1 ⌊x / (p : ℝ)⌋₊)
  have hmem_sig : ∀ {p m : ℕ}, ⟨p, m⟩ ∈ S_sigma →
      p.Prime ∧ P₁ < (p : ℝ) ∧ 1 ≤ m ∧ (0 : ℝ) < (p : ℝ) ∧ (m : ℝ) ≤ x / (p : ℝ) := by
    intro p m hpm
    rcases Finset.mem_sigma.mp hpm with ⟨hp, hm⟩
    rcases Pretentious.mem_primesInRange.mp hp with ⟨hp_pr, hp_gt, _⟩
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm_hi⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
    exact ⟨hp_pr, hp_gt, hm1, hp_pos, (Nat.le_floor_iff (div_nonneg hx_pos.le hp_pos.le)).mp hm_hi⟩
  have hrestrict : logPartialSum fPos x - logPartialSum fNeg x =
      ∑ n ∈ S_large, (fPos n - fNeg n) / (n : ℂ) := by
    rw [logPartialSum_def, logPartialSum_def, ← Finset.sum_sub_distrib]
    simp_rw [← sub_div]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    obtain ⟨heq1, heq2⟩ := hsmall_eq hn0 fun q hqp hqn ↦
      le_of_not_gt fun hgt ↦ hnot (Finset.mem_filter.mpr ⟨hn, q, hqp, hgt, hqn⟩)
    rw [heq1, heq2, sub_self, zero_div]
  have hbij : ∑ n ∈ S_large, (fPos n - fNeg n) / (n : ℂ) =
      ∑ pm ∈ S_sigma, (2 * u pm.1 / (pm.1 : ℂ)) * (h pm.2 / (pm.2 : ℂ)) := by
    symm
    refine Finset.sum_bij (fun pm _ ↦ pm.1 * pm.2) ?_ ?_ ?_ ?_
    · rintro ⟨p, m⟩ hpm
      obtain ⟨hp_pr, hp_gt, hm1, hp_pos, hm_real⟩ := hmem_sig hpm
      have hpm_real : ((p * m : ℕ) : ℝ) ≤ x := by
        push_cast
        exact (mul_le_mul_of_nonneg_left hm_real hp_pos.le).trans_eq (mul_div_cancel₀ x hp_pos.ne')
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp_pr.pos hm1, (Nat.le_floor_iff hx_pos.le).mpr hpm_real⟩,
          p, hp_pr, hp_gt, dvd_mul_right p m⟩
    · rintro ⟨p₁, m₁⟩ hpm₁ ⟨p₂, m₂⟩ hpm₂ heq
      dsimp only at heq
      obtain ⟨hp₁_pr, hp₁_gt, _, _, _⟩ := hmem_sig hpm₁
      obtain ⟨hp₂_pr, hp₂_gt, hm₂1, hp₂_pos, hm2_le⟩ := hmem_sig hpm₂
      have hp_eq : p₁ = p₂ := by
        rcases hp₁_pr.dvd_mul.mp (heq ▸ dvd_mul_right p₁ m₁) with hp12 | hp1m2
        · exact (hp₂_pr.eq_one_or_self_of_dvd p₁ hp12).resolve_left hp₁_pr.ne_one
        · have hp1_le_m2 : (p₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hm₂1 hp1m2)
          have hmul_le : (p₁ : ℝ) * (p₂ : ℝ) ≤ x :=
            (mul_le_mul_of_nonneg_right (hp1_le_m2.trans hm2_le) hp₂_pos.le).trans_eq
              (div_mul_cancel₀ x hp₂_pos.ne')
          exact absurd hmul_le
            (not_le.mpr (hP₁_sq ▸ mul_lt_mul'' hp₁_gt hp₂_gt hP₁_pos.le hP₁_pos.le))
      subst hp_eq
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_left_cancel hp₁_pr.pos heq))
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_Icc, p, hp_pr, hp_gt, hpn⟩
      rcases Finset.mem_Icc.mp hn_Icc with ⟨hn1, hnx⟩
      have hnx_real : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hnx
      have hp_le : (p : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_dvd hn1 hpn)).trans hnx_real
      let m : ℕ := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hpn
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hpm; omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hm_le : (m : ℝ) ≤ x / (p : ℝ) := (le_div_iff₀' hp_pos).mpr
        ((show (p : ℝ) * (m : ℝ) = (n : ℝ) by exact_mod_cast hpm).trans_le hnx_real)
      exact ⟨⟨p, m⟩, Finset.mem_sigma.mpr
        ⟨Pretentious.mem_primesInRange.mpr ⟨hp_pr, hp_gt, hp_le⟩,
          Finset.mem_Icc.mpr ⟨hm1, (Nat.le_floor_iff (div_nonneg hx_pos.le hp_pos.le)).mpr hm_le⟩⟩,
        hpm⟩
    · rintro ⟨p, m⟩ hpm
      dsimp only
      obtain ⟨hp_pr, hp_gt, hm1, hp_pos, hm_le⟩ := hmem_sig hpm
      have hx_div_lt : x / (p : ℝ) < P₁ :=
        (div_lt_iff₀ hp_pos).mpr (hP₁_sq ▸ mul_lt_mul_of_pos_left hp_gt hP₁_pos)
      obtain ⟨hm_pos_eq, hm_neg_eq⟩ := hsmall_eq (Nat.ne_of_gt hm1) fun q _ hqm ↦ by
        linarith [show (q : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr (Nat.le_of_dvd hm1 hqm)]
      have hp_pos_eq : fPos p = u p := by
        rw [ofPrimes_prime _ hp_pr, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hp_gt)]
      have hp_neg_eq : fNeg p = -u p := by
        rw [ofPrimes_prime _ hp_pr, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hp_gt)]
      rw [hfPos.1.map_mul, hfNeg.1.map_mul, hp_pos_eq, hp_neg_eq, hm_pos_eq, hm_neg_eq]
      push_cast; ring
  rw [hrestrict, hbij, Finset.sum_sigma]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.mul_sum, ← logPartialSum_def]
  calc
    (2 * u p / (p : ℂ)) * logPartialSum h (x / (p : ℝ))
      = 2 * (u p * logPartialSum h (x / (p : ℝ))) / (p : ℂ) := by ring
    _ = 2 * ((‖logPartialSum h (x / (p : ℝ))‖ : ℂ) / (p : ℂ)) := by
      rw [alignPhase_mul_self]; ring

private lemma exists_phase_aligned_ext {h : ArithmeticFunction ℂ}
    (hh : IsOneBoundedCompMult h) (hunimod : ∀ p : ℕ, p.Prime → ‖h p‖ = 1)
    {x : ℝ} (hx : 4 ≤ x) :
    ∃ f : ArithmeticFunction ℂ,
      IsOneBoundedCompMult f ∧
      (∀ p : ℕ, p.Prime → ‖f p‖ = 1) ∧
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.sqrt x → f p = h p) ∧
      ∑ p ∈ Pretentious.primesInRange (Real.sqrt x) x,
        ‖logPartialSum h (x / (p : ℝ))‖ / (p : ℝ) ≤ ‖logPartialSum f x‖ := by
  let P₁ : ℝ := Real.sqrt x
  let u : ℕ → ℂ := fun p ↦ alignPhase (logPartialSum h (x / (p : ℝ)))
  let fPos : ArithmeticFunction ℂ := ofPrimes (fun p ↦ if (p : ℝ) ≤ P₁ then h p else u p)
  let fNeg : ArithmeticFunction ℂ := ofPrimes (fun p ↦ if (p : ℝ) ≤ P₁ then h p else -u p)
  have hunimodPos : ∀ p : ℕ, p.Prime → ‖fPos p‖ = 1 := fun p hp ↦ by
    rw [ofPrimes_prime _ hp]; split_ifs <;> [exact hunimod p hp; exact norm_alignPhase _]
  have hunimodNeg : ∀ p : ℕ, p.Prime → ‖fNeg p‖ = 1 := fun p hp ↦ by
    rw [ofPrimes_prime _ hp]
    split_ifs <;> [exact hunimod p hp; exact (norm_neg _).trans (norm_alignPhase _)]
  have hfPos : IsOneBoundedCompMult fPos := isOneBoundedCompMult_ofPrimes fun p hp ↦ by
    have h1 := hunimodPos p hp; rw [ofPrimes_prime _ hp] at h1; exact h1.le
  have hfNeg : IsOneBoundedCompMult fNeg := isOneBoundedCompMult_ofPrimes fun p hp ↦ by
    have h1 := hunimodNeg p hp; rw [ofPrimes_prime _ hp] at h1; exact h1.le
  have heqPos : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ P₁ → fPos p = h p := fun p hp hle ↦ by
    rw [ofPrimes_prime _ hp, ite_eq_left_iff.mpr fun hc ↦ absurd hle hc]
  have heqNeg : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ P₁ → fNeg p = h p := fun p hp hle ↦ by
    rw [ofPrimes_prime _ hp, ite_eq_left_iff.mpr fun hc ↦ absurd hle hc]
  let S : ℝ := ∑ p ∈ Pretentious.primesInRange P₁ x, ‖logPartialSum h (x / (p : ℝ))‖ / (p : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have h2S_le : 2 * S ≤ ‖logPartialSum fPos x‖ + ‖logPartialSum fNeg x‖ := by
    have hnorm : ‖logPartialSum fPos x - logPartialSum fNeg x‖ = 2 * S := by
      rw [logPartialSum_phaseFlip_sub_eq hh hx, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    exact hnorm ▸ norm_sub_le _ _
  by_cases hpos : S ≤ ‖logPartialSum fPos x‖
  · exact ⟨fPos, hfPos, hunimodPos, heqPos, hpos⟩
  · exact ⟨fNeg, hfNeg, hunimodNeg, heqNeg, by linarith⟩

/-! ### Multiplicative-Block Prime Discretization -/

private lemma exists_sum_range_logPartialSum_le_primesInRange :
    ∃ x_blk : ℝ, 4 ≤ x_blk ∧ ∀ {h : ArithmeticFunction ℂ}, (∀ n, ‖h n‖ ≤ 1) →
      ∀ {x : ℝ}, x_blk ≤ x → ∀ {N : ℕ}, Real.exp ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt x →
      (1 / (2 * Real.log x)) *
          ∑ k ∈ Finset.range (N + 1), (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2) ≤
        ∑ p ∈ Pretentious.primesInRange (Real.sqrt x) x,
          ‖logPartialSum h (x / (p : ℝ))‖ / (p : ℝ) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hunif⟩ :=
    Pretentious.exists_abs_sum_primesInRange_log_div_sub_log_unif_le
  let K₁ : ℝ := max 1 (Real.log (2 * C₁)) / c₁
  have hK₁_pos : 0 < K₁ := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hc₁
  let x_blk : ℝ := Real.exp (max 4 (2 * K₁ ^ 2))
  have hx_blk4 : 4 ≤ x_blk :=
    (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans
      (Real.exp_le_exp.mpr (le_max_left _ _))
  refine ⟨x_blk, hx_blk4, fun {h} hh {x} hx {N} hN ↦ ?_⟩
  have hx_pos : 0 < x := by linarith [hx_blk4.trans hx]
  have hlogx_ge : max 4 (2 * K₁ ^ 2) ≤ Real.log x :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx)
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlogx_ge)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_ge2 : 2 ≤ Real.sqrt x :=
    (Real.sqrt_sq zero_le_two).symm.trans_le (Real.sqrt_le_sqrt (by linarith [hx_blk4.trans hx]))
  have herr_sqrt : C₁ * Real.exp (-c₁ * Real.sqrt (Real.log (Real.sqrt x))) ≤ 1 / 2 := by
    have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
    have hK_le : K₁ ≤ Real.sqrt (Real.log (Real.sqrt x)) :=
      (Real.sqrt_sq hK₁_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [(le_max_right _ _).trans hlogx_ge]))
    have hlog2C : Real.log (2 * C₁) ≤ c₁ * Real.sqrt (Real.log (Real.sqrt x)) := by
      have h1 : Real.log (2 * C₁) ≤ c₁ * K₁ := by
        dsimp only [K₁]; rw [mul_div_cancel₀ _ hc₁.ne']; exact le_max_right _ _
      exact h1.trans (mul_le_mul_of_nonneg_left hK_le hc₁.le)
    have hexp_le : Real.exp (-c₁ * Real.sqrt (Real.log (Real.sqrt x))) ≤ (2 * C₁)⁻¹ := by
      rw [← Real.exp_log (show 0 < 2 * C₁ by positivity), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hexp_le hC₁.le).trans_eq (by field_simp [hC₁.ne'])
  let S : ℕ → Finset ℕ := fun k ↦
    Pretentious.primesInRange (x / Real.exp ((k + 1 : ℕ) : ℝ)) (x / Real.exp (k : ℝ))
  have hdisj_lt : ∀ {i j : ℕ}, i < j → Disjoint (S i) (S j) := fun {i j} hij ↦
    Finset.disjoint_left.mpr fun p hpi hpj ↦ by
      have hij_le : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      have hcut := div_le_div_of_nonneg_left hx_pos.le (Real.exp_pos _) (Real.exp_le_exp.mpr hij_le)
      linarith [(Pretentious.mem_primesInRange.mp hpi).2.1,
        (Pretentious.mem_primesInRange.mp hpj).2.2]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) S :=
    fun _ _ _ _ hij ↦ (lt_or_gt_of_ne hij).elim hdisj_lt fun hgt ↦ (hdisj_lt hgt).symm
  have hbounds : ∀ k ∈ Finset.range (N + 1),
      Real.sqrt x ≤ x / Real.exp ((k + 1 : ℕ) : ℝ) ∧ x / Real.exp (k : ℝ) ≤ x := fun k hk ↦ by
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hexp_k1 : Real.exp ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt x := (Real.exp_le_exp.mpr hk_le).trans hN
    exact ⟨(le_div_iff₀ (Real.exp_pos _)).mpr
        ((mul_le_mul_of_nonneg_left hexp_k1 hsqrt_pos.le).trans_eq (Real.mul_self_sqrt hx_pos.le)),
      div_le_self hx_pos.le (Real.one_le_exp (Nat.cast_nonneg k))⟩
  have hsub : (Finset.range (N + 1)).biUnion S ⊆ Pretentious.primesInRange (Real.sqrt x) x :=
    Finset.biUnion_subset.mpr fun k hk ↦
      Pretentious.primesInRange_subset_primesInRange (hbounds k hk).1 (hbounds k hk).2
  have hblock : ∀ k ∈ Finset.range (N + 1),
      (1 / (2 * Real.log x)) * (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2) ≤
        ∑ p ∈ S k, ‖logPartialSum h (x / (p : ℝ))‖ / (p : ℝ) := fun k hk ↦ by
    obtain ⟨hA_ge, hB_le⟩ := hbounds k hk
    let A : ℝ := x / Real.exp ((k + 1 : ℕ) : ℝ)
    let B : ℝ := x / Real.exp (k : ℝ)
    have hexp_succ : Real.exp ((k + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (k : ℝ) := by
      push_cast; rw [add_comm, Real.exp_add]
    have hAB : A ≤ B := div_le_div_of_nonneg_left hx_pos.le (Real.exp_pos _)
      (Real.exp_le_exp.mpr (by push_cast; linarith))
    have hBA_div : B / A = Real.exp 1 := by
      dsimp only [A, B]; rw [hexp_succ]
      field_simp [hx_pos.ne', (Real.exp_pos (k : ℝ)).ne', (Real.exp_pos 1).ne']
    have hunif_k := hunif (hsqrt_ge2.trans hA_ge) hAB
    rw [hBA_div, Real.log_exp] at hunif_k
    have herr_A : C₁ * Real.exp (-c₁ * Real.sqrt (Real.log A)) ≤ 1 / 2 := by
      have hsqrt_le := Real.sqrt_le_sqrt (Real.log_le_log hsqrt_pos hA_ge)
      have hexp_le : Real.exp (-c₁ * Real.sqrt (Real.log A)) ≤
          Real.exp (-c₁ * Real.sqrt (Real.log (Real.sqrt x))) :=
        Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hsqrt_le hc₁.le])
      exact (mul_le_mul_of_nonneg_left hexp_le hC₁.le).trans herr_sqrt
    have hsum_rec : 1 / (2 * Real.log x) ≤ ∑ p ∈ S k, 1 / (p : ℝ) := by
      have hle_mul : ∑ p ∈ S k, Real.log (p : ℝ) / (p : ℝ) ≤
          Real.log x * ∑ p ∈ S k, 1 / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rcases Pretentious.mem_primesInRange.mp hp with ⟨hp_pr, _, hpB⟩
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
        exact (div_le_div_of_nonneg_right (Real.log_le_log hp_pos (hpB.trans hB_le))
          hp_pos.le).trans_eq (by ring)
      rw [div_le_iff₀' (by positivity)]; linarith [(abs_le.mp hunif_k).1]
    let M_k : ℝ := max 0 (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2)
    calc
      (1 / (2 * Real.log x)) * (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2)
        ≤ M_k * (1 / (2 * Real.log x)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ M_k * ∑ p ∈ S k, 1 / (p : ℝ) := mul_le_mul_of_nonneg_left hsum_rec (le_max_left _ _)
      _ = ∑ p ∈ S k, M_k / (p : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ p ∈ S k, ‖logPartialSum h (x / (p : ℝ))‖ / (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rcases Pretentious.mem_primesInRange.mp hp with ⟨hp_pr, hpA, hpB⟩
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
        have hlo_xp : Real.exp (k : ℝ) ≤ x / (p : ℝ) := (le_div_iff₀ hp_pos).mpr
          ((mul_le_mul_of_nonneg_left hpB (Real.exp_pos _).le).trans_eq
            (mul_div_cancel₀ x (Real.exp_pos _).ne'))
        have hhi_xp : x / (p : ℝ) ≤ Real.exp 1 * Real.exp (k : ℝ) := by
          rw [← hexp_succ, div_le_iff₀ hp_pos]
          exact (mul_div_cancel₀ x (Real.exp_pos ((k + 1 : ℕ) : ℝ)).ne').symm.trans_le
            (mul_le_mul_of_nonneg_left hpA.le (Real.exp_pos ((k + 1 : ℕ) : ℝ)).le)
        have hlip := norm_logPartialSum_sub_le_of_le_mul_exp hh
          (Real.one_le_exp (Nat.cast_nonneg k)) hlo_xp hhi_xp
        have htri := norm_le_add_norm_sub' (logPartialSum h (Real.exp (k : ℝ)))
          (logPartialSum h (x / (p : ℝ)))
        exact div_le_div_of_nonneg_right (max_le (norm_nonneg _) (by linarith)) hp_pos.le
  exact (Finset.mul_sum _ _ _).trans_le ((Finset.sum_le_sum hblock).trans
    ((Finset.sum_biUnion hdisj).symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))))

/-! ### Auxiliary-Scale $L^1$ Mellin Sum Lower Bound -/

private lemma exists_admissible_params {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ α : ℝ,
      δ ∈ Set.Ioo (0 : ℝ) δ₀ ∧ δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      α ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ α ∈ Set.Ioo (alpha0Param δ) 1 ∧ 0 < betaParam δ α := by
  let δ : ℝ := min δ₀ (Real.pi / 12) / 2
  have hmin_pos : 0 < min δ₀ (Real.pi / 12) := lt_min hδ₀ (by positivity)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_min : δ < min δ₀ (Real.pi / 12) := by dsimp only [δ]; linarith
  have hδ_lt_pi : δ < Real.pi / 12 := hδ_lt_min.trans_le (min_le_right _ _)
  have hδ_half : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hδ_pos, by linarith [Real.pi_lt_four]⟩
  obtain ⟨hα0_pos, hα0_hi⟩ := alpha0Param_mem_Ioo hδ_half
  have hα0_lt : alpha0Param δ < 1 / 3 :=
    hα0_hi.trans ((div_lt_div_iff₀ Real.pi_pos (by norm_num)).mpr (by linarith))
  let α : ℝ := (alpha0Param δ + 1 / 3) / 2
  have hα_gt : alpha0Param δ < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 / 3 := by dsimp only [α]; linarith
  have hα_one : α ∈ Set.Ioo (alpha0Param δ) 1 := ⟨hα_gt, by linarith⟩
  exact ⟨δ, α, ⟨hδ_pos, hδ_lt_min.trans_le (min_le_left _ _)⟩, hδ_half,
    ⟨hα0_pos.trans hα_gt, by linarith⟩, hα_one, (betaParam_mem_Ioo hδ_half hα_one).1⟩

private lemma setIntegral_Ioc_nat_sum {F : ℝ → ℝ} (n : ℕ)
    (hint : IntegrableOn F (Set.Ioi 0) volume) :
    ∫ v in Set.Ioc (0 : ℝ) (n : ℝ), F v =
      ∑ k ∈ Finset.range n, ∫ v in Set.Ioc (k : ℝ) ((k : ℝ) + 1), F v := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hu : Set.Ioc (0 : ℝ) (m : ℝ) ∪ Set.Ioc (m : ℝ) ((m : ℝ) + 1) =
        Set.Ioc (0 : ℝ) ((m + 1 : ℕ) : ℝ) := by
      push_cast; exact Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg m) (by linarith)
    have hd : Disjoint (Set.Ioc (0 : ℝ) (m : ℝ)) (Set.Ioc (m : ℝ) ((m : ℝ) + 1)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [← hu, MeasureTheory.setIntegral_union hd measurableSet_Ioc
      (hint.mono_set fun _ hv ↦ hv.1)
      (hint.mono_set fun _ hv ↦ lt_of_le_of_lt (Nat.cast_nonneg m) hv.1),
      Finset.sum_range_succ, ih]

private lemma mellin_integral_le_sum_add_linear {h : ArithmeticFunction ℂ}
    (hh : ∀ n, ‖h n‖ ≤ 1) {L_Z : ℝ} (hL_Z : Real.exp 2 ≤ L_Z) (ξ : ℝ) :
    let σ_Z : ℝ := 1 + 1 / L_Z
    let N : ℕ := ⌊4 * Real.log L_Z * L_Z⌋₊
    let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * h) n
    ‖LSeries g ((σ_Z : ℂ) + Complex.I * ξ)‖ / ‖(σ_Z : ℂ) + Complex.I * ξ‖ ≤
      (∑ k ∈ Finset.range (N + 1), (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2)) +
        (6 + 5 * ((N + 1 : ℕ) : ℝ)) := by
  intro σ_Z N g
  let V_Z : ℝ := 4 * Real.log L_Z * L_Z
  have hL_Z_ge2 : 2 ≤ L_Z :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans hL_Z
  have hL_Z_pos : 0 < L_Z := by linarith
  have hlogLZ_ge2 : 2 ≤ Real.log L_Z :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hL_Z)
  have hσ_gt1 : 1 < σ_Z := by dsimp only [σ_Z]; linarith [one_div_pos.mpr hL_Z_pos]
  obtain ⟨hint, hmellin⟩ := norm_LSeries_zeta_mul_div_le_integral_avgPartialSum hh hσ_gt1 ξ
  let F : ℝ → ℝ := fun v ↦ ‖avgPartialSum g (Real.exp v)‖ * Real.exp (-(σ_Z - 1) * v)
  change IntegrableOn F (Set.Ioi 0) volume at hint
  change ‖LSeries g ((σ_Z : ℂ) + Complex.I * ξ)‖ / ‖(σ_Z : ℂ) + Complex.I * ξ‖ ≤
    ∫ v in Set.Ioi (0 : ℝ), F v at hmellin
  have hVZ_pos : 0 < V_Z := by dsimp only [V_Z]; positivity
  have hVZ_le_N1 : V_Z ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one V_Z).le
  have hsplit_Ioi : ∫ v in Set.Ioi (0 : ℝ), F v =
      (∫ v in Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ), F v) +
      (∫ v in Set.Ioi ((N + 1 : ℕ) : ℝ), F v) := by
    have hu : Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ) ∪ Set.Ioi ((N + 1 : ℕ) : ℝ) = Set.Ioi 0 :=
      Set.Ioc_union_Ioi_eq_Ioi (by positivity)
    have hd : Disjoint (Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ)) (Set.Ioi ((N + 1 : ℕ) : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [← hu, MeasureTheory.setIntegral_union hd measurableSet_Ioi
      (hint.mono_set fun _ hv ↦ hv.1) (hint.mono_set fun _ hv ↦ lt_of_le_of_lt (by positivity) hv)]
  have htail_le : ∫ v in Set.Ioi ((N + 1 : ℕ) : ℝ), F v ≤ 6 := by
    have hsub_VZ : Set.Ioi V_Z ⊆ Set.Ioi 0 := fun _ hv ↦ hVZ_pos.trans hv
    have hstep1 : ∫ v in Set.Ioi ((N + 1 : ℕ) : ℝ), F v ≤ ∫ v in Set.Ioi V_Z, F v :=
      MeasureTheory.setIntegral_mono_set (hint.mono_set hsub_VZ)
        (Filter.Eventually.of_forall fun v ↦ by dsimp only [F]; positivity)
        (Filter.Eventually.of_forall fun _ hv ↦ lt_of_le_of_lt hVZ_le_N1 hv)
    have hneg : -(1 / (2 * L_Z)) < 0 := neg_lt_zero.mpr (by positivity)
    have hint_dom : IntegrableOn (fun v : ℝ ↦ 3 * L_Z * Real.exp (-(1 / (2 * L_Z)) * v))
        (Set.Ioi V_Z) volume :=
      (integrableOn_exp_mul_Ioi hneg V_Z).const_mul (3 * L_Z)
    have hstep2 : ∫ v in Set.Ioi V_Z, F v ≤
        ∫ v in Set.Ioi V_Z, 3 * L_Z * Real.exp (-(1 / (2 * L_Z)) * v) :=
      MeasureTheory.setIntegral_mono_on (hint.mono_set hsub_VZ) hint_dom measurableSet_Ioi
        fun v hv ↦ by
          have hv_pos : 0 < v := hVZ_pos.trans hv
          have havg : ‖avgPartialSum g (Real.exp v)‖ ≤ 2 + v := by
            have h1 := norm_avgPartialSum_zeta_mul_le_two_add_log hh (Real.one_le_exp hv_pos.le)
            rwa [Real.log_exp] at h1
          have he1 : 1 ≤ Real.exp (v / (2 * L_Z)) := Real.one_le_exp (by positivity)
          have he2 : v ≤ 2 * L_Z * Real.exp (v / (2 * L_Z)) :=
            (div_le_iff₀' (show 0 < 2 * L_Z by positivity)).mp
              (by linarith [Real.add_one_le_exp (v / (2 * L_Z))])
          have h2v : 2 + v ≤ 3 * L_Z * Real.exp (v / (2 * L_Z)) := by
            linarith [mul_le_mul_of_nonneg_left he1 hL_Z_pos.le]
          exact (mul_le_mul_of_nonneg_right (havg.trans h2v) (Real.exp_pos _).le).trans_eq (by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [σ_Z]; ring)
    have heval : ∫ v in Set.Ioi V_Z, 3 * L_Z * Real.exp (-(1 / (2 * L_Z)) * v) = 6 := by
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hneg V_Z]
      have harg : -(1 / (2 * L_Z)) * V_Z = -(2 * Real.log L_Z) := by
        dsimp only [V_Z]; field_simp [hL_Z_pos.ne']; ring
      have hexp2 : Real.exp (-(2 * Real.log L_Z)) = 1 / L_Z ^ 2 := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log L_Z = ((2 : ℕ) : ℝ) * Real.log L_Z by norm_num,
          Real.exp_nat_mul, Real.exp_log hL_Z_pos, one_div]
      rw [harg, hexp2]; field_simp [hL_Z_pos.ne']; ring
    exact hstep1.trans (hstep2.trans_eq heval)
  have hmain_le : ∫ v in Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ), F v ≤
      (∑ k ∈ Finset.range (N + 1), (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2)) +
        5 * ((N + 1 : ℕ) : ℝ) := by
    rw [setIntegral_Ioc_nat_sum (N + 1) hint]
    have hunit : ∀ k ∈ Finset.range (N + 1),
        ∫ v in Set.Ioc (k : ℝ) ((k : ℝ) + 1), F v ≤
          (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2) + 5 := fun k _ ↦ by
      let B_k : ℝ := (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2) + 5
      have hsub_k : Set.Ioc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ioi 0 :=
        fun _ hv ↦ lt_of_le_of_lt (Nat.cast_nonneg k) hv.1
      have hint_c : IntegrableOn (fun _ : ℝ ↦ B_k) (Set.Ioc (k : ℝ) ((k : ℝ) + 1)) volume :=
        MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hle_k := MeasureTheory.setIntegral_mono_on (hint.mono_set hsub_k) hint_c
        measurableSet_Ioc fun v hv ↦ by
          have hv_pos : 0 < v := lt_of_le_of_lt (Nat.cast_nonneg k) hv.1
          have hexp_le1 : Real.exp (-(σ_Z - 1) * v) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv_pos.le)
          have hFv : F v ≤ ‖avgPartialSum g (Real.exp v)‖ :=
            (mul_le_mul_of_nonneg_left hexp_le1 (norm_nonneg _)).trans_eq (mul_one _)
          have hdiff1 := norm_logPartialSum_sub_avgPartialSum_le h hh (Real.one_le_exp hv_pos.le)
          have htri1 := norm_le_add_norm_sub' (avgPartialSum g (Real.exp v))
            (logPartialSum h (Real.exp v))
          have hhi_ev : Real.exp v ≤ Real.exp 1 * Real.exp (k : ℝ) := by
            rw [← Real.exp_add, add_comm]; exact Real.exp_le_exp.mpr hv.2
          have hlip := norm_logPartialSum_sub_le_of_le_mul_exp hh
            (Real.one_le_exp (Nat.cast_nonneg k)) (Real.exp_le_exp.mpr hv.1.le) hhi_ev
          have htri2 := norm_le_add_norm_sub (logPartialSum h (Real.exp v))
            (logPartialSum h (Real.exp (k : ℝ)))
          dsimp only [B_k]; linarith
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul,
        add_sub_cancel_left, one_mul] at hle_k
      exact hle_k
    exact (Finset.sum_le_sum hunit).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  rw [hsplit_Ioi] at hmellin; linarith

private lemma exists_mellin_sum_logPartialSum_ge :
    ∃ c_m c_exp δ α L_Z₀ : ℝ,
      0 < c_m ∧ 0 < c_exp ∧ δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ α ∈ Set.Ioo (alpha0Param δ) 1 ∧
      2 ≤ L_Z₀ ∧
      ∀ {L_Z : ℝ}, L_Z₀ ≤ L_Z →
        let N : ℕ := ⌊4 * Real.log L_Z * L_Z⌋₊
        let h : ArithmeticFunction ℂ := counterFunc (L_Z ^ (-α)) δ
        c_m * L_Z ^ (1 + c_exp) * Real.exp (primeReSum h (Real.exp L_Z)) ≤
          ∑ k ∈ Finset.range (N + 1), (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2) := by
  obtain ⟨c_pk, δ₀, C_pk, x_pk, hc_pk, hδ₀, hC_pk, hx_pk3, hpeak⟩ :=
    exists_LSeries_mul_riemannZeta_peak
  obtain ⟨δ, α, hδ_pk, hδ_half, hα_half, hα_one, hβ_pos⟩ := exists_admissible_params hδ₀
  obtain ⟨c_L, _, hc_L, _, hL_bounds⟩ :=
    Pretentious.exists_norm_LSeries_bounds_of_isCompletelyMultiplicative
  obtain ⟨C_R, hC_R, hasymp⟩ := exists_primeReSum_counterFunc_rpow_asymptotic
  let c_exp : ℝ := c_pk * δ
  have hc_exp : 0 < c_exp := mul_pos hc_pk hδ_pk.1
  let c_0 : ℝ := C_pk * c_L / 3
  have hc_0 : 0 < c_0 := by positivity
  let η₁ : ℝ := c_exp / 2
  have hη₁ : 0 < η₁ := by positivity
  let M_abs : ℝ := max 1 ((44 / η₁) / (c_0 * Real.exp (-C_R)))
  let L_Z₀ : ℝ := max (max 8 (Real.exp 2)) (max (Real.log x_pk) (M_abs ^ (1 / η₁)))
  have hL_Z₀_ge8 : 8 ≤ L_Z₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨c_0 / 2, c_exp, δ, α, L_Z₀, by positivity, hc_exp, hδ_half, hα_one, by linarith,
    fun {L_Z} hL_Z_ge ↦ ?_⟩
  dsimp only
  set Z : ℝ := Real.exp L_Z
  have hlogZ : Real.log Z = L_Z := Real.log_exp L_Z
  set N : ℕ := ⌊4 * Real.log L_Z * L_Z⌋₊
  set ξ_Z : ℝ := L_Z ^ (-α)
  set σ_Z : ℝ := 1 + 1 / L_Z
  set h : ArithmeticFunction ℂ := counterFunc ξ_Z δ
  let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * h) n
  have hL_Z_ge8 : 8 ≤ L_Z := hL_Z₀_ge8.trans hL_Z_ge
  have hL_Z_pos : 0 < L_Z := by linarith
  have hL_Z_e2 : Real.exp 2 ≤ L_Z := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_Z_ge
  have hlogLZ_ge2 : 2 ≤ Real.log L_Z :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hL_Z_e2)
  have hx_pk_le : x_pk ≤ Z := by
    rw [← Real.exp_log (by linarith : 0 < x_pk)]
    exact Real.exp_le_exp.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hL_Z_ge)
  have hh : IsOneBoundedCompMult h := isOneBoundedCompMult_counterFunc ξ_Z hδ_half
  have hσ_gt1 : 1 < σ_Z := by dsimp only [σ_Z]; linarith [one_div_pos.mpr hL_Z_pos]
  have hσ_le2 : σ_Z ≤ 2 := by
    dsimp only [σ_Z]; linarith [(div_le_one hL_Z_pos).mpr (by linarith : (1 : ℝ) ≤ L_Z)]
  have hξ_pos : 0 < ξ_Z := Real.rpow_pos_of_pos hL_Z_pos (-α)
  have hξ_le1 : ξ_Z ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hα_half.1])
  have hs_re : ((σ_Z : ℂ) + Complex.I * (ξ_Z : ℂ)).re = σ_Z := by simp
  have hs_norm_pos : 0 < ‖(σ_Z : ℂ) + Complex.I * (ξ_Z : ℂ)‖ := by
    linarith [Complex.re_le_norm ((σ_Z : ℂ) + Complex.I * (ξ_Z : ℂ)), hs_re]
  have hs_norm_le3 : ‖(σ_Z : ℂ) + Complex.I * (ξ_Z : ℂ)‖ ≤ 3 :=
    (norm_add_le _ _).trans (by
      rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hξ_pos.le]
      linarith)
  have hlhs_ge : c_0 * L_Z ^ (1 + c_exp) * Real.exp (primeReSum h Z) ≤
      ‖LSeries g ((σ_Z : ℂ) + Complex.I * ξ_Z)‖ / ‖(σ_Z : ℂ) + Complex.I * ξ_Z‖ := by
    have hpk := hpeak hx_pk_le hα_half hδ_pk
    dsimp only at hpk; rw [hlogZ] at hpk
    change C_pk * (σ_Z - 1) ^ (-c_pk * δ) *
        (‖LSeries (fun n ↦ h n) (σ_Z : ℂ)‖ * ‖riemannZeta (σ_Z : ℂ)‖) ≤
      ‖LSeries (fun n ↦ h n) ((σ_Z : ℂ) + Complex.I * ξ_Z) *
        riemannZeta ((σ_Z : ℂ) + Complex.I * ξ_Z)‖ at hpk
    have hLg_eq : ‖LSeries g ((σ_Z : ℂ) + Complex.I * ξ_Z)‖ =
        ‖LSeries (fun n ↦ h n) ((σ_Z : ℂ) + Complex.I * ξ_Z) *
          riemannZeta ((σ_Z : ℂ) + Complex.I * ξ_Z)‖ := by
      rw [Pretentious.LSeries_zeta_mul_eq_riemannZeta_mul hh.2 (by linarith [hs_re]), mul_comm]
    have hσ_sub : σ_Z - 1 = 1 / L_Z := by dsimp only [σ_Z]; ring
    have hσ_rpow : (σ_Z - 1) ^ (-c_pk * δ) = L_Z ^ c_exp := by
      rw [hσ_sub, one_div, Real.inv_rpow hL_Z_pos.le, ← Real.rpow_neg hL_Z_pos.le]
      congr 1; dsimp only [c_exp]; ring
    have hzeta_ge : L_Z ≤ ‖riemannZeta (σ_Z : ℂ)‖ := by
      have hz := Pretentious.one_le_sub_one_mul_norm_riemannZeta hσ_gt1
      rwa [hσ_sub, one_div_mul_eq_div, one_le_div hL_Z_pos] at hz
    have hLh_ge : c_L * Real.exp (primeReSum h Z) ≤ ‖LSeries (fun n ↦ h n) (σ_Z : ℂ)‖ := by
      have h0 := (hL_bounds hh.1 hh.2 0 (hx_pk3.trans hx_pk_le)).1
      rw [hlogZ] at h0
      have hcast0 : (1 + 1 / (L_Z : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) = (σ_Z : ℂ) := by
        dsimp only [σ_Z]; push_cast; ring
      have hsum0 : (∑ p ∈ Pretentious.primesInRange 0 Z,
          (h p * (p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ)))).re / (p : ℝ)) = primeReSum h Z := by
        rw [primeReSum_def]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
      rwa [hcast0, hsum0] at h0
    have hLg_ge : C_pk * c_L * L_Z ^ (1 + c_exp) * Real.exp (primeReSum h Z) ≤
        ‖LSeries g ((σ_Z : ℂ) + Complex.I * ξ_Z)‖ := by
      rw [hLg_eq]; rw [hσ_rpow] at hpk
      have hprod := mul_le_mul hLh_ge hzeta_ge hL_Z_pos.le (norm_nonneg _)
      have hrp : L_Z ^ (1 + c_exp) = L_Z ^ c_exp * L_Z := by
        rw [add_comm, Real.rpow_add hL_Z_pos, Real.rpow_one]
      exact (by rw [hrp]; ring : C_pk * c_L * L_Z ^ (1 + c_exp) * Real.exp (primeReSum h Z) =
          C_pk * L_Z ^ c_exp * (c_L * Real.exp (primeReSum h Z) * L_Z)).trans_le
        ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans hpk)
    exact (by dsimp only [c_0]; ring : c_0 * L_Z ^ (1 + c_exp) * Real.exp (primeReSum h Z) =
        (C_pk * c_L * L_Z ^ (1 + c_exp) * Real.exp (primeReSum h Z)) / 3).trans_le
      ((div_le_div_of_nonneg_right hLg_ge (by norm_num)).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) hs_norm_pos hs_norm_le3))
  have habsorb : 6 + 5 * ((N + 1 : ℕ) : ℝ) ≤
      (c_0 / 2) * L_Z ^ (1 + c_exp) * Real.exp (primeReSum h Z) := by
    have hN_le : (N : ℝ) ≤ 4 * Real.log L_Z * L_Z := Nat.floor_le (by positivity)
    have h16_le : 16 ≤ Real.log L_Z * L_Z := by
      linarith [mul_le_mul hlogLZ_ge2 hL_Z_ge8 (by norm_num) (by linarith)]
    have hlin_N : 6 + 5 * ((N + 1 : ℕ) : ℝ) ≤ 22 * Real.log L_Z * L_Z := by
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith
    have h22_le : 22 * Real.log L_Z * L_Z ≤ (22 / η₁) * L_Z ^ (1 + η₁) := by
      have hrp : L_Z ^ η₁ * L_Z = L_Z ^ (1 + η₁) := by
        rw [add_comm, Real.rpow_add hL_Z_pos, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_le_inv_mul_rpow hL_Z_pos hη₁) (by norm_num))
        hL_Z_pos.le).trans_eq (by rw [← hrp]; ring)
    have hM_le_rpow : M_abs ≤ L_Z ^ η₁ := le_rpow_of_rpow_inv_le (by positivity) hη₁
      (((le_max_right _ _).trans (le_max_right _ _)).trans hL_Z_ge)
    have hcoeff_le : 22 / η₁ ≤ (c_0 / 2) * Real.exp (-C_R) * L_Z ^ η₁ := by
      have h1 : 44 / η₁ ≤ L_Z ^ η₁ * (c_0 * Real.exp (-C_R)) :=
        (div_le_iff₀ (by positivity : 0 < c_0 * Real.exp (-C_R))).mp
          ((le_max_right _ _).trans hM_le_rpow)
      exact (by ring : 22 / η₁ = (44 / η₁) / 2).trans_le
        ((div_le_div_of_nonneg_right h1 zero_le_two).trans_eq (by ring))
    have hZ_gt_e : Real.exp 1 < Z := Real.exp_lt_exp.mpr (by linarith)
    have hR_lo : -C_R ≤ primeReSum h Z := by
      have ha := (abs_le.mp (hasymp hδ_half hα_one hZ_gt_e)).1
      rw [hlogZ] at ha
      have hβ_nn : 0 ≤ betaParam δ α * Real.log L_Z := mul_nonneg hβ_pos.le (by linarith)
      dsimp only [h, ξ_Z] at ha ⊢; linarith
    have hrp_split : L_Z ^ η₁ * L_Z ^ (1 + η₁) = L_Z ^ (1 + c_exp) := by
      rw [← Real.rpow_add hL_Z_pos]; congr 1; dsimp only [η₁]; ring
    calc
      6 + 5 * ((N + 1 : ℕ) : ℝ) ≤ (22 / η₁) * L_Z ^ (1 + η₁) := hlin_N.trans h22_le
      _ ≤ ((c_0 / 2) * Real.exp (-C_R) * L_Z ^ η₁) * L_Z ^ (1 + η₁) :=
          mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
      _ = (c_0 / 2) * L_Z ^ (1 + c_exp) * Real.exp (-C_R) := by rw [← hrp_split]; ring
      _ ≤ (c_0 / 2) * L_Z ^ (1 + c_exp) * Real.exp (primeReSum h Z) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR_lo) (by positivity)
  linarith [hlhs_ge.trans (mellin_integral_le_sum_add_linear hh.2 hL_Z_e2 ξ_Z)]

/-! ### Prime-Sum Comparison and Pointwise Counterexample Theorems -/

private lemma primeReSum_le_add_log_of_eq_on_primes {f h : ArithmeticFunction ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) {Z x : ℝ} (hZ2 : 2 ≤ Z) (hZx : Z ≤ x)
    (heq : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → f p = h p) :
    primeReSum f x ≤
      primeReSum h Z + Real.log (Real.log x / Real.log Z) + 30 / Real.log Z := by
  have hZ0 : 0 ≤ Z := by linarith
  have hx0 : 0 ≤ x := hZ0.trans hZx
  have hsplit : primeReSum f x = primeReSum h Z +
      ∑ p ∈ Pretentious.primesInRange Z x, (f p).re / (p : ℝ) := by
    rw [primeReSum_def, primeReSum_def,
      ← Pretentious.primesInRange_union_primesInRange hZ0 hZx,
      Finset.sum_union (Pretentious.disjoint_primesInRange 0 Z x)]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Pretentious.mem_primesInRange.mp hp with ⟨hp_pr, _, hpZ⟩
    rw [heq p hp_pr hpZ]
  have htail_le : ∑ p ∈ Pretentious.primesInRange Z x, (f p).re / (p : ℝ) ≤
      ∑ p ∈ Pretentious.primesInRange Z x, 1 / (p : ℝ) :=
    Finset.sum_le_sum fun p _ ↦
      div_le_div_of_nonneg_right ((Complex.re_le_norm _).trans (hf p)) (Nat.cast_nonneg p)
  have hsdiff : Pretentious.primesInRange Z x =
      (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    rw [Pretentious.mem_primesInRange, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨fun ⟨hp_pr, hZp, hpx⟩ ↦ ⟨⟨⟨hp_pr.one_lt.le, (Nat.le_floor_iff hx0).mpr hpx⟩, hp_pr⟩,
        fun ⟨⟨_, hpZ⟩, _⟩ ↦ not_lt_of_ge ((Nat.le_floor_iff hZ0).mp hpZ) hZp⟩,
      fun ⟨⟨⟨_, hpx⟩, hp_pr⟩, hnot⟩ ↦ ⟨hp_pr,
        lt_of_not_ge fun hpZ ↦ hnot ⟨⟨hp_pr.one_lt.le, (Nat.le_floor_iff hZ0).mpr hpZ⟩, hp_pr⟩,
        (Nat.le_floor_iff hx0).mp hpx⟩⟩
  have hmert := (abs_le.mp (EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le hZ2 hZx)).2
  rw [← hsdiff] at hmert; linarith

private lemma log_div_log_scale_bounds {L_Z₀ x : ℝ} (hLZ₀2 : 2 ≤ L_Z₀) (hx4 : 4 ≤ x)
    (hL64 : (64 : ℝ) ^ (4 : ℕ) ≤ Real.log x) (hLL4 : 4 ≤ Real.log (Real.log x))
    (hLZ₀_sq : L_Z₀ ^ (2 : ℕ) ≤ Real.log x) :
    let L : ℝ := Real.log x
    let LL : ℝ := Real.log L
    let L_Z : ℝ := L / (16 * LL)
    let Z : ℝ := Real.exp L_Z
    let N : ℕ := ⌊4 * Real.log L_Z * L_Z⌋₊
    L ^ (1 / 2 : ℝ) ≤ L_Z ∧ L_Z₀ ≤ L_Z ∧ 2 ≤ Z ∧ Z ≤ Real.sqrt x ∧ Z ≤ x ∧
      Real.exp ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt x := by
  intro L LL L_Z Z N
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL64
  have hLL_pos : 0 < LL := by linarith
  have hL_Z_pos : 0 < L_Z := by dsimp only [L_Z]; positivity
  have hL_half_le_LZ : L ^ (1 / 2 : ℝ) ≤ L_Z := by
    have h64_le : (64 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
      simpa only [Nat.cast_ofNat] using le_rpow_inv_of_pow_le (by norm_num) (by decide) hL64
    have h16LL : 16 * LL ≤ L ^ (1 / 2 : ℝ) := calc
      16 * LL ≤ 16 * ((1 / (1 / 4 : ℝ)) * L ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_le_inv_mul_rpow hL_pos (by norm_num)) (by norm_num)
      _ ≤ L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right h64_le (by positivity : 0 ≤ L ^ (1 / 4 : ℝ))]
      _ = L ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
    dsimp only [L_Z]; rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h16LL (by positivity)).trans_eq
      (by rw [← Real.rpow_add hL_pos]; norm_num)
  have hLZ₀_le : L_Z₀ ≤ L_Z :=
    (show L_Z₀ ≤ L ^ (1 / 2 : ℝ) by
      simpa only [Nat.cast_ofNat] using
        le_rpow_inv_of_pow_le (by linarith) (by decide) hLZ₀_sq).trans hL_half_le_LZ
  have hLZ_ge2 : 2 ≤ L_Z := hLZ₀2.trans hLZ₀_le
  have hZ_ge2 : 2 ≤ Z :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
      (Real.exp_le_exp.mpr hLZ_ge2)
  have hexp_L2 : Real.exp (L / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; dsimp only [L]; ring
  have hZ_sqrt : Z ≤ Real.sqrt x :=
    hexp_L2 ▸ Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL_pos.le two_pos (by linarith))
  have hZ_le_x : Z ≤ x := hZ_sqrt.trans ((Real.sqrt_le_left (by linarith)).mpr (by nlinarith))
  have hN1_sqrt : Real.exp ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt x := by
    have hVZ_nn : 0 ≤ 4 * Real.log L_Z * L_Z :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hL_Z_pos.le
    have hLZ_le_L : L_Z ≤ L := div_le_self hL_pos.le (by linarith)
    have hVZ_le : 4 * Real.log L_Z * L_Z ≤ L / 4 := calc
      4 * Real.log L_Z * L_Z ≤ 4 * LL * L_Z :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.log_le_log hL_Z_pos hLZ_le_L) (by norm_num))
          hL_Z_pos.le
      _ = L / 4 := by dsimp only [L_Z]; field_simp [hLL_pos.ne']; ring
    have hN_le : (N : ℝ) ≤ L / 4 := (Nat.floor_le hVZ_nn).trans hVZ_le
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    exact hexp_L2 ▸ Real.exp_le_exp.mpr (by linarith)
  exact ⟨hL_half_le_LZ, hLZ₀_le, hZ_ge2, hZ_sqrt, hZ_le_x, hN1_sqrt⟩

/-- Pointwise counterexample at every sufficiently large scale in prime real-part exponential form:
for every $C > 0$, there exists $x_0 \ge 1$ such that for every $x \ge x_0$, there is a unimodular
$1$-bounded completely multiplicative arithmetic function $f$ satisfying both
$\|L_f(x)\| \ge C (1 + e^{\mathcal{R}_f(x)})$ and
$\|\tilde{M}_{1 \ast f}(x)\| \ge C (1 + e^{\mathcal{R}_f(x)})$. -/
theorem exists_avgPartialSum_counterexample_at_every_scale {C : ℝ} (hC : 0 < C) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ {x : ℝ}, x₀ ≤ x →
      ∃ f : ArithmeticFunction ℂ,
        IsOneBoundedCompMult f ∧
        (∀ p : ℕ, p.Prime → ‖f p‖ = 1) ∧
        C * (1 + Real.exp (primeReSum f x)) ≤ ‖logPartialSum f x‖ ∧
        C * (1 + Real.exp (primeReSum f x)) ≤
          ‖avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) x‖ := by
  obtain ⟨c_m, c_exp, δ, α, L_Z₀, hc_m, hc_exp, hδ_half, hα_one, hLZ₀2, hmellin_sum⟩ :=
    exists_mellin_sum_logPartialSum_ge
  obtain ⟨x_blk, hx_blk4, hblk⟩ := exists_sum_range_logPartialSum_le_primesInRange
  obtain ⟨C_R, hC_R, hasymp⟩ := exists_primeReSum_counterFunc_rpow_asymptotic
  have hβ_pos : 0 < betaParam δ α := (betaParam_mem_Ioo hδ_half hα_one).1
  let K_R : ℝ := Real.exp C_R + 16 * Real.exp 30
  have hK_R : 0 < K_R := by positivity
  let η : ℝ := c_exp / 8
  have hη : 0 < η := by positivity
  let M_C : ℝ := max 1 (((C + 1) * K_R / (c_m / 32)) * (1 / η) ^ 2)
  let L₀ : ℝ := max ((64 : ℝ) ^ (4 : ℕ)) (max (Real.exp 4) (max (L_Z₀ ^ 2) (M_C ^ (1 / (2 * η)))))
  let x₀ : ℝ := max x_blk (Real.exp L₀)
  refine ⟨x₀, (by linarith : (1 : ℝ) ≤ x_blk).trans (le_max_left _ _), fun {x} hx ↦ ?_⟩
  have hx_blk : x_blk ≤ x := (le_max_left _ _).trans hx
  have hx4 : 4 ≤ x := hx_blk4.trans hx_blk
  set L : ℝ := Real.log x
  set LL : ℝ := Real.log L
  have hL_ge_L₀ : L₀ ≤ L :=
    (Real.log_exp L₀).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx))
  have hL_ge64 : (64 : ℝ) ^ (4 : ℕ) ≤ L := (le_max_left _ _).trans hL_ge_L₀
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge64
  have hLL_ge4 : 4 ≤ LL := (Real.log_exp 4).symm.trans_le
    (Real.log_le_log (Real.exp_pos 4)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge_L₀))
  have hLL_pos : 0 < LL := by linarith
  set L_Z : ℝ := L / (16 * LL)
  set Z : ℝ := Real.exp L_Z
  let N : ℕ := ⌊4 * Real.log L_Z * L_Z⌋₊
  obtain ⟨(hL_half_le_LZ : L ^ (1 / 2 : ℝ) ≤ L_Z), (hLZ₀_le : L_Z₀ ≤ L_Z), (hZ_ge2 : 2 ≤ Z),
      (hZ_sqrt : Z ≤ Real.sqrt x), (hZ_le_x : Z ≤ x),
      (hN1_sqrt : Real.exp ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt x)⟩ :=
    log_div_log_scale_bounds hLZ₀2 hx4 hL_ge64 hLL_ge4
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge_L₀)
  have hLZ_ge2 : 2 ≤ L_Z := hLZ₀2.trans hLZ₀_le
  have hL_Z_pos : 0 < L_Z := by linarith
  have hlogZ_eq : Real.log Z = L_Z := Real.log_exp L_Z
  set h : ArithmeticFunction ℂ := counterFunc (L_Z ^ (-α)) δ
  have hh : IsOneBoundedCompMult h := isOneBoundedCompMult_counterFunc (L_Z ^ (-α)) hδ_half
  have hunimod_h : ∀ p : ℕ, p.Prime → ‖h p‖ = 1 := fun p hp ↦ by
    rw [counterFunc_prime _ _ hp]; exact norm_counterPrimeVal_eq_one _ hδ_half p
  obtain ⟨f, hf, hunimod_f, heq_f, halign_le⟩ := exists_phase_aligned_ext hh hunimod_h hx4
  have hmellin_le : c_m * L_Z ^ (1 + c_exp) * Real.exp (primeReSum h Z) ≤
      ∑ k ∈ Finset.range (N + 1), (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2) :=
    hmellin_sum hLZ₀_le
  have hLf_ge : (c_m / 32) * (L_Z ^ c_exp / LL) * Real.exp (primeReSum h Z) ≤
      ‖logPartialSum f x‖ := by
    have h2L : 2 * L = 32 * LL * L_Z := by dsimp only [L_Z]; field_simp [hLL_pos.ne']; ring
    have hrp : L_Z ^ (1 + c_exp) = L_Z * L_Z ^ c_exp := by
      rw [Real.rpow_add hL_Z_pos, Real.rpow_one]
    calc
      (c_m / 32) * (L_Z ^ c_exp / LL) * Real.exp (primeReSum h Z)
        = (1 / (2 * L)) * (c_m * L_Z ^ (1 + c_exp) * Real.exp (primeReSum h Z)) := by
          rw [h2L, hrp]; field_simp [hLL_pos.ne', hL_Z_pos.ne']
      _ ≤ (1 / (2 * L)) * ∑ k ∈ Finset.range (N + 1), (‖logPartialSum h (Real.exp (k : ℝ))‖ - 2) :=
          mul_le_mul_of_nonneg_left hmellin_le (by positivity)
      _ ≤ _ := (hblk hh.2 hx_blk hN1_sqrt).trans halign_le
  have hprime_cmp := primeReSum_le_add_log_of_eq_on_primes hf.2 hZ_ge2 hZ_le_x
    fun p hp hpZ ↦ heq_f p hp (hpZ.trans hZ_sqrt)
  have hlogx_ne : Real.log x ≠ 0 := hL_pos.ne'
  have hratio_eq : Real.log x / Real.log Z = 16 * LL := by
    rw [hlogZ_eq]; dsimp only [L_Z, L]; field_simp [hlogx_ne, hLL_pos.ne']
  rw [hratio_eq, hlogZ_eq] at hprime_cmp
  have hexp_fx : Real.exp (primeReSum f x) ≤
      16 * Real.exp 30 * LL * Real.exp (primeReSum h Z) := by
    have h30 : 30 / L_Z ≤ 30 := (div_le_iff₀ hL_Z_pos).mpr (by linarith)
    exact (Real.exp_le_exp.mpr
      (by linarith : primeReSum f x ≤ primeReSum h Z + Real.log (16 * LL) + 30)).trans_eq
      (by rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]; ring)
  have h1_le_R : 1 ≤ Real.exp C_R * LL * Real.exp (primeReSum h Z) := by
    have hZ_gt_e : Real.exp 1 < Z := Real.exp_lt_exp.mpr (by linarith : 1 < L_Z)
    have ha := (abs_le.mp (hasymp hδ_half hα_one hZ_gt_e)).1
    rw [hlogZ_eq] at ha
    have hlo : -C_R ≤ primeReSum h Z := by
      linarith [mul_nonneg hβ_pos.le (Real.log_nonneg (by linarith : (1 : ℝ) ≤ L_Z))]
    calc
      (1 : ℝ) = Real.exp C_R * Real.exp (-C_R) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp C_R * Real.exp (primeReSum h Z) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlo) (Real.exp_pos _).le
      _ ≤ Real.exp C_R * LL * Real.exp (primeReSum h Z) :=
          mul_le_mul_of_nonneg_right ((mul_one (Real.exp C_R)).symm.trans_le
            (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)) (Real.exp_pos _).le
  have h1_add_exp : 1 + Real.exp (primeReSum f x) ≤ K_R * LL * Real.exp (primeReSum h Z) := by
    dsimp only [K_R]; linarith
  have hgrowth : (C + 1) * K_R * LL ≤ (c_m / 32) * (L_Z ^ c_exp / LL) := by
    have hLL_sq : LL ^ 2 ≤ (1 / η) ^ 2 * L ^ (2 * η) := by
      have hsq := pow_le_pow_left₀ hLL_pos.le (log_le_inv_mul_rpow hL_pos hη) 2
      rwa [mul_pow, ← Real.rpow_natCast (L ^ η) 2, ← Real.rpow_mul hL_pos.le,
        show η * ((2 : ℕ) : ℝ) = 2 * η by push_cast; ring] at hsq
    have hMC_le : M_C ≤ L ^ (2 * η) := le_rpow_of_rpow_inv_le (by positivity) (by positivity)
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge_L₀)
    have hLZ_pow : L ^ (4 * η) ≤ L_Z ^ c_exp := by
      have h1 := Real.rpow_le_rpow (by positivity) hL_half_le_LZ hc_exp.le
      rwa [← Real.rpow_mul hL_pos.le,
        show (1 / 2 : ℝ) * c_exp = 4 * η by dsimp only [η]; ring] at h1
    have hprod_le : ((C + 1) * K_R / (c_m / 32)) * LL ^ 2 ≤ L_Z ^ c_exp := calc
      ((C + 1) * K_R / (c_m / 32)) * LL ^ 2
        ≤ (((C + 1) * K_R / (c_m / 32)) * (1 / η) ^ 2) * L ^ (2 * η) := by
          linarith [mul_le_mul_of_nonneg_left hLL_sq
            (by positivity : 0 ≤ (C + 1) * K_R / (c_m / 32))]
      _ ≤ M_C * L ^ (2 * η) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ L ^ (2 * η) * L ^ (2 * η) := mul_le_mul_of_nonneg_right hMC_le (by positivity)
      _ = L ^ (4 * η) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
      _ ≤ L_Z ^ c_exp := hLZ_pow
    rw [mul_div_assoc', le_div_iff₀ hLL_pos]
    exact (by field_simp [hc_m.ne'] : (C + 1) * K_R * LL * LL =
        (c_m / 32) * (((C + 1) * K_R / (c_m / 32)) * LL ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  have hC1_le_Lf : (C + 1) * (1 + Real.exp (primeReSum f x)) ≤ ‖logPartialSum f x‖ := calc
    (C + 1) * (1 + Real.exp (primeReSum f x))
      ≤ ((C + 1) * K_R * LL) * Real.exp (primeReSum h Z) := by
        linarith [mul_le_mul_of_nonneg_left h1_add_exp (by positivity : 0 ≤ C + 1)]
    _ ≤ ((c_m / 32) * (L_Z ^ c_exp / LL)) * Real.exp (primeReSum h Z) :=
        mul_le_mul_of_nonneg_right hgrowth (Real.exp_pos _).le
    _ ≤ ‖logPartialSum f x‖ := hLf_ge
  have hC_le_Lf : C * (1 + Real.exp (primeReSum f x)) ≤ ‖logPartialSum f x‖ :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hC1_le_Lf
  let g_f : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
  have hdiff := norm_logPartialSum_sub_avgPartialSum_le f hf.2 (by linarith : 1 ≤ x)
  have htri := norm_le_add_norm_sub (logPartialSum f x) (avgPartialSum g_f x)
  exact ⟨f, hf, hunimod_f, hC_le_Lf, by linarith [Real.exp_pos (primeReSum f x)]⟩

/-- Finite-scale counterexample to Goldmakher's conjecture at every sufficiently large scale: for
every $C > 0$, there exists $x_0 \ge 1$ such that for every $x \ge x_0$, there is a unimodular
$1$-bounded completely multiplicative arithmetic function $f$ satisfying
$\|L_f(x)\| \ge C (1 + (\log x) e^{-\mathbb{D}(f, 1; x)^2})$. -/
theorem exists_counterexample_at_every_scale {C : ℝ} (hC : 0 < C) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ {x : ℝ}, x₀ ≤ x →
      ∃ f : ArithmeticFunction ℂ,
        IsOneBoundedCompMult f ∧
        (∀ p : ℕ, p.Prime → ‖f p‖ = 1) ∧
        C * (1 + Real.log x *
          Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x ^ 2)) ≤
          ‖logPartialSum f x‖ := by
  obtain ⟨_, C_d, _, hC_d, hdist⟩ := Pretentious.exists_log_mul_exp_neg_distanceSq_bounds
  let K_d : ℝ := max 1 C_d
  have hK_d_pos : 0 < K_d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨x₁, hx₁1, havg⟩ :=
    exists_avgPartialSum_counterexample_at_every_scale (show 0 < C * K_d by positivity)
  refine ⟨max 2 x₁, le_trans one_le_two (le_max_left _ _), fun {x} hx ↦ ?_⟩
  obtain ⟨f, hf, hunimod, hLf, _⟩ := havg ((le_max_right _ _).trans hx)
  refine ⟨f, hf, hunimod, ?_⟩
  have hsq : Pretentious.distance f (Pretentious.archTwist 0) x ^ 2 =
      Pretentious.distanceSq f (Pretentious.archTwist 0) x := by
    rw [Pretentious.distance_def, Pretentious.distanceSq_def]
    exact Pretentious.sq_distanceOn (fun p _ ↦ hf.2 p)
      (fun p _ ↦ Pretentious.norm_archTwist_le_one 0 p)
  have hm := (hdist (fun p _ ↦ hf.2 p) ((le_max_left _ _).trans hx)).2
  rw [← primeReSum_def] at hm
  have hstep : 1 + Real.log x *
      Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x ^ 2) ≤
      K_d * (1 + Real.exp (primeReSum f x)) := by
    rw [hsq]
    have h1 : 1 ≤ K_d := le_max_left _ _
    have hmul : C_d * Real.exp (primeReSum f x) ≤ K_d * Real.exp (primeReSum f x) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    linarith
  exact (mul_le_mul_of_nonneg_left hstep hC.le).trans
    ((by ring : C * (K_d * (1 + Real.exp (primeReSum f x))) =
      (C * K_d) * (1 + Real.exp (primeReSum f x))).trans_le hLf)

end Papers.arxiv_2605_29111
