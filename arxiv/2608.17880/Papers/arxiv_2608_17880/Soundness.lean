module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique, "A
   Kernel-Checked Exclusion Certificate for Erdős Problem 647", arXiv:2608.17880 (v1),
   https://arxiv.org/abs/2608.17880. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_17880.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Soundness of the Smooth-Factorization Witness Checker

Proves the soundness of the kernel-checked certificate verifier for Erdős Problem 647:
trial-division primality below `1024`, multiplicativity of `σ 0` across pairwise-coprime
prime powers, cofactor coprimality and doubling from maximality, and gapless interval covering
from `chainOk`.

## Main declarations

- `isPrimeBelow1024_sound`: soundness of `isPrimeBelow1024` via `Nat.minFac_sq_le_self`.
- `sigma_zero_smoothProd`: `σ 0 (smoothProd factors) = smoothBound factors`.
- `smoothProd_dvd_of_factorsValid`: divisibility `smoothProd factors ∣ m`.
- `coprime_cofactor_of_factorsValid`: coprimality of `smoothProd factors` and
  `m / smoothProd factors`.
- `certifiedBound_le_sigma_zero`: lower bound `certifiedBound m factors ≤ σ 0 m`.
- `chainOk_sound`: `chainOk cover target ws = true` yields a kill witness for every
  `n ∈ (cover, target]`.
- `sigma_zero_mono_of_dvd`: monotonicity of `σ 0` under divisibility.
- `cautionary_witness_69030650`, `sigma_zero_69030650`,
  `cautionary_witness_69030650_stall_and_advance`: verification of the gap-minimum witness
  `m = 69030650` (`σ 0 = 48`, `smoothBound = 24`, `certifiedBound = 48`, zero advance at
  cover `69030671` without doubling vs. advance to `69030695` with doubling).

## Source correspondence

- `main.tex`, Section 3 (`\label{sec:cert}`): maximal `< 1024`-smooth
  factorizations, cofactor doubling (`m = 69030650`), and interval covering.
- `main.tex`, Section 4 (`\label{sec:lean}`): soundness of
  `isPrimeBelow1024`, `smoothProd`, `certifiedBound`, and `chainOk`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Papers.arxiv_2608_17880

private lemma prime_lt_32_mem_trialPrimes11 {q : ℕ} (hq : q.Prime) (hq32 : q < 32) :
    q ∈ trialPrimes11 := by
  have hdec : ∀ k ∈ Finset.Icc 2 31, Nat.Prime k → k ∈ trialPrimes11 := by decide
  exact hdec q (Finset.mem_Icc.mpr ⟨hq.two_le, by omega⟩) hq

public section

/-- Soundness of the eleven-division primality test below `1024`: any `p` passing
`isPrimeBelow1024 p = true` is genuinely prime. -/
theorem isPrimeBelow1024_sound {p : ℕ} (hp : isPrimeBelow1024 p = true) :
    Nat.Prime p := by
  unfold isPrimeBelow1024 at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at hp
  rcases hp with ⟨⟨hp2, hp1024⟩, hdiv⟩
  by_contra hnot
  have hmin_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnot
  have hmin_lt32 : p.minFac < 32 := by nlinarith
  have hmin_mem : p.minFac ∈ trialPrimes11 := prime_lt_32_mem_trialPrimes11 hmin_prime hmin_lt32
  rcases hdiv p.minFac hmin_mem with heq | hndvd
  · rw [heq] at hnot
    exact hnot hmin_prime
  · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

end

private def ValidFactors (factors : List (ℕ × ℕ)) : Prop :=
  (∀ x ∈ factors, Nat.Prime x.1 ∧ 1 ≤ x.2) ∧ (factors.map Prod.fst).Nodup

private lemma primesStrictlyDecreasing_tail :
    ∀ {p e : ℕ} {rest : List (ℕ × ℕ)},
      primesStrictlyDecreasing ((p, e) :: rest) = true →
      primesStrictlyDecreasing rest = true
  | _, _, [], _ => rfl
  | p, e, (p', e') :: rest, h => by
    change (isPrimeBelow1024 p && decide (1 ≤ e) &&
      (decide (p' < p) && primesStrictlyDecreasing ((p', e') :: rest))) = true at h
    simp only [Bool.and_eq_true] at h
    exact h.2.2

private lemma primesStrictlyDecreasing_all_lt :
    ∀ {p e : ℕ} {rest : List (ℕ × ℕ)},
      primesStrictlyDecreasing ((p, e) :: rest) = true →
      ∀ q ∈ rest.map Prod.fst, q < p
  | _, _, [], _, _, hq => by simp at hq
  | p, e, (p', e') :: rest, h, q, hq => by
    have hrest : primesStrictlyDecreasing ((p', e') :: rest) = true :=
      primesStrictlyDecreasing_tail h
    change (isPrimeBelow1024 p && decide (1 ≤ e) &&
      (decide (p' < p) && primesStrictlyDecreasing ((p', e') :: rest))) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact h.2.1
    · exact Nat.lt_trans (primesStrictlyDecreasing_all_lt hrest q hq') h.2.1

private lemma validFactors_of_primesStrictlyDecreasing :
    ∀ {factors : List (ℕ × ℕ)},
      primesStrictlyDecreasing factors = true → ValidFactors factors
  | [], _ => ⟨by simp, List.nodup_nil⟩
  | (p, e) :: [], h => by
    change (isPrimeBelow1024 p && decide (1 ≤ e) && true) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨?_, by simp⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨isPrimeBelow1024_sound h.1.1, h.1.2⟩
  | (p, e) :: (p', e') :: rest, h => by
    have hall_lt := primesStrictlyDecreasing_all_lt h
    have hrest := primesStrictlyDecreasing_tail h
    change (isPrimeBelow1024 p && decide (1 ≤ e) &&
      (decide (p' < p) && primesStrictlyDecreasing ((p', e') :: rest))) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := validFactors_of_primesStrictlyDecreasing hrest
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨isPrimeBelow1024_sound h.1.1, h.1.2⟩
      · exact ih.1 x (List.mem_cons.mpr hx')
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih.2⟩
      intro hp_mem
      exact Nat.lt_irrefl p (hall_lt p hp_mem)

private lemma coprime_prime_pow_smoothProd {p e : ℕ} (hp : Nat.Prime p) :
    ∀ {rest : List (ℕ × ℕ)},
      (∀ x ∈ rest, Nat.Prime x.1) →
      p ∉ rest.map Prod.fst →
      Nat.Coprime (p ^ e) (smoothProd rest)
  | [], _, _ => Nat.coprime_one_right _
  | (q, f) :: rest, hprimes, hnotmem => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnotmem
    have hq : Nat.Prime q := hprimes (q, f) (by simp)
    have hpq : p ≠ q := hnotmem.1
    have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hdvd =>
      hpq ((hq.dvd_iff_eq hp.ne_one).mp hdvd).symm
    have hcop_pe_qf : Nat.Coprime (p ^ e) (q ^ f) := hcop_pq.pow e f
    have hcop_rest : Nat.Coprime (p ^ e) (smoothProd rest) :=
      coprime_prime_pow_smoothProd hp (fun x hx => hprimes x (by simp [hx])) hnotmem.2
    rw [smoothProd_cons]
    exact hcop_pe_qf.mul_right hcop_rest

private lemma smoothProd_pos :
    ∀ {factors : List (ℕ × ℕ)},
      (∀ x ∈ factors, Nat.Prime x.1) → 0 < smoothProd factors
  | [], _ => Nat.one_pos
  | (p, e) :: rest, hprimes => by
    rw [smoothProd_cons]
    have hp : Nat.Prime p := hprimes (p, e) (by simp)
    exact Nat.mul_pos (Nat.pow_pos hp.pos) (smoothProd_pos fun x hx => hprimes x (by simp [hx]))

private lemma prime_dvd_smoothProd_mem :
    ∀ {q : ℕ}, Nat.Prime q → {factors : List (ℕ × ℕ)} →
      (∀ x ∈ factors, Nat.Prime x.1) →
      q ∣ smoothProd factors →
      ∃ e, (q, e) ∈ factors
  | _, hq, [], _, hdvd => by
    rw [smoothProd_nil] at hdvd
    exact absurd hdvd (Nat.Prime.not_dvd_one hq)
  | q, hq, (p, e) :: rest, hprimes, hdvd => by
    rw [smoothProd_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hp : Nat.Prime p := hprimes (p, e) (by simp)
      have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      have heq : q = p := ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm
      subst heq
      exact ⟨e, by simp⟩
    · rcases prime_dvd_smoothProd_mem hq (fun x hx => hprimes x (by simp [hx])) h2 with ⟨f, hf⟩
      exact ⟨f, by simp [hf]⟩

private lemma prime_pow_dvd_smoothProd_of_mem :
    ∀ {p e : ℕ} {factors : List (ℕ × ℕ)},
      (p, e) ∈ factors → p ^ e ∣ smoothProd factors
  | p, e, [], hmem => by simp at hmem
  | p, e, (q, f) :: rest, hmem => by
    rw [smoothProd_cons]
    simp only [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (prime_pow_dvd_smoothProd_of_mem hmem') _

private lemma powersMaximalIn_spec :
    ∀ {m : ℕ} {factors : List (ℕ × ℕ)},
      powersMaximalIn m factors = true →
      ∀ x ∈ factors, x.1 ^ x.2 ∣ m ∧ ¬ (x.1 ^ (x.2 + 1) ∣ m)
  | _, [], _, _, hx => by simp at hx
  | m, (p, e) :: rest, h, x, hx => by
    simp only [powersMaximalIn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
      ne_eq] at h
    rcases h with ⟨⟨hdvd_mod, hndvd_mod⟩, hrest⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · refine ⟨Nat.dvd_of_mod_eq_zero hdvd_mod, ?_⟩
      intro hdvd_succ
      rw [pow_succ] at hdvd_succ
      exact hndvd_mod (Nat.mod_eq_zero_of_dvd hdvd_succ)
    · exact powersMaximalIn_spec hrest x hx'

private lemma smoothProd_dvd_of_valid :
    ∀ {m : ℕ} {factors : List (ℕ × ℕ)},
      ValidFactors factors →
      (∀ x ∈ factors, x.1 ^ x.2 ∣ m) →
      smoothProd factors ∣ m
  | _, [], _, _ => one_dvd _
  | m, (p, e) :: rest, hval, hdvd_all => by
    rw [smoothProd_cons]
    have hp : Nat.Prime p := (hval.1 (p, e) (by simp)).1
    have hnodup : p ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup :=
      List.nodup_cons.mp hval.2
    have hval_rest : ValidFactors rest := ⟨fun x hx => hval.1 x (by simp [hx]), hnodup.2⟩
    have hcop : Nat.Coprime (p ^ e) (smoothProd rest) :=
      coprime_prime_pow_smoothProd hp (fun x hx => (hval_rest.1 x hx).1) hnodup.1
    have h1 : p ^ e ∣ m := hdvd_all (p, e) (by simp)
    have h2 : smoothProd rest ∣ m :=
      smoothProd_dvd_of_valid hval_rest (fun x hx => hdvd_all x (by simp [hx]))
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

public section

/-- The divisor count `σ 0` of `smoothProd factors` equals `smoothBound factors` whenever
`factors` has distinct prime bases. -/
theorem sigma_zero_smoothProd :
    ∀ {factors : List (ℕ × ℕ)},
      primesStrictlyDecreasing factors = true →
      σ 0 (smoothProd factors) = smoothBound factors
  | [], _ => by simp
  | (p, e) :: rest, h => by
    have hval := validFactors_of_primesStrictlyDecreasing h
    have hp : Nat.Prime p := (hval.1 (p, e) (by simp)).1
    have hnodup : p ∉ rest.map Prod.fst := (List.nodup_cons.mp hval.2).1
    have hrest_dec : primesStrictlyDecreasing rest = true := primesStrictlyDecreasing_tail h
    have hcop : Nat.Coprime (p ^ e) (smoothProd rest) :=
      coprime_prime_pow_smoothProd hp (fun x hx => (hval.1 x (by simp [hx])).1) hnodup
    rw [smoothProd_cons, smoothBound_cons, isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_zero_apply_prime_pow hp, sigma_zero_smoothProd hrest_dec]

/-- If `factorsValid m factors = true`, then `smoothProd factors` divides `m`. -/
theorem smoothProd_dvd_of_factorsValid {m : ℕ} {factors : List (ℕ × ℕ)}
    (h : factorsValid m factors = true) :
    smoothProd factors ∣ m := by
  simp only [factorsValid, Bool.and_eq_true] at h
  have hval := validFactors_of_primesStrictlyDecreasing h.1
  have hmax := powersMaximalIn_spec h.2
  exact smoothProd_dvd_of_valid hval fun x hx => (hmax x hx).1

/-- Maximality of the stored prime powers in `m` forces the cofactor `m / smoothProd factors`
to be coprime to `smoothProd factors`. -/
theorem coprime_cofactor_of_factorsValid {m : ℕ} {factors : List (ℕ × ℕ)}
    (h : factorsValid m factors = true) :
    Nat.Coprime (smoothProd factors) (m / smoothProd factors) := by
  have hdvd : smoothProd factors ∣ m := smoothProd_dvd_of_factorsValid h
  simp only [factorsValid, Bool.and_eq_true] at h
  have hval := validFactors_of_primesStrictlyDecreasing h.1
  have hmax := powersMaximalIn_spec h.2
  apply Nat.coprime_of_dvd
  intro q hq hq_s hq_c
  rcases prime_dvd_smoothProd_mem hq (fun x hx => (hval.1 x hx).1) hq_s with ⟨e, hmem⟩
  have hpe_s : q ^ e ∣ smoothProd factors := prime_pow_dvd_smoothProd_of_mem hmem
  have hmul : q ^ e * q ∣ smoothProd factors * (m / smoothProd factors) :=
    mul_dvd_mul hpe_s hq_c
  rw [Nat.mul_div_cancel' hdvd, ← pow_succ] at hmul
  exact (hmax (q, e) hmem).2 hmul

/-- Soundness of `certifiedBound`: for any positive `m` passing `factorsValid m factors = true`,
`certifiedBound m factors ≤ σ 0 m`. -/
theorem certifiedBound_le_sigma_zero {m : ℕ} {factors : List (ℕ × ℕ)}
    (hm : 0 < m) (h : factorsValid m factors = true) :
    certifiedBound m factors ≤ σ 0 m := by
  have hdvd : smoothProd factors ∣ m := smoothProd_dvd_of_factorsValid h
  have hcop : Nat.Coprime (smoothProd factors) (m / smoothProd factors) :=
    coprime_cofactor_of_factorsValid h
  simp only [factorsValid, Bool.and_eq_true] at h
  have hval := validFactors_of_primesStrictlyDecreasing h.1
  have hs_pos : 0 < smoothProd factors := smoothProd_pos fun x hx => (hval.1 x hx).1
  have hm_eq : m = smoothProd factors * (m / smoothProd factors) := (Nat.mul_div_cancel' hdvd).symm
  have hsigma_eq : σ 0 m = smoothBound factors * σ 0 (m / smoothProd factors) := by
    conv_lhs => rw [hm_eq]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_zero_smoothProd h.1]
  have hc_pos : 0 < m / smoothProd factors := Nat.div_pos (Nat.le_of_dvd hm hdvd) hs_pos
  rw [certifiedBound_def, hsigma_eq]
  split_ifs with hlt
  · have hc_gt1 : 1 < m / smoothProd factors := by
      by_contra hle
      have hc1 : m / smoothProd factors = 1 := by omega
      rw [hc1, mul_one] at hm_eq
      omega
    have hsub : ({1, m / smoothProd factors} : Finset ℕ) ⊆ (m / smoothProd factors).divisors := by
      intro d hd
      rw [Nat.mem_divisors]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨dvd_rfl, by omega⟩
    have hcard : ({1, m / smoothProd factors} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp; omega
    have htau_c : 2 ≤ σ 0 (m / smoothProd factors) := by
      rw [sigma_zero_apply]
      calc 2 = ({1, m / smoothProd factors} : Finset ℕ).card := hcard.symm
        _ ≤ #(m / smoothProd factors).divisors := Finset.card_le_card hsub
    calc 2 * smoothBound factors = smoothBound factors * 2 := Nat.mul_comm _ _
      _ ≤ smoothBound factors * σ 0 (m / smoothProd factors) :=
        Nat.mul_le_mul_left _ htau_c
  · have htau_c : 1 ≤ σ 0 (m / smoothProd factors) :=
      (sigma_pos_iff (k := 0)).mpr hc_pos
    calc smoothBound factors = smoothBound factors * 1 := (mul_one _).symm
      _ ≤ smoothBound factors * σ 0 (m / smoothProd factors) :=
        Nat.mul_le_mul_left _ htau_c

/-- A valid smooth-factorization certificate for `m < n` with `n + 3 ≤ m + certifiedBound m factors`
yields `IsKillWitness m n`. -/
theorem isKillWitness_of_certifiedBound {m n : ℕ} {factors : List (ℕ × ℕ)}
    (hm : 0 < m) (hval : factorsValid m factors = true)
    (hlt : m < n) (hbound : n + 3 ≤ m + certifiedBound m factors) :
    IsKillWitness m n := by
  rw [isKillWitness_def]
  refine ⟨hlt, ?_⟩
  have hcb := certifiedBound_le_sigma_zero hm hval
  omega

/-- Soundness of `chainOk`: if `chainOk cover target ws = true`, then every `n` with
`cover < n ≤ target` admits a kill witness `m < n`. -/
theorem chainOk_sound :
    ∀ {cover target : ℕ} {ws : List Witness},
      chainOk cover target ws = true →
      ∀ n, cover < n → n ≤ target → ∃ m, IsKillWitness m n
  | cover, target, [], h, n, hgt, hle => by
    rw [chainOk_nil, decide_eq_true_eq] at h
    omega
  | cover, target, w :: rest, h, n, hgt, hle => by
    rw [chainOk_cons] at h
    split at h
    · cases h
    · rename_i nextCover heq
      unfold chainStep at heq
      dsimp only at heq
      split at heq
      · split at heq
        · split at heq
          · injection heq with hnext
            rename_i hoff hvalid hadv
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
            set m := cover - w.offset
            by_cases hn_le : n ≤ nextCover
            · refine ⟨m, ?_⟩
              apply isKillWitness_of_certifiedBound hvalid.1 hvalid.2
              · omega
              · omega
            · exact chainOk_sound h n (by omega) hle
          · cases heq
        · cases heq
      · cases heq

/-- If `chainOk cover target ws = true`, no integer `n` in `(cover, target]` satisfies
`IsErdos647Solution n`. -/
theorem not_isErdos647Solution_of_chainOk {cover target : ℕ} {ws : List Witness}
    (h : chainOk cover target ws = true) {n : ℕ} (hgt : cover < n) (hle : n ≤ target) :
    ¬ IsErdos647Solution n := by
  rcases chainOk_sound h n hgt hle with ⟨m, hm⟩
  exact not_isErdos647Solution_of_isKillWitness hm

/-- Divisor counts are monotone under divisibility (`main.tex:275`): if `a ∣ b` and `0 < b`,
then `σ 0 a ≤ σ 0 b`. -/
theorem sigma_zero_mono_of_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) :
    σ 0 a ≤ σ 0 b := by
  rw [sigma_zero_apply, sigma_zero_apply]
  exact Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hb) h)

/-- Verification of the cautionary gap-minimum witness `m = 69030650 = 2 * 5^2 * 13 * 61 * 1741`:
its `< 1024`-smooth bound is `24`, while cofactor doubling recovers the true divisor count `48`. -/
theorem cautionary_witness_69030650 :
    factorsValid 69030650 [(61, 1), (13, 1), (5, 2), (2, 1)] = true ∧
      smoothBound [(61, 1), (13, 1), (5, 2), (2, 1)] = 24 ∧
      certifiedBound 69030650 [(61, 1), (13, 1), (5, 2), (2, 1)] = 48 := by
  decide

/-- The true divisor count of the cautionary witness `69030650 = 2 * 5^2 * 13 * 61 * 1741` is
exactly `48` (with prime cofactor `1741 > 1024`, `main.tex:244-245`). -/
theorem sigma_zero_69030650 : σ 0 69030650 = 48 := by
  have h1741 : Nat.Prime 1741 := by norm_num
  have hfac : (69030650 : ℕ) = smoothProd [(61, 1), (13, 1), (5, 2), (2, 1)] * 1741 := by
    decide
  have hcop : Nat.Coprime (smoothProd [(61, 1), (13, 1), (5, 2), (2, 1)]) 1741 := by
    decide
  have hdec : primesStrictlyDecreasing [(61, 1), (13, 1), (5, 2), (2, 1)] = true := by
    decide
  rw [hfac, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_zero_smoothProd hdec,
    show (1741 : ℕ) = 1741 ^ 1 by norm_num, sigma_zero_apply_prime_pow h1741]
  decide

/-- At cover position `69030671`, the smooth-only bound `24` for `m = 69030650` advances the cover
by zero (`69030650 + 24 - 3 = 69030671`), whereas cofactor doubling (`48`) advances `chainStep` to
`69030695` (`main.tex:242-248`). -/
theorem cautionary_witness_69030650_stall_and_advance :
    69030650 + smoothBound [(61, 1), (13, 1), (5, 2), (2, 1)] - 3 = 69030671 ∧
      chainStep 69030671 ⟨21, [(61, 1), (13, 1), (5, 2), (2, 1)]⟩ = some 69030695 := by
  decide

end

end Papers.arxiv_2608_17880
