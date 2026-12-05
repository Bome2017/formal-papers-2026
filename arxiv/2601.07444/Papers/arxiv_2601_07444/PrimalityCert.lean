module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Chen, Haolun Tang, Jingyi Zhan,
   "Formalization of Amicable Numbers Theory", arXiv:2601.07444,
   https://arxiv.org/abs/2601.07444. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.LucasPrimality

/-!
# Kernel-Verified Lucas Primality Certificates

This helper module provides a small structurally recursive binary modular exponentiation
evaluator (`modPowFuel`) and a generic Lucas primality certificate theorem (`prime_of_lucas_cert`)
used by `BorhoHoffmann` and `Examples` to certify multi-digit primes under standard Lean axioms
without `native_decide` or large-domain `decide`.

## Main definitions

* `Papers.arxiv_2601_07444.modPowFuel`: structurally recursive binary modular exponentiation.
* `Papers.arxiv_2601_07444.prodPrimePows`: product of prime-power pairs `(q, e)`.

## Main results

* `Papers.arxiv_2601_07444.prime_of_lucas_cert`: certifies `Nat.Prime p` from a primitive-root
  witness `a` and a verified prime-power factorization of `p - 1`.
-/

public section

namespace Papers.arxiv_2601_07444

/-- Structurally recursive binary modular exponentiation `a ^ e % m` with recursion fuel. -/
@[expose]
def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := modPowFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

/-- Product of prime-power pairs `(q, e)` in a certificate list. -/
@[expose]
def prodPrimePows : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * prodPrimePows rest

private lemma natCast_modPowFuel (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    (modPowFuel fuel a e m : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by rw [pow_zero] at he; omega
    subst he0
    simp [modPowFuel, ZMod.natCast_mod]
  | succ fuel ih =>
    unfold modPowFuel
    split_ifs with he0 heven
    · subst he0
      simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      have hih := ih (e / 2) hlt
      have he_eq : e = e / 2 + e / 2 := by omega
      push_cast [ZMod.natCast_mod]
      rw [hih, ← pow_add, ← he_eq]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      have hih := ih (e / 2) hlt
      have he_eq : e = e / 2 + e / 2 + 1 := by omega
      push_cast [ZMod.natCast_mod]
      rw [hih, ← pow_add, ← pow_succ, ← he_eq]

private lemma mem_of_prime_dvd_prodPrimePows {q : ℕ} (hq : q.Prime) :
    ∀ {L : List (ℕ × ℕ)}, (∀ qe ∈ L, qe.1.Prime) → q ∣ prodPrimePows L →
      ∃ e, (q, e) ∈ L
  | [], _, hd => absurd (Nat.eq_one_of_dvd_one hd) hq.ne_one
  | (p, e) :: rest, hprimes, hd => by
    have hp : p.Prime := hprimes (p, e) (by simp)
    have hrest : ∀ qe ∈ rest, qe.1.Prime := fun qe hqe ↦ hprimes qe (by simp [hqe])
    rw [prodPrimePows] at hd
    rcases hq.dvd_mul.mp hd with hdp | hdrest
    · have hqp : q = p := (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hdp)).resolve_left
        hq.ne_one
      exact ⟨e, by simp [hqp]⟩
    · obtain ⟨e', he'⟩ := mem_of_prime_dvd_prodPrimePows hq hrest hdrest
      exact ⟨e', by simp [he']⟩

/-- Certifies `p.Prime` via `lucas_primality` given a base `a` and a prime-power factorization
`factors` of `p - 1` checked using `modPowFuel 30`. -/
theorem prime_of_lucas_cert (p a : ℕ) (factors : List (ℕ × ℕ))
    (hp : 1 < p) (hbound : p - 1 < 2 ^ 30)
    (hprod : prodPrimePows factors = p - 1)
    (hprimes : ∀ qe ∈ factors, qe.1.Prime)
    (hpow : modPowFuel 30 a (p - 1) p = 1)
    (hchecks : ∀ qe ∈ factors,
      modPowFuel 30 a ((p - 1) / qe.1) p ≠ 1 ∧ modPowFuel 30 a ((p - 1) / qe.1) p < p) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← natCast_modPowFuel 30 a (p - 1) p hbound, hpow]
    simp
  · intro q hq hd
    rw [← hprod] at hd
    obtain ⟨e, hmem⟩ := mem_of_prime_dvd_prodPrimePows hq hprimes hd
    obtain ⟨hne1, hltp⟩ := hchecks (q, e) hmem
    have hdiv_lt : (p - 1) / q < 2 ^ 30 := lt_of_le_of_lt (Nat.div_le_self _ _) hbound
    rw [← natCast_modPowFuel 30 a ((p - 1) / q) p hdiv_lt]
    intro heq
    have : Fact (1 < p) := ⟨hp⟩
    have hval := congr_arg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltp, ZMod.val_one p] at hval
    exact hne1 hval

end Papers.arxiv_2601_07444
