module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso, Colomán Samprón, Jacobo
   Veiga, Andrés Gómez, "Can PCE solve the factorisation problem via optimisation?",
   arXiv:2607.23727, https://arxiv.org/abs/2607.23727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Factoring.PollardRho
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2607_23727.ClassicalClauses
public import Papers.arxiv_2607_23727.Defs

import CslibFrontier.Crypto.Computational.Factoring
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic PCE Factorisation Formulation

This module formalizes the Basic approach of Section 4.1 (`main.tex:410-484`) and the balanced-RSA
variable-count comparison of Section 6 (`main.tex:819-823`) in Alonso, Samprón, Veiga, and Gómez,
*Can PCE solve the factorisation problem via optimisation?* (`arXiv:2607.23727`).

## Main results

* `Papers.arxiv_2607_23727.basicNumVars_eq`: Exact variable-count identity
  `m = (l_p - 1) + (l_q - 1) = ⌈3 l_N / 2⌉ - 2` (`main.tex:434-436`).
* `Papers.arxiv_2607_23727.basicLoss_eq_zero_iff`: Zero-loss iff non-trivial factorisation
  characterized via `Cslib.Crypto.IsNontrivialFactor` (`main.tex:471-483`).
* `Papers.arxiv_2607_23727.basicLoss_trivial_N_one` and
  `Papers.arxiv_2607_23727.basicLoss_ge_lam_of_trivial`: Penalty lower bounds excluding trivial
  factorisations `N = N · 1` and `N = 1 · N` (`main.tex:483`).
* `Papers.arxiv_2607_23727.exists_basic_global_minimizer_of_odd_semiprime` and
  `Papers.arxiv_2607_23727.basic_global_minimizer_recovers_primes`: Soundness and completeness
  of the Basic binary encoding for every odd semiprime `N = p * q`.
* `Papers.arxiv_2607_23727.basic_global_minimizers_card_le_two` and
  `Papers.arxiv_2607_23727.basic_global_minimizer_unique_of_ge`: At most two (and generically
  unique) global minimizers in `{0, 1}^m`.
-/

public section

namespace Papers.arxiv_2607_23727

open Cslib

/-! ### Variable-Count Identities (§4.1 `main.tex:432-437`, §6 `main.tex:819-823`) -/

/-- Exact variable-count identity for the Basic approach (`main.tex:434-436`):
`m = (l_p - 1) + (l_q - 1) = ⌈3 l_N / 2⌉ - 2`. -/
theorem basicNumVars_eq (N : ℕ) :
    basicNumVars N = (3 * bitLength N) ⌈/⌉ 2 - 2 := by
  have hpos : 1 ≤ bitLength N := bitLength_pos N
  have hqpos : 1 ≤ bitLength N ⌈/⌉ 2 := by
    have := basicFactorBitsQ_pos N
    rwa [basicFactorBitsQ_eq] at this
  have hadd : bitLength N + bitLength N ⌈/⌉ 2 = (3 * bitLength N) ⌈/⌉ 2 := by
    have h1 : bitLength N ≤ bitLength N ⌈/⌉ 2 * 2 := Nat.le_ceilDiv_mul (by decide)
    have h2 : bitLength N ⌈/⌉ 2 * 2 < bitLength N + 2 := Nat.ceilDiv_mul_lt (by decide)
    have h3 : 3 * bitLength N ≤ (3 * bitLength N) ⌈/⌉ 2 * 2 := Nat.le_ceilDiv_mul (by decide)
    have h4 : (3 * bitLength N) ⌈/⌉ 2 * 2 < 3 * bitLength N + 2 := Nat.ceilDiv_mul_lt (by decide)
    omega
  change (basicFactorBitsP N - 1) + (basicFactorBitsQ N - 1) = (3 * bitLength N) ⌈/⌉ 2 - 2
  rw [basicFactorBitsP_eq, basicFactorBitsQ_eq]
  omega

/-- Real-ceiling form of the Basic variable-count identity (`main.tex:435`):
`m = ⌈(3 * l_N : ℝ) / 2⌉₊ - 2`. -/
theorem basicNumVars_eq_real_ceil (N : ℕ) :
    basicNumVars N = ⌈(3 * (bitLength N : ℝ)) / 2⌉₊ - 2 := by
  rw [basicNumVars_eq]
  have h := Nat.ceil_div_eq_ceilDiv (3 * bitLength N) (by decide : 0 < 2)
  push_cast at h
  rw [h]

/-- The Basic approach uses strictly fewer binary variables than the DoTS approach
(`m_basic < 2 l_N = m_DoTS`, `main.tex:629`). -/
theorem basicNumVars_lt_dotsNumVars (N : ℕ) : basicNumVars N < dotsNumVars N := by
  have hpos : 1 ≤ bitLength N := bitLength_pos N
  have hq : bitLength N ⌈/⌉ 2 * 2 < bitLength N + 2 := Nat.ceilDiv_mul_lt (by decide)
  change (basicFactorBitsP N - 1) + (basicFactorBitsQ N - 1) < bitLength N + bitLength N
  rw [basicFactorBitsP_eq, basicFactorBitsQ_eq]
  omega

/-- Balanced-factor variable reduction (`main.tex:819-823`): when both factors have bit-length
`⌈l_N / 2⌉`, the reduced variable count `2 * (⌈l_N / 2⌉ - 1)` is at most `l_N` and is strictly
smaller than `basicNumVars N` whenever `3 ≤ l_N`. -/
theorem balanced_vars_le_and_lt_basic {N : ℕ} (hN : 3 ≤ bitLength N) :
    (basicFactorBitsQ N - 1) + (basicFactorBitsQ N - 1) ≤ bitLength N ∧
      (basicFactorBitsQ N - 1) + (basicFactorBitsQ N - 1) < basicNumVars N := by
  have hq1 : bitLength N ≤ bitLength N ⌈/⌉ 2 * 2 := Nat.le_ceilDiv_mul (by decide)
  have hq2 : bitLength N ⌈/⌉ 2 * 2 < bitLength N + 2 := Nat.ceilDiv_mul_lt (by decide)
  have hqpos : 1 ≤ bitLength N ⌈/⌉ 2 := by
    have := basicFactorBitsQ_pos N
    rwa [basicFactorBitsQ_eq] at this
  change (basicFactorBitsQ N - 1) + (basicFactorBitsQ N - 1) ≤ bitLength N ∧
    (basicFactorBitsQ N - 1) + (basicFactorBitsQ N - 1) <
      (basicFactorBitsP N - 1) + (basicFactorBitsQ N - 1)
  rw [basicFactorBitsP_eq, basicFactorBitsQ_eq]
  omega

/-! ### Bit-Width Sufficiency and Candidate Bounds -/

/-- The target integer `N` fits strictly within `basicBitWidth N` bits. -/
theorem lt_two_pow_basicBitWidth (N : ℕ) : N < 2 ^ basicBitWidth N := by
  have hle : bitLength N ≤ basicBitWidth N := by
    rw [basicBitWidth_eq, basicFactorBitsP_eq]
    omega
  exact (lt_two_pow_bitLength N).trans_le (Nat.pow_le_pow_right (by decide) hle)

/-- Every candidate product `x_p · x_q` fits strictly within `basicBitWidth N` bits. -/
theorem basicCandidate_prod_lt (N : ℕ) (x : BitString (basicNumVars N)) :
    basicCandidateP N x * basicCandidateQ N x < 2 ^ basicBitWidth N := by
  rw [basicBitWidth_eq, pow_add]
  exact Nat.mul_lt_mul'' (basicCandidateP_lt N x) (basicCandidateQ_lt N x)

/-- For every `N ≥ 4` (in particular every semiprime), `basicCandidateQ N x < N`, so the reversed
trivial pair `(1, N)` cannot even be encoded in the Basic domain. -/
theorem basicCandidateQ_lt_self {N : ℕ} (hN : 4 ≤ N) (x : BitString (basicNumVars N)) :
    basicCandidateQ N x < N := by
  have hl3 : 3 ≤ bitLength N := by
    have h4 : bitLength 4 = 3 := by
      rw [bitLength_eq_size (by decide)]
      decide
    exact h4 ▸ bitLength_mono hN
  have hq2 : bitLength N ⌈/⌉ 2 * 2 < bitLength N + 2 := Nat.ceilDiv_mul_lt (by decide)
  have hle : basicFactorBitsQ N ≤ bitLength N - 1 := by
    rw [basicFactorBitsQ_eq]
    omega
  calc basicCandidateQ N x < 2 ^ basicFactorBitsQ N := basicCandidateQ_lt N x
    _ ≤ 2 ^ (bitLength N - 1) := Nat.pow_le_pow_right (by decide) hle
    _ ≤ N := two_pow_bitLength_sub_one_le (by omega)

/-! ### Cost Function Characterization & Trivial-Solution Exclusion (§4.1 `main.tex:445-484`) -/

/-- Zero-loss characterization for the Basic cost function (`main.tex:471-483`): for `1 < N`,
`0 < lam`, and common bit-width `s` covering both `N` and `xp * xq`, `basicLoss s N lam xp xq = 0`
iff `xp * xq = N` and both `xp` and `xq` are non-trivial factors of `N`. -/
theorem basicLoss_eq_zero_iff {s N lam xp xq : ℕ} (hN : 1 < N) (hlam : 0 < lam)
    (hNs : N < 2 ^ s) (hprod : xp * xq < 2 ^ s) :
    basicLoss s N lam xp xq = 0 ↔
      xp * xq = N ∧ Crypto.IsNontrivialFactor N xp ∧ Crypto.IsNontrivialFactor N xq := by
  rw [basicLoss_eq_zero_iff_parts hlam, binaryHammingDist_eq_zero_iff hNs hprod]
  constructor
  · rintro ⟨heq, hNxp, h1xp, h1xq⟩
    have hmul : xp * xq = N := heq.symm
    have hxp_pos : 0 < xp := by
      by_contra h0
      have : xp = 0 := by omega
      rw [this, zero_mul] at hmul
      omega
    have hxq_pos : 0 < xq := by
      by_contra h0
      have : xq = 0 := by omega
      rw [this, mul_zero] at hmul
      omega
    have hxp_le : xp ≤ N := hmul ▸ Nat.le_mul_of_pos_right xp hxq_pos
    have hxq_le : xq ≤ N := hmul ▸ Nat.le_mul_of_pos_left xq hxp_pos
    have hxq_ne_N : xq ≠ N := by
      intro hxqN
      rw [hxqN] at hmul
      have : xp = 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) (by rw [hmul, one_mul])
      exact h1xp this.symm
    refine ⟨hmul, ?_, ?_⟩
    · exact ⟨⟨xq, hmul.symm⟩, by omega, by omega⟩
    · exact ⟨⟨xp, (mul_comm xp xq ▸ hmul).symm⟩, by omega, by omega⟩
  · rintro ⟨hmul, hxp, hxq⟩
    exact ⟨hmul.symm, Nat.ne_of_gt hxp.2.2, Nat.ne_of_lt hxp.2.1, Nat.ne_of_lt hxq.2.1⟩

/-- Exact penalty on the trivial factorisation `(x_p, x_q) = (N, 1)` (`main.tex:483`):
`ℒ(N, 1) = 2 λ`. -/
theorem basicLoss_trivial_N_one {s N lam : ℕ} (hN : 1 < N) :
    basicLoss s N lam N 1 = 2 * lam := by
  rw [basicLoss_eq, mul_one, binaryHammingDist_self, eqIndicator_self,
    eqIndicator_of_ne (by omega : (1 : ℕ) ≠ N), eqIndicator_self]
  ring

/-- Exact penalty on the reversed trivial factorisation `(x_p, x_q) = (1, N)`: `ℒ(1, N) = λ`. -/
theorem basicLoss_trivial_one_N {s N lam : ℕ} (hN : 1 < N) :
    basicLoss s N lam 1 N = lam := by
  rw [basicLoss_eq, one_mul, binaryHammingDist_self, eqIndicator_of_ne (by omega : N ≠ 1),
    eqIndicator_self, eqIndicator_of_ne (by omega : (1 : ℕ) ≠ N)]
  ring

/-- Every trivial factorisation (`x_p = 1` or `x_q = 1`) incurs cost at least `λ`. -/
theorem basicLoss_ge_lam_of_trivial {s N lam xp xq : ℕ} (htriv : xp = 1 ∨ xq = 1) :
    lam ≤ basicLoss s N lam xp xq := by
  rw [basicLoss_eq]
  rcases htriv with rfl | rfl
  · have h1 : 1 ≤ eqIndicator N 1 + eqIndicator 1 1 + eqIndicator 1 xq := by
      rw [eqIndicator_self]
      omega
    calc lam = lam * 1 := (mul_one lam).symm
      _ ≤ lam * (eqIndicator N 1 + eqIndicator 1 1 + eqIndicator 1 xq) :=
        Nat.mul_le_mul_left lam h1
      _ ≤ _ := Nat.le_add_left _ _
  · have h1 : 1 ≤ eqIndicator N xp + eqIndicator 1 xp + eqIndicator 1 1 := by
      rw [eqIndicator_self]
      omega
    calc lam = lam * 1 := (mul_one lam).symm
      _ ≤ lam * (eqIndicator N xp + eqIndicator 1 xp + eqIndicator 1 1) :=
        Nat.mul_le_mul_left lam h1
      _ ≤ _ := Nat.le_add_left _ _

/-- Semiprime zero-loss characterization (`main.tex:445-484`): for `N = p * q` with `p, q` prime,
`0 < lam`, and sufficient bit-width `s`, `basicLoss s N lam xp xq = 0` iff `(xp, xq)` coincides
with `(p, q)` or `(q, p)`. -/
theorem basicLoss_eq_zero_iff_semiprime_factors {s N lam p q xp xq : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hN : N = p * q) (hlam : 0 < lam)
    (hNs : N < 2 ^ s) (hprod : xp * xq < 2 ^ s) :
    basicLoss s N lam xp xq = 0 ↔ (xp = p ∧ xq = q) ∨ (xp = q ∧ xq = p) := by
  have hN1 : 1 < N := (isSemiprime_composite (isSemiprime_iff_exists_prime_mul.mpr
    ⟨p, q, hp, hq, hN⟩)).1
  rw [basicLoss_eq_zero_iff hN1 hlam hNs hprod]
  constructor
  · rintro ⟨hmul, hxp, hxq⟩
    exact Crypto.mul_eq_mul_primes_cases hp hq hxp.2.1 hxq.2.1 (hmul.trans hN)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hp1 : 1 < xp := hp.one_lt
      have hq1 : 1 < xq := hq.one_lt
      refine ⟨hN.symm, ⟨⟨xq, hN⟩, hp1, by nlinarith⟩,
        ⟨⟨xp, hN.trans (mul_comm xp xq)⟩, hq1, by nlinarith⟩⟩
    · have hp1 : 1 < xq := hp.one_lt
      have hq1 : 1 < xp := hq.one_lt
      refine ⟨(mul_comm xq xp ▸ hN).symm, ⟨⟨xq, hN.trans (mul_comm xq xp)⟩, hq1, by nlinarith⟩,
        ⟨⟨xp, hN⟩, hp1, by nlinarith⟩⟩

/-! ### Completeness, Soundness & Minimizer Cardinality on `{0, 1}^m` -/

/-- Completeness of the Basic PCE encoding (`main.tex:425-484`): for every odd semiprime
`N = p * q` (`q ≤ p`) and `0 < lam`, there exists a bit assignment `x : BitString (basicNumVars N)`
recovering `(p, q)` with zero cost. -/
theorem exists_basic_global_minimizer_of_odd_semiprime {N p q lam : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hodd_p : Odd p) (hodd_q : Odd q)
    (hqp : q ≤ p) (hN : N = p * q) (hlam : 0 < lam) :
    ∃ x : BitString (basicNumVars N),
      basicCandidateP N x = p ∧ basicCandidateQ N x = q ∧
        basicLoss (basicBitWidth N) N lam (basicCandidateP N x) (basicCandidateQ N x) = 0 := by
  have hbounds := factor_bitLength_bounds (by linarith [hq.two_le] : 1 ≤ q) hqp hN
  have hp_lt : p < 2 ^ (basicFactorBitsP N - 1 + 1) := by
    rw [Nat.sub_add_cancel (basicFactorBitsP_pos N), basicFactorBitsP_eq]
    exact (lt_two_pow_bitLength p).trans_le (Nat.pow_le_pow_right (by decide) hbounds.1)
  have hq_lt : q < 2 ^ (basicFactorBitsQ N - 1 + 1) := by
    rw [Nat.sub_add_cancel (basicFactorBitsQ_pos N), basicFactorBitsQ_eq]
    exact (lt_two_pow_bitLength q).trans_le (Nat.pow_le_pow_right (by decide) hbounds.2)
  rcases (existsUnique_oddBitStringToNat_eq hodd_p hp_lt).exists with ⟨u, hu⟩
  rcases (existsUnique_oddBitStringToNat_eq hodd_q hq_lt).exists with ⟨v, hv⟩
  let x : BitString (basicNumVars N) := Fin.append u v
  refine ⟨x, ?_, ?_, ?_⟩
  · simpa [x] using hu
  · simpa [x] using hv
  · have hxp : basicCandidateP N x = p := by simpa [x] using hu
    have hxq : basicCandidateQ N x = q := by simpa [x] using hv
    rw [basicLoss_eq_zero_iff_semiprime_factors hp hq hN hlam
      (lt_two_pow_basicBitWidth N) (basicCandidate_prod_lt N x)]
    exact Or.inl ⟨hxp, hxq⟩

/-- Soundness of the Basic PCE encoding (`main.tex:445-484`): for any semiprime `N = p * q` and
`0 < lam`, every zero-loss assignment `x : BitString (basicNumVars N)` recovers the prime factors
`{p, q}`. -/
theorem basic_global_minimizer_recovers_primes {N p q lam : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hN : N = p * q) (hlam : 0 < lam)
    (x : BitString (basicNumVars N))
    (hloss : basicLoss (basicBitWidth N) N lam (basicCandidateP N x) (basicCandidateQ N x) = 0) :
    (basicCandidateP N x = p ∧ basicCandidateQ N x = q) ∨
      (basicCandidateP N x = q ∧ basicCandidateQ N x = p) :=
  (basicLoss_eq_zero_iff_semiprime_factors hp hq hN hlam
    (lt_two_pow_basicBitWidth N) (basicCandidate_prod_lt N x)).mp hloss

/-- Uniqueness of the Basic global minimizer whenever `p = q` or `p` does not fit in
`basicFactorBitsQ N` bits (`2 ^ basicFactorBitsQ N ≤ p`). -/
theorem basic_global_minimizer_unique_of_ge {N p q lam : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hodd_p : Odd p) (hodd_q : Odd q)
    (hqp : q ≤ p) (hN : N = p * q) (hlam : 0 < lam)
    (hsep : p = q ∨ 2 ^ basicFactorBitsQ N ≤ p) :
    ∃! x : BitString (basicNumVars N),
      basicLoss (basicBitWidth N) N lam (basicCandidateP N x) (basicCandidateQ N x) = 0 := by
  rcases exists_basic_global_minimizer_of_odd_semiprime hp hq hodd_p hodd_q hqp hN hlam with
    ⟨x₀, hx₀p, hx₀q, hx₀loss⟩
  refine ⟨x₀, hx₀loss, fun y hy ↦ ?_⟩
  rcases basic_global_minimizer_recovers_primes hp hq hN hlam y hy with
    ⟨hyp, hyq⟩ | ⟨hyp, hyq⟩
  · exact basicCandidate_injective N (hyp.trans hx₀p.symm) (hyq.trans hx₀q.symm)
  · rcases hsep with rfl | hbig
    · exact basicCandidate_injective N (hyp.trans hx₀p.symm) (hyq.trans hx₀q.symm)
    · have hlt := basicCandidateQ_lt N y
      omega

/-- The Basic formulation admits at most `2` global minimizers in `{0, 1}^m` for any semiprime
`N = p * q` and `0 < lam`. -/
theorem basic_global_minimizers_card_le_two {N p q lam : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hN : N = p * q) (hlam : 0 < lam) :
    (Finset.univ.filter fun x : BitString (basicNumVars N) ↦
      basicLoss (basicBitWidth N) N lam (basicCandidateP N x) (basicCandidateQ N x) = 0).card ≤
      2 := by
  let S := Finset.univ.filter fun x : BitString (basicNumVars N) ↦
    basicLoss (basicBitWidth N) N lam (basicCandidateP N x) (basicCandidateQ N x) = 0
  let f : BitString (basicNumVars N) → ℕ × ℕ := fun x ↦ (basicCandidateP N x, basicCandidateQ N x)
  have hinj : Function.Injective f := by
    intro x y hxy
    exact basicCandidate_injective N (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  have hsub : S.image f ⊆ {(p, q), (q, p)} := by
    intro pair hpair
    rcases Finset.mem_image.mp hpair with ⟨x, hx, rfl⟩
    have hloss := (Finset.mem_filter.mp hx).2
    rcases basic_global_minimizer_recovers_primes hp hq hN hlam x hloss with
      ⟨hp', hq'⟩ | ⟨hp', hq'⟩
    · simp [f, hp', hq']
    · simp [f, hp', hq']
  calc S.card = (S.image f).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ ({(p, q), (q, p)} : Finset (ℕ × ℕ)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-degenerate intended-domain witness for the Basic approach on `N = 15 = 5 * 3` (`l_N = 4`,
`m = 4`, `λ = 15`): the unique global minimizer recovers `(5, 3)` with loss `0`, while the trivial
factorisation `(15, 1)` incurs loss `30 = 2 λ`. -/
theorem basic_nonvacuity_witness_15 :
    basicNumVars 15 = 4 ∧
      (∃! x : BitString (basicNumVars 15),
        basicLoss (basicBitWidth 15) 15 15 (basicCandidateP 15 x) (basicCandidateQ 15 x) = 0) ∧
      basicLoss (basicBitWidth 15) 15 15 15 1 = 30 := by
  have h15 : bitLength 15 = 4 := by
    rw [bitLength_eq_size (by decide)]
    decide
  have hm : basicNumVars 15 = 4 := by
    rw [basicNumVars_eq, h15]
    decide
  have hqbits : basicFactorBitsQ 15 = 2 := by
    rw [basicFactorBitsQ_eq, h15]
    decide
  refine ⟨hm, ?_, ?_⟩
  · exact basic_global_minimizer_unique_of_ge (p := 5) (q := 3)
      (by decide) (by decide) ⟨2, rfl⟩ ⟨1, rfl⟩ (by decide) rfl (by decide)
      (Or.inr (by rw [hqbits]; decide))
  · rw [basicLoss_trivial_N_one (by decide)]

end Papers.arxiv_2607_23727
