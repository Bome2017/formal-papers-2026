module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "Graph Energy Maximisation
   for Integral Circulant Graphs of Order $n = p^2q^3$", arXiv:2604.09491,
   https://arxiv.org/abs/2604.09491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntegralCirculantSpectrum
public import Papers.arxiv_2604_09491.Defs

import PaperLib.NumberTheory.DirichletCharacter.RamanujanPrimePower

/-!
# Kronecker Factorisation of Eigenvalues for `ICG(p^2 q^3, D*)`

This module formalizes Section 2 (`sec:pattern`) and Theorem 1.1 (`thm:kronecker`) of
`arXiv:2604.09491`:

1. Prime-power Ramanujan sum evaluation `c(p^i, p^k)` (`eq:ram-prime-power`).
2. Multiplicative eigenvalue factorization `λ_{d_{a,b}}(D) = ∑_{(c,f) ∈ D} A_{a,c} B_{b,f}`
   (`eq:lambda-factor`) over all subsets of proper divisors of `p^2 q^3`.
3. Complete `3 × 3` and `4 × 4` tables for `A_{a,c}` and `B_{b,f}`.
4. Parity grouping of `D*` into `Π_a Φ_b + Ξ_a Ψ_b` and proof of Theorem 1.1 (`thm:kronecker`,
   equations `eq:lam-b012`, `eq:lam-03`, `eq:lam-13`, `eq:lam-23`), generalized to all pairs of
   distinct primes `(p, q)`.

## Main declarations

* `Papers.arxiv_2604_09491.intRamanujanSum_prime_pow_eval`: prime-power Ramanujan evaluation.
* `Papers.arxiv_2604_09491.icgGraphEigenvalue_p2q3_eq_sum`: multiplicative eigenvalue
  factorization over exponent pairs.
* `Papers.arxiv_2604_09491.pRamFactor_eval`, `Papers.arxiv_2604_09491.qRamFactor_eval`:
  explicit `3 × 3` and `4 × 4` Ramanujan factor tables.
* `Papers.arxiv_2604_09491.kronecker_factorisation_b_le_two`,
  `Papers.arxiv_2604_09491.kronecker_factorisation_03`,
  `Papers.arxiv_2604_09491.kronecker_factorisation_13`,
  `Papers.arxiv_2604_09491.kronecker_factorisation_23`,
  `Papers.arxiv_2604_09491.kronecker_factorisation`: Theorem 1.1 (`thm:kronecker`).

## Source correspondence

`icg_p2q3_arxiv__1_.tex` (`arXiv:2604.09491`):
* `\label{eq:ram-prime-power}`: `intRamanujanSum_prime_pow_eval`.
* `\label{eq:lambda-factor}`: `icgGraphEigenvalue_p2q3_eq_sum`.
* `\label{thm:kronecker}`: `kronecker_factorisation` and component lemmas.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_09491

/-! ### 1. Prime-Power Ramanujan Evaluation and Multiplicative Eigenvalue Expansion -/

/-- Prime-power Ramanujan sum evaluation (`eq:ram-prime-power`): for prime `p`, `k ≥ 1`, and
`i : ℕ`, `c(p^i, p^k)` equals `p^{k-1}(p - 1)` for `i ≥ k`, `-p^i` for `i + 1 = k`, and `0` for
`i + 1 < k`. -/
theorem intRamanujanSum_prime_pow_eval {p : ℕ} (hp : p.Prime) {i k : ℕ} (hk : 1 ≤ k) :
    ZMod.intRamanujanSum (p ^ k) (p ^ i : ℤ) =
      if k ≤ i then (p : ℤ) ^ (k - 1) * ((p : ℤ) - 1)
      else if i + 1 = k then -(p : ℤ) ^ i
      else 0 := by
  have h := ZMod.intRamanujanSum_prime_pow_ite_dvd hp hk (p ^ i : ℤ)
  have hdvd_iff (m : ℕ) : (p ^ m : ℤ) ∣ (p ^ i : ℤ) ↔ m ≤ i := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, Int.natCast_dvd_natCast,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  have htot : ((p ^ k).totient : ℤ) = (p : ℤ) ^ (k - 1) * ((p : ℤ) - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.totient_prime_pow_succ hp m, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.pos, Nat.cast_one]
    rfl
  simp only [hdvd_iff, htot] at h
  rw [h]
  split_ifs <;> try first | rfl | omega
  rw [show k - 1 = i from by omega]

private lemma pRamFactor_eq_padic_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b c : ℕ) :
    ZMod.intRamanujanSum (p ^ (2 - c)) ((p ^ a * q ^ b : ℕ) : ℤ) = pRamFactor p a c := by
  have hcop : (q ^ b).Coprime (p ^ (2 - c)) :=
    ((Nat.coprime_primes hq hp).mpr hpq.symm).pow _ _
  simp only [pRamFactor_def, ZMod.intRamanujanSum_def, ← Int.natCast_pow,
    Int.gcd_natCast_natCast, hcop.gcd_mul_right_cancel (p ^ a)]

private lemma qRamFactor_eq_padic_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b f : ℕ) :
    ZMod.intRamanujanSum (q ^ (3 - f)) ((p ^ a * q ^ b : ℕ) : ℤ) = qRamFactor q b f := by
  have hcop : (p ^ a).Coprime (q ^ (3 - f)) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  simp only [qRamFactor_def, ZMod.intRamanujanSum_def, ← Int.natCast_pow,
    Int.gcd_natCast_natCast, hcop.gcd_mul_left_cancel (q ^ b)]

private lemma p2q3_div_expPair {p q c f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : c ≤ 2) (hf : f ≤ 3) :
    p ^ 2 * q ^ 3 / (p ^ c * q ^ f) = p ^ (2 - c) * q ^ (3 - f) := by
  have hpos : 0 < p ^ c * q ^ f := mul_pos (pow_pos hp.pos c) (pow_pos hq.pos f)
  refine Nat.div_eq_of_eq_mul_left hpos ?_
  calc p ^ 2 * q ^ 3
      = p ^ ((2 - c) + c) * q ^ ((3 - f) + f) := by
        rw [Nat.sub_add_cancel hc, Nat.sub_add_cancel hf]
    _ = (p ^ (2 - c) * p ^ c) * (q ^ (3 - f) * q ^ f) := by rw [pow_add, pow_add]
    _ = p ^ (2 - c) * q ^ (3 - f) * (p ^ c * q ^ f) := by ring

/-- **Multiplicative eigenvalue expansion** (`eq:lambda-factor`): for distinct primes `p, q`, any
exponent subset `S ⊆ properExpPairs`, and any `(a, b)`, the eigenvalue of `icgGraph (p^2 q^3) D`
at `d_{a,b} = p^a q^b` equals `∑ (c, f) ∈ S, A_{a,c} * B_{b,f}`. -/
theorem icgGraphEigenvalue_p2q3_eq_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ properExpPairs) (a b : ℕ) :
    SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3)
        ((S.image (expPairToDiv p q) : Finset ℕ) : Set ℕ) (p ^ a * q ^ b) =
      ∑ x ∈ S, pRamFactor p a x.1 * qRamFactor q b x.2 := by
  classical
  have hinj := expPairToDiv_injective hp hq hpq
  have hsub_prop : S.image (expPairToDiv p q) ⊆ (p ^ 2 * q ^ 3).properDivisors := by
    rw [← image_properExpPairs_eq_properDivisors hp hq hpq]
    exact Finset.image_subset_image hS
  rw [SimpleGraph.icgGraphEigenvalue_def]
  have hfilt :
      (p ^ 2 * q ^ 3).properDivisors.filter
          (· ∈ ((S.image (expPairToDiv p q) : Finset ℕ) : Set ℕ)) =
        S.image (expPairToDiv p q) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_coe]
    exact ⟨And.right, fun hd ↦ ⟨hsub_prop hd, hd⟩⟩
  rw [hfilt, Finset.sum_image (fun x _ y _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun ⟨c, f⟩ hx ↦ ?_
  have hmem := mem_properExpPairs_iff.mp (hS hx)
  have hcop : (p ^ (2 - c)).Coprime (q ^ (3 - f)) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  rw [expPairToDiv_apply, p2q3_div_expPair hp hq hmem.1 hmem.2.1,
    ZMod.intRamanujanSum_mul_of_coprime hcop,
    pRamFactor_eq_padic_mul hp hq hpq a b c,
    qRamFactor_eq_padic_mul hp hq hpq a b f]

/-- Exponent-pair expansion specialized to `dStar p q`. -/
theorem icgGraphEigenvalue_dStar_eq_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b : ℕ) :
    SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b) =
      ∑ x ∈ dStarExpPairs, pRamFactor p a x.1 * qRamFactor q b x.2 := by
  have heq := dStar_eq_coe_dStarFinset p q
  have hsub := icgGraphEigenvalue_p2q3_eq_sum hp hq hpq dStarExpPairs_subset_properExpPairs a b
  rw [← dStarFinset_def] at hsub
  rw [← hsub]
  exact SimpleGraph.icgGraphEigenvalue_congr_set
    (fun d _ ↦ by simp only [heq, Finset.mem_coe]) (p ^ a * q ^ b)

/-! ### 2. The `3 × 3` and `4 × 4` Prime-Power Ramanujan Factor Tables -/

/-- Exact table for `A_{a,c} = c(p^a, p^{2-c})` on `0 ≤ a ≤ 2`, `0 ≤ c ≤ 2`. -/
theorem pRamFactor_eval {p : ℕ} (hp : p.Prime) :
    pRamFactor p 0 0 = 0 ∧ pRamFactor p 0 1 = -1 ∧ pRamFactor p 0 2 = 1 ∧
    pRamFactor p 1 0 = -(p : ℤ) ∧ pRamFactor p 1 1 = (p : ℤ) - 1 ∧ pRamFactor p 1 2 = 1 ∧
    pRamFactor p 2 0 = (p : ℤ) * ((p : ℤ) - 1) ∧ pRamFactor p 2 1 = (p : ℤ) - 1 ∧
      pRamFactor p 2 2 = 1 := by
  have h0 (a : ℕ) := intRamanujanSum_prime_pow_eval hp (i := a) (k := 2) (by decide)
  have h1 (a : ℕ) := intRamanujanSum_prime_pow_eval hp (i := a) (k := 1) (by decide)
  simp only [pRamFactor_def]
  refine ⟨?_, ?_, by simp, ?_, ?_, by simp, ?_, ?_, by simp⟩
  · simpa using h0 0
  · simpa using h1 0
  · simpa using h0 1
  · simpa using h1 1
  · rw [h0 2]; norm_num
  · simpa using h1 2

/-- Exact table for `B_{b,f} = c(q^b, q^{3-f})` on `0 ≤ b ≤ 3`, `0 ≤ f ≤ 3`. -/
theorem qRamFactor_eval {q : ℕ} (hq : q.Prime) :
    (qRamFactor q 0 0 = 0 ∧ qRamFactor q 0 1 = 0 ∧
      qRamFactor q 0 2 = -1 ∧ qRamFactor q 0 3 = 1) ∧
    (qRamFactor q 1 0 = 0 ∧ qRamFactor q 1 1 = -(q : ℤ) ∧
      qRamFactor q 1 2 = (q : ℤ) - 1 ∧ qRamFactor q 1 3 = 1) ∧
    (qRamFactor q 2 0 = -((q : ℤ) ^ 2) ∧ qRamFactor q 2 1 = (q : ℤ) * ((q : ℤ) - 1) ∧
      qRamFactor q 2 2 = (q : ℤ) - 1 ∧ qRamFactor q 2 3 = 1) ∧
    (qRamFactor q 3 0 = (q : ℤ) ^ 2 * ((q : ℤ) - 1) ∧
      qRamFactor q 3 1 = (q : ℤ) * ((q : ℤ) - 1) ∧
      qRamFactor q 3 2 = (q : ℤ) - 1 ∧ qRamFactor q 3 3 = 1) := by
  have h0 (b : ℕ) := intRamanujanSum_prime_pow_eval hq (i := b) (k := 3) (by decide)
  have h1 (b : ℕ) := intRamanujanSum_prime_pow_eval hq (i := b) (k := 2) (by decide)
  have h2 (b : ℕ) := intRamanujanSum_prime_pow_eval hq (i := b) (k := 1) (by decide)
  simp only [qRamFactor_def]
  refine ⟨⟨?_, ?_, ?_, by simp⟩, ⟨?_, ?_, ?_, by simp⟩,
      ⟨?_, ?_, ?_, by simp⟩, ⟨?_, ?_, ?_, by simp⟩⟩
  · simpa using h0 0
  · simpa using h1 0
  · simpa using h2 0
  · simpa using h0 1
  · simpa using h1 1
  · simpa using h2 1
  · simpa using h0 2
  · rw [h1 2]; norm_num
  · simpa using h2 2
  · rw [h0 3]; norm_num
  · rw [h1 3]; norm_num
  · simpa using h2 3

/-! ### 3. Parity Grouping and Theorem 1.1 (`thm:kronecker`) -/

/-- Parity-grouped decomposition of `λ_{d_{a,b}}(D*)`:
`λ_{d_{a,b}}(D*) = Π_a * Φ_b + Ξ_a * Ψ_b`. -/
theorem icgGraphEigenvalue_dStar_eq_parity_split {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (a b : ℕ) :
    SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b) =
      piFactor p a * phiFactor q b + xiFactor p a * psiFactor q b := by
  rw [icgGraphEigenvalue_dStar_eq_sum hp hq hpq a b, dStarExpPairs_def]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Nat.reduceEqDiff, and_false, false_and, or_self, not_false_eq_true, Finset.sum_singleton,
    piFactor_def, xiFactor_def, phiFactor_def, psiFactor_def]
  ring

/-- Evaluations of `Π_a`, `Ξ_a`, and `Ξ_a - Π_a = α_a` for `a ∈ {0, 1, 2}`. -/
theorem pi_xi_alpha_eval {p : ℕ} (hp : p.Prime) :
    (piFactor p 0 = 1 ∧ xiFactor p 0 = -1) ∧
    (piFactor p 1 = 1 - (p : ℤ) ∧ xiFactor p 1 = (p : ℤ) - 1) ∧
    (piFactor p 2 = (p : ℤ) ^ 2 - p + 1 ∧ xiFactor p 2 = (p : ℤ) - 1) ∧
    (∀ a ≤ 2, xiFactor p a - piFactor p a = alphaFactor p a) := by
  rcases pRamFactor_eval hp with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun a ha ↦ ?_⟩
  · simp [piFactor_def, h00, h02]
  · simp [xiFactor_def, h01]
  · simp [piFactor_def, h10, h12]; ring
  · simp [xiFactor_def, h11]
  · simp [piFactor_def, h20, h22]; ring
  · simp [xiFactor_def, h21]
  · interval_cases a
    · simp [piFactor_def, xiFactor_def, h00, h01, h02]
    · simp [piFactor_def, xiFactor_def, h10, h11, h12]; ring
    · simp [piFactor_def, xiFactor_def, h20, h21, h22]; ring

/-- Evaluations of `Φ_b` and `Ψ_b` for `b ∈ {0, 1, 2, 3}`: for `b ≤ 2`, `Φ_b = -S_b(q)` and
`Ψ_b = S_b(q)`, while at `b = 3`, `Φ_3 = (q - 1)(q^2 + 1)` and `Ψ_3 = q^2 - q + 1`. -/
theorem phi_psi_eval {q : ℕ} (hq : q.Prime) :
    (∀ b ≤ 2, phiFactor q b = -altGeomSum q b ∧ psiFactor q b = altGeomSum q b) ∧
    phiFactor q 3 = ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) ∧
    psiFactor q 3 = (q : ℤ) ^ 2 - q + 1 := by
  rcases qRamFactor_eval hq with
    ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩, ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩
  refine ⟨fun b hb ↦ ?_, ?_, ?_⟩
  · interval_cases b
    · constructor <;> simp [phiFactor_def, psiFactor_def, h00, h01, h02, h03]
    · constructor
      · simp [phiFactor_def, h10, h12]
      · simp [psiFactor_def, h11, h13]; ring
    · constructor <;> [simp [phiFactor_def, h20, h22]; simp [psiFactor_def, h21, h23]]; ring
  · simp [phiFactor_def, h30, h32]; ring
  · simp [psiFactor_def, h31, h33]; ring

/-- **Kronecker separation for `b ≤ 2`** (`eq:lam-b012`): for all `a ≤ 2` and `b ≤ 2`,
`λ_{d_{a,b}}(D*) = α_a * S_b(q)`. -/
theorem kronecker_factorisation_b_le_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) :
    SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b) =
      alphaFactor p a * altGeomSum q b := by
  rw [icgGraphEigenvalue_dStar_eq_parity_split hp hq hpq a b]
  have hphi := (phi_psi_eval hq).1 b hb
  have halpha := (pi_xi_alpha_eval hp).2.2.2 a ha
  rw [hphi.1, hphi.2, ← halpha]
  ring

/-- **Eigenvalue at `d_{0,3} = q^3`** (`eq:lam-03`): `λ_{q^3}(D*) = q^3 - 2q^2 + 2q - 2`. -/
theorem kronecker_factorisation_03 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 0 * q ^ 3) =
      (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 2 * q - 2 := by
  rw [icgGraphEigenvalue_dStar_eq_parity_split hp hq hpq 0 3]
  have hpa := (pi_xi_alpha_eval hp).1
  have hqb := (phi_psi_eval hq).2
  rw [hpa.1, hpa.2, hqb.1, hqb.2]
  ring

/-- **Eigenvalue at `d_{1,3} = p q^3`** (`eq:lam-13`):
`λ_{pq^3}(D*) = (p - 1)(2 - 2q + 2q^2 - q^3)`. -/
theorem kronecker_factorisation_13 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 1 * q ^ 3) =
      ((p : ℤ) - 1) * (2 - 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2 - (q : ℤ) ^ 3) := by
  rw [icgGraphEigenvalue_dStar_eq_parity_split hp hq hpq 1 3]
  have hpa := (pi_xi_alpha_eval hp).2.1
  have hqb := (phi_psi_eval hq).2
  rw [hpa.1, hpa.2, hqb.1, hqb.2]
  ring

/-- **Eigenvalue at `d_{2,3} = p^2 q^3`** (`eq:lam-23`):
`λ_{p^2 q^3}(D*) = (p^2 - 2p + 2)(q - 1)(q^2 + 1) + (p - 1) q^3`. -/
theorem kronecker_factorisation_23 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 2 * q ^ 3) =
      ((p : ℤ) ^ 2 - 2 * p + 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) +
        ((p : ℤ) - 1) * (q : ℤ) ^ 3 := by
  rw [icgGraphEigenvalue_dStar_eq_parity_split hp hq hpq 2 3]
  have hpa := (pi_xi_alpha_eval hp).2.2.1
  have hqb := (phi_psi_eval hq).2
  rw [hpa.1, hpa.2, hqb.1, hqb.2]
  ring

/-- **Kronecker factorisation (`thm:kronecker`)**: for every pair of distinct primes
`(p, q)`, all `12` divisor eigenvalues `λ_{p^a q^b}(D*)` (`a ≤ 2, b ≤ 3`) of
`ICG(p^2 q^3, D*)` satisfy the exact Kronecker separation identities `eq:lam-b012`–`eq:lam-23`. -/
theorem kronecker_factorisation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (∀ a ≤ 2, ∀ b ≤ 2,
      SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b) =
        alphaFactor p a * altGeomSum q b) ∧
    (SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 0 * q ^ 3) =
      (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 2 * q - 2) ∧
    (SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 1 * q ^ 3) =
      ((p : ℤ) - 1) * (2 - 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2 - (q : ℤ) ^ 3)) ∧
    (SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 2 * q ^ 3) =
      ((p : ℤ) ^ 2 - 2 * p + 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) +
        ((p : ℤ) - 1) * (q : ℤ) ^ 3) :=
  ⟨fun _ ha _ hb ↦ kronecker_factorisation_b_le_two hp hq hpq ha hb,
    kronecker_factorisation_03 hp hq hpq,
    kronecker_factorisation_13 hp hq hpq,
    kronecker_factorisation_23 hp hq hpq⟩

end Papers.arxiv_2604_09491
