module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "On Heights and Diameters
   of Ternary Cyclotomic and Inclusion-Exclusion Polynomials", arXiv:2602.07727,
   https://arxiv.org/abs/2602.07727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07727.ShiftLemmas

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.Zify

/-!
# Binary Inclusion-Exclusion Convolution and Semigroup Indicator Identities

This module develops Kaplan's convolution identity relating `inclusionExclusionTernary p q r ℤ`
to the binary inclusion-exclusion polynomial `binIE p q` and numerical-semigroup indicator
`sInd p q` (`arXiv:2602.07727`, Sections 2 and 4).

## Main declarations

- `binIE`, `kerPoly`, `binIE_mul_kerPoly`: binary inclusion-exclusion polynomial $Q_{\{p,q\}}$
  and kernel factor $(1 + x + \dots + x^{p-1})(1 - x^q)$ satisfying
  `binIE p q * kerPoly p q = 1 - X ^ (p * q)`.
- `ieCoeff_eq_sum_binIE`, `sum_binIE_kerPoly_eq_zero`: convolution expansion of $a_m$ over
  `binIE p q` and `kerPoly p q` and vanishing above the degree $\varphi(T)$.
- `sInd`, `binIE_coeff_eq_sInd_sub`, `chi_mul_eq_sInd`: numerical-semigroup indicator of
  $\langle p, q \rangle$ and its connection to coefficients of $Q_{\{p,q\}}$ and $\chi(kr)$.

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 2 (`main.tex:216-220`): Theorem 4 background (Kaplan's method).
  - Section 4 (`main.tex:404-417`): Lemma 4 convolution machinery.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement discrepancies.
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

section BinaryConvolution

/-- Binary inclusion-exclusion polynomial
$\prod_{d_p \mid p,\, d_p > 1} \prod_{d_q \mid q,\, d_q > 1} \Phi_{d_p d_q}(X)$. -/
noncomputable def binIE (p q : ℕ) : ℤ[X] :=
  ∏ dp ∈ p.divisors.erase 1, ∏ dq ∈ q.divisors.erase 1, cyclotomic (dp * dq) ℤ

theorem binIE_def (p q : ℕ) :
    binIE p q = ∏ dp ∈ p.divisors.erase 1, ∏ dq ∈ q.divisors.erase 1, cyclotomic (dp * dq) ℤ := by
  rfl

private theorem prod_divisors_mul_coprime_aux {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ d ∈ (a * b).divisors, f d) =
      ∏ da ∈ a.divisors, ∏ db ∈ b.divisors, f (da * db) := by
  rw [← Finset.prod_product']
  refine Finset.prod_nbij' (fun d ↦ (d.gcd a, d.gcd b)) (fun ab ↦ ab.1 * ab.2)
    (fun d _ ↦ ?_) (fun ab hab' ↦ ?_) (fun d hd ↦ ?_) (fun ab hab' ↦ ?_) (fun d hd ↦ ?_)
  · simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩
  · simp only [Finset.mem_product, Nat.mem_divisors] at hab' ⊢
    exact ⟨mul_dvd_mul hab'.1.1 hab'.2.1, mul_ne_zero hab'.1.2 hab'.2.2⟩
  · exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).2 (Nat.mem_divisors.1 hd).1
  · simp only [Finset.mem_product, Nat.mem_divisors] at hab'
    ext1 <;> dsimp
    · rw [mul_comm ab.1 ab.2,
        Nat.Coprime.gcd_mul_left_cancel ab.1 (hab.coprime_dvd_right hab'.2.1).symm,
        Nat.gcd_eq_left hab'.1.1]
    · rw [Nat.Coprime.gcd_mul_left_cancel ab.2 (hab.symm.coprime_dvd_right hab'.1.1).symm,
        Nat.gcd_eq_left hab'.2.1]
  · dsimp only
    rw [(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).2 (Nat.mem_divisors.1 hd).1]

private theorem prod_divisors_split_aux {n : ℕ} (hn : n ≠ 0) {M : Type*} [CommMonoid M]
    (f : ℕ → M) :
    (∏ d ∈ n.divisors, f d) = f 1 * ∏ d ∈ n.divisors.erase 1, f d := by
  rw [← Finset.prod_erase_mul n.divisors f (Nat.one_mem_divisors.2 hn), mul_comm]

/-- Defining rational identity for `binIE p q` when $p, q > 0$ are coprime:
$Q_{\{p,q\}}(X)(X^p - 1)(X^q - 1) = (X^{pq} - 1)(X - 1)$. -/
theorem binIE_mul_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q) :
    binIE p q * (X ^ p - 1) * (X ^ q - 1) = (X ^ (p * q) - 1) * (X - 1) := by
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : q ≠ 0 := hq.ne'
  rw [← prod_cyclotomic_eq_X_pow_sub_one (mul_pos hp hq) ℤ,
    ← cyclotomic_one ℤ,
    ← prod_cyclotomic_eq_X_pow_sub_one hp ℤ,
    ← prod_cyclotomic_eq_X_pow_sub_one hq ℤ]
  rw [prod_divisors_mul_coprime_aux hp0 hq0 hpq (fun d ↦ cyclotomic d ℤ)]
  let P : ℕ → ℕ → ℤ[X] := fun dp dq ↦ cyclotomic (dp * dq) ℤ
  let Ep := p.divisors.erase 1
  let Eq := q.divisors.erase 1
  let B := ∏ dp ∈ Ep, ∏ dq ∈ Eq, P dp dq
  let Bp := ∏ dp ∈ Ep, P dp 1
  let Bq := ∏ dq ∈ Eq, P 1 dq
  let C1 := P 1 1
  have hB : binIE p q = B := rfl
  have h11 : C1 = cyclotomic 1 ℤ := by simp [C1, P]
  have hpq_eq : (∏ dp ∈ p.divisors, ∏ dq ∈ q.divisors, P dp dq) = B * Bp * Bq * C1 := by
    simp only [prod_divisors_split_aux hp0, prod_divisors_split_aux hq0, Finset.prod_mul_distrib]
    simp only [Ep, Eq, B, Bp, Bq, C1]
    ring
  have hp_eq : (∏ dp ∈ p.divisors, cyclotomic dp ℤ) = Bp * C1 := by
    rw [prod_divisors_split_aux hp0]
    simp [Ep, Bp, C1, P, mul_comm]
  have hq_eq : (∏ dq ∈ q.divisors, cyclotomic dq ℤ) = Bq * C1 := by
    rw [prod_divisors_split_aux hq0]
    simp [Eq, Bq, C1, P, mul_comm]
  rw [hB, hpq_eq, hp_eq, hq_eq, ← h11]
  ring

/-- Degree formula $\deg Q_{\{p,q\}} = (p - 1)(q - 1)$ for coprime $p, q \ge 1$. -/
theorem natDegree_binIE {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p.Coprime q) :
    (binIE p q).natDegree = (p - 1) * (q - 1) := by
  rw [binIE]
  have hmon : ∀ dp ∈ p.divisors.erase 1,
      (∏ dq ∈ q.divisors.erase 1, cyclotomic (dp * dq) ℤ).Monic :=
    fun _ _ ↦ monic_prod_of_monic _ _ fun _ _ ↦ cyclotomic.monic _ _
  rw [natDegree_prod_of_monic _ _ hmon]
  have hsum : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors.erase 1, d.totient = n - 1 := by
    intro n hn
    have h := Nat.sum_totient n
    rw [← Finset.add_sum_erase n.divisors Nat.totient (Nat.one_mem_divisors.2 (by omega)),
      Nat.totient_one] at h
    omega
  trans ∑ dp ∈ p.divisors.erase 1, ∑ dq ∈ q.divisors.erase 1, (dp * dq).totient
  · refine Finset.sum_congr rfl fun dp _ ↦ ?_
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ cyclotomic.monic _ _]
    exact Finset.sum_congr rfl fun dq _ ↦ natDegree_cyclotomic _ ℤ
  · have htot : ∀ dp ∈ p.divisors.erase 1, ∀ dq ∈ q.divisors.erase 1,
        (dp * dq).totient = dp.totient * dq.totient := fun dp hdp dq hdq ↦
      Nat.totient_mul
        ((hpq.coprime_dvd_left (Nat.mem_divisors.1 (Finset.mem_erase.1 hdp).2).1).coprime_dvd_right
          (Nat.mem_divisors.1 (Finset.mem_erase.1 hdq).2).1)
    calc
      ∑ dp ∈ p.divisors.erase 1, ∑ dq ∈ q.divisors.erase 1, (dp * dq).totient
          = ∑ dp ∈ p.divisors.erase 1, ∑ dq ∈ q.divisors.erase 1,
              dp.totient * dq.totient := by
            exact Finset.sum_congr rfl fun dp hdp ↦ Finset.sum_congr rfl fun dq hdq ↦
              htot dp hdp dq hdq
      _ = (∑ dp ∈ p.divisors.erase 1, dp.totient) *
            (∑ dq ∈ q.divisors.erase 1, dq.totient) := (Finset.sum_mul_sum _ _ _ _).symm
      _ = (p - 1) * (q - 1) := by rw [hsum p hp, hsum q hq]

private theorem reverse_prod_eq_self {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (hf : ∀ i ∈ s, (f i).reverse = f i) : (∏ i ∈ s, f i).reverse = ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [← C_1, reverse_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, reverse_mul_of_domain, hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The binary inclusion-exclusion polynomial `binIE p q` is palindromic for all $p, q \in
\mathbb{N}$. -/
theorem reverse_binIE (p q : ℕ) : (binIE p q).reverse = binIE p q := by
  rw [binIE]
  refine reverse_prod_eq_self _ _ fun dp hdp ↦ reverse_prod_eq_self _ _ fun dq hdq ↦ ?_
  refine reverse_cyclotomic_int ?_
  have hdp1 : 1 < dp := by
    have hmem := Finset.mem_erase.1 hdp
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  have hdq1 : 1 < dq := by
    have hmem := Finset.mem_erase.1 hdq
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  exact lt_of_lt_of_le (by omega : 1 < 4) (Nat.mul_le_mul hdp1 hdq1)

/-- Coefficient symmetry of `binIE p q` for coprime $p, q \ge 1$ and $k \le (p - 1)(q - 1)$. -/
theorem binIE_coeff_rev {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p.Coprime q)
    (hk : k ≤ (p - 1) * (q - 1)) :
    (binIE p q).coeff ((p - 1) * (q - 1) - k) = (binIE p q).coeff k := by
  have hdeg := natDegree_binIE hp hq hpq
  have hrev := congrArg (fun f : ℤ[X] ↦ f.coeff k) (reverse_binIE p q)
  rw [coeff_reverse, hdeg, revAt_le (by omega)] at hrev
  exact hrev

/-- Auxiliary convolution kernel $(1 + X + \dots + X^{p-1})(1 - X^q)$ satisfying
`binIE p q * kerPoly p q = 1 - X ^ (p * q)`. -/
noncomputable def kerPoly (p q : ℕ) : ℤ[X] :=
  geomSumPoly p * (1 - X ^ q)

theorem kerPoly_def (p q : ℕ) : kerPoly p q = geomSumPoly p * (1 - X ^ q) := by
  rfl

/-- Algebraic relation `kerPoly p q * (1 - X) = (1 - X ^ p) * (1 - X ^ q)`. -/
theorem kerPoly_mul_one_sub_X (p q : ℕ) :
    kerPoly p q * (1 - X) = (1 - X ^ p) * (1 - X ^ q) := by
  rw [kerPoly, geomSumPoly_def]
  have hg := geom_sum_mul (X : ℤ[X]) p
  have h1 : (∑ t ∈ Finset.range p, (X : ℤ[X]) ^ t) * (1 - X) = 1 - X ^ p := by
    linear_combination -hg
  calc
    (∑ t ∈ Finset.range p, (X : ℤ[X]) ^ t) * (1 - X ^ q) * (1 - X)
        = ((∑ t ∈ Finset.range p, (X : ℤ[X]) ^ t) * (1 - X)) * (1 - X ^ q) := by ring
    _ = (1 - X ^ p) * (1 - X ^ q) := by rw [h1]

/-- For $p, q \ge 2$, the degree of `kerPoly p q` is strictly less than $pq$. -/
theorem natDegree_kerPoly_lt {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (kerPoly p q).natDegree < p * q := by
  rw [kerPoly]
  have h1 : (geomSumPoly p).natDegree ≤ p - 1 := by
    rw [geomSumPoly_def]
    refine natDegree_sum_le_of_forall_le _ _ fun t ht ↦ ?_
    rw [natDegree_X_pow]
    exact Nat.le_pred_of_lt (Finset.mem_range.1 ht)
  have h2 : (1 - (X : ℤ[X]) ^ q).natDegree ≤ q := by
    have hq0 : (1 - (X : ℤ[X]) ^ q) = -(X ^ q - C 1) := by simp
    rw [hq0, natDegree_neg, natDegree_X_pow_sub_C]
  have hmul := (natDegree_mul_le (p := geomSumPoly p) (q := 1 - (X : ℤ[X]) ^ q)).trans
    (Nat.add_le_add h1 h2)
  have hlt : p - 1 + q < p * q := by
    zify [show 1 ≤ p by omega]
    nlinarith only [hp, hq]
  exact lt_of_le_of_lt hmul hlt

/-- Explicit formula for the $t$-th coefficient of `kerPoly p q`. -/
theorem kerPoly_coeff (p q t : ℕ) :
    (kerPoly p q).coeff t =
      (if t < p then (1 : ℤ) else 0) - (if q ≤ t ∧ t < p + q then (1 : ℤ) else 0) := by
  rw [kerPoly, geomSumPoly_def, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow',
    finsetSum_coeff, finsetSum_coeff]
  simp only [coeff_X_pow]
  have hsum : ∀ n : ℕ, (∑ i ∈ Finset.range p, (if n = i then (1 : ℤ) else 0)) =
      if n < p then 1 else 0 := by
    intro n
    by_cases hn : n < p
    · rw [ite_eq_left hn, Finset.sum_eq_single n]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro hnot
        exact absurd (Finset.mem_range.2 hn) hnot
    · rw [ite_eq_right hn]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : i < p := Finset.mem_range.1 hi
      simp [show n ≠ i by omega]
  rw [hsum t]
  by_cases hqt : q ≤ t
  · rw [ite_eq_left hqt, hsum (t - q)]
    have hiff : t - q < p ↔ q ≤ t ∧ t < p + q := by omega
    simp only [hiff]
  · have hiff : ¬ (q ≤ t ∧ t < p + q) := by omega
    rw [ite_eq_right hqt, ite_eq_right hiff]

/-- Every coefficient of `kerPoly p q` lies in $\{-1, 0, 1\}$. -/
theorem abs_kerPoly_coeff_le_one (p q t : ℕ) :
    |(kerPoly p q).coeff t| ≤ 1 := by
  rw [kerPoly_coeff]
  by_cases h1 : t < p <;> by_cases h2 : q ≤ t ∧ t < p + q <;> simp [h1, h2]

private theorem X_pow_sub_one_ne_zero {k : ℕ} (hk : 0 < k) :
    (X ^ k - 1 : ℤ[X]) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : ℤ[X] ↦ f.coeff k) h
  rw [coeff_sub, coeff_X_pow_self, ← C_1, coeff_C, ite_eq_right hk.ne'] at hc
  norm_num at hc

/-- Key kernel inverse identity `binIE p q * kerPoly p q = 1 - X ^ (p * q)` for coprime $p, q > 0$.
-/
theorem binIE_mul_kerPoly {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q) :
    binIE p q * kerPoly p q = 1 - X ^ (p * q) := by
  have h1 : (X ^ p - 1 : ℤ[X]) ≠ 0 := X_pow_sub_one_ne_zero hp
  have h2 : (X ^ q - 1 : ℤ[X]) ≠ 0 := X_pow_sub_one_ne_zero hq
  have h3 : (1 - X : ℤ[X]) ≠ 0 := by
    intro h0
    apply X_sub_C_ne_zero (1 : ℤ)
    rw [C_1]
    linear_combination -h0
  have hmul :
      (binIE p q * kerPoly p q) * ((X ^ p - 1) * (X ^ q - 1) * (1 - X)) =
        (1 - X ^ (p * q)) * ((X ^ p - 1) * (X ^ q - 1) * (1 - X)) := by
    calc
      (binIE p q * kerPoly p q) * ((X ^ p - 1) * (X ^ q - 1) * (1 - X))
          = (binIE p q * (X ^ p - 1) * (X ^ q - 1)) * (kerPoly p q * (1 - X)) := by ring
      _ = ((X ^ (p * q) - 1) * (X - 1)) * ((1 - X ^ p) * (1 - X ^ q)) := by
            rw [binIE_mul_eq hp hq hpq, kerPoly_mul_one_sub_X]
      _ = (1 - X ^ (p * q)) * ((X ^ p - 1) * (X ^ q - 1) * (1 - X)) := by ring
  exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h1 h2) h3) hmul

/-- Kaplan's ternary-to-binary factorization: for pairwise coprime $p, q, r > 0$,
$Q_{\{p,q,r\}}(X)(1 - X^{pq}) = \mathrm{kerPoly}(p, q)\, Q_{\{p,q\}}(X^r)$. -/
theorem inclusionExclusionTernary_mul_one_sub_pq {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) :
    inclusionExclusionTernary p q r ℤ * (1 - X ^ (p * q)) =
      kerPoly p q * (binIE p q).comp (X ^ r) := by
  have hcomp_eq :
      (binIE p q).comp (X ^ r) * (X ^ (p * r) - 1) * (X ^ (q * r) - 1) =
        (X ^ (p * q * r) - 1) * (X ^ r - 1) := by
    have h := congrArg (fun f : ℤ[X] ↦ f.comp (X ^ r)) (binIE_mul_eq hp hq hpq)
    simp only [mul_comp, sub_comp, one_comp, X_pow_comp, ← pow_mul] at h
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hie := inclusionExclusionTernary_mul_eq hp hq hr hpq hqr hrp ℤ
  have h1 :
      (inclusionExclusionTernary p q r ℤ * (X ^ (p * q) - 1) * (X - 1) *
          (X ^ (q * r) - 1)) * (X ^ (r * p) - 1) =
        ((binIE p q).comp (X ^ r) * (X ^ p - 1) * (X ^ q - 1) * (X ^ (q * r) - 1)) *
          (X ^ (r * p) - 1) := by
    calc
      (inclusionExclusionTernary p q r ℤ * (X ^ (p * q) - 1) * (X - 1) *
          (X ^ (q * r) - 1)) * (X ^ (r * p) - 1)
          = inclusionExclusionTernary p q r ℤ * (X ^ (p * q) - 1) * (X ^ (q * r) - 1) *
              (X ^ (r * p) - 1) * (X - 1) := by ring
      _ = (X ^ (p * q * r) - 1) * (X ^ r - 1) * (X ^ p - 1) * (X ^ q - 1) := by
            rw [hie]; ring
      _ = ((binIE p q).comp (X ^ r) * (X ^ (p * r) - 1) * (X ^ (q * r) - 1)) *
            (X ^ p - 1) * (X ^ q - 1) := by rw [hcomp_eq]
      _ = ((binIE p q).comp (X ^ r) * (X ^ p - 1) * (X ^ q - 1) * (X ^ (q * r) - 1)) *
            (X ^ (r * p) - 1) := by rw [mul_comm r p]; ring
  have h2 := mul_right_cancel₀ (X_pow_sub_one_ne_zero (mul_pos hr hp)) h1
  have h3 := mul_right_cancel₀ (X_pow_sub_one_ne_zero (mul_pos hq hr)) h2
  have h5 :
      inclusionExclusionTernary p q r ℤ * (1 - X ^ (p * q)) * (1 - X) =
        kerPoly p q * (binIE p q).comp (X ^ r) * (1 - X) := by
    calc
      inclusionExclusionTernary p q r ℤ * (1 - X ^ (p * q)) * (1 - X)
          = inclusionExclusionTernary p q r ℤ * (X ^ (p * q) - 1) * (X - 1) := by ring
      _ = (binIE p q).comp (X ^ r) * (X ^ p - 1) * (X ^ q - 1) := h3
      _ = ((1 - X ^ p) * (1 - X ^ q)) * (binIE p q).comp (X ^ r) := by ring
      _ = kerPoly p q * (binIE p q).comp (X ^ r) * (1 - X) := by
        rw [← kerPoly_mul_one_sub_X]; ring
  have hne : (1 - X : ℤ[X]) ≠ 0 := by
    intro h0
    apply X_sub_C_ne_zero (1 : ℤ)
    rw [C_1]
    linear_combination -h0
  exact mul_right_cancel₀ hne h5

/-- Convolution formula expressing $a_m$ in terms of `binIE p q` and `kerPoly p q` for pairwise
coprime $p, q, r \ge 2$ and $m \in \mathbb{N}$. -/
theorem ieCoeff_eq_sum_binIE {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (m : ℕ) :
    ieCoeff p q r (m : ℤ) =
      ∑ k ∈ Finset.range ((p - 1) * (q - 1) + 1),
        if k * r ≤ m then
          (binIE p q).coeff k * (kerPoly p q).coeff ((m - k * r) % (p * q))
        else 0 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hpq_pos : 0 < p * q := Nat.mul_pos hp0 hq0
  let N : ℕ := m / (p * q) + 1
  have hm_lt : m < N * (p * q) := by
    have := Nat.lt_div_mul_add hpq_pos (a := m)
    dsimp only [N]
    nlinarith only [this]
  let G : ℤ[X] := ∑ u ∈ Finset.range N, (X : ℤ[X]) ^ (u * (p * q))
  have hG_mul : G * (1 - X ^ (p * q)) = 1 - X ^ (N * (p * q)) := by
    have hgeom := geom_sum_mul ((X : ℤ[X]) ^ (p * q)) N
    have hG_eq : G = ∑ u ∈ Finset.range N, ((X : ℤ[X]) ^ (p * q)) ^ u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← pow_mul, mul_comm]
    rw [hG_eq]
    rw [← pow_mul, mul_comm (p * q) N] at hgeom
    linear_combination -hgeom
  have hQ_id := inclusionExclusionTernary_mul_one_sub_pq hp0 hq0 hr0 hpq hqr hrp
  have hmul : inclusionExclusionTernary p q r ℤ * (1 - X ^ (N * (p * q))) =
      (G * kerPoly p q) * (binIE p q).comp (X ^ r) := by
    calc
      inclusionExclusionTernary p q r ℤ * (1 - X ^ (N * (p * q)))
          = (inclusionExclusionTernary p q r ℤ * (1 - X ^ (p * q))) * G := by
            rw [← hG_mul]; ring
      _ = (kerPoly p q * (binIE p q).comp (X ^ r)) * G := by rw [hQ_id]
      _ = (G * kerPoly p q) * (binIE p q).comp (X ^ r) := by ring
  have hlhs : (inclusionExclusionTernary p q r ℤ * (1 - X ^ (N * (p * q)))).coeff m =
      ieCoeff p q r (m : ℤ) := by
    rw [ieCoeff_ofNat, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
    simp [hm_lt.not_ge]
  have hG_ker_coeff : ∀ n : ℕ, n < N * (p * q) →
      (G * kerPoly p q).coeff n = (kerPoly p q).coeff (n % (p * q)) := by
    intro n hn
    dsimp only [G]
    rw [Finset.sum_mul, finsetSum_coeff]
    have hterm : ∀ u ∈ Finset.range N,
        ((X : ℤ[X]) ^ (u * (p * q)) * kerPoly p q).coeff n =
          if u = n / (p * q) then (kerPoly p q).coeff (n % (p * q)) else 0 := by
      intro u _
      rw [coeff_X_pow_mul']
      by_cases hu : u * (p * q) ≤ n
      · rw [ite_eq_left hu]
        by_cases hdiv : u = n / (p * q)
        · rw [ite_eq_left hdiv]
          subst hdiv
          have hdm := Nat.div_add_mod n (p * q)
          rw [Nat.mul_comm (p * q) (n / (p * q))] at hdm
          have hsub : n - (n / (p * q)) * (p * q) = n % (p * q) := by omega
          rw [hsub]
        · rw [ite_eq_right hdiv]
          rcases lt_or_gt_of_ne hdiv with hlt | hgt
          · have hdm := Nat.div_add_mod n (p * q)
            rw [Nat.mul_comm (p * q) (n / (p * q))] at hdm
            have hmul_le : (u + 1) * (p * q) ≤ (n / (p * q)) * (p * q) :=
              Nat.mul_le_mul_right (p * q) hlt
            rw [Nat.add_mul, Nat.one_mul] at hmul_le
            have hge : p * q ≤ n - u * (p * q) := by omega
            exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_kerPoly_lt hp hq) hge)
          · exfalso
            have hdm := Nat.div_add_mod n (p * q)
            rw [Nat.mul_comm (p * q) (n / (p * q))] at hdm
            have hmul_le : (n / (p * q) + 1) * (p * q) ≤ u * (p * q) :=
              Nat.mul_le_mul_right (p * q) hgt
            rw [Nat.add_mul, Nat.one_mul] at hmul_le
            have hmod_lt := Nat.mod_lt n hpq_pos
            omega
      · rw [ite_eq_right hu]
        have hdiv : u ≠ n / (p * q) := by
          intro h; subst h; exact hu (Nat.div_mul_le_self n (p * q))
        rw [ite_eq_right hdiv]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_eq_single (n / (p * q))]
    · simp
    · intro u _ hne
      simp [hne]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by nlinarith only [hn])
  have hcomp_expand : (binIE p q).comp (X ^ r) =
      ∑ k ∈ Finset.range ((p - 1) * (q - 1) + 1),
        C ((binIE p q).coeff k) * X ^ (k * r) := by
    have hdeg := natDegree_binIE (by omega) (by omega) hpq
    have hdeg_lt : (binIE p q).natDegree < (p - 1) * (q - 1) + 1 := by omega
    conv_lhs => rw [(binIE p q).as_sum_range' _ hdeg_lt]
    rw [sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, ← pow_mul, mul_comm r k]
  rw [← hlhs, hmul, hcomp_expand, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, mul_comm (G * kerPoly p q) (C ((binIE p q).coeff k)),
    mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs with hkr
  · rw [hG_ker_coeff (m - k * r) (by omega)]
  · rw [mul_zero]

/-- Vanishing of the periodic convolution sum over `binIE p q` and `kerPoly p q` for every
residue shift $m_0 \in \mathbb{Z}$, obtained from `ieCoeff p q r m = 0` for $m > \varphi(T)$. -/
theorem sum_binIE_kerPoly_eq_zero {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (m₀ : ℤ) :
    ∑ k ∈ Finset.range ((p - 1) * (q - 1) + 1),
      (binIE p q).coeff k * (kerPoly p q).coeff (((m₀ - k * r).emod (p * q)).toNat) = 0 := by
  have hpq_pos : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have hpq4 : 4 ≤ p * q := by nlinarith only [hp, hq]
  let r₀ : ℕ := (m₀.emod (p * q)).toNat
  let N : ℕ := phiTriple p q r + (p - 1) * (q - 1) * r + 1
  let m : ℕ := r₀ + N * (p * q)
  have hN_le : N ≤ N * (p * q) := Nat.le_mul_of_pos_right N hpq_pos
  have hm_gt_phi : (phiTriple p q r : ℤ) < m := by
    have h1 : phiTriple p q r < N := by dsimp only [N]; omega
    exact Int.ofNat_lt.2 (by dsimp only [m]; omega)
  have hm_ge_kr : ∀ k ∈ Finset.range ((p - 1) * (q - 1) + 1), k * r ≤ m := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 : k * r ≤ (p - 1) * (q - 1) * r := Nat.mul_le_mul_right r (by omega)
    have h2 : (p - 1) * (q - 1) * r < N := by dsimp only [N]; omega
    dsimp only [m]
    omega
  have heq0 : ieCoeff p q r (m : ℤ) = 0 :=
    ieCoeff_eq_zero_of_phiTriple_lt (by omega) (by omega) (by omega) hpq hqr hrp hm_gt_phi
  rw [ieCoeff_eq_sum_binIE hp hq hr hpq hqr hrp m] at heq0
  rw [← heq0]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ite_eq_left (hm_ge_kr k hk)]
  congr 2
  have hnn : 0 ≤ (m₀ - (k : ℤ) * r).emod (p * q) := Int.emod_nonneg _ (by positivity)
  have hlt_mod : (m₀ - (k : ℤ) * r).emod (p * q) < (p : ℤ) * q :=
    Int.emod_lt_of_pos _ (by positivity)
  have hr₀_eq : (r₀ : ℤ) = m₀ % ((p : ℤ) * q) :=
    Int.toNat_of_nonneg (Int.emod_nonneg m₀ (by positivity))
  have hmod_z : (((m - k * r : ℕ) : ℤ) : ℤ) ≡
      ((((m₀ - (k : ℤ) * r).emod (p * q)).toNat : ℕ) : ℤ) [ZMOD (p * q : ℕ)] := by
    have hsub_cast : ((m - k * r : ℕ) : ℤ) = (r₀ : ℤ) + N * ((p : ℤ) * q) - k * r := by
      have hle := hm_ge_kr k hk
      zify [hle]
      simp only [m]
      push_cast
      ring
    rw [hsub_cast, Int.toNat_of_nonneg hnn]
    have h1 : (r₀ : ℤ) + (N : ℤ) * ((p : ℤ) * q) - (k : ℤ) * r ≡
        m₀ - (k : ℤ) * r [ZMOD (p * q : ℕ)] := by
      rw [hr₀_eq, Int.modEq_iff_dvd]
      have hdm := Int.emod_def m₀ ((p : ℤ) * q)
      refine ⟨m₀ / ((p : ℤ) * q) - (N : ℤ), ?_⟩
      push_cast
      linarith only [hdm]
    have h2 : (m₀ - (k : ℤ) * r).emod ((p * q : ℕ) : ℤ) ≡
        m₀ - (k : ℤ) * r [ZMOD (p * q : ℕ)] := Int.mod_modEq _ _
    simpa [Nat.cast_mul] using h1.trans h2.symm
  have htoNat_lt : ((m₀ - (k : ℤ) * r).emod (p * q)).toNat < p * q := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg hnn]
    exact_mod_cast hlt_mod
  have hmod_nat : (m - k * r) % (p * q) ≡
      ((m₀ - (k : ℤ) * r).emod (p * q)).toNat [MOD p * q] := by
    rw [Nat.ModEq, Nat.mod_mod]
    exact Int.natCast_modEq_iff.1 hmod_z
  exact (Nat.ModEq.eq_of_lt_of_lt hmod_nat (Nat.mod_lt _ hpq_pos) htoNat_lt).symm

end BinaryConvolution

section SemigroupIndicator

/-- Indicator function of the numerical semigroup
$\langle p, q \rangle = \{ip + jq : i, j \in \mathbb{N}\}$. -/
noncomputable def sInd (p q : ℕ) (k : ℤ) : ℤ := by
  classical
  exact if 0 ≤ k ∧ ∃ i j : ℕ, (i : ℤ) * p + (j : ℤ) * q = k then 1 else 0

theorem sInd_eq_one_iff {p q : ℕ} {k : ℤ} :
    sInd p q k = 1 ↔ 0 ≤ k ∧ ∃ i j : ℕ, (i : ℤ) * p + (j : ℤ) * q = k := by
  unfold sInd
  split_ifs with h <;> simp [h]

theorem sInd_eq_zero_iff {p q : ℕ} {k : ℤ} :
    sInd p q k = 0 ↔ ¬ (0 ≤ k ∧ ∃ i j : ℕ, (i : ℤ) * p + (j : ℤ) * q = k) := by
  unfold sInd
  split_ifs with h <;> simp [h]

/-- The semigroup indicator `sInd p q k` takes only the values $0$ and $1$. -/
theorem sInd_zero_or_one (p q : ℕ) (k : ℤ) : sInd p q k = 0 ∨ sInd p q k = 1 := by
  unfold sInd
  split_ifs <;> simp

/-- For negative integers $k < 0$, `sInd p q k = 0`. -/
theorem sInd_of_neg (p q : ℕ) {k : ℤ} (hk : k < 0) : sInd p q k = 0 :=
  sInd_eq_zero_iff.2 fun h ↦ not_le.2 hk h.1

/-- `sInd p q 0 = 1`. -/
theorem sInd_zero (p q : ℕ) : sInd p q 0 = 1 :=
  sInd_eq_one_iff.2 ⟨le_rfl, 0, 0, by simp⟩

/-- Shifting a representable nonnegative integer by $p$ remains in $\langle p, q \rangle$. -/
theorem sInd_add_p {p q : ℕ} {k : ℤ} (hk : 0 ≤ k) (h : sInd p q k = 1) :
    sInd p q (k + p) = 1 := by
  obtain ⟨_, i, j, hij⟩ := sInd_eq_one_iff.1 h
  exact sInd_eq_one_iff.2 ⟨by omega, i + 1, j, by push_cast; linarith only [hij]⟩

/-- Shifting a representable nonnegative integer by $q$ remains in $\langle p, q \rangle$. -/
theorem sInd_add_q {p q : ℕ} {k : ℤ} (hk : 0 ≤ k) (h : sInd p q k = 1) :
    sInd p q (k + q) = 1 := by
  obtain ⟨_, i, j, hij⟩ := sInd_eq_one_iff.1 h
  exact sInd_eq_one_iff.2 ⟨by omega, i, j + 1, by push_cast; linarith only [hij]⟩

/-- For coprime $p, q \ge 2$, the Frobenius number $pq - p - q$ does not lie in
$\langle p, q \rangle$. -/
theorem sInd_frobenius {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p.Coprime q) :
    sInd p q ((p : ℤ) * q - p - q) = 0 := by
  rw [sInd_eq_zero_iff]
  rintro ⟨_, i, j, hij⟩
  have hmul : (i + 1 : ℤ) * p + (j + 1 : ℤ) * q = p * q := by linarith only [hij]
  have hq_dvd : q ∣ i + 1 := by
    have : (q : ℤ) ∣ ((i + 1 : ℕ) : ℤ) * p :=
      ⟨(p : ℤ) - (j + 1 : ℤ), by push_cast; linarith only [hmul]⟩
    rw [Int.natCast_dvd] at this
    exact hpq.symm.dvd_of_dvd_mul_right this
  have hp_dvd : p ∣ j + 1 := by
    have : (p : ℤ) ∣ ((j + 1 : ℕ) : ℤ) * q :=
      ⟨(q : ℤ) - (i + 1 : ℤ), by push_cast; linarith only [hmul]⟩
    rw [Int.natCast_dvd] at this
    exact hpq.dvd_of_dvd_mul_right this
  have hq_le : (q : ℤ) ≤ i + 1 := by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos i) hq_dvd
  have hp_le : (p : ℤ) ≤ j + 1 := by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos j) hp_dvd
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
  nlinarith only [hmul, hq_le, hp_le, hp2, hq2]

/-- Uniqueness of the representation $n = ip + jq$ below $pq$ when $q > 0$ and $p, q$ are coprime.
-/
theorem sInd_unique_rep {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q)
    {i₁ j₁ i₂ j₂ : ℕ} (hlt : i₁ * p + j₁ * q < p * q) (heq : i₁ * p + j₁ * q = i₂ * p + j₂ * q) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi1 : i₁ * p < q * p := by nlinarith only [hlt]
  have hi1' : i₁ < q := Nat.lt_of_mul_lt_mul_right hi1
  have hi2 : i₂ * p < q * p := by nlinarith only [hlt, heq]
  have hi2' : i₂ < q := Nat.lt_of_mul_lt_mul_right hi2
  have hz : ((i₁ : ℤ) - i₂) * p = q * ((j₂ : ℤ) - j₁) := by
    have hnat := Int.natCast_inj.2 heq
    push_cast at hnat
    linarith only [hnat]
  have hdvd : (q : ℤ) ∣ ((i₁ : ℤ) - i₂) * p := ⟨(j₂ : ℤ) - j₁, hz⟩
  rw [Int.natCast_dvd] at hdvd
  have hdvd' : q ∣ ((i₁ : ℤ) - i₂).natAbs * p := by
    simpa [Int.natAbs_mul] using hdvd
  have hq_dvd : q ∣ ((i₁ : ℤ) - i₂).natAbs := hpq.symm.dvd_of_dvd_mul_right hdvd'
  have hlt_abs : ((i₁ : ℤ) - i₂).natAbs < q := by omega
  have hi_abs : ((i₁ : ℤ) - i₂).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hq_dvd hlt_abs
  have hi_eq : i₁ = i₂ := by omega
  subst hi_eq
  have hj_eq : j₁ = j₂ := by nlinarith only [heq, hq]
  exact ⟨rfl, hj_eq⟩

/-- Inclusion-exclusion recurrence for `sInd p q` below $pq$:
$\mathbf{1}_{\langle p,q\rangle}(n) - \mathbf{1}_{\langle p,q\rangle}(n-p)
- \mathbf{1}_{\langle p,q\rangle}(n-q) + \mathbf{1}_{\langle p,q\rangle}(n-p-q)
= \delta_{n,0}$. -/
theorem sInd_recurrence {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    {n : ℕ} (hn : n < p * q) :
    sInd p q n - sInd p q ((n : ℤ) - p) - sInd p q ((n : ℤ) - q) + sInd p q ((n : ℤ) - p - q) =
      if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte, Nat.cast_zero, zero_sub]
    rw [sInd_zero, sInd_of_neg p q (by omega), sInd_of_neg p q (by omega),
      sInd_of_neg p q (by omega)]
    ring
  · rw [ite_eq_right hn0]
    by_cases hs : sInd p q n = 1
    · obtain ⟨_, i, j, hij⟩ := sInd_eq_one_iff.1 hs
      have hnat : i * p + j * q = n := by exact_mod_cast hij
      have hsub_p : sInd p q ((n : ℤ) - p) = if 0 < i then 1 else 0 := by
        split_ifs with hi
        · exact sInd_eq_one_iff.2
            ⟨by nlinarith only [hij, hi, hp], i - 1, j, by zify [hi]; linarith only [hij]⟩
        · have hi0 : i = 0 := by omega
          subst hi0
          by_contra hne
          have h1 : sInd p q ((n : ℤ) - p) = 1 :=
            (sInd_zero_or_one p q _).resolve_left hne
          obtain ⟨_, i', j', hij'⟩ := sInd_eq_one_iff.1 h1
          simp only [Nat.cast_zero, zero_mul, zero_add] at hij
          have hnat2 : (i' + 1) * p + j' * q = 0 * p + j * q := by
            zify
            linarith only [hij, hij']
          have hlt2 : 0 * p + j * q < p * q := by omega
          have hu := sInd_unique_rep hq hpq hlt2 hnat2.symm
          omega
      have hsub_q : sInd p q ((n : ℤ) - q) = if 0 < j then 1 else 0 := by
        split_ifs with hj
        · exact sInd_eq_one_iff.2
            ⟨by nlinarith only [hij, hj, hq], i, j - 1, by zify [hj]; linarith only [hij]⟩
        · have hj0 : j = 0 := by omega
          subst hj0
          by_contra hne
          have h1 : sInd p q ((n : ℤ) - q) = 1 :=
            (sInd_zero_or_one p q _).resolve_left hne
          obtain ⟨_, i', j', hij'⟩ := sInd_eq_one_iff.1 h1
          simp only [Nat.cast_zero, zero_mul, add_zero] at hij
          have hnat2 : i' * p + (j' + 1) * q = i * p + 0 * q := by
            zify
            linarith only [hij, hij']
          have hlt2 : i * p + 0 * q < p * q := by omega
          have hu := sInd_unique_rep hq hpq hlt2 hnat2.symm
          omega
      have hsub_pq : sInd p q ((n : ℤ) - p - q) = if 0 < i ∧ 0 < j then 1 else 0 := by
        split_ifs with hij_pos
        · exact sInd_eq_one_iff.2
            ⟨by nlinarith only [hij, hij_pos.1, hij_pos.2, hp, hq], i - 1, j - 1,
              by zify [hij_pos.1, hij_pos.2]; linarith only [hij]⟩
        · by_contra hne
          have h1 : sInd p q ((n : ℤ) - p - q) = 1 :=
            (sInd_zero_or_one p q _).resolve_left hne
          obtain ⟨_, i', j', hij'⟩ := sInd_eq_one_iff.1 h1
          have hnat2 : (i' + 1) * p + (j' + 1) * q = i * p + j * q := by
            zify
            linarith only [hij, hij']
          have hlt2 : i * p + j * q < p * q := by omega
          have hu := sInd_unique_rep hq hpq hlt2 hnat2.symm
          omega
      rw [hs, hsub_p, hsub_q, hsub_pq]
      by_cases hi : 0 < i <;> by_cases hj : 0 < j <;> simp [hi, hj]
      have hij0 : i = 0 ∧ j = 0 := by omega
      rcases hij0 with ⟨rfl, rfl⟩
      omega
    · have h0 : sInd p q n = 0 := (sInd_zero_or_one p q n).resolve_right hs
      have hp0 : sInd p q ((n : ℤ) - p) = 0 := by
        by_contra hne
        have h1 : sInd p q ((n : ℤ) - p) = 1 := (sInd_zero_or_one p q _).resolve_left hne
        by_cases hnonneg : 0 ≤ (n : ℤ) - p
        · have := sInd_add_p hnonneg h1
          rw [show (n : ℤ) - p + p = n by ring] at this
          exact hs this
        · rw [sInd_of_neg p q (not_le.1 hnonneg)] at h1; omega
      have hq0 : sInd p q ((n : ℤ) - q) = 0 := by
        by_contra hne
        have h1 : sInd p q ((n : ℤ) - q) = 1 := (sInd_zero_or_one p q _).resolve_left hne
        by_cases hnonneg : 0 ≤ (n : ℤ) - q
        · have := sInd_add_q hnonneg h1
          rw [show (n : ℤ) - q + q = n by ring] at this
          exact hs this
        · rw [sInd_of_neg p q (not_le.1 hnonneg)] at h1; omega
      have hpq0 : sInd p q ((n : ℤ) - p - q) = 0 := by
        by_contra hne
        have h1 : sInd p q ((n : ℤ) - p - q) = 1 := (sInd_zero_or_one p q _).resolve_left hne
        by_cases hnonneg : 0 ≤ (n : ℤ) - p - q
        · have := sInd_add_q hnonneg h1
          rw [show (n : ℤ) - p - q + q = (n : ℤ) - p by ring] at this
          omega
        · rw [sInd_of_neg p q (not_le.1 hnonneg)] at h1; omega
      rw [h0, hp0, hq0, hpq0]
      ring

/-- Expresses the $k$-th coefficient of `binIE p q` ($k < pq$) as a first difference of the
semigroup indicator `sInd p q`. -/
theorem binIE_coeff_eq_sInd_sub {p q k : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (hk : k < p * q) :
    (binIE p q).coeff k = sInd p q k - sInd p q ((k : ℤ) - 1) := by
  let S : ℤ[X] := ∑ n ∈ Finset.range (p * q), C (sInd p q n) * X ^ n
  have hS_coeff : ∀ n : ℕ, S.coeff n = if n < p * q then sInd p q n else 0 := by
    intro n
    dsimp only [S]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    split_ifs with hn
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro hnot
        exact absurd (Finset.mem_range.2 hn) hnot
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : i < p * q := Finset.mem_range.1 hi
      simp [show n ≠ i by omega]
  have hS_inv : ∀ n < p * q, (S * (1 - X ^ p) * (1 - X ^ q)).coeff n = if n = 0 then 1 else 0 := by
    intro n hn
    have hexp : S * (1 - X ^ p) * (1 - X ^ q) =
        S - S * X ^ p - S * X ^ q + S * X ^ (p + q) := by
      rw [pow_add]; ring
    rw [hexp, coeff_add, coeff_sub, coeff_sub, coeff_mul_X_pow', coeff_mul_X_pow',
      coeff_mul_X_pow', hS_coeff n, ite_eq_left hn]
    have hsp : (if p ≤ n then S.coeff (n - p) else 0) = sInd p q ((n : ℤ) - p) := by
      split_ifs with hpn
      · rw [hS_coeff (n - p), ite_eq_left (by omega), Nat.cast_sub hpn]
      · exact (sInd_of_neg p q (by omega)).symm
    have hsq : (if q ≤ n then S.coeff (n - q) else 0) = sInd p q ((n : ℤ) - q) := by
      split_ifs with hqn
      · rw [hS_coeff (n - q), ite_eq_left (by omega), Nat.cast_sub hqn]
      · exact (sInd_of_neg p q (by omega)).symm
    have hspq : (if p + q ≤ n then S.coeff (n - (p + q)) else 0) = sInd p q ((n : ℤ) - p - q) := by
      split_ifs with hpqn
      · rw [hS_coeff (n - (p + q)), ite_eq_left (by omega),
          Nat.cast_sub hpqn, Nat.cast_add]
        ring_nf
      · exact (sInd_of_neg p q (by omega)).symm
    rw [hsp, hsq, hspq]
    exact sInd_recurrence hp hq hpq hn
  have hlhs : (binIE p q * (S * (1 - X ^ p) * (1 - X ^ q))).coeff k = (binIE p q).coeff k := by
    rw [coeff_mul]
    have hterm : ∀ x ∈ Finset.antidiagonal k,
        (binIE p q).coeff x.1 * (S * (1 - X ^ p) * (1 - X ^ q)).coeff x.2 =
          if x.2 = 0 then (binIE p q).coeff k else 0 := by
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rw [hS_inv x.2 (by omega)]
      split_ifs with h0
      · rcases x with ⟨x1, x2⟩
        dsimp only at hx h0 ⊢
        subst h0
        rw [add_zero] at hx
        subst hx
        ring
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (k, 0)]
    · simp
    · intro x _ hne
      split_ifs with h0
      · exfalso
        apply hne
        ext <;> simp_all
      · rfl
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.2 (add_zero k)) hnot
  have hrhs : (binIE p q * (S * (1 - X ^ p) * (1 - X ^ q))).coeff k =
      sInd p q k - sInd p q ((k : ℤ) - 1) := by
    have heq : binIE p q * (S * (1 - X ^ p) * (1 - X ^ q)) =
        (S * (1 - X)) * (1 - X ^ (p * q)) := by
      calc
        binIE p q * (S * (1 - X ^ p) * (1 - X ^ q))
            = (binIE p q * (X ^ p - 1) * (X ^ q - 1)) * S := by ring
        _ = (X ^ (p * q) - 1) * (X - 1) * S := by rw [binIE_mul_eq hp hq hpq]
        _ = (S * (1 - X)) * (1 - X ^ (p * q)) := by ring
    rw [heq, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow',
      ite_eq_right hk.not_ge, sub_zero,
      mul_sub, mul_one, coeff_sub, hS_coeff k, ite_eq_left hk]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [sInd_of_neg p q (by omega : (-1 : ℤ) < 0)]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [coeff_mul_X, hS_coeff k', ite_eq_left (by omega)]
      simp
  exact hlhs.symm.trans hrhs

/-- For pairwise coprime $p, q, r > 0$ and $0 \le k < pq$, $\chi(kr) = \mathbf{1}_{\langle p,
q \rangle}(k)$. -/
theorem chi_mul_eq_sInd {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {k : ℕ} (hk : k < p * q) :
    chi p q r ((k : ℤ) * r) = sInd p q k := by
  by_cases hs : sInd p q k = 1
  · rw [hs]
    obtain ⟨_, i, j, hij⟩ := sInd_eq_one_iff.1 hs
    have hnat : i * p + j * q = k := by omega
    have hi : i < q := by nlinarith only [hk, hnat, hp]
    have hj : j < p := by nlinarith only [hk, hnat, hq]
    have hrepr : (k : ℤ) * r = (j : ℤ) * (q * r) + (i : ℤ) * (p * r) + 0 * (p * q) +
        (0 : ℤ) * (p * q * r) := by
      have : (k : ℤ) = i * p + j * q := by exact_mod_cast hnat.symm
      linear_combination (r : ℤ) * this
    have hu := crt_unique hp hq hr hpq hqr hrp
      (Int.natCast_nonneg j) (by exact_mod_cast hj)
      (Int.natCast_nonneg i) (by exact_mod_cast hi)
      le_rfl (by positivity) hrepr
    exact (chi_eq_one_iff p q r ((k : ℤ) * r)).2 hu.2.2.2.symm
  · have h0 : sInd p q k = 0 := (sInd_zero_or_one p q k).resolve_right hs
    rw [h0, chi_eq_zero_iff]
    intro hd
    have hdec := crt_decomp hpq hqr hrp ((k : ℤ) * r)
    rw [hd, zero_mul, add_zero] at hdec
    have hz0 : zCoord p q r ((k : ℤ) * r) = 0 := zCoord_mul_left p q r k
    rw [hz0, zero_mul, add_zero] at hdec
    have hr_ne : (r : ℤ) ≠ 0 := by positivity
    have hcomb : ((k : ℤ) - xCoord p q r (k * r) * q - yCoord p q r (k * r) * p) * r = 0 := by
      linear_combination hdec
    have hk_eq : (k : ℤ) = yCoord p q r (k * r) * p + xCoord p q r (k * r) * q := by
      have := (mul_eq_zero.1 hcomb).resolve_right hr_ne
      linarith only [this]
    have hy0 := yCoord_nonneg p hq r ((k : ℤ) * r)
    have hx0 := xCoord_nonneg hp q r ((k : ℤ) * r)
    apply hs
    refine sInd_eq_one_iff.2 ⟨Int.natCast_nonneg k, (yCoord p q r (k * r)).toNat,
      (xCoord p q r (k * r)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg hy0, Int.toNat_of_nonneg hx0]
    exact hk_eq.symm

end SemigroupIndicator

end Papers.arxiv_2602_07727
