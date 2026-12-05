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

public import Papers.arxiv_2602_07727.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Zify

/-!
# Preliminaries: Expansion `(4.1)`, Lemmas 2–3, and the Consecutive-Coefficient Property `(5)`

This module develops the general inclusion-exclusion polynomial identities and coefficient bounds
from Sections 2 and 4 of Bachman (`arXiv:2602.07727`) for any pairwise coprime triple
`p, q, r ≥ 2`.

## Main declarations

- `geomSumPoly`, `ternaryCubeSum`: the polynomial factors $1 + x + \dots + x^{p-1}$ and
  $\sum_{i < p, j < q, k < r} x^{iqr + jpr + kpq}$ in `(4.1)`.
- `ieCoeff_eq_coeff_expansion`: the truncated congruence `(4.1)` for
  $Q_{\{p,q,r\}}(x) \pmod{x^{\varphi(T)+1}}$ (in fact up to degree $< pqr$).
- `ieCoeff_eq_sum_chi`: **Lemma 2** (`main.tex:361-366`, equation `(4.6)`).
- `chi_eq_one_iff_fWeight`: **Lemma 3** (`main.tex:395-398`).
- `chi_swap_left`, `chi_swap_right`: symmetry of $\chi(n)$ under permuting $p, q, r$.
- `mem_coeffSet_iff_coeffMin_le_le_coeffMax`: Gallot–Moree consecutive-coefficient theorem `(5)`
  (`main.tex:147-150`): $\mathcal{A}_T = [A^-(T), A^+(T)] \cap \mathbb{Z}$.

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 2 (`main.tex:147-150`): equation `(5)`.
  - Section 4 (`main.tex:336-402`): equation `(4.1)`, Lemma 2 `(4.6)`, Lemma 3.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement discrepancies.
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

section PolynomialExpansion

/-- The geometric polynomial factor $1 + x + \dots + x^{p-1}$. -/
noncomputable def geomSumPoly (p : ℕ) : ℤ[X] :=
  ∑ t ∈ Finset.range p, X ^ t

theorem geomSumPoly_def (p : ℕ) : geomSumPoly p = ∑ t ∈ Finset.range p, X ^ t := by
  rfl

/-- The truncated triple geometric sum $\sum_{i < p, j < q, k < r} x^{iqr + jpr + kpq}$. -/
noncomputable def ternaryCubeSum (p q r : ℕ) : ℤ[X] :=
  ∑ x ∈ Finset.range p ×ˢ (Finset.range q ×ˢ Finset.range r),
    X ^ (x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q))

theorem ternaryCubeSum_def (p q r : ℕ) :
    ternaryCubeSum p q r =
      ∑ x ∈ Finset.range p ×ˢ (Finset.range q ×ˢ Finset.range r),
        X ^ (x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q)) := by
  rfl

private theorem ternary_sum_injOn {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) :
    Set.InjOn (fun x : ℕ × ℕ × ℕ ↦ x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q))
      ↑(Finset.range p ×ˢ (Finset.range q ×ˢ Finset.range r)) := by
  rintro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h₁ h₂
  have hz := Int.natCast_inj.2 heq
  have h1 := crt_unique hp hq hr hpq hqr hrp
    (by positivity : (0 : ℤ) ≤ i₁) (by exact_mod_cast h₁.1)
    (by positivity : (0 : ℤ) ≤ j₁) (by exact_mod_cast h₁.2.1)
    (by positivity : (0 : ℤ) ≤ k₁) (by exact_mod_cast h₁.2.2)
    (n := (i₂ * (q * r) + j₂ * (r * p) + k₂ * (p * q) : ℕ)) (d := 0)
    (by push_cast at hz ⊢; linarith)
  have h2 := crt_unique hp hq hr hpq hqr hrp
    (by positivity : (0 : ℤ) ≤ i₂) (by exact_mod_cast h₂.1)
    (by positivity : (0 : ℤ) ≤ j₂) (by exact_mod_cast h₂.2.1)
    (by positivity : (0 : ℤ) ≤ k₂) (by exact_mod_cast h₂.2.2)
    (n := (i₂ * (q * r) + j₂ * (r * p) + k₂ * (p * q) : ℕ)) (d := 0)
    (by push_cast; ring)
  have hi : i₁ = i₂ := by omega
  have hj : j₁ = j₂ := by omega
  have hk : k₁ = k₂ := by omega
  exact Prod.ext hi (Prod.ext hj hk)

/-- For pairwise coprime $p, q, r > 0$, the coefficient of $X^n$ in `ternaryCubeSum p q r` is
the representability indicator $\chi(n)$. -/
theorem ternaryCubeSum_coeff {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (n : ℕ) :
    (ternaryCubeSum p q r).coeff n = chi p q r (n : ℤ) := by
  rw [ternaryCubeSum_def, finsetSum_coeff]
  simp only [coeff_X_pow]
  have hinj := ternary_sum_injOn hp hq hr hpq hqr hrp
  by_cases hchi : chi p q r (n : ℤ) = 1
  · rw [hchi]
    have hd : deltaCoord p q r (n : ℤ) = 0 := (chi_eq_one_iff p q r n).1 hchi
    have hdec := crt_decomp hpq hqr hrp (n : ℤ)
    rw [hd, zero_mul, add_zero] at hdec
    have hx0 := xCoord_nonneg hp q r (n : ℤ)
    have hxp := xCoord_lt hp q r (n : ℤ)
    have hy0 := yCoord_nonneg p hq r (n : ℤ)
    have hyp := yCoord_lt p hq r (n : ℤ)
    have hz0 := zCoord_nonneg p q hr (n : ℤ)
    have hzr := zCoord_lt p q hr (n : ℤ)
    let x₀ : ℕ × ℕ × ℕ :=
      ((xCoord p q r n).toNat, (yCoord p q r n).toNat, (zCoord p q r n).toNat)
    have hx₀_mem : x₀ ∈ Finset.range p ×ˢ (Finset.range q ×ˢ Finset.range r) := by
      simp only [Finset.mem_product, Finset.mem_range, x₀]
      omega
    have hx₀_eq : x₀.1 * (q * r) + x₀.2.1 * (r * p) + x₀.2.2 * (p * q) = n := by
      zify
      simp only [x₀]
      rw [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0, Int.toNat_of_nonneg hz0]
      linarith only [hdec]
    rw [Finset.sum_eq_single x₀]
    · simp [hx₀_eq]
    · intro y hy hyne
      have hne : n ≠ y.1 * (q * r) + y.2.1 * (r * p) + y.2.2 * (p * q) := by
        intro hyeq
        exact hyne (hinj hy hx₀_mem (hyeq.symm.trans hx₀_eq.symm))
      simp [hne]
    · intro hnot
      exact absurd hx₀_mem hnot
  · have h0 : chi p q r (n : ℤ) = 0 :=
      (chi_zero_or_one p q r n).resolve_right hchi
    rw [h0]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hne : n ≠ y.1 * (q * r) + y.2.1 * (r * p) + y.2.2 * (p * q) := by
      intro heq
      simp only [Finset.mem_product, Finset.mem_range] at hy
      have hz := Int.natCast_inj.2 heq
      have hu := crt_unique hp hq hr hpq hqr hrp
        (by positivity : (0 : ℤ) ≤ y.1) (by exact_mod_cast hy.1)
        (by positivity : (0 : ℤ) ≤ y.2.1) (by exact_mod_cast hy.2.1)
        (by positivity : (0 : ℤ) ≤ y.2.2) (by exact_mod_cast hy.2.2)
        (n := (n : ℤ)) (d := 0) (by push_cast at hz ⊢; linarith)
      have h1 : chi p q r (n : ℤ) = 1 := (chi_eq_one_iff p q r n).2 hu.2.2.2.symm
      exact hchi h1
    simp [hne]

/-- Polynomial identity expanding $Q_{\{p,q,r\}}(X)(X^{pqr} - 1)^3$ in terms of
`geomSumPoly p` and `ternaryCubeSum p q r` for pairwise coprime $p, q, r > 0$. -/
theorem inclusionExclusionTernary_cube_eq {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) :
    inclusionExclusionTernary p q r ℤ * (X ^ (p * q * r) - 1) ^ 3 =
      ((1 - X ^ q - X ^ r + X ^ (q + r)) * geomSumPoly p * ternaryCubeSum p q r) *
        (X ^ (p * q * r) - 1) := by
  let Q := inclusionExclusionTernary p q r ℤ
  have hmul := inclusionExclusionTernary_mul_eq hp hq hr hpq hqr hrp ℤ
  have hXp : (X ^ p - 1 : ℤ[X]) = geomSumPoly p * (X - 1) := by
    rw [geomSumPoly_def, geom_sum_mul]
  rw [hXp] at hmul
  have hcancel : Q * (X ^ (p * q) - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) =
      (X ^ (p * q * r) - 1) * geomSumPoly p * (X ^ q - 1) * (X ^ r - 1) := by
    apply mul_right_cancel₀ (by simpa using X_sub_C_ne_zero (1 : ℤ))
    calc
      Q * (X ^ (p * q) - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X - 1)
          = (X ^ (p * q * r) - 1) * (geomSumPoly p * (X - 1)) * (X ^ q - 1) *
              (X ^ r - 1) := hmul
      _ = (X ^ (p * q * r) - 1) * geomSumPoly p * (X ^ q - 1) * (X ^ r - 1) *
            (X - 1) := by ring
  let G1 : ℤ[X] := ∑ i ∈ Finset.range p, (X ^ (q * r)) ^ i
  let G2 : ℤ[X] := ∑ j ∈ Finset.range q, (X ^ (r * p)) ^ j
  let G3 : ℤ[X] := ∑ k ∈ Finset.range r, (X ^ (p * q)) ^ k
  have hG1 : G1 * (X ^ (q * r) - 1) = X ^ (p * q * r) - 1 := by
    rw [geom_sum_mul, ← pow_mul, mul_comm (q * r) p, ← mul_assoc]
  have hG2 : G2 * (X ^ (r * p) - 1) = X ^ (p * q * r) - 1 := by
    rw [geom_sum_mul, ← pow_mul]
    ring_nf
  have hG3 : G3 * (X ^ (p * q) - 1) = X ^ (p * q * r) - 1 := by
    rw [geom_sum_mul, ← pow_mul]
  have hG_expand : G1 * (G2 * G3) = ternaryCubeSum p q r := by
    calc
      G1 * (G2 * G3) = G1 * (∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
            (X ^ (r * p)) ^ j * (X ^ (p * q)) ^ k) := by
          simp only [G2, G3, Finset.sum_mul_sum]
      _ = ∑ i ∈ Finset.range p, (X ^ (q * r)) ^ i *
            (∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
              (X ^ (r * p)) ^ j * (X ^ (p * q)) ^ k) := by
          simp only [G1, Finset.sum_mul]
      _ = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
            (X ^ (q * r)) ^ i * ((X ^ (r * p)) ^ j * (X ^ (p * q)) ^ k) := by
          simp only [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q, ∑ k ∈ Finset.range r,
            X ^ (i * (q * r) + j * (r * p) + k * (p * q)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [← pow_mul, ← pow_add, mul_comm i (q * r), mul_comm j (r * p),
            mul_comm k (p * q), add_assoc]
      _ = ternaryCubeSum p q r := by
          rw [ternaryCubeSum_def]
          symm
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_product]
  have hqr_poly : (X ^ q - 1 : ℤ[X]) * (X ^ r - 1) = 1 - X ^ q - X ^ r + X ^ (q + r) := by
    rw [pow_add]
    ring
  calc
    Q * (X ^ (p * q * r) - 1) ^ 3
        = Q * ((G3 * (X ^ (p * q) - 1)) * (G1 * (X ^ (q * r) - 1)) *
            (G2 * (X ^ (r * p) - 1))) := by
          rw [hG3, hG1, hG2]
          ring
    _ = (Q * (X ^ (p * q) - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1)) *
          (G1 * (G2 * G3)) := by ring
    _ = ((X ^ (p * q * r) - 1) * geomSumPoly p * (X ^ q - 1) * (X ^ r - 1)) *
          ternaryCubeSum p q r := by rw [hcancel, hG_expand]
    _ = ((1 - X ^ q - X ^ r + X ^ (q + r)) * geomSumPoly p * ternaryCubeSum p q r) *
          (X ^ (p * q * r) - 1) := by
          rw [← hqr_poly]
          ring

private theorem coeff_mul_X_pow_sub_one {f : ℤ[X]} {N m : ℕ} (hm : m < N) :
    (f * (X ^ N - 1)).coeff m = -f.coeff m := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
  simp [hm.not_ge]

/-- Equation `(4.1)`: coefficient-wise congruence of $Q_{\{p,q,r\}}(x)$ with
$(1 - x^q - x^r + x^{q+r})(1 + \dots + x^{p-1})\sum x^{iqr + jpr + kpq}$ for all degrees
$m < pqr$ (and in particular $m \le \varphi(T)$). -/
theorem ieCoeff_eq_coeff_expansion {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℕ} (hm : m < p * q * r) :
    (inclusionExclusionTernary p q r ℤ).coeff m =
      ((1 - X ^ q - X ^ r + X ^ (q + r)) * geomSumPoly p * ternaryCubeSum p q r).coeff m := by
  have hcube := inclusionExclusionTernary_cube_eq hp hq hr hpq hqr hrp
  have hlhs : (inclusionExclusionTernary p q r ℤ * (X ^ (p * q * r) - 1) ^ 3).coeff m =
      -(inclusionExclusionTernary p q r ℤ).coeff m := by
    rw [pow_succ, ← mul_assoc, coeff_mul_X_pow_sub_one hm,
      pow_two, ← mul_assoc, coeff_mul_X_pow_sub_one hm,
      coeff_mul_X_pow_sub_one hm]
    ring
  have hrhs : (((1 - X ^ q - X ^ r + X ^ (q + r)) * geomSumPoly p * ternaryCubeSum p q r) *
      (X ^ (p * q * r) - 1)).coeff m =
      -((1 - X ^ q - X ^ r + X ^ (q + r)) * geomSumPoly p * ternaryCubeSum p q r).coeff m :=
    coeff_mul_X_pow_sub_one hm
  have hcoeff := congrArg (fun f : ℤ[X] ↦ f.coeff m) hcube
  rw [hlhs, hrhs] at hcoeff
  exact neg_inj.1 hcoeff

end PolynomialExpansion

section Lemma2And3

/-- **Lemma 2** (`main.tex:361-366`, equation `(4.6)`): for every $m < pqr$,
$$a_m = \sum_{m - p < n \le m} (\chi(n) - \chi(n-q) - \chi(n-r) + \chi(n-q-r)).$$ -/
theorem ieCoeff_eq_sum_chi {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℤ} (hm : m < p * q * r) :
    ieCoeff p q r m =
      ∑ n ∈ subRange p m,
        (chi p q r n - chi p q r (n - q) - chi p q r (n - r) + chi p q r (n - q - r)) := by
  by_cases hm0 : m < 0
  · rw [ieCoeff_of_neg hm0]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_le : n ≤ m := (mem_subRange.1 hn).2
    have h1 : chi p q r n = 0 := chi_of_neg hp hq hr hpq hqr hrp (by omega)
    have h2 : chi p q r (n - q) = 0 := chi_of_neg hp hq hr hpq hqr hrp (by omega)
    have h3 : chi p q r (n - r) = 0 := chi_of_neg hp hq hr hpq hqr hrp (by omega)
    have h4 : chi p q r (n - q - r) = 0 := chi_of_neg hp hq hr hpq hqr hrp (by omega)
    rw [h1, h2, h3, h4]
    ring
  · have hm_nonneg : 0 ≤ m := not_lt.1 hm0
    let m₀ : ℕ := m.toNat
    have hm_eq : (m₀ : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
    have hm₀_lt : m₀ < p * q * r := by
      zify
      linarith only [hm_eq, hm]
    rw [← hm_eq, ieCoeff_ofNat, ieCoeff_eq_coeff_expansion hp hq hr hpq hqr hrp hm₀_lt]
    let H := (1 - X ^ q - X ^ r + X ^ (q + r) : ℤ[X]) * ternaryCubeSum p q r
    have hmul_comm : (1 - X ^ q - X ^ r + X ^ (q + r)) * geomSumPoly p * ternaryCubeSum p q r =
        geomSumPoly p * H := by
      simp only [H]
      ring
    rw [hmul_comm, geomSumPoly_def, Finset.sum_mul, finsetSum_coeff]
    have hH_coeff : ∀ k : ℕ,
        H.coeff k = chi p q r k - chi p q r ((k : ℤ) - q) -
          chi p q r ((k : ℤ) - r) + chi p q r ((k : ℤ) - q - r) := by
      intro k
      have hH_eq : H = ternaryCubeSum p q r - ternaryCubeSum p q r * X ^ q -
          ternaryCubeSum p q r * X ^ r + ternaryCubeSum p q r * X ^ (q + r) := by
        simp only [H]
        ring
      rw [hH_eq, coeff_add, coeff_sub, coeff_sub, coeff_mul_X_pow', coeff_mul_X_pow',
        coeff_mul_X_pow', ternaryCubeSum_coeff hp hq hr hpq hqr hrp k]
      have hq_term : (if q ≤ k then (ternaryCubeSum p q r).coeff (k - q) else 0) =
          chi p q r ((k : ℤ) - q) := by
        split_ifs with hqk
        · rw [ternaryCubeSum_coeff hp hq hr hpq hqr hrp (k - q), Nat.cast_sub hqk]
        · exact (chi_of_neg hp hq hr hpq hqr hrp (by omega)).symm
      have hr_term : (if r ≤ k then (ternaryCubeSum p q r).coeff (k - r) else 0) =
          chi p q r ((k : ℤ) - r) := by
        split_ifs with hrk
        · rw [ternaryCubeSum_coeff hp hq hr hpq hqr hrp (k - r), Nat.cast_sub hrk]
        · exact (chi_of_neg hp hq hr hpq hqr hrp (by omega)).symm
      have hqr_term : (if q + r ≤ k then (ternaryCubeSum p q r).coeff (k - (q + r)) else 0) =
          chi p q r ((k : ℤ) - q - r) := by
        split_ifs with hqrk
        · rw [ternaryCubeSum_coeff hp hq hr hpq hqr hrp (k - (q + r)), Nat.cast_sub hqrk,
            Nat.cast_add]
          ring_nf
        · exact (chi_of_neg hp hq hr hpq hqr hrp (by omega)).symm
      rw [hq_term, hr_term, hqr_term]
    have hsum_term : ∀ t ∈ Finset.range p,
        (X ^ t * H).coeff m₀ =
          chi p q r (m - t) - chi p q r (m - t - q) -
            chi p q r (m - t - r) + chi p q r (m - t - q - r) := by
      intro t _
      rw [coeff_X_pow_mul']
      split_ifs with htm
      · rw [hH_coeff (m₀ - t)]
        have hcast : ((m₀ - t : ℕ) : ℤ) = m - t := by omega
        rw [hcast]
      · have hneg : m - t < 0 := by omega
        have h1 : chi p q r (m - t) = 0 := chi_of_neg hp hq hr hpq hqr hrp hneg
        have h2 : chi p q r (m - t - q) = 0 := chi_of_neg hp hq hr hpq hqr hrp (by omega)
        have h3 : chi p q r (m - t - r) = 0 := chi_of_neg hp hq hr hpq hqr hrp (by omega)
        have h4 : chi p q r (m - t - q - r) = 0 := chi_of_neg hp hq hr hpq hqr hrp (by omega)
        rw [h1, h2, h3, h4]
        ring
    rw [Finset.sum_congr rfl hsum_term]
    symm
    refine Finset.sum_nbij' (fun n ↦ (m - n).toNat) (fun t ↦ m - t)
      (fun n hn ↦ ?_) (fun t ht ↦ ?_) (fun n hn ↦ ?_) (fun t ht ↦ ?_) (fun n hn ↦ ?_)
    · rw [mem_subRange] at hn
      exact Finset.mem_range.2 (by omega)
    · rw [Finset.mem_range] at ht
      rw [mem_subRange]
      omega
    · rw [mem_subRange] at hn
      omega
    · rw [Finset.mem_range] at ht
      omega
    · rw [mem_subRange] at hn
      have hcast : (((m - n).toNat : ℕ) : ℤ) = m - n := by omega
      rw [hcast]
      ring_nf

/-- **Lemma 3** (`main.tex:395-398`): for $n < pqr$, $\chi(n) = 1$ if and only if
$f(n) = \langle n r^* \rangle_{pq} \le \lfloor n / r \rfloor$. -/
theorem chi_eq_one_iff_fWeight {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {n : ℤ} (hn : n < p * q * r) :
    chi p q r n = 1 ↔
      fWeight p q r n = leastResidue (n * rInv p q r) (p * q) ∧ fWeight p q r n ≤ n / r := by
  constructor
  · intro hchi
    have hd : deltaCoord p q r n = 0 := (chi_eq_one_iff p q r n).1 hchi
    have hdec := crt_decomp hpq hqr hrp n
    rw [hd, zero_mul, add_zero] at hdec
    have hz0 := zCoord_nonneg p q hr n
    have hzr := zCoord_lt p q hr n
    have hf_eq : n = fWeight p q r n * r + zCoord p q r n * (p * q) := by
      rw [fWeight_def]
      linarith
    have hle_div : fWeight p q r n ≤ n / r := by
      have hr_pos : (0 : ℤ) < r := by positivity
      have hznn : 0 ≤ zCoord p q r n * (p * q) := by positivity
      exact (Int.le_ediv_iff_mul_le hr_pos).2 (by linarith)
    have hf_lt : fWeight p q r n < p * q := by
      have hf0 := fWeight_nonneg hp hq r n
      have h1 : fWeight p q r n * r ≤ n := by
        have hznn : 0 ≤ zCoord p q r n * (p * q) := by positivity
        linarith
      have hr_pos : (0 : ℤ) < r := by positivity
      nlinarith
    have hf_res : fWeight p q r n = leastResidue (n * rInv p q r) (p * q) := by
      rcases fWeight_eq_leastResidue_or hp hq hpq hqr hrp n with h | h
      · exact h
      · have hr0 := leastResidue_nonneg (n * rInv p q r) (Nat.mul_pos hp hq)
        push_cast at h
        linarith
    exact ⟨hf_res, hle_div⟩
  · rintro ⟨_, hle⟩
    have hr_pos : (0 : ℤ) < r := by positivity
    have hf_le_n : fWeight p q r n * r ≤ n := (Int.le_ediv_iff_mul_le hr_pos).1 hle
    have hf0 := fWeight_nonneg hp hq r n
    have hrem_nn : 0 ≤ n - fWeight p q r n * r := by linarith
    have hrem_lt : n - fWeight p q r n * r < (p : ℤ) * q * r := by nlinarith
    have hmod : n - fWeight p q r n * r ≡ 0 [ZMOD (p * q : ℕ)] := by
      have h1 := (fWeight_modEq hpq hqr hrp n).mul_right r
      have hinv := (rInv_mul_modEq hqr hrp).mul_left n
      rw [mul_one] at hinv
      have h2 : n ≡ fWeight p q r n * r [ZMOD (p * q : ℕ)] := by
        refine hinv.symm.trans ?_
        simpa [mul_assoc, mul_comm, mul_left_comm] using h1
      have hsub : n - fWeight p q r n * r ≡
          fWeight p q r n * r - fWeight p q r n * r [ZMOD (p * q : ℕ)] := h2.sub rfl
      simpa using hsub
    obtain ⟨z, hz_eq⟩ := Int.modEq_iff_dvd.1 hmod.symm
    have hz_def : n - fWeight p q r n * r = z * (p * q) := by
      push_cast at hz_eq
      linarith
    have hpq_pos : (0 : ℤ) < (p : ℤ) * q := by positivity
    have hz0 : 0 ≤ z := by nlinarith
    have hzr : z < r := by nlinarith
    have hcrt_eq : n = xCoord p q r n * (q * r) + yCoord p q r n * (p * r) +
        z * (p * q) + (0 : ℤ) * (p * q * r) := by
      rw [fWeight_def] at hz_def
      linarith
    have hu := crt_unique hp hq hr hpq hqr hrp
      (xCoord_nonneg hp q r n) (xCoord_lt hp q r n)
      (yCoord_nonneg p hq r n) (yCoord_lt p hq r n)
      hz0 hzr hcrt_eq
    exact (chi_eq_one_iff p q r n).2 hu.2.2.2.symm

/-- Simplified equivalence form of Lemma 3 for $n < pqr$:
$\chi(n) = 1 \iff f(n) \le \lfloor n / r \rfloor$. -/
theorem chi_eq_one_iff_fWeight_le {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {n : ℤ} (hn : n < p * q * r) :
    chi p q r n = 1 ↔ fWeight p q r n ≤ n / r := by
  constructor
  · intro h
    exact ((chi_eq_one_iff_fWeight hp hq hr hpq hqr hrp hn).1 h).2
  · intro hle
    have hf0 := fWeight_nonneg hp hq r n
    have hdiv_lt : n / r < (p : ℤ) * q := by
      have hr_pos : (0 : ℤ) < r := by positivity
      exact Int.ediv_lt_of_lt_mul hr_pos (by nlinarith)
    have hf_lt : fWeight p q r n < p * q := lt_of_le_of_lt hle hdiv_lt
    have hf_res : fWeight p q r n = leastResidue (n * rInv p q r) (p * q) := by
      rcases fWeight_eq_leastResidue_or hp hq hpq hqr hrp n with h | h
      · exact h
      · have hr0 := leastResidue_nonneg (n * rInv p q r) (Nat.mul_pos hp hq)
        push_cast at h
        linarith
    exact (chi_eq_one_iff_fWeight hp hq hr hpq hqr hrp hn).2 ⟨hf_res, hle⟩

end Lemma2And3

section SymmetryAndConsecutive

/-- For pairwise coprime $p, q, r > 0$, $\chi$ is symmetric in $p$ and $q$. -/
theorem chi_swap_left {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (n : ℤ) :
    chi p q r n = chi q p r n := by
  have hdec := crt_decomp hpq hqr hrp n
  have hswap : n = yCoord p q r n * (p * r) + xCoord p q r n * (q * r) +
      zCoord p q r n * (q * p) + deltaCoord p q r n * (q * p * r) := by
    linarith
  have hu := crt_unique hq hp hr hpq.symm hrp.symm hqr.symm
    (yCoord_nonneg p hq r n) (yCoord_lt p hq r n)
    (xCoord_nonneg hp q r n) (xCoord_lt hp q r n)
    (zCoord_nonneg p q hr n) (zCoord_lt p q hr n) hswap
  simp only [chi_def, hu.2.2.2]

/-- For pairwise coprime $p, q, r > 0$, $\chi$ is symmetric in $q$ and $r$. -/
theorem chi_swap_right {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (n : ℤ) :
    chi p q r n = chi p r q n := by
  have hdec := crt_decomp hpq hqr hrp n
  have hswap : n = xCoord p q r n * (r * q) + zCoord p q r n * (p * q) +
      yCoord p q r n * (p * r) + deltaCoord p q r n * (p * r * q) := by
    linarith
  have hu := crt_unique hp hr hq hrp.symm hqr.symm hpq.symm
    (xCoord_nonneg hp q r n) (xCoord_lt hp q r n)
    (zCoord_nonneg p q hr n) (zCoord_lt p q hr n)
    (yCoord_nonneg p hq r n) (yCoord_lt p hq r n) hswap
  simp only [chi_def, hu.2.2.2]

private theorem chi_cycle {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (n : ℤ) :
    chi p q r n = chi q r p n :=
  (chi_swap_left hp hq hr hpq hqr hrp n).trans
    (chi_swap_right hq hp hr hpq.symm hrp.symm hqr.symm n)

private theorem chi_basis_p {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) :
    (p : ℤ) = yCoord p q r p * (p * r) + zCoord p q r p * (p * q) - (p * q * r : ℤ) ∧
      xCoord p q r p = 0 ∧ 1 ≤ yCoord p q r p ∧ 1 ≤ zCoord p q r p := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hx0 : xCoord p q r p = 0 := by
    simpa [one_mul] using xCoord_mul_left p q r 1
  have hy_ne0 : yCoord p q r p ≠ 0 := by
    intro h0
    have hm := yCoord_modEq hpq hqr p
    rw [h0, zero_mul] at hm
    have hq_dvd_p : q ∣ p := Int.natCast_dvd_natCast.1 (Int.modEq_zero_iff_dvd.1 hm)
    have h1 : q ∣ 1 := hpq ▸ Nat.dvd_gcd hq_dvd_p dvd_rfl
    have := Nat.le_of_dvd Nat.one_pos h1
    omega
  have hz_ne0 : zCoord p q r p ≠ 0 := by
    intro h0
    have hm := zCoord_modEq hqr hrp p
    rw [h0, zero_mul] at hm
    have hr_dvd_p : r ∣ p := Int.natCast_dvd_natCast.1 (Int.modEq_zero_iff_dvd.1 hm)
    have h1 : r ∣ 1 := hrp ▸ Nat.dvd_gcd dvd_rfl hr_dvd_p
    have := Nat.le_of_dvd Nat.one_pos h1
    omega
  have hy1 : 1 ≤ yCoord p q r p := by
    have := yCoord_nonneg p hq0 r p
    omega
  have hz1 : 1 ≤ zCoord p q r p := by
    have := zCoord_nonneg p q hr0 p
    omega
  have hdec := crt_decomp hpq hqr hrp p
  rw [hx0, zero_mul, zero_add] at hdec
  have hyp := yCoord_lt p hq0 r p
  have hzr := zCoord_lt p q hr0 p
  have hd_eq : deltaCoord p q r p = -1 := by
    have hlow1 : (p : ℤ) * r ≤ yCoord p q r p * (p * r) := by
      simpa [one_mul] using
        mul_le_mul_of_nonneg_right hy1 (mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg r))
    have hlow2 : (p : ℤ) * q ≤ zCoord p q r p * (p * q) := by
      simpa [one_mul] using
        mul_le_mul_of_nonneg_right hz1 (mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg q))
    have hup1 : yCoord p q r p * (p * r) ≤ ((q : ℤ) - 1) * (p * r) :=
      mul_le_mul_of_nonneg_right (by omega)
        (mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg r))
    have hup2 : zCoord p q r p * (p * q) ≤ ((r : ℤ) - 1) * (p * q) :=
      mul_le_mul_of_nonneg_right (by omega)
        (mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg q))
    have hmul_pos : (0 : ℤ) < (p : ℤ) * q * r := by positivity
    nlinarith only [hdec, hlow1, hlow2, hup1, hup2, hmul_pos, hp, hq, hr]
  rw [hd_eq] at hdec
  refine ⟨by linarith only [hdec], hx0, hy1, hz1⟩

private theorem chi_pair_diag {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {n : ℤ} (hn : n < p * q * r)
    (h1 : chi p q r n = 1) (h2 : chi p q r (n - q - r) = 1) :
    (chi p q r (n - q) = 1 ∨ chi p q r (n - r) = 1) ∧
      (chi p q r (n - q) = 0 →
        xCoord p q r n < zCoord r q p r ∧ yCoord r q p r ≤ yCoord p q r n) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hq_rep := chi_basis_p hq hp hr hpq.symm hrp.symm hqr.symm
  have hr_rep := chi_basis_p hr hq hp hqr.symm hpq.symm hrp.symm
  have hd1 := (chi_eq_one_iff p q r n).1 h1
  have hd2 := (chi_eq_one_iff p q r (n - q - r)).1 h2
  have hn_eq := crt_decomp hpq hqr hrp n
  rw [hd1, zero_mul, add_zero] at hn_eq
  have hnqr_eq := crt_decomp hpq hqr hrp (n - q - r)
  rw [hd2, zero_mul, add_zero] at hnqr_eq
  let x := xCoord p q r n
  let y := yCoord p q r n
  let z := zCoord p q r n
  let x' := xCoord p q r (n - q - r)
  let y' := yCoord p q r (n - q - r)
  let z' := zCoord p q r (n - q - r)
  let xq := yCoord q p r q
  let zq := zCoord q p r q
  let xr := zCoord r q p r
  let yr := yCoord r q p r
  have hq_eq : (q : ℤ) = xq * (q * r) + zq * (p * q) - (p * q * r : ℤ) := by
    linear_combination hq_rep.1
  have hr_eq : (r : ℤ) = xr * (q * r) + yr * (p * r) - (p * q * r : ℤ) := by
    linear_combination hr_rep.1
  have hx_lt : x < p := xCoord_lt hp0 q r n
  have hx_nn : 0 ≤ x := xCoord_nonneg hp0 q r n
  have hy_lt : y < q := yCoord_lt p hq0 r n
  have hy_nn : 0 ≤ y := yCoord_nonneg p hq0 r n
  have hz_lt : z < r := zCoord_lt p q hr0 n
  have hz_nn : 0 ≤ z := zCoord_nonneg p q hr0 n
  have hx'_lt : x' < p := xCoord_lt hp0 q r (n - q - r)
  have hx'_nn : 0 ≤ x' := xCoord_nonneg hp0 q r (n - q - r)
  have hy'_lt : y' < q := yCoord_lt p hq0 r (n - q - r)
  have hy'_nn : 0 ≤ y' := yCoord_nonneg p hq0 r (n - q - r)
  have hz'_lt : z' < r := zCoord_lt p q hr0 (n - q - r)
  have hz'_nn : 0 ≤ z' := zCoord_nonneg p q hr0 (n - q - r)
  have hxq_nn : 1 ≤ xq := hq_rep.2.2.1
  have hxq_lt : xq < p := yCoord_lt q hp0 r q
  have hzq_nn : 1 ≤ zq := hq_rep.2.2.2
  have hzq_lt : zq < r := zCoord_lt q p hr0 q
  have hxr_nn : 1 ≤ xr := hr_rep.2.2.2
  have hxr_lt : xr < p := zCoord_lt r q hp0 r
  have hyr_nn : 1 ≤ yr := hr_rep.2.2.1
  have hyr_lt : yr < q := yCoord_lt r hq0 p r
  have hx_mod : x' ≡ x - xq - xr [ZMOD p] := by
    have hmod_n' := xCoord_modEq hpq hrp (n - q - r)
    have hmod_n := xCoord_modEq hpq hrp n
    have hdiv : (p : ℤ) ∣ ((q : ℤ) * r) * (x' - (x - xq - xr)) := by
      obtain ⟨k₁, hk₁⟩ := Int.modEq_iff_dvd.1 hmod_n'
      obtain ⟨k₂, hk₂⟩ := Int.modEq_iff_dvd.1 hmod_n
      refine ⟨k₁ - k₂ - zq * q - yr * r + 2 * (q * r), ?_⟩
      linear_combination hk₁ - hk₂ - hq_eq - hr_eq
    rw [Int.natCast_dvd] at hdiv
    have hdiv' : p ∣ (q * r) * (x' - (x - xq - xr)).natAbs := by
      simpa [Int.natAbs_mul] using hdiv
    have hp_dvd : (p : ℤ) ∣ (x' - (x - xq - xr)) := by
      rw [Int.natCast_dvd]
      exact (hpq.mul_right hrp.symm).dvd_of_dvd_mul_left hdiv'
    exact (Int.modEq_iff_dvd.2 hp_dvd).symm
  have hy_mod : y' ≡ y - yr [ZMOD q] := by
    have hmod_n' := yCoord_modEq hpq hqr (n - q - r)
    have hmod_n := yCoord_modEq hpq hqr n
    have hdiv : (q : ℤ) ∣ ((p : ℤ) * r) * (y' - (y - yr)) := by
      obtain ⟨k₁, hk₁⟩ := Int.modEq_iff_dvd.1 hmod_n'
      obtain ⟨k₂, hk₂⟩ := Int.modEq_iff_dvd.1 hmod_n
      refine ⟨k₁ - k₂ - 1 - xr * r + p * r, ?_⟩
      linear_combination hk₁ - hk₂ - hr_eq
    rw [Int.natCast_dvd] at hdiv
    have hdiv' : q ∣ (p * r) * (y' - (y - yr)).natAbs := by
      simpa [Int.natAbs_mul] using hdiv
    have hq_dvd : (q : ℤ) ∣ (y' - (y - yr)) := by
      rw [Int.natCast_dvd]
      exact (hpq.symm.mul_right hqr).dvd_of_dvd_mul_left hdiv'
    exact (Int.modEq_iff_dvd.2 hq_dvd).symm
  have hz_mod : z' ≡ z - zq [ZMOD r] := by
    have hmod_n' := zCoord_modEq hqr hrp (n - q - r)
    have hmod_n := zCoord_modEq hqr hrp n
    have hdiv : (r : ℤ) ∣ ((p : ℤ) * q) * (z' - (z - zq)) := by
      obtain ⟨k₁, hk₁⟩ := Int.modEq_iff_dvd.1 hmod_n'
      obtain ⟨k₂, hk₂⟩ := Int.modEq_iff_dvd.1 hmod_n
      refine ⟨k₁ - k₂ - 1 - xq * q + p * q, ?_⟩
      linear_combination hk₁ - hk₂ - hq_eq
    rw [Int.natCast_dvd] at hdiv
    have hdiv' : r ∣ (p * q) * (z' - (z - zq)).natAbs := by
      simpa [Int.natAbs_mul] using hdiv
    have hr_dvd : (r : ℤ) ∣ (z' - (z - zq)) := by
      rw [Int.natCast_dvd]
      exact (hrp.mul_right hqr.symm).dvd_of_dvd_mul_left hdiv'
    exact (Int.modEq_iff_dvd.2 hr_dvd).symm
  obtain ⟨cx, hcx⟩ := Int.modEq_iff_dvd.1 hx_mod.symm
  obtain ⟨cy, hcy⟩ := Int.modEq_iff_dvd.1 hy_mod.symm
  obtain ⟨cz, hcz⟩ := Int.modEq_iff_dvd.1 hz_mod.symm
  have hx'_eq : x' = x - xq - xr + cx * p := by linarith only [hcx]
  have hy'_eq : y' = y - yr + cy * q := by linarith only [hcy]
  have hz'_eq : z' = z - zq + cz * r := by linarith only [hcz]
  have hp0z : (0 : ℤ) ≤ p := by positivity
  have hq0z : (0 : ℤ) ≤ q := by positivity
  have hr0z : (0 : ℤ) ≤ r := by positivity
  have hcx_range : cx = 0 ∨ cx = 1 ∨ cx = 2 := by
    have hlo : -(p : ℤ) < cx * p := by linarith only [hx_lt, hx'_nn, hxq_nn, hxr_nn, hx'_eq]
    have hhi : cx * p < 3 * (p : ℤ) := by linarith only [hx_nn, hx'_lt, hxq_lt, hxr_lt, hx'_eq]
    have hgt : -1 < cx := by
      by_contra hle
      have hm := mul_le_mul_of_nonneg_right (by omega : cx ≤ -1) hp0z
      linarith only [hlo, hm]
    have hlt : cx < 3 := by
      by_contra hge
      have hm := mul_le_mul_of_nonneg_right (by omega : (3 : ℤ) ≤ cx) hp0z
      linarith only [hhi, hm]
    omega
  have hcy_range : cy = 0 ∨ cy = 1 := by
    have hlo : -(q : ℤ) < cy * q := by linarith only [hy_lt, hy'_nn, hyr_nn, hy'_eq]
    have hhi : cy * q < 2 * (q : ℤ) := by linarith only [hy_nn, hy'_lt, hyr_lt, hy'_eq]
    have hgt : -1 < cy := by
      by_contra hle
      have hm := mul_le_mul_of_nonneg_right (by omega : cy ≤ -1) hq0z
      linarith only [hlo, hm]
    have hlt : cy < 2 := by
      by_contra hge
      have hm := mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ cy) hq0z
      linarith only [hhi, hm]
    omega
  have hcz_range : cz = 0 ∨ cz = 1 := by
    have hlo : -(r : ℤ) < cz * r := by linarith only [hz_lt, hz'_nn, hzq_nn, hz'_eq]
    have hhi : cz * r < 2 * (r : ℤ) := by linarith only [hz_nn, hz'_lt, hzq_lt, hz'_eq]
    have hgt : -1 < cz := by
      by_contra hle
      have hm := mul_le_mul_of_nonneg_right (by omega : cz ≤ -1) hr0z
      linarith only [hlo, hm]
    have hlt : cz < 2 := by
      by_contra hge
      have hm := mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ cz) hr0z
      linarith only [hhi, hm]
    omega
  have hsum_c : cx + cy + cz = 2 := by
    have hcomb : (cx + cy + cz - 2) * ((p : ℤ) * q * r) = 0 := by
      linear_combination (hn_eq - hnqr_eq - hq_eq - hr_eq) -
        (q * r) * hx'_eq - (p * r) * hy'_eq - (p * q) * hz'_eq
    have hpqr_ne : ((p : ℤ) * q * r) ≠ 0 := by positivity
    have h0 := (mul_eq_zero.1 hcomb).resolve_right hpqr_ne
    linarith only [h0]
  have hq0_imp : chi p q r (n - q) = 0 → chi p q r (n - r) = 1 ∧ x < xr ∧ yr ≤ y := by
    intro hq0_eq
    have hnot_ge : ¬ (xq ≤ x ∧ zq ≤ z) := by
      rintro ⟨hx_ge, hz_ge⟩
      have hx_le : xq * (q * r) ≤ x * (q * r) :=
        mul_le_mul_of_nonneg_right hx_ge (by positivity)
      have hz_le : zq * (p * q) ≤ z * (p * q) :=
        mul_le_mul_of_nonneg_right hz_ge (by positivity)
      have hy_nn' : 0 ≤ y * (p * r) := mul_nonneg hy_nn (by positivity)
      linarith only [hx_le, hz_le, hy_nn', hn_eq, hq_eq, hq0, hn]
    have hcases : (x < xq ∧ zq ≤ z) ∨ (xq ≤ x ∧ z < zq) ∨ (x < xq ∧ z < zq) := by omega
    rcases hcases with ⟨hx_lt', hz_ge⟩ | ⟨hx_ge, hz_lt'⟩ | ⟨hx_lt', hz_lt'⟩
    · have hrepr : n - q = (x - xq + p) * (q * r) + y * (p * r) + (z - zq) * (p * q) +
          (0 : ℤ) * (p * q * r) := by
        linear_combination hn_eq - hq_eq
      have hu := crt_unique hp0 hq0 hr0 hpq hqr hrp
        (by omega) (by omega) hy_nn hy_lt (by omega) (by omega) hrepr
      have : chi p q r (n - q) = 1 := (chi_eq_one_iff p q r (n - q)).2 hu.2.2.2.symm
      omega
    · have hrepr : n - q = (x - xq) * (q * r) + y * (p * r) + (z - zq + r) * (p * q) +
          (0 : ℤ) * (p * q * r) := by
        linear_combination hn_eq - hq_eq
      have hu := crt_unique hp0 hq0 hr0 hpq hqr hrp
        (by omega) (by omega) hy_nn hy_lt (by omega) (by omega) hrepr
      have : chi p q r (n - q) = 1 := (chi_eq_one_iff p q r (n - q)).2 hu.2.2.2.symm
      omega
    · have htuple : cx = 1 ∧ cy = 0 ∧ cz = 1 := by
        rcases hcx_range with rfl | rfl | rfl <;>
          rcases hcy_range with rfl | rfl <;>
          rcases hcz_range with rfl | rfl <;>
          simp only [zero_mul, one_mul, add_zero] at hx'_eq hy'_eq hz'_eq hsum_c <;>
          omega
      have hyr_le : yr ≤ y := by
        rw [htuple.2.1, zero_mul, add_zero] at hy'_eq
        omega
      have hx_lt_xr : x < xr := by
        by_contra hge
        have hnr_eq : n - r = (x - xr) * (q * r) + (y - yr) * (p * r) + z * (p * q) +
            (p * q * r : ℤ) := by
          linear_combination hn_eq - hr_eq
        have h1' : 0 ≤ (x - xr) * (q * r) := mul_nonneg (by omega) (by positivity)
        have h2' : 0 ≤ (y - yr) * (p * r) := mul_nonneg (by omega) (by positivity)
        have h3' : 0 ≤ z * (p * q) := mul_nonneg hz_nn (by positivity)
        linarith only [hnr_eq, h1', h2', h3', hn, hr0]
      have hrepr : n - r = (x - xr + p) * (q * r) + (y - yr) * (p * r) + z * (p * q) +
          (0 : ℤ) * (p * q * r) := by
        linear_combination hn_eq - hr_eq
      have hu := crt_unique hp0 hq0 hr0 hpq hqr hrp
        (by omega) (by omega) (by omega) (by omega) hz_nn hz_lt hrepr
      exact ⟨(chi_eq_one_iff p q r (n - r)).2 hu.2.2.2.symm, hx_lt_xr, hyr_le⟩
  refine ⟨?_, fun h ↦ (hq0_imp h).2⟩
  rcases chi_zero_or_one p q r (n - q) with hq0' | hq1'
  · exact Or.inr (hq0_imp hq0').1
  · exact Or.inl hq1'

private theorem chi_pair_face {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {n : ℤ} (hn : n < p * q * r)
    (h1 : chi p q r (n - p - q) = 1) (h2 : chi p q r (n - q - r) = 1)
    (h0 : chi p q r (n - q) = 0) :
    chi p q r (n - p - q - r) = 1 ∧
      yCoord p q r (n - p - q) < yCoord r q p r ∧
      xCoord p q r (n - p - q) = xCoord p q r (n - q - r) + zCoord r q p r := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hp_rep := chi_basis_p hp hq hr hpq hqr hrp
  have hr_rep := chi_basis_p hr hq hp hqr.symm hpq.symm hrp.symm
  let u := n - p - q
  let v := n - q - r
  have hdu := (chi_eq_one_iff p q r u).1 h1
  have hdv := (chi_eq_one_iff p q r v).1 h2
  have hu_eq := crt_decomp hpq hqr hrp u
  rw [hdu, zero_mul, add_zero] at hu_eq
  have hv_eq := crt_decomp hpq hqr hrp v
  rw [hdv, zero_mul, add_zero] at hv_eq
  let x₁ := xCoord p q r u
  let y₁ := yCoord p q r u
  let z₁ := zCoord p q r u
  let x₂ := xCoord p q r v
  let y₂ := yCoord p q r v
  let z₂ := zCoord p q r v
  let yp := yCoord p q r p
  let zp := zCoord p q r p
  let xr := zCoord r q p r
  let yr := yCoord r q p r
  have hp_eq : (p : ℤ) = yp * (p * r) + zp * (p * q) - (p * q * r : ℤ) := hp_rep.1
  have hr_eq : (r : ℤ) = xr * (q * r) + yr * (p * r) - (p * q * r : ℤ) := by
    linear_combination hr_rep.1
  have hx1_lt : x₁ < p := xCoord_lt hp0 q r u
  have hx1_nn : 0 ≤ x₁ := xCoord_nonneg hp0 q r u
  have hy1_lt : y₁ < q := yCoord_lt p hq0 r u
  have hy1_nn : 0 ≤ y₁ := yCoord_nonneg p hq0 r u
  have hz1_lt : z₁ < r := zCoord_lt p q hr0 u
  have hz1_nn : 0 ≤ z₁ := zCoord_nonneg p q hr0 u
  have hx2_lt : x₂ < p := xCoord_lt hp0 q r v
  have hx2_nn : 0 ≤ x₂ := xCoord_nonneg hp0 q r v
  have hy2_lt : y₂ < q := yCoord_lt p hq0 r v
  have hy2_nn : 0 ≤ y₂ := yCoord_nonneg p hq0 r v
  have hz2_lt : z₂ < r := zCoord_lt p q hr0 v
  have hz2_nn : 0 ≤ z₂ := zCoord_nonneg p q hr0 v
  have hyp_lt : yp < q := yCoord_lt p hq0 r p
  have hyp_nn : 1 ≤ yp := hp_rep.2.2.1
  have hzp_lt : zp < r := zCoord_lt p q hr0 p
  have hzp_nn : 1 ≤ zp := hp_rep.2.2.2
  have hxr_lt : xr < p := zCoord_lt r q hp0 r
  have hxr_nn : 1 ≤ xr := hr_rep.2.2.2
  have hyr_lt : yr < q := yCoord_lt r hq0 p r
  have hyr_nn : 1 ≤ yr := hr_rep.2.2.1
  have hnq_lt : n - q < p * q * r := by omega
  have hnq_eq1 : n - q = x₁ * (q * r) + (y₁ + yp) * (p * r) + (z₁ + zp) * (p * q) -
      (p * q * r : ℤ) := by
    have : n - q = u + p := by simp [u]; ring
    linear_combination this + hu_eq + hp_eq
  have hnq_eq2 : n - q = (x₂ + xr) * (q * r) + (y₂ + yr) * (p * r) + z₂ * (p * q) -
      (p * q * r : ℤ) := by
    have : n - q = v + r := by simp [v]
    linear_combination this + hv_eq + hr_eq
  have h_not_up1 : ¬ (q ≤ y₁ + yp ∧ z₁ + zp < r) := by
    rintro ⟨hyq, hzr⟩
    have hrepr : n - q = x₁ * (q * r) + (y₁ + yp - q) * (p * r) + (z₁ + zp) * (p * q) +
        (0 : ℤ) * (p * q * r) := by
      linear_combination hnq_eq1
    have hu_crt := crt_unique hp0 hq0 hr0 hpq hqr hrp
      hx1_nn hx1_lt (by omega) (by omega) (by omega) hzr hrepr
    have : chi p q r (n - q) = 1 := (chi_eq_one_iff p q r (n - q)).2 hu_crt.2.2.2.symm
    omega
  have h_not_up2 : ¬ (y₁ + yp < q ∧ r ≤ z₁ + zp) := by
    rintro ⟨hyq, hzr⟩
    have hrepr : n - q = x₁ * (q * r) + (y₁ + yp) * (p * r) + (z₁ + zp - r) * (p * q) +
        (0 : ℤ) * (p * q * r) := by
      linear_combination hnq_eq1
    have hu_crt := crt_unique hp0 hq0 hr0 hpq hqr hrp
      hx1_nn hx1_lt (by omega) hyq (by omega) (by omega) hrepr
    have : chi p q r (n - q) = 1 := (chi_eq_one_iff p q r (n - q)).2 hu_crt.2.2.2.symm
    omega
  have h_not_up3 : ¬ (q ≤ y₁ + yp ∧ r ≤ z₁ + zp) := by
    rintro ⟨hyq, hzr⟩
    have hx_nn' : 0 ≤ x₁ * (q * r) := mul_nonneg hx1_nn (by positivity)
    have hy_nn' : 0 ≤ (y₁ + yp - q) * (p * r) := mul_nonneg (by omega) (by positivity)
    have hz_nn' : 0 ≤ (z₁ + zp - r) * (p * q) := mul_nonneg (by omega) (by positivity)
    linarith only [hx_nn', hy_nn', hz_nn', hnq_eq1, hnq_lt]
  have hy1p_lt : y₁ + yp < q := by omega
  have hz1p_lt : z₁ + zp < r := by omega
  have h_not_vr1 : ¬ (p ≤ x₂ + xr ∧ y₂ + yr < q) := by
    rintro ⟨hxp, hyq⟩
    have hrepr : n - q = (x₂ + xr - p) * (q * r) + (y₂ + yr) * (p * r) + z₂ * (p * q) +
        (0 : ℤ) * (p * q * r) := by
      linear_combination hnq_eq2
    have hu_crt := crt_unique hp0 hq0 hr0 hpq hqr hrp
      (by omega) (by omega) (by omega) hyq hz2_nn hz2_lt hrepr
    have : chi p q r (n - q) = 1 := (chi_eq_one_iff p q r (n - q)).2 hu_crt.2.2.2.symm
    omega
  have h_not_vr2 : ¬ (x₂ + xr < p ∧ q ≤ y₂ + yr) := by
    rintro ⟨hxp, hyq⟩
    have hrepr : n - q = (x₂ + xr) * (q * r) + (y₂ + yr - q) * (p * r) + z₂ * (p * q) +
        (0 : ℤ) * (p * q * r) := by
      linear_combination hnq_eq2
    have hu_crt := crt_unique hp0 hq0 hr0 hpq hqr hrp
      (by omega) hxp (by omega) (by omega) hz2_nn hz2_lt hrepr
    have : chi p q r (n - q) = 1 := (chi_eq_one_iff p q r (n - q)).2 hu_crt.2.2.2.symm
    omega
  have h_not_vr3 : ¬ (p ≤ x₂ + xr ∧ q ≤ y₂ + yr) := by
    rintro ⟨hxp, hyq⟩
    have hx_nn' : 0 ≤ (x₂ + xr - p) * (q * r) := mul_nonneg (by omega) (by positivity)
    have hy_nn' : 0 ≤ (y₂ + yr - q) * (p * r) := mul_nonneg (by omega) (by positivity)
    have hz_nn' : 0 ≤ z₂ * (p * q) := mul_nonneg hz2_nn (by positivity)
    linarith only [hx_nn', hy_nn', hz_nn', hnq_eq2, hnq_lt]
  have hx2r_lt : x₂ + xr < p := by omega
  have hy2r_lt : y₂ + yr < q := by omega
  have hc1 := crt_unique hp0 hq0 hr0 hpq hqr hrp
    hx1_nn hx1_lt (by omega) hy1p_lt (by omega) hz1p_lt (d := -1)
    (n := n - q) (by linear_combination hnq_eq1)
  have hc2 := crt_unique hp0 hq0 hr0 hpq hqr hrp
    (by omega) hx2r_lt (by omega) hy2r_lt hz2_nn hz2_lt (d := -1)
    (n := n - q) (by linear_combination hnq_eq2)
  have hx_eq : x₁ = x₂ + xr := by linarith only [hc1.1, hc2.1]
  have hy1_lt_yr : y₁ < yr := by
    by_contra hge
    have hy_ge : yr ≤ y₁ := not_lt.1 hge
    have hur_lt : u - r < p * q * r := by simp [u]; omega
    have hx_nn' : 0 ≤ (x₁ - xr) * (q * r) := mul_nonneg (by omega) (by positivity)
    have hy_nn' : 0 ≤ (y₁ - yr) * (p * r) := mul_nonneg (by omega) (by positivity)
    have hz_nn' : 0 ≤ z₁ * (p * q) := mul_nonneg hz1_nn (by positivity)
    have hur_eq : u - r = (x₁ - xr) * (q * r) + (y₁ - yr) * (p * r) + z₁ * (p * q) +
        (p * q * r : ℤ) := by
      linear_combination hu_eq - hr_eq
    linarith only [hx_nn', hy_nn', hz_nn', hur_eq, hur_lt]
  have hur_repr : n - p - q - r =
      (x₁ - xr) * (q * r) + (y₁ - yr + q) * (p * r) + z₁ * (p * q) +
        (0 : ℤ) * (p * q * r) := by
    have : n - p - q - r = u - r := by simp [u]
    linear_combination this + hu_eq - hr_eq
  have hu_all := crt_unique hp0 hq0 hr0 hpq hqr hrp
    (by omega) (by omega) (by omega) (by omega) hz1_nn hz1_lt hur_repr
  have hchi_all : chi p q r (n - p - q - r) = 1 :=
    (chi_eq_one_iff p q r (n - p - q - r)).2 hu_all.2.2.2.symm
  exact ⟨hchi_all, hy1_lt_yr, hx_eq⟩

private theorem xCoord_swap_left {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (n : ℤ) :
    xCoord q p r n = yCoord p q r n := by
  have hdec := crt_decomp hpq hqr hrp n
  have hswap : n = yCoord p q r n * (p * r) + xCoord p q r n * (q * r) +
      zCoord p q r n * (q * p) + deltaCoord p q r n * (q * p * r) := by
    linarith only [hdec]
  have hu := crt_unique hq hp hr hpq.symm hrp.symm hqr.symm
    (yCoord_nonneg p hq r n) (yCoord_lt p hq r n)
    (xCoord_nonneg hp q r n) (xCoord_lt hp q r n)
    (zCoord_nonneg p q hr n) (zCoord_lt p q hr n) hswap
  exact hu.1.symm

private theorem zCoord_swap_right {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (n : ℤ) :
    zCoord p r q n = yCoord p q r n := by
  have hdec := crt_decomp hpq hqr hrp n
  have hswap : n = xCoord p q r n * (r * q) + zCoord p q r n * (p * q) +
      yCoord p q r n * (p * r) + deltaCoord p q r n * (p * r * q) := by
    linarith only [hdec]
  have hu := crt_unique hp hr hq hrp.symm hqr.symm hpq.symm
    (xCoord_nonneg hp q r n) (xCoord_lt hp q r n)
    (zCoord_nonneg p q hr n) (zCoord_lt p q hr n)
    (yCoord_nonneg p hq r n) (yCoord_lt p hq r n) hswap
  exact hu.2.2.1.symm

private theorem chi_not_both_zero {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {n : ℤ} (hn : n < p * q * r)
    (h0 : chi p q r n = 1) (hqr1 : chi p q r (n - q - r) = 1)
    (hpr1 : chi p q r (n - p - r) = 1) :
    chi p q r (n - p) = 1 ∨ chi p q r (n - q) = 1 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  rcases chi_zero_or_one p q r (n - p) with hp_z | hp_o
  · rcases chi_zero_or_one p q r (n - q) with hq_z | hq_o
    · exfalso
      have h1 := (chi_pair_diag hp hq hr hpq hqr hrp hn h0 hqr1).2 hq_z
      have h0s : chi q p r n = 1 := by rwa [← chi_swap_left hp0 hq0 hr0 hpq hqr hrp]
      have hprs : chi q p r (n - p - r) = 1 := by
        rwa [← chi_swap_left hp0 hq0 hr0 hpq hqr hrp]
      have hps : chi q p r (n - p) = 0 := by
        rwa [← chi_swap_left hp0 hq0 hr0 hpq hqr hrp]
      have h2 := (chi_pair_diag hq hp hr hpq.symm hrp.symm hqr.symm
        (by nlinarith only [hn] : n < q * p * r) h0s hprs).2 hps
      have hx : yCoord q p r n = xCoord p q r n :=
        (xCoord_swap_left hq0 hp0 hr0 hpq.symm hrp.symm hqr.symm n).symm
      have hzr : zCoord r q p r = yCoord r p q r :=
        zCoord_swap_right hr0 hp0 hq0 hrp hpq hqr r
      linarith only [h1.1, h2.2, hx, hzr]
    · exact Or.inr hq_o
  · exact Or.inl hp_o

private theorem cube_diff_le_one {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {n : ℤ} (hn : n < p * q * r) :
    (chi p q r n + chi p q r (n - p - q) + chi p q r (n - q - r) + chi p q r (n - p - r)) -
      (chi p q r (n - p) + chi p q r (n - q) + chi p q r (n - r) +
        chi p q r (n - p - q - r)) ≤ 1 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hb0 := chi_zero_or_one p q r n
  have hb1 := chi_zero_or_one p q r (n - p - q)
  have hb2 := chi_zero_or_one p q r (n - q - r)
  have hb3 := chi_zero_or_one p q r (n - p - r)
  have hc1 := chi_zero_or_one p q r (n - p)
  have hc2 := chi_zero_or_one p q r (n - q)
  have hc3 := chi_zero_or_one p q r (n - r)
  have hc4 := chi_zero_or_one p q r (n - p - q - r)
  have hpair_qr : chi p q r n = 1 → chi p q r (n - q - r) = 1 →
      chi p q r (n - q) = 1 ∨ chi p q r (n - r) = 1 :=
    fun hA hB ↦ (chi_pair_diag hp hq hr hpq hqr hrp hn hA hB).1
  have hpair_pq : chi p q r n = 1 → chi p q r (n - p - q) = 1 →
      chi p q r (n - p) = 1 ∨ chi p q r (n - q) = 1 := by
    intro hA hB
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp n,
      chi_cycle hq0 hr0 hp0 hqr hrp hpq n] at hA
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - p - q),
      chi_cycle hq0 hr0 hp0 hqr hrp hpq (n - p - q)] at hB
    have hres := (chi_pair_diag hr hp hq hrp hpq hqr
      (by nlinarith only [hn] : n < r * p * q) hA hB).1
    rw [← chi_cycle hq0 hr0 hp0 hqr hrp hpq (n - p),
      ← chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - p),
      ← chi_cycle hq0 hr0 hp0 hqr hrp hpq (n - q),
      ← chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - q)] at hres
    exact hres
  have hpair_pr : chi p q r n = 1 → chi p q r (n - p - r) = 1 →
      chi p q r (n - p) = 1 ∨ chi p q r (n - r) = 1 := by
    intro hA hB
    rw [chi_swap_left hp0 hq0 hr0 hpq hqr hrp n] at hA
    rw [chi_swap_left hp0 hq0 hr0 hpq hqr hrp (n - p - r)] at hB
    have hres := (chi_pair_diag hq hp hr hpq.symm hrp.symm hqr.symm
      (by nlinarith only [hn] : n < q * p * r) hA hB).1
    rw [← chi_swap_left hp0 hq0 hr0 hpq hqr hrp (n - p),
      ← chi_swap_left hp0 hq0 hr0 hpq hqr hrp (n - r)] at hres
    exact hres
  have hnot_pq : chi p q r n = 1 → chi p q r (n - q - r) = 1 → chi p q r (n - p - r) = 1 →
      chi p q r (n - p) = 1 ∨ chi p q r (n - q) = 1 :=
    chi_not_both_zero hp hq hr hpq hqr hrp hn
  have hnot_qr : chi p q r n = 1 → chi p q r (n - p - r) = 1 → chi p q r (n - p - q) = 1 →
      chi p q r (n - q) = 1 ∨ chi p q r (n - r) = 1 := by
    intro h0 hpr1 hpq1
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp n] at h0
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - p - r),
      show n - p - r = n - r - p by ring] at hpr1
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - p - q),
      show n - p - q = n - q - p by ring] at hpq1
    have hres := chi_not_both_zero hq hr hp hqr hrp hpq
      (by nlinarith only [hn] : n < q * r * p) h0 hpr1 hpq1
    rw [← chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - q),
      ← chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - r)] at hres
    exact hres
  have hnot_pr : chi p q r n = 1 → chi p q r (n - p - q) = 1 → chi p q r (n - q - r) = 1 →
      chi p q r (n - r) = 1 ∨ chi p q r (n - p) = 1 := by
    intro h0 hpq1 hqr1
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp n,
      chi_cycle hq0 hr0 hp0 hqr hrp hpq n] at h0
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - p - q),
      chi_cycle hq0 hr0 hp0 hqr hrp hpq (n - p - q)] at hpq1
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - q - r),
      chi_cycle hq0 hr0 hp0 hqr hrp hpq (n - q - r),
      show n - q - r = n - r - q by ring] at hqr1
    have hres := chi_not_both_zero hr hp hq hrp hpq hqr
      (by nlinarith only [hn] : n < r * p * q) h0 hpq1 hqr1
    rw [← chi_cycle hq0 hr0 hp0 hqr hrp hpq (n - r),
      ← chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - r),
      ← chi_cycle hq0 hr0 hp0 hqr hrp hpq (n - p),
      ← chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - p)] at hres
    exact hres
  have hface_q : chi p q r (n - p - q) = 1 → chi p q r (n - q - r) = 1 →
      chi p q r (n - q) = 0 →
      chi p q r (n - p - q - r) = 1 ∧ yCoord p q r (n - p - q) < yCoord r q p r := by
    intro ha hb hc
    have hres := chi_pair_face hp hq hr hpq hqr hrp hn ha hb hc
    exact ⟨hres.1, hres.2.1⟩
  have hface_p : chi p q r (n - p - q) = 1 → chi p q r (n - p - r) = 1 →
      chi p q r (n - p) = 0 →
      chi p q r (n - p - q - r) = 1 ∧
        yCoord p q r (n - p - q) = yCoord p q r (n - p - r) + yCoord r q p r := by
    intro ha hb hc
    rw [chi_swap_left hp0 hq0 hr0 hpq hqr hrp (n - p - q),
      show n - p - q = n - q - p by ring] at ha
    rw [chi_swap_left hp0 hq0 hr0 hpq hqr hrp (n - p - r)] at hb
    rw [chi_swap_left hp0 hq0 hr0 hpq hqr hrp (n - p)] at hc
    have hres := chi_pair_face hq hp hr hpq.symm hrp.symm hqr.symm
      (by nlinarith only [hn] : n < q * p * r) ha hb hc
    rw [show n - q - p - r = n - p - q - r by ring,
      ← chi_swap_left hp0 hq0 hr0 hpq hqr hrp (n - p - q - r)] at hres
    have hx1 : xCoord q p r (n - q - p) = yCoord p q r (n - p - q) := by
      rw [show n - q - p = n - p - q by ring]
      exact xCoord_swap_left hp0 hq0 hr0 hpq hqr hrp _
    have hx3 : xCoord q p r (n - p - r) = yCoord p q r (n - p - r) :=
      xCoord_swap_left hp0 hq0 hr0 hpq hqr hrp _
    have hzr : zCoord r p q r = yCoord r q p r :=
      zCoord_swap_right hr0 hq0 hp0 hqr.symm hpq.symm hrp.symm r
    refine ⟨hres.1, ?_⟩
    linarith only [hres.2.2, hx1, hx3, hzr]
  have hface_r : chi p q r (n - q - r) = 1 → chi p q r (n - p - r) = 1 →
      chi p q r (n - r) = 0 → chi p q r (n - p - q - r) = 1 := by
    intro ha hb hc
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - q - r)] at ha
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - p - r),
      show n - p - r = n - r - p by ring] at hb
    rw [chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - r)] at hc
    have hres := chi_pair_face hq hr hp hqr hrp hpq
      (by nlinarith only [hn] : n < q * r * p) ha hb hc
    have h4 := hres.1
    rw [show n - q - r - p = n - p - q - r by ring,
      ← chi_cycle hp0 hq0 hr0 hpq hqr hrp (n - p - q - r)] at h4
    exact h4
  have hchi01 : ∀ x : ℤ, 0 ≤ chi p q r x := fun x ↦ by
    rcases chi_zero_or_one p q r x with h | h <;> simp [h]
  have hc1_nn := hchi01 (n - p)
  have hc2_nn := hchi01 (n - q)
  have hc3_nn := hchi01 (n - r)
  have hc4_nn := hchi01 (n - p - q - r)
  rcases hb0 with hn0 | hn1
  · rcases hb1 with ha1 | ha1 <;> rcases hb2 with ha2 | ha2 <;> rcases hb3 with ha3 | ha3
    · linarith only [hn0, ha1, ha2, ha3, hc1_nn, hc2_nn, hc3_nn, hc4_nn]
    · linarith only [hn0, ha1, ha2, ha3, hc1_nn, hc2_nn, hc3_nn, hc4_nn]
    · linarith only [hn0, ha1, ha2, ha3, hc1_nn, hc2_nn, hc3_nn, hc4_nn]
    · rcases hc3 with hc3_0 | hc3_1
      · have h4 := hface_r ha2 ha3 hc3_0
        linarith only [hn0, ha1, ha2, ha3, hc1_nn, hc2_nn, hc3_0, h4]
      · linarith only [hn0, ha1, ha2, ha3, hc1_nn, hc2_nn, hc3_1, hc4_nn]
    · linarith only [hn0, ha1, ha2, ha3, hc1_nn, hc2_nn, hc3_nn, hc4_nn]
    · rcases hc1 with hc1_0 | hc1_1
      · have h4 := (hface_p ha1 ha3 hc1_0).1
        linarith only [hn0, ha1, ha2, ha3, hc1_0, hc2_nn, hc3_nn, h4]
      · linarith only [hn0, ha1, ha2, ha3, hc1_1, hc2_nn, hc3_nn, hc4_nn]
    · rcases hc2 with hc2_0 | hc2_1
      · have h4 := (hface_q ha1 ha2 hc2_0).1
        linarith only [hn0, ha1, ha2, ha3, hc1_nn, hc2_0, hc3_nn, h4]
      · linarith only [hn0, ha1, ha2, ha3, hc1_nn, hc2_1, hc3_nn, hc4_nn]
    · rcases hc2 with hc2_0 | hc2_1
      · rcases hc1 with hc1_0 | hc1_1
        · exfalso
          have hq_res := hface_q ha1 ha2 hc2_0
          have hp_res := hface_p ha1 ha3 hc1_0
          have hy_nn := yCoord_nonneg p hq0 r (n - p - r)
          linarith only [hq_res.2, hp_res.2, hy_nn]
        · have h4 := (hface_q ha1 ha2 hc2_0).1
          linarith only [hn0, ha1, ha2, ha3, hc1_1, hc2_0, hc3_nn, h4]
      · rcases hc1 with hc1_0 | hc1_1
        · have h4 := (hface_p ha1 ha3 hc1_0).1
          linarith only [hn0, ha1, ha2, ha3, hc1_0, hc2_1, hc3_nn, h4]
        · linarith only [hn0, ha1, ha2, ha3, hc1_1, hc2_1, hc3_nn, hc4_nn]
  · rcases hb1 with ha1 | ha1 <;> rcases hb2 with ha2 | ha2 <;> rcases hb3 with ha3 | ha3
    · linarith only [hn1, ha1, ha2, ha3, hc1_nn, hc2_nn, hc3_nn, hc4_nn]
    · rcases hpair_pr hn1 ha3 with h | h <;>
        linarith only [hn1, ha1, ha2, ha3, h, hc1_nn, hc2_nn, hc3_nn, hc4_nn]
    · rcases hpair_qr hn1 ha2 with h | h <;>
        linarith only [hn1, ha1, ha2, ha3, h, hc1_nn, hc2_nn, hc3_nn, hc4_nn]
    · rcases hnot_pq hn1 ha2 ha3 with hc1_1 | hc2_1
      · rcases hpair_qr hn1 ha2 with h | h <;>
          linarith only [hn1, ha1, ha2, ha3, hc1_1, h, hc2_nn, hc3_nn, hc4_nn]
      · rcases hpair_pr hn1 ha3 with h | h <;>
          linarith only [hn1, ha1, ha2, ha3, hc2_1, h, hc1_nn, hc3_nn, hc4_nn]
    · rcases hpair_pq hn1 ha1 with h | h <;>
        linarith only [hn1, ha1, ha2, ha3, h, hc1_nn, hc2_nn, hc3_nn, hc4_nn]
    · rcases hnot_qr hn1 ha3 ha1 with hc2_1 | hc3_1
      · rcases hpair_pr hn1 ha3 with h | h <;>
          linarith only [hn1, ha1, ha2, ha3, hc2_1, h, hc1_nn, hc3_nn, hc4_nn]
      · rcases hpair_pq hn1 ha1 with h | h <;>
          linarith only [hn1, ha1, ha2, ha3, hc3_1, h, hc1_nn, hc2_nn, hc4_nn]
    · rcases hnot_pr hn1 ha1 ha2 with hc3_1 | hc1_1
      · rcases hpair_pq hn1 ha1 with h | h <;>
          linarith only [hn1, ha1, ha2, ha3, hc3_1, h, hc1_nn, hc2_nn, hc4_nn]
      · rcases hpair_qr hn1 ha2 with h | h <;>
          linarith only [hn1, ha1, ha2, ha3, hc1_1, h, hc2_nn, hc3_nn, hc4_nn]
    · rcases hc1 with hc1_0 | hc1_1
      · have hc2_1 := (hnot_pq hn1 ha2 ha3).resolve_left (by omega)
        have hc3_1 := (hnot_pr hn1 ha1 ha2).resolve_right (by omega)
        have hc4_1 := (hface_p ha1 ha3 hc1_0).1
        linarith only [hn1, ha1, ha2, ha3, hc1_0, hc2_1, hc3_1, hc4_1]
      · rcases hc2 with hc2_0 | hc2_1
        · have hc3_1 := (hnot_qr hn1 ha3 ha1).resolve_left (by omega)
          have hc4_1 := (hface_q ha1 ha2 hc2_0).1
          linarith only [hn1, ha1, ha2, ha3, hc1_1, hc2_0, hc3_1, hc4_1]
        · rcases hc3 with hc3_0 | hc3_1
          · have hc4_1 := hface_r ha2 ha3 hc3_0
            linarith only [hn1, ha1, ha2, ha3, hc1_1, hc2_1, hc3_0, hc4_1]
          · linarith only [hn1, ha1, ha2, ha3, hc1_1, hc2_1, hc3_1, hc4_nn]

/-- For pairwise coprime $p, q, r \ge 2$ and $0 \le m < \varphi(T)$, successive coefficients
satisfy $a_{m+1} - a_m \le 1$. -/
theorem ieCoeff_succ_sub_ieCoeff_le_one {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℕ} (hm : m < phiTriple p q r) :
    ieCoeff p q r ((m + 1 : ℕ) : ℤ) - ieCoeff p q r (m : ℤ) ≤ 1 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  let Q := inclusionExclusionTernary p q r ℤ
  have hdeg_lt : phiTriple p q r + 1 < p * q * r := by
    rw [phiTriple_def]
    have hpq_diff : (p - 1) * (q - 1) + 2 ≤ p * q := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
      nlinarith only [hp, hq]
    have hmul1 : (p - 1) * (q - 1) * (r - 1) ≤ (p - 1) * (q - 1) * r :=
      Nat.mul_le_mul_left _ (Nat.sub_le r 1)
    have hmul2 : ((p - 1) * (q - 1) + 2) * r ≤ p * q * r :=
      Nat.mul_le_mul_right r hpq_diff
    rw [add_mul] at hmul2
    omega
  have hm1_lt : m + 1 < p * q * r := by omega
  have hm_lt : m < p * q * r := by omega
  have h1 := ieCoeff_eq_coeff_expansion hp0 hq0 hr0 hpq hqr hrp hm1_lt
  have h0 := ieCoeff_eq_coeff_expansion hp0 hq0 hr0 hpq hqr hrp hm_lt
  rw [ieCoeff_ofNat, ieCoeff_ofNat]
  have hdiff : Q.coeff (m + 1) - Q.coeff m = ((1 - X) * Q).coeff (m + 1) := by
    rw [sub_mul, one_mul, coeff_sub, coeff_X_mul]
  have hcube := inclusionExclusionTernary_cube_eq hp0 hq0 hr0 hpq hqr hrp
  have hmul1X : ((1 - X) * Q) * (X ^ (p * q * r) - 1) ^ 3 =
      ((1 - X ^ p) * (1 - X ^ q) * (1 - X ^ r) * ternaryCubeSum p q r) *
        (X ^ (p * q * r) - 1) := by
    have h1Xp : (1 - X : ℤ[X]) * geomSumPoly p = 1 - X ^ p := by
      rw [geomSumPoly_def]
      have hg := geom_sum_mul (X : ℤ[X]) p
      linear_combination -hg
    have hqr_eq : (1 - X ^ q - X ^ r + X ^ (q + r) : ℤ[X]) = (1 - X ^ q) * (1 - X ^ r) := by
      rw [pow_add]
      ring
    calc
      ((1 - X) * Q) * (X ^ (p * q * r) - 1) ^ 3
          = (1 - X) * (Q * (X ^ (p * q * r) - 1) ^ 3) := by ring
      _ = (1 - X) * (((1 - X ^ q - X ^ r + X ^ (q + r)) * geomSumPoly p *
            ternaryCubeSum p q r) * (X ^ (p * q * r) - 1)) := by rw [hcube]
      _ = ((1 - X) * geomSumPoly p * (1 - X ^ q - X ^ r + X ^ (q + r)) *
            ternaryCubeSum p q r) * (X ^ (p * q * r) - 1) := by ring
      _ = ((1 - X ^ p) * (1 - X ^ q) * (1 - X ^ r) * ternaryCubeSum p q r) *
            (X ^ (p * q * r) - 1) := by rw [h1Xp, hqr_eq]; ring
  have hlhs : (((1 - X) * Q) * (X ^ (p * q * r) - 1) ^ 3).coeff (m + 1) =
      -((1 - X) * Q).coeff (m + 1) := by
    rw [pow_succ, ← mul_assoc, coeff_mul_X_pow_sub_one hm1_lt,
      pow_two, ← mul_assoc, coeff_mul_X_pow_sub_one hm1_lt,
      coeff_mul_X_pow_sub_one hm1_lt]
    ring
  have hrhs : (((1 - X ^ p) * (1 - X ^ q) * (1 - X ^ r) * ternaryCubeSum p q r) *
      (X ^ (p * q * r) - 1)).coeff (m + 1) =
      -((1 - X ^ p) * (1 - X ^ q) * (1 - X ^ r) * ternaryCubeSum p q r).coeff (m + 1) :=
    coeff_mul_X_pow_sub_one hm1_lt
  have hcoeff_eq : ((1 - X) * Q).coeff (m + 1) =
      ((1 - X ^ p) * (1 - X ^ q) * (1 - X ^ r) * ternaryCubeSum p q r).coeff (m + 1) := by
    have h := congrArg (fun f : ℤ[X] ↦ f.coeff (m + 1)) hmul1X
    rw [hlhs, hrhs] at h
    exact neg_inj.1 h
  let n : ℕ := m + 1
  have hn_lt : n < p * q * r := hm1_lt
  have hexpand : (1 - X ^ p) * (1 - X ^ q) * (1 - X ^ r) * ternaryCubeSum p q r =
      ternaryCubeSum p q r + ternaryCubeSum p q r * X ^ (p + q) +
        ternaryCubeSum p q r * X ^ (q + r) + ternaryCubeSum p q r * X ^ (p + r) -
      ternaryCubeSum p q r * X ^ p - ternaryCubeSum p q r * X ^ q -
        ternaryCubeSum p q r * X ^ r - ternaryCubeSum p q r * X ^ (p + q + r) := by
    simp only [pow_add]
    ring
  have hsub_chi : ∀ d : ℕ,
      (if d ≤ n then (ternaryCubeSum p q r).coeff (n - d) else 0) =
        chi p q r ((n : ℤ) - d) := by
    intro d
    split_ifs with hdn
    · rw [ternaryCubeSum_coeff hp0 hq0 hr0 hpq hqr hrp (n - d), Nat.cast_sub hdn]
    · exact (chi_of_neg hp0 hq0 hr0 hpq hqr hrp (by omega)).symm
  rw [hdiff, hcoeff_eq, hexpand]
  simp only [coeff_sub, coeff_add, coeff_mul_X_pow']
  rw [ternaryCubeSum_coeff hp0 hq0 hr0 hpq hqr hrp n,
    hsub_chi (p + q), hsub_chi (q + r), hsub_chi (p + r),
    hsub_chi p, hsub_chi q, hsub_chi r, hsub_chi (p + q + r)]
  have hcast : ∀ a b : ℕ, ((n : ℤ) - ((a + b : ℕ) : ℤ)) = (n : ℤ) - a - b := fun a b ↦ by
    push_cast; ring
  have hcast3 : ((n : ℤ) - ((p + q + r : ℕ) : ℤ)) = (n : ℤ) - p - q - r := by
    push_cast; ring
  rw [hcast p q, hcast q r, hcast p r, hcast3]
  have hle := cube_diff_le_one hp hq hr hpq hqr hrp (n := (n : ℤ)) (by exact_mod_cast hn_lt)
  linarith only [hle]

/-- For pairwise coprime $p, q, r \ge 2$ and $0 \le m < \varphi(T)$, consecutive coefficients
differ by at most $1$: $\lvert a_{m+1} - a_m \rvert \le 1$. -/
theorem abs_ieCoeff_succ_sub_le_one {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℕ} (hm : m < phiTriple p q r) :
    |ieCoeff p q r ((m + 1 : ℕ) : ℤ) - ieCoeff p q r (m : ℤ)| ≤ 1 := by
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hr1 : 1 ≤ r := by omega
  have hup := ieCoeff_succ_sub_ieCoeff_le_one hp hq hr hpq hqr hrp hm
  let m' : ℕ := phiTriple p q r - 1 - m
  have hm' : m' < phiTriple p q r := by omega
  have hup' := ieCoeff_succ_sub_ieCoeff_le_one hp hq hr hpq hqr hrp hm'
  have hpal1 := ieCoeff_palindromic hp1 hq1 hr1 hpq hqr hrp
    (m := (m : ℤ)) (by positivity) (by exact_mod_cast hm.le)
  have hpal2 := ieCoeff_palindromic hp1 hq1 hr1 hpq hqr hrp
    (m := ((m + 1 : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hm)
  have heq1 : (phiTriple p q r : ℤ) - (m : ℤ) = ((m' + 1 : ℕ) : ℤ) := by omega
  have heq2 : (phiTriple p q r : ℤ) - ((m + 1 : ℕ) : ℤ) = (m' : ℤ) := by omega
  rw [heq1] at hpal1
  rw [heq2] at hpal2
  have hlo : ieCoeff p q r (m : ℤ) - ieCoeff p q r ((m + 1 : ℕ) : ℤ) ≤ 1 := by
    rw [← hpal1, ← hpal2]
    exact hup'
  exact abs_le.2 ⟨by omega, hup⟩

private theorem discrete_ivt_aux {N : ℕ} (f : ℕ → ℤ)
    (hstep : ∀ m < N, |f (m + 1) - f m| ≤ 1) :
    ∀ (d i : ℕ), i + d ≤ N → ∀ {c : ℤ}, f i ≤ c → c ≤ f (i + d) →
      ∃ k ≤ N, f k = c := by
  intro d
  induction d with
  | zero =>
    intro i hi c hlo hhi
    simp only [add_zero] at hhi
    exact ⟨i, hi, by omega⟩
  | succ d ih =>
    intro i hi c hlo hhi
    have hi1 : i + 1 ≤ N := by omega
    have hs := hstep i (by omega)
    rcases le_or_gt c (f (i + 1)) with hle | hgt
    · rw [abs_le] at hs
      have h1 : f i = c ∨ f (i + 1) = c := by omega
      rcases h1 with hfi | hfi1
      · exact ⟨i, by omega, hfi⟩
      · exact ⟨i + 1, hi1, hfi1⟩
    · have hge : f (i + 1) ≤ c := hgt.le
      rw [show i + (d + 1) = (i + 1) + d by omega] at hi hhi
      exact ih (i + 1) hi hge hhi

private theorem discrete_ivt {N : ℕ} (f : ℕ → ℤ)
    (hstep : ∀ m < N, |f (m + 1) - f m| ≤ 1)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) {c : ℤ}
    (hlo : f i ≤ c) (hhi : c ≤ f j) :
    ∃ k ≤ N, f k = c := by
  rcases le_total i j with hij | hji
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact discrete_ivt_aux f hstep d i hj hlo hhi
  · obtain ⟨d, heq⟩ := Nat.exists_eq_add_of_le hji
    have hstep' : ∀ m < N, |(-f (m + 1)) - (-f m)| ≤ 1 := fun m hm ↦ by
      have h := hstep m hm
      rw [abs_le] at h ⊢
      omega
    have hj' : j + d ≤ N := by omega
    have hlo' : -f j ≤ -c := by omega
    have hhi' : -c ≤ -f (j + d) := by rw [← heq]; omega
    obtain ⟨k, hkN, hfk⟩ := discrete_ivt_aux (fun x ↦ -f x) hstep' d j hj' hlo' hhi'
    exact ⟨k, hkN, by omega⟩

/-- **Gallot–Moree consecutive-coefficient property `(5)`** (`main.tex:147-150`):
$\mathcal{A}_T = [A^-(T), A^+(T)] \cap \mathbb{Z}$ for all pairwise coprime $p, q, r \ge 2$. -/
theorem mem_coeffSet_iff_coeffMin_le_le_coeffMax {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : 2 ≤ r) (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (c : ℤ) :
    c ∈ (inclusionExclusionTernary p q r ℤ).coeffSet ↔
      (inclusionExclusionTernary p q r ℤ).coeffMin ≤ c ∧
        c ≤ (inclusionExclusionTernary p q r ℤ).coeffMax := by
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hr1 : 1 ≤ r := by omega
  constructor
  · intro hc
    exact ⟨coeffMin_le_of_mem hc, le_coeffMax_of_mem hc⟩
  · rintro ⟨hmin, hmax⟩
    obtain ⟨m₁, hm₁_0, hm₁_le, hm₁_eq⟩ := exists_ieCoeff_eq_coeffMin hp1 hq1 hr1 hpq hqr hrp
    obtain ⟨m₂, hm₂_0, hm₂_le, hm₂_eq⟩ := exists_ieCoeff_eq_coeffMax hp1 hq1 hr1 hpq hqr hrp
    have hstep : ∀ m < phiTriple p q r,
        |ieCoeff p q r ((m + 1 : ℕ) : ℤ) - ieCoeff p q r (m : ℤ)| ≤ 1 :=
      fun m hm ↦ abs_ieCoeff_succ_sub_le_one hp hq hr hpq hqr hrp hm
    let i := m₁.toNat
    let j := m₂.toNat
    have hi_eq : (i : ℤ) = m₁ := Int.toNat_of_nonneg hm₁_0
    have hj_eq : (j : ℤ) = m₂ := Int.toNat_of_nonneg hm₂_0
    have hiN : i ≤ phiTriple p q r := by omega
    have hjN : j ≤ phiTriple p q r := by omega
    obtain ⟨k, hkN, hfk⟩ := discrete_ivt (fun m ↦ ieCoeff p q r (m : ℤ)) hstep hiN hjN
      (by simpa [hi_eq, hm₁_eq] using hmin) (by simpa [hj_eq, hm₂_eq] using hmax)
    exact (ieCoeff_mem_coeffSet_iff hp1 hq1 hr1 hpq hqr hrp).2
      ⟨(k : ℤ), Int.natCast_nonneg k, Int.ofNat_le.2 hkN, hfk⟩

end SymmetryAndConsecutive

end Papers.arxiv_2602_07727
