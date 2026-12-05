module

/-
Source paper attribution (adapted work):
* Authors: Evagoras Stylianou, Holger Boche
* Title: Bounds for Pure Disjoint (r, δ)-Quantum Locally Recoverable Codes
* Source: arXiv:2608.10922 (v1), https://arxiv.org/abs/2608.10922
* Copyright: Copyright © 2026 Evagoras Stylianou, Holger Boche. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty of any kind; see Section 5
  of the CC BY 4.0 legal code.
* Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source preprint above.
* Non-endorsement: The authors and attribution parties do not endorse this adaptation.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators

/-!
# Krawtchouk Polynomials and Blockwise Erasure Patterns

This module formalizes Section II-B (*Krawtchouk polynomials and expansion*) and the blockwise
correctable and uncorrectable erasure pattern sets $\mathcal{T}_{d,\delta}$ and
$\mathcal{T}_{d,\delta}^{\mathrm{c}}$ from Sections III and VI of `arXiv:2608.10922v1`.

## Main definitions

* `Papers.arxiv_2608_10922.krawtchouk1D`: the $q^2$-ary 1D Krawtchouk polynomial $K_i^{(n)}(k)$.
* `Papers.arxiv_2608_10922.mvKrawtchouk`: the multivariate Krawtchouk polynomial
  $K_{\boldsymbol{i}}(\boldsymbol{k}) = \prod_{\ell=1}^s K_{i_\ell}^{(N)}(k_\ell)$ on
  $\mathcal{I}_N^s = \{0, \dots, N\}^s$.
* `Papers.arxiv_2608_10922.krawtchoukCoeff`: the Krawtchouk expansion coefficient
  $f_{\boldsymbol{i}} = q^{-2sN} \sum_{\boldsymbol{k} \in \mathcal{I}_N^s}
  f(\boldsymbol{k}) K_{\boldsymbol{k}}(\boldsymbol{i})$.
* `Papers.arxiv_2608_10922.correctablePatterns`,
  `Papers.arxiv_2608_10922.uncorrectablePatterns`: the sets $\mathcal{T}_{d,\delta}$ and
  $\mathcal{T}_{d,\delta}^{\mathrm{c}}$ of blockwise erasure profiles.

## Main theorems

* `Papers.arxiv_2608_10922.sum_krawtchouk_mul_krawtchouk`,
  `Papers.arxiv_2608_10922.sum_krawtchouk1D_mul`: discrete orthogonality
  $\sum_{j=0}^n K_i^{(n)}(j) K_j^{(n)}(m) = q^{2n} \delta_{im}$.
* `Papers.arxiv_2608_10922.sum_mvKrawtchouk_mul`: multivariate discrete orthogonality
  $\sum_{\boldsymbol{k} \in \mathcal{I}_N^s} K_{\boldsymbol{i}}(\boldsymbol{k})
  K_{\boldsymbol{k}}(\boldsymbol{m}) = q^{2sN} \delta_{\boldsymbol{i},\boldsymbol{m}}$.
* `Papers.arxiv_2608_10922.krawtchouk_expansion`,
  `Papers.arxiv_2608_10922.krawtchouk_expansion_unique`: Equation (2)
  establishing existence and uniqueness of the multivariate Krawtchouk expansion
  $f(\boldsymbol{k}) = \sum_{\boldsymbol{i} \in \mathcal{I}_N^s}
  f_{\boldsymbol{i}} K_{\boldsymbol{i}}(\boldsymbol{k})$.
* `Papers.arxiv_2608_10922.mem_correctablePatterns_iff`,
  `Papers.arxiv_2608_10922.mem_uncorrectablePatterns_iff`: equivalence between the existential
  block-subset definition of $\mathcal{T}_{d,\delta}$ and the threshold sum characterization
  $\sum_{j : i_j \ge \delta} i_j \le d - 1$.
-/

public section
noncomputable section

namespace TauCeti

/-- The $Q$-ary 1D Krawtchouk polynomial $K_i^{(n)}(k)$ over $\mathbb{Z}$. -/
def krawtchouk (Q n i k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i + 1),
    (-1 : ℤ) ^ j * ((Q : ℤ) - 1) ^ (i - j) * (k.choose j : ℤ) *
      ((n - k).choose (i - j) : ℤ)

theorem krawtchouk_def (Q n i k : ℕ) :
    krawtchouk Q n i k =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ j * ((Q : ℤ) - 1) ^ (i - j) * (k.choose j : ℤ) *
          ((n - k).choose (i - j) : ℤ) := by rfl

@[simp]
theorem krawtchouk_zero (Q n k : ℕ) : krawtchouk Q n 0 k = 1 := by
  simp [krawtchouk]

theorem coeff_C_add_C_mul_X_pow {R : Type*} [CommRing R] (a b : R) (n k : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ n).coeff k =
      a ^ (n - k) * b ^ k * (n.choose k : R) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm (j : ℕ) :
      ((Polynomial.C b * Polynomial.X) ^ j * Polynomial.C a ^ (n - j) *
          (n.choose j : Polynomial R)).coeff k =
        a ^ (n - j) * b ^ j * (n.choose j : R) * if j = k then 1 else 0 := by
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
      show (n.choose j : Polynomial R) = Polynomial.C (n.choose j : R) by simp]
    rw [show Polynomial.C (b ^ j) * Polynomial.X ^ j * Polynomial.C (a ^ (n - j)) *
          Polynomial.C (n.choose j : R) =
        Polynomial.C (a ^ (n - j) * b ^ j * (n.choose j : R)) * Polynomial.X ^ j by
      simp only [map_mul]; ring]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : j = k <;> simp [h, Ne.symm]
  simp_rw [hterm]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [Finset.sum_eq_zero]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hk)]
    · intro j hj
      have hne : j ≠ k := by
        rw [Finset.mem_range] at hj
        omega
      simp [hne]

theorem coeff_krawtchouk_generating (Q n j i : ℕ) :
    ((1 + ((Q : Polynomial ℤ) - 1) * Polynomial.X) ^ (n - j) *
        (1 - Polynomial.X) ^ j).coeff i =
      krawtchouk Q n i j := by
  have h1 : (1 + ((Q : Polynomial ℤ) - 1) * Polynomial.X) =
      Polynomial.C 1 + Polynomial.C ((Q : ℤ) - 1) * Polynomial.X := by simp
  have h2 : (1 - Polynomial.X : Polynomial ℤ) =
      Polynomial.C 1 + Polynomial.C (-1 : ℤ) * Polynomial.X := by
    simp [sub_eq_add_neg]
  rw [h1, h2, Polynomial.coeff_mul, krawtchouk_def]
  refine Finset.sum_bij' (fun p _ ↦ p.2) (fun a _ ↦ (i - a, a))
    (fun p hp ↦ ?_) (fun a ha ↦ ?_) (fun p hp ↦ ?_) (fun a _ ↦ rfl) (fun p hp ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hp
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_range] at ha
    exact Finset.mem_antidiagonal.mpr (by omega)
  · rw [Finset.mem_antidiagonal] at hp
    exact Prod.ext (by omega) rfl
  · rw [Finset.mem_antidiagonal] at hp
    rw [coeff_C_add_C_mul_X_pow, coeff_C_add_C_mul_X_pow,
      show p.1 = i - p.2 by omega]
    simp only [one_pow, one_mul]
    ring

end TauCeti

namespace Papers.arxiv_2608_10922

open Finset Polynomial

/-! ### 1. Homogeneous generating identity, discrete orthogonality, and binomial transform -/

/-- Homogeneous two-variable generating identity for `TauCeti.krawtchouk`: for any elements
`A, B` in a commutative ring `R` and any `m ≤ n`,
`∑ j ∈ range (n + 1), krawtchouk Q n j m * A ^ (n - j) * B ^ j =
  (A + (Q - 1) * B) ^ (n - m) * (A - B) ^ m`. -/
theorem sum_krawtchouk_mul_pow_sub_mul_pow {R : Type*} [CommRing R] (Q n m : ℕ) (hm : m ≤ n)
    (A B : R) :
    ∑ j ∈ range (n + 1),
        (TauCeti.krawtchouk Q n j m : R) * A ^ (n - j) * B ^ j =
      (A + (Q - 1 : R) * B) ^ (n - m) * (A - B) ^ m := by
  let f (a b : ℕ) : R :=
    (-1 : R) ^ a * (Q - 1 : R) ^ b * (m.choose a : R) *
      ((n - m).choose b : R) * A ^ (n - (a + b)) * B ^ (a + b)
  have hL :
      ∑ j ∈ range (n + 1), (TauCeti.krawtchouk Q n j m : R) * A ^ (n - j) * B ^ j =
        ∑ p ∈ ((range (n + 1)).sigma (fun j ↦ range (j + 1))).filter
          (fun p ↦ p.2 < m + 1 ∧ p.1 - p.2 < n - m + 1),
          f p.2 (p.1 - p.2) := by
    rw [sum_filter_of_ne]
    · rw [sum_sigma]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.krawtchouk_def, Int.cast_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun a ha ↦ ?_
      simp only [mem_range] at ha
      have hsub : a + (j - a) = j := by omega
      dsimp [f]
      rw [hsub]
      push_cast
      ring
    · intro p _ hne
      by_cases ha : p.2 < m + 1
      · refine ⟨ha, ?_⟩
        by_contra hb
        have hch : (n - m).choose (p.1 - p.2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        exact hne (by dsimp [f]; simp [hch])
      · have hch : m.choose p.2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        exact (hne (by dsimp [f]; simp [hch])).elim
  have hR :
      (A + (Q - 1 : R) * B) ^ (n - m) * (A - B) ^ m =
        ∑ ab ∈ range (m + 1) ×ˢ range (n - m + 1), f ab.1 ab.2 := by
    rw [show A - B = -B + A by ring, add_comm A ((Q - 1 : R) * B),
      add_pow ((Q - 1 : R) * B) A (n - m), add_pow (-B) A m, mul_comm, sum_mul_sum,
      ← sum_product']
    refine sum_congr rfl fun ab hab ↦ ?_
    simp only [mem_product, mem_range] at hab
    have hab_sub : m - ab.1 + (n - m - ab.2) = n - (ab.1 + ab.2) := by omega
    rw [neg_eq_neg_one_mul B, mul_pow, mul_pow]
    dsimp [f]
    calc (-1 : R) ^ ab.1 * B ^ ab.1 * A ^ (m - ab.1) * (m.choose ab.1 : R) *
          ((Q - 1 : R) ^ ab.2 * B ^ ab.2 * A ^ (n - m - ab.2) * ((n - m).choose ab.2 : R))
        = (-1 : R) ^ ab.1 * (Q - 1 : R) ^ ab.2 * (m.choose ab.1 : R) *
            ((n - m).choose ab.2 : R) *
            (A ^ (m - ab.1) * A ^ (n - m - ab.2)) * (B ^ ab.1 * B ^ ab.2) := by ring
      _ = (-1 : R) ^ ab.1 * (Q - 1 : R) ^ ab.2 * (m.choose ab.1 : R) *
            ((n - m).choose ab.2 : R) *
            A ^ (n - (ab.1 + ab.2)) * B ^ (ab.1 + ab.2) := by
          rw [← pow_add, ← pow_add, hab_sub]
  rw [hL, hR]
  symm
  refine sum_bij' (fun ab _ ↦ ⟨ab.1 + ab.2, ab.1⟩) (fun p _ ↦ (p.2, p.1 - p.2))
    (fun ab hab ↦ ?_) (fun p hp ↦ ?_) (fun ab _ ↦ ?_) (fun ⟨j, a⟩ hp ↦ ?_) (fun ab _ ↦ ?_)
  · simp only [mem_product, mem_range] at hab
    simp only [mem_filter, mem_sigma, mem_range]
    omega
  · simp only [mem_filter, mem_sigma, mem_range] at hp
    simp only [mem_product, mem_range]
    exact ⟨hp.2.1, hp.2.2⟩
  · exact Prod.ext rfl (by dsimp; omega)
  · rw [mem_filter, mem_sigma] at hp
    dsimp at hp
    simp only [mem_range] at hp
    exact Sigma.ext (by dsimp; omega) HEq.rfl
  · dsimp
    rw [Nat.add_sub_cancel_left]

/-- **Discrete orthogonality of 1D Krawtchouk polynomials** over `ℤ`:
for any alphabet size `Q` and `m ≤ n`,
`∑ j ∈ range (n + 1), krawtchouk Q n i j * krawtchouk Q n j m = Q ^ n * δ_{i, m}`. -/
theorem sum_krawtchouk_mul_krawtchouk (Q n i m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ range (n + 1),
        TauCeti.krawtchouk Q n i j * TauCeti.krawtchouk Q n j m =
      if i = m then (Q : ℤ) ^ n else 0 := by
  let A : Polynomial ℤ := 1 + (Q - 1 : Polynomial ℤ) * X
  let B : Polynomial ℤ := 1 - X
  have hgen :=
    congrArg (fun p : Polynomial ℤ ↦ p.coeff i)
      (sum_krawtchouk_mul_pow_sub_mul_pow Q n m hm A B)
  have hA : A + (Q - 1 : Polynomial ℤ) * B = (Q : Polynomial ℤ) := by
    dsimp [A, B]; ring
  have hB : A - B = (Q : Polynomial ℤ) * X := by
    dsimp [A, B]; ring
  have hRHS :
      ((A + (Q - 1 : Polynomial ℤ) * B) ^ (n - m) * (A - B) ^ m).coeff i =
        if i = m then (Q : ℤ) ^ n else 0 := by
    rw [hA, hB, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm,
      show (Q : Polynomial ℤ) ^ n = C ((Q : ℤ) ^ n) by simp, coeff_C_mul, coeff_X_pow]
    by_cases him : i = m <;> simp [him]
  have hLHS :
      (∑ j ∈ range (n + 1),
          (TauCeti.krawtchouk Q n j m : Polynomial ℤ) * A ^ (n - j) * B ^ j).coeff i =
        ∑ j ∈ range (n + 1),
          TauCeti.krawtchouk Q n i j * TauCeti.krawtchouk Q n j m := by
    rw [finsetSum_coeff]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show (TauCeti.krawtchouk Q n j m : Polynomial ℤ) * A ^ (n - j) * B ^ j =
        C (TauCeti.krawtchouk Q n j m) * (A ^ (n - j) * B ^ j) by
      simp [mul_assoc], coeff_C_mul, TauCeti.coeff_krawtchouk_generating, mul_comm]
  rw [hLHS, hRHS] at hgen
  exact hgen

/-- **Binomial transform of 1D Krawtchouk polynomials**:
for any `m ≤ n` and `b ≤ n`,
`∑ k ∈ range (n + 1), (n - k).choose b * krawtchouk Q n k m =
  Q ^ (n - b) * (n - m).choose (n - b)`. -/
theorem sum_choose_sub_mul_krawtchouk (Q n m b : ℕ) (hm : m ≤ n) (hb : b ≤ n) :
    ∑ k ∈ range (n + 1),
        ((n - k).choose b : ℤ) * TauCeti.krawtchouk Q n k m =
      (Q : ℤ) ^ (n - b) * ((n - m).choose (n - b) : ℤ) := by
  let A : Polynomial ℤ := 1 + X
  let B : Polynomial ℤ := 1
  have hgen :=
    congrArg (fun p : Polynomial ℤ ↦ p.coeff b)
      (sum_krawtchouk_mul_pow_sub_mul_pow Q n m hm A B)
  have hA : A + (Q - 1 : Polynomial ℤ) * B = C (Q : ℤ) + C 1 * X := by
    dsimp [A, B]; simp; ring
  have hB : A - B = X := by
    dsimp [A, B]; ring
  rw [hA, hB, finsetSum_coeff] at hgen
  have hLHS :
      (∑ k ∈ range (n + 1),
          ((TauCeti.krawtchouk Q n k m : Polynomial ℤ) * A ^ (n - k) * B ^ k).coeff b) =
        ∑ k ∈ range (n + 1),
          ((n - k).choose b : ℤ) * TauCeti.krawtchouk Q n k m := by
    refine sum_congr rfl fun k _ ↦ ?_
    have hA1 : A = C 1 + C 1 * X := by dsimp [A]; simp
    rw [show B ^ k = 1 by dsimp [B]; simp, mul_one,
      show (TauCeti.krawtchouk Q n k m : Polynomial ℤ) * A ^ (n - k) =
        C (TauCeti.krawtchouk Q n k m) * A ^ (n - k) by simp,
      coeff_C_mul, hA1, TauCeti.coeff_C_add_C_mul_X_pow]
    simp [mul_comm]
  rw [hLHS] at hgen
  rw [hgen, mul_comm ((C (Q : ℤ) + C 1 * X) ^ (n - m)) (X ^ m), coeff_X_pow_mul']
  by_cases hmb : m ≤ b
  · simp only [hmb, ↓reduceIte, TauCeti.coeff_C_add_C_mul_X_pow, one_pow, mul_one]
    have hsub1 : n - m - (b - m) = n - b := by omega
    have hsub2 : n - m - (n - b) = b - m := by omega
    rw [hsub1, ← Nat.choose_symm (show n - b ≤ n - m by omega), hsub2, mul_comm]
  · simp only [hmb, ↓reduceIte]
    have hgt : n - m < n - b := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]

/-! ### 2. 1D and multivariate Krawtchouk polynomials over `ℝ` (Section II-B) -/

/-- The $q^2$-ary 1D Krawtchouk polynomial $K_i^{(n)}(k)$ over $\mathbb{R}$ from Section II-B:
$$K_i^{(n)}(k) = \sum_{j=0}^i (-1)^j (q^2 - 1)^{i - j} \binom{k}{j} \binom{n - k}{i - j}.$$ -/
def krawtchouk1D (q n i k : ℕ) : ℝ :=
  (TauCeti.krawtchouk (q ^ 2) n i k : ℝ)

/-- Explicit binomial sum formula for `krawtchouk1D` matching Section II-B. -/
theorem krawtchouk1D_def (q n i k : ℕ) :
    krawtchouk1D q n i k =
      ∑ j ∈ range (i + 1),
        (-1 : ℝ) ^ j * ((q : ℝ) ^ 2 - 1) ^ (i - j) * (k.choose j : ℝ) *
          ((n - k).choose (i - j) : ℝ) := by
  unfold krawtchouk1D
  rw [TauCeti.krawtchouk_def]
  push_cast
  rfl

/-- At degree `0`, `krawtchouk1D q n 0 k = 1`. -/
@[simp]
theorem krawtchouk1D_zero_left (q n k : ℕ) : krawtchouk1D q n 0 k = 1 := by
  simp [krawtchouk1D]

/-- At variable `0`, `krawtchouk1D q n i 0 = (q ^ 2 - 1) ^ i * n.choose i`. -/
theorem krawtchouk1D_zero_right (q n i : ℕ) :
    krawtchouk1D q n i 0 = ((q : ℝ) ^ 2 - 1) ^ i * (n.choose i : ℝ) := by
  rw [krawtchouk1D_def, sum_eq_single 0]
  · simp
  · intro j _ hj
    have : (0 : ℕ).choose j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)
    simp [this]
  · simp

/-- Discrete orthogonality of `krawtchouk1D` over `Fin (n + 1)`:
$$\sum_{j=0}^n K_i^{(n)}(j)\, K_j^{(n)}(m) = q^{2n} \delta_{im}.$$ -/
theorem sum_krawtchouk1D_mul (q n : ℕ) (i m : Fin (n + 1)) :
    ∑ j : Fin (n + 1), krawtchouk1D q n i.val j.val * krawtchouk1D q n j.val m.val =
      if i = m then (q : ℝ) ^ (2 * n) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ krawtchouk1D q n i.val j * krawtchouk1D q n j m.val)]
  have h := congrArg (Int.cast (R := ℝ))
    (sum_krawtchouk_mul_krawtchouk (q ^ 2) n i.val m.val (Fin.is_le m))
  push_cast at h
  rw [show (∑ x ∈ range (n + 1),
      (TauCeti.krawtchouk (q ^ 2) n i.val x : ℝ) *
        (TauCeti.krawtchouk (q ^ 2) n x m.val : ℝ)) =
      ∑ x ∈ range (n + 1), krawtchouk1D q n i.val x * krawtchouk1D q n x m.val from rfl] at h
  rw [h, ← pow_mul]
  simp [Fin.ext_iff]

/-- The multivariate Krawtchouk polynomial $K_{\boldsymbol{i}}(\boldsymbol{k}) =
\prod_{\ell=1}^s K_{i_\ell}^{(N)}(k_\ell)$ on $\mathcal{I}_N^s = \{0, \dots, N\}^s$. -/
def mvKrawtchouk (q : ℕ) {s N : ℕ} (i k : Fin s → Fin (N + 1)) : ℝ :=
  ∏ ℓ : Fin s, krawtchouk1D q N (i ℓ).val (k ℓ).val

/-- Definitional expansion of `mvKrawtchouk`. -/
theorem mvKrawtchouk_def (q : ℕ) {s N : ℕ} (i k : Fin s → Fin (N + 1)) :
    mvKrawtchouk q i k = ∏ ℓ : Fin s, krawtchouk1D q N (i ℓ).val (k ℓ).val := by rfl

/-- At degree profile `0`, `mvKrawtchouk q 0 k = 1`. -/
@[simp]
theorem mvKrawtchouk_zero_left (q : ℕ) {s N : ℕ} (k : Fin s → Fin (N + 1)) :
    mvKrawtchouk q 0 k = 1 := by
  simp [mvKrawtchouk]

/-- **Multivariate Krawtchouk discrete orthogonality**:
$$\sum_{\boldsymbol{k} \in \mathcal{I}_N^s} K_{\boldsymbol{i}}(\boldsymbol{k})\,
K_{\boldsymbol{k}}(\boldsymbol{m}) = q^{2sN} \delta_{\boldsymbol{i},\boldsymbol{m}}.$$ -/
theorem sum_mvKrawtchouk_mul (q : ℕ) {s N : ℕ} (i m : Fin s → Fin (N + 1)) :
    ∑ k : Fin s → Fin (N + 1), mvKrawtchouk q i k * mvKrawtchouk q k m =
      if i = m then (q : ℝ) ^ (2 * (s * N)) else 0 := by
  simp only [mvKrawtchouk_def, ← prod_mul_distrib]
  rw [(Fintype.prod_sum fun ℓ (kℓ : Fin (N + 1)) ↦
    krawtchouk1D q N (i ℓ).val kℓ.val * krawtchouk1D q N kℓ.val (m ℓ).val).symm]
  simp_rw [sum_krawtchouk1D_mul]
  by_cases him : i = m
  · subst him
    simp only [↓reduceIte, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    ring
  · simp only [him, ↓reduceIte]
    obtain ⟨ℓ₀, hℓ₀⟩ := Function.ne_iff.mp him
    exact prod_eq_zero (mem_univ ℓ₀) (by simp [hℓ₀])

/-- The multivariate Krawtchouk expansion coefficient
$f_{\boldsymbol{i}} = q^{-2sN} \sum_{\boldsymbol{k} \in \mathcal{I}_N^s}
f(\boldsymbol{k})\, K_{\boldsymbol{k}}(\boldsymbol{i})$ from Equation (2). -/
def krawtchoukCoeff (q : ℕ) {s N : ℕ} (f : (Fin s → Fin (N + 1)) → ℝ)
    (i : Fin s → Fin (N + 1)) : ℝ :=
  ((q : ℝ) ^ (2 * (s * N)))⁻¹ * ∑ k : Fin s → Fin (N + 1), f k * mvKrawtchouk q k i

/-- Definitional expansion of `krawtchoukCoeff`. -/
theorem krawtchoukCoeff_def (q : ℕ) {s N : ℕ} (f : (Fin s → Fin (N + 1)) → ℝ)
    (i : Fin s → Fin (N + 1)) :
    krawtchoukCoeff q f i =
      ((q : ℝ) ^ (2 * (s * N)))⁻¹ * ∑ k : Fin s → Fin (N + 1), f k * mvKrawtchouk q k i := by rfl

/-- **Multivariate Krawtchouk expansion** (Equation (2)):
every function $f : \mathcal{I}_N^s \to \mathbb{R}$ expands as
$$f(\boldsymbol{k}) = \sum_{\boldsymbol{i} \in \mathcal{I}_N^s}
f_{\boldsymbol{i}}\, K_{\boldsymbol{i}}(\boldsymbol{k}).$$ -/
theorem krawtchouk_expansion {q s N : ℕ} [NeZero q] (f : (Fin s → Fin (N + 1)) → ℝ)
    (k : Fin s → Fin (N + 1)) :
    ∑ i : Fin s → Fin (N + 1), krawtchoukCoeff q f i * mvKrawtchouk q i k = f k := by
  have hq : (q : ℝ) ^ (2 * (s * N)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  simp only [krawtchoukCoeff_def, mul_assoc, ← mul_sum]
  have hswap :
      (∑ i : Fin s → Fin (N + 1),
          (∑ m : Fin s → Fin (N + 1), f m * mvKrawtchouk q m i) * mvKrawtchouk q i k) =
        ∑ m : Fin s → Fin (N + 1),
          f m * ∑ i : Fin s → Fin (N + 1), mvKrawtchouk q m i * mvKrawtchouk q i k := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ by rw [← mul_sum]
  rw [hswap]
  simp_rw [sum_mvKrawtchouk_mul]
  rw [sum_eq_single k]
  · simp only [↓reduceIte]
    rw [mul_comm (f k), ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  · intro m _ hmk; simp [hmk]
  · simp

/-- **Uniqueness of the multivariate Krawtchouk expansion** (Section II-B, Equation (2)):
if $f(\boldsymbol{k}) = \sum_{\boldsymbol{i} \in \mathcal{I}_N^s} c_{\boldsymbol{i}}\,
K_{\boldsymbol{i}}(\boldsymbol{k})$ for all $\boldsymbol{k} \in \mathcal{I}_N^s$, then
$c_{\boldsymbol{i}} = f_{\boldsymbol{i}}$ for all $\boldsymbol{i} \in \mathcal{I}_N^s$. -/
theorem krawtchouk_expansion_unique {q s N : ℕ} [NeZero q]
    (f c : (Fin s → Fin (N + 1)) → ℝ)
    (hfc : ∀ k : Fin s → Fin (N + 1),
      f k = ∑ i : Fin s → Fin (N + 1), c i * mvKrawtchouk q i k)
    (i : Fin s → Fin (N + 1)) :
    c i = krawtchoukCoeff q f i := by
  have hq : (q : ℝ) ^ (2 * (s * N)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [krawtchoukCoeff_def]
  simp_rw [hfc, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_mvKrawtchouk_mul]
  rw [sum_eq_single i]
  · simp only [↓reduceIte]
    rw [mul_comm (c i), ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  · intro m _ hmi; simp [hmi]
  · simp

/-- **Factorization of Krawtchouk expansion coefficients for product functions**:
if $f(\boldsymbol{k}) = \prod_{\ell=1}^s f_\ell(k_\ell)$, then its multivariate Krawtchouk
coefficient $f_{\boldsymbol{i}}$ factors as the product of the 1D Krawtchouk coefficients
$\prod_{\ell=1}^s (f_\ell)_{i_\ell}$. -/
theorem krawtchoukCoeff_prod (q : ℕ) {s N : ℕ}
    (g : Fin s → Fin (N + 1) → ℝ) (i : Fin s → Fin (N + 1)) :
    krawtchoukCoeff q (fun k ↦ ∏ ℓ : Fin s, g ℓ (k ℓ)) i =
      ∏ ℓ : Fin s,
        (((q : ℝ) ^ (2 * N))⁻¹ *
          ∑ kℓ : Fin (N + 1), g ℓ kℓ * krawtchouk1D q N kℓ.val (i ℓ).val) := by
  rw [krawtchoukCoeff_def]
  simp only [mvKrawtchouk_def, ← prod_mul_distrib]
  rw [(Fintype.prod_sum fun ℓ (kℓ : Fin (N + 1)) ↦
    g ℓ kℓ * krawtchouk1D q N kℓ.val (i ℓ).val).symm]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp only [inv_pow, ← pow_mul]
  congr 2
  ring

/-! ### 3. Correctable and uncorrectable blockwise erasure patterns (Sections III and VI) -/

/-- The set $\mathcal{T}_{d,\delta} \subseteq \mathcal{I}_N^s$ of correctable blockwise erasure
patterns from Section III:
$$\mathcal{T}_{d,\delta} = \left\{ \boldsymbol{i} \in \mathcal{I}_N^s \;\middle|\;
\exists V \subseteq [s],\ \sum_{j \in V} i_j \le d - 1 \text{ and }
\forall j \notin V,\ i_j \le \delta - 1 \right\}.$$ -/
def correctablePatterns (s N d δ : ℕ) : Set (Fin s → Fin (N + 1)) :=
  { i | ∃ V : Finset (Fin s),
    (∑ j ∈ V, (i j).val ≤ d - 1) ∧ ∀ j ∉ V, (i j).val ≤ δ - 1 }

/-- The complement $\mathcal{T}_{d,\delta}^{\mathrm{c}} = \mathcal{I}_N^s \setminus
\mathcal{T}_{d,\delta}$ of uncorrectable blockwise erasure patterns (Section VI). -/
def uncorrectablePatterns (s N d δ : ℕ) : Set (Fin s → Fin (N + 1)) :=
  (correctablePatterns s N d δ)ᶜ

/-- Definitional membership characterization for `correctablePatterns`. -/
theorem mem_correctablePatterns_def {s N d δ : ℕ} (i : Fin s → Fin (N + 1)) :
    i ∈ correctablePatterns s N d δ ↔
      ∃ V : Finset (Fin s),
        (∑ j ∈ V, (i j).val ≤ d - 1) ∧ ∀ j ∉ V, (i j).val ≤ δ - 1 := by rfl

/-- Definitional membership characterization for `uncorrectablePatterns`. -/
theorem mem_uncorrectablePatterns_def {s N d δ : ℕ} (i : Fin s → Fin (N + 1)) :
    i ∈ uncorrectablePatterns s N d δ ↔ i ∉ correctablePatterns s N d δ := by rfl

/-- Equivalence between the existential subset definition of $\mathcal{T}_{d,\delta}$ and
the threshold sum characterization $\sum_{j : i_j \ge \delta} i_j \le d - 1$ (Section III). -/
theorem mem_correctablePatterns_iff {s N d δ : ℕ} (hδ : 1 ≤ δ)
    (i : Fin s → Fin (N + 1)) :
    i ∈ correctablePatterns s N d δ ↔
      ∑ j ∈ univ.filter (fun j : Fin s ↦ δ ≤ (i j).val), (i j).val ≤ d - 1 := by
  refine ⟨fun ⟨V, hVsum, hVcompl⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · refine le_trans (sum_le_sum_of_subset fun j hj ↦ ?_) hVsum
    simp only [mem_filter, mem_univ, true_and] at hj
    by_contra hjV
    have := hVcompl j hjV
    omega
  · refine ⟨univ.filter (fun j : Fin s ↦ δ ≤ (i j).val), hsum, fun j hj ↦ ?_⟩
    simp only [mem_filter, mem_univ, true_and, not_le] at hj
    omega

/-- Equivalence for the uncorrectable erasure pattern set $\mathcal{T}_{d,\delta}^{\mathrm{c}}$:
for $1 \le d$ and $1 \le \delta$,
$\boldsymbol{i} \in \mathcal{T}_{d,\delta}^{\mathrm{c}} \iff
\sum_{j : i_j \ge \delta} i_j \ge d$ (Section VI, line 960). -/
theorem mem_uncorrectablePatterns_iff {s N d δ : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ)
    (i : Fin s → Fin (N + 1)) :
    i ∈ uncorrectablePatterns s N d δ ↔
      d ≤ ∑ j ∈ univ.filter (fun j : Fin s ↦ δ ≤ (i j).val), (i j).val := by
  rw [uncorrectablePatterns, Set.mem_compl_iff, mem_correctablePatterns_iff hδ, not_le]
  omega

/-- The zero erasure profile $\mathbf{0}$ belongs to $\mathcal{T}_{d,\delta}$. -/
theorem zero_mem_correctablePatterns (s N d δ : ℕ) :
    (0 : Fin s → Fin (N + 1)) ∈ correctablePatterns s N d δ :=
  ⟨∅, by simp, fun _ _ ↦ Nat.zero_le _⟩

/-- $\mathcal{T}_{d,\delta}$ is downward closed under componentwise order $\boldsymbol{k} \le
\boldsymbol{i}$. -/
theorem mem_correctablePatterns_of_le {s N d δ : ℕ} {k i : Fin s → Fin (N + 1)}
    (hki : k ≤ i) (hi : i ∈ correctablePatterns s N d δ) :
    k ∈ correctablePatterns s N d δ := by
  rcases hi with ⟨V, hVsum, hVcompl⟩
  refine ⟨V, le_trans (sum_le_sum fun j _ ↦ hki j) hVsum,
    fun j hj ↦ le_trans (hki j) (hVcompl j hj)⟩

end Papers.arxiv_2608_10922
