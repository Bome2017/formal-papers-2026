module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "Multi-point variants of
   the Newton-Raphson-Simpson method arising from organizing a formal zero according to a
   function $ϕ$", arXiv:2608.12384 (v1), https://arxiv.org/abs/2608.12384. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12384.Recurrence
public import Mathlib.Algebra.Polynomial.HasseDeriv

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Main Recurrence Theorem for the Partial Formal Zeros `Z_N`

This module proves Theorem `\label{t main}` (Equation `\eqref{main}`) of `arXiv:2608.12384v1`,
deriving the multi-point recurrence relation satisfied by the partial formal zeros `Z_N` when
`φ : ℤ_{≥ 1} → [0, L]` satisfies `φ⁻¹({0}) = {1}`, as well as the `L = 1` Newton–Raphson–Simpson
specialization stated in Section 1.

## Main declarations

- `Papers.arxiv_2608_12384.sum_choose_indetCoeff_eq_hasseDeriv`,
  `Papers.arxiv_2608_12384.sum_choose_indetCoeff_eq_derivative_one`: polynomial Hasse-derivative
  and first-derivative identities from the proof of Theorem `\label{t main}`.
- `Papers.arxiv_2608_12384.partialFormalZero_main_hasse`: Theorem `\label{t main}` over an
  arbitrary field `K`, expressed via `Polynomial.hasseDeriv`.
- `Papers.arxiv_2608_12384.partialFormalZero_main_charZero`,
  `Papers.arxiv_2608_12384.partialFormalZero_main_of_range_eq`: Theorem `\label{t main}` over
  a characteristic-zero field `K` using `f^{(r)}(x) * (r!)⁻¹` (both for `im(φ) ⊆ [0, L]` and for
  `im(φ) = [0, L]`).
- `Papers.arxiv_2608_12384.partialFormalZero_nrs_recurrence`: the `L = 1` specialization
  `Z_N = Z_{N-1} - f(Z_{N-1}) * f'(Z_{N-1})⁻¹` from Section 1.

## Source correspondence

Corresponds to `Final_methods.tex` (`arXiv:2608.12384v1`):
- Section 1, Introduction (lines 97–101): `partialFormalZero_nrs_recurrence`.
- Section 2, Theorem (`\label{t main}`, Equation `\eqref{main}`, lines 181–229):
  `sum_choose_indetCoeff_eq_hasseDeriv`, `sum_choose_indetCoeff_eq_derivative_one`,
  `partialFormalZero_main_hasse`, `partialFormalZero_main_charZero`,
  `partialFormalZero_main_of_range_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12384

open TauCeti

section PolynomialIdentities

variable (K : Type*) [Field K]

private theorem hasseDeriv_formalPoly_eval (d r : ℕ) (x : FormalRing K d) :
    (Polynomial.hasseDeriv r (formalPoly K d)).eval x =
      ∑ j ∈ Finset.range (d + 1),
        ((j + r).choose r : FormalRing K d) * indetCoeff K d (j + r) * x ^ j := by
  have hdeg : (Polynomial.hasseDeriv r (formalPoly K d)).natDegree < d + 1 := by
    have h1 :
        (Polynomial.hasseDeriv r (formalPoly K d)).natDegree ≤ (formalPoly K d).natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [Polynomial.hasseDeriv_coeff]
      have hgt : (formalPoly K d).natDegree < n + r := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    exact Nat.lt_succ_of_le (h1.trans (formalPoly_natDegree_le K d))
  rw [Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.hasseDeriv_coeff, coeff_formalPoly]

private theorem sum_Icc_hasseDeriv_terms (d r : ℕ) (x : FormalRing K d) :
    (∑ l ∈ Finset.Icc r d,
      (l.choose r : FormalRing K d) * indetCoeff K d l * x ^ (l - r)) =
      (Polynomial.hasseDeriv r (formalPoly K d)).eval x := by
  rw [hasseDeriv_formalPoly_eval]
  have hshrink :
      (∑ j ∈ Finset.range (d + 1),
        ((j + r).choose r : FormalRing K d) * indetCoeff K d (j + r) * x ^ j) =
      ∑ j ∈ Finset.range (d + 1 - r),
        ((j + r).choose r : FormalRing K d) * indetCoeff K d (j + r) * x ^ j := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjnot ↦ ?_).symm
    have hgt : d < j + r := by
      rw [Finset.mem_range] at hjnot
      omega
    rw [indetCoeff_eq_zero_of_gt K hgt, mul_zero, zero_mul]
  rw [hshrink]
  by_cases hrd : r ≤ d
  · refine Finset.sum_nbij' (fun l ↦ l - r) (fun j ↦ j + r) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_Icc.mp hl with ⟨hrl, hld⟩
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      have hjlt : j < d + 1 - r := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro l hl
      exact Nat.sub_add_cancel (Finset.mem_Icc.mp hl).1
    · intro j _
      exact Nat.add_sub_cancel j r
    · intro l hl
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hl).1]
  · have hemp1 : Finset.Icc r d = ∅ := Finset.Icc_eq_empty (by omega)
    have hemp2 : Finset.range (d + 1 - r) = ∅ := by
      have h0 : d + 1 - r = 0 := by omega
      rw [h0, Finset.range_zero]
    rw [hemp1, hemp2, Finset.sum_empty, Finset.sum_empty]

/-- For `r ≥ 2`, `∑_{l=2}^d \binom{l}{r} (-a_l / a_1) x^{l-r} = -(D^r f)(x) * a_1⁻¹`, where `D^r f`
is the `r`-th Hasse derivative of `f`. -/
theorem sum_choose_indetCoeff_eq_hasseDeriv (d : ℕ) {r : ℕ} (hr : 2 ≤ r)
    (x : FormalRing K d) :
    (∑ l ∈ Finset.Icc 2 d,
      (l.choose r : FormalRing K d) *
        (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) * x ^ (l - r)) =
      -((Polynomial.hasseDeriv r (formalPoly K d)).eval x) * (indetCoeff K d 1)⁻¹ := by
  have hsub :
      (∑ l ∈ Finset.Icc 2 d,
        (l.choose r : FormalRing K d) *
          (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) * x ^ (l - r)) =
      ∑ l ∈ Finset.Icc r d,
        (l.choose r : FormalRing K d) *
          (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) * x ^ (l - r) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_left hr) fun l hl hlnot ↦ ?_).symm
    have hlt : l < r := by
      simp only [Finset.mem_Icc] at hl hlnot
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]
  rw [hsub]
  have hfactor :
      (∑ l ∈ Finset.Icc r d,
        (l.choose r : FormalRing K d) *
          (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) * x ^ (l - r)) =
      -(∑ l ∈ Finset.Icc r d,
        (l.choose r : FormalRing K d) * indetCoeff K d l * x ^ (l - r)) *
        (indetCoeff K d 1)⁻¹ := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hfactor, sum_Icc_hasseDeriv_terms]

/-- For `r = 1` and `d ≥ 1`, `∑_{l=2}^d \binom{l}{1} (-a_l / a_1) x^{l-1} = 1 - f'(x) * a_1⁻¹`. -/
theorem sum_choose_indetCoeff_eq_derivative_one {d : ℕ} (hd : 1 ≤ d) (x : FormalRing K d) :
    (∑ l ∈ Finset.Icc 2 d,
      (l.choose 1 : FormalRing K d) *
        (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) * x ^ (l - 1)) =
      1 - ((Polynomial.derivative (formalPoly K d)).eval x) * (indetCoeff K d 1)⁻¹ := by
  have hhasse := sum_Icc_hasseDeriv_terms K d 1 x
  rw [Polynomial.hasseDeriv_one'] at hhasse
  have hsplit : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)] at hhasse
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hhasse
  have hfactor :
      (∑ l ∈ Finset.Icc 2 d,
        (l.choose 1 : FormalRing K d) *
          (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) * x ^ (l - 1)) =
      -(∑ l ∈ Finset.Icc 2 d,
        (l.choose 1 : FormalRing K d) * indetCoeff K d l * x ^ (l - 1)) *
        (indetCoeff K d 1)⁻¹ := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hfactor]
  have hrest :
      (∑ l ∈ Finset.Icc 2 d,
        (l.choose 1 : FormalRing K d) * indetCoeff K d l * x ^ (l - 1)) =
      (Polynomial.derivative (formalPoly K d)).eval x - indetCoeff K d 1 := by
    linear_combination hhasse
  rw [hrest, neg_sub, sub_mul, indetCoeff_one_mul_inv K hd]

/-- Over a field of characteristic zero, the `r`-th Hasse derivative of `f` evaluated at `x`
equals `f^{(r)}(x) * (r!)⁻¹`. -/
theorem hasseDeriv_formalPoly_eval_eq_mul_inv_factorial [CharZero K] (d r : ℕ)
    (x : FormalRing K d) :
    (Polynomial.hasseDeriv r (formalPoly K d)).eval x =
      ((Polynomial.derivative^[r] (formalPoly K d)).eval x) *
        (r.factorial : FormalRing K d)⁻¹ := by
  have hsmul :
      ((r.factorial : FormalRing K d) * (Polynomial.hasseDeriv r (formalPoly K d)).eval x) =
        (Polynomial.derivative^[r] (formalPoly K d)).eval x := by
    have h1 := congrArg (Polynomial.evalRingHom x)
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := FormalRing K d) r) (formalPoly K d))
    rw [LinearMap.smul_apply, map_nsmul, nsmul_eq_mul] at h1
    exact h1
  have hconst_ne : MvPowerSeries.constantCoeff (r.factorial : FormalRing K d) ≠ 0 := by
    have hcast : (r.factorial : FormalRing K d) =
        MvPowerSeries.C (r.factorial : RatFunc K) := by
      rw [map_natCast]
    rw [hcast, MvPowerSeries.constantCoeff_C]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hinv : (r.factorial : FormalRing K d) * (r.factorial : FormalRing K d)⁻¹ = 1 :=
    MvPowerSeries.mul_inv_cancel _ hconst_ne
  calc
    (Polynomial.hasseDeriv r (formalPoly K d)).eval x
        = ((Polynomial.hasseDeriv r (formalPoly K d)).eval x) *
            ((r.factorial : FormalRing K d) * (r.factorial : FormalRing K d)⁻¹) := by
          rw [hinv, mul_one]
    _ = ((r.factorial : FormalRing K d) *
            (Polynomial.hasseDeriv r (formalPoly K d)).eval x) *
          (r.factorial : FormalRing K d)⁻¹ := by
          ring
    _ = ((Polynomial.derivative^[r] (formalPoly K d)).eval x) *
          (r.factorial : FormalRing K d)⁻¹ := by
          rw [hsmul]

end PolynomialIdentities

section MainTheorem

variable (K : Type*) [Field K]

private theorem tail_poly_rewrite {d : ℕ} (hd : 1 ≤ d) (z : FormalRing K d) :
    -(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹) +
      (∑ i ∈ Finset.Icc 2 d, -(indetCoeff K d i * (indetCoeff K d 1)⁻¹) * z ^ i) =
    -((formalPoly K d).eval z) * (indetCoeff K d 1)⁻¹ + z := by
  rw [formalPoly_eval]
  have hrange : Finset.range (d + 1) = insert 0 (insert 1 (Finset.Icc 2 d)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  simp only [pow_zero, mul_one, pow_one]
  have hsum_neg :
      (∑ i ∈ Finset.Icc 2 d, -(indetCoeff K d i * (indetCoeff K d 1)⁻¹) * z ^ i) =
      -(∑ i ∈ Finset.Icc 2 d, indetCoeff K d i * z ^ i) * (indetCoeff K d 1)⁻¹ := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_neg]
  calc
    -(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹) +
        -(∑ i ∈ Finset.Icc 2 d, indetCoeff K d i * z ^ i) * (indetCoeff K d 1)⁻¹
        = -(indetCoeff K d 0 + indetCoeff K d 1 * z +
              ∑ i ∈ Finset.Icc 2 d, indetCoeff K d i * z ^ i) * (indetCoeff K d 1)⁻¹ +
            (indetCoeff K d 1 * (indetCoeff K d 1)⁻¹) * z := by
          ring
    _ = -(indetCoeff K d 0 + (indetCoeff K d 1 * z +
            ∑ i ∈ Finset.Icc 2 d, indetCoeff K d i * z ^ i)) * (indetCoeff K d 1)⁻¹ + z := by
          rw [indetCoeff_one_mul_inv K hd]
          ring

private theorem sum_Ico_sub_prev_eq {d : ℕ} (f : ℤ → FormalRing K d) (N : ℤ) :
    ∀ {L : ℕ}, 1 ≤ L →
      (∑ k ∈ Finset.Ico 1 L, (f (N - k) - f (N - k - 1))) = f (N - 1) - f (N - L) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    have hidx : N - (m : ℤ) - 1 = N - ((m + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hidx]
    ring

private theorem krsumTerm_zero_eq {d : ℕ} (hd : 1 ≤ d) {φ : ℕ → ℕ}
    (hφ0 : ∀ r, 1 ≤ r → (φ r = 0 ↔ r = 1)) (N : ℕ) :
    krsumTerm K φ d N 0 =
      (partialFormalZero K φ d N - partialFormalZero K φ d ((N : ℤ) - 1)) *
        (1 - ((Polynomial.derivative (formalPoly K d)).eval
          (partialFormalZero K φ d ((N : ℤ) - 1))) * (indetCoeff K d 1)⁻¹) := by
  rw [krsumTerm_eq_sum_Icc]
  have hfilt : (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ 0) = {1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hr1, _⟩, hφr⟩
      exact (hφ0 r hr1).mp (Nat.eq_zero_of_le_zero hφr)
    · rintro rfl
      exact ⟨⟨le_rfl, hd⟩, le_of_eq ((hφ0 1 le_rfl).mpr rfl)⟩
  rw [hfilt, Finset.sum_singleton]
  simp only [Nat.cast_zero, sub_zero, pow_one]
  rw [sum_choose_indetCoeff_eq_derivative_one K hd]

private theorem krsumTerm_pos_eq {d : ℕ} (hd : 1 ≤ d) {φ : ℕ → ℕ}
    (hφ0 : ∀ r, 1 ≤ r → (φ r = 0 ↔ r = 1)) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    krsumTerm K φ d N k =
      (partialFormalZero K φ d ((N : ℤ) - k) - partialFormalZero K φ d ((N : ℤ) - k - 1)) -
        (∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
          (partialFormalZero K φ d ((N : ℤ) - k) -
            partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
            ((Polynomial.hasseDeriv r (formalPoly K d)).eval
              (partialFormalZero K φ d ((N : ℤ) - k - 1)))) *
          (indetCoeff K d 1)⁻¹ := by
  have h1mem : 1 ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hφ1 : φ 1 = 0 := (hφ0 1 le_rfl).mpr rfl
    exact ⟨⟨le_rfl, hd⟩, by omega⟩
  have hfinsum_eq :
      (∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
        (partialFormalZero K φ d ((N : ℤ) - k) -
          partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
          ((Polynomial.hasseDeriv r (formalPoly K d)).eval
            (partialFormalZero K φ d ((N : ℤ) - k - 1)))) =
      ∑ r ∈ (Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k),
        (partialFormalZero K φ d ((N : ℤ) - k) -
          partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
          ((Polynomial.hasseDeriv r (formalPoly K d)).eval
            (partialFormalZero K φ d ((N : ℤ) - k - 1))) := by
    classical
    refine finsum_cond_eq_sum_of_cond_iff _ fun {r} hne ↦ ?_
    rw [mem_phiPreimage, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hr1, hφr⟩
      refine ⟨⟨hr1, ?_⟩, hφr⟩
      by_contra hgt
      apply hne
      have hdeg : (formalPoly K d).natDegree < r :=
        lt_of_le_of_lt (formalPoly_natDegree_le K d) (by omega)
      rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ hdeg, Polynomial.eval_zero, mul_zero]
    · rintro ⟨⟨hr1, _⟩, hφr⟩
      exact ⟨hr1, hφr⟩
  rw [krsumTerm_eq_sum_Icc, ← Finset.add_sum_erase _ _ h1mem, hfinsum_eq,
    ← Finset.add_sum_erase _ _ h1mem]
  simp only [pow_one, Polynomial.hasseDeriv_one']
  rw [sum_choose_indetCoeff_eq_derivative_one K hd]
  have herase :
      (∑ r ∈ ((Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k)).erase 1,
        (partialFormalZero K φ d ((N : ℤ) - k) -
          partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
          ∑ l ∈ Finset.Icc 2 d,
            (l.choose r : FormalRing K d) *
              (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹)) *
              (partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ (l - r)) =
      -(∑ r ∈ ((Finset.Icc 1 d).filter (fun r ↦ φ r ≤ k)).erase 1,
        (partialFormalZero K φ d ((N : ℤ) - k) -
          partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
          ((Polynomial.hasseDeriv r (formalPoly K d)).eval
            (partialFormalZero K φ d ((N : ℤ) - k - 1)))) *
        (indetCoeff K d 1)⁻¹ := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hne1, hmem⟩ := Finset.mem_erase.mp hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
    rw [sum_choose_indetCoeff_eq_hasseDeriv K d (by omega : 2 ≤ r)]
    ring
  rw [herase]
  ring

/-- **Theorem (`\label{t main}`, Hasse derivative form over an arbitrary field `K`)**:
Suppose `L ≥ 1`, `φ : ℤ_{≥ 1} → [0, L]`, and `φ⁻¹({0}) = {1}`. Then for every `N : ℕ`,
`Z_N = Z_{N-1} - (f(Z_{N-L}) + ∑_{k=1}^{L-1} ∑_{r ∈ φ⁻¹([0, k])}
  (Z_{N-k} - Z_{N-k-1})^r (D^r f)(Z_{N-k-1})) * f'(Z_{N-1})⁻¹`. -/
theorem partialFormalZero_main_hasse {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {φ : ℕ → ℕ}
    (hφ_le : ∀ n, 1 ≤ n → φ n ≤ L) (hφ_zero : ∀ r, 1 ≤ r → (φ r = 0 ↔ r = 1)) (N : ℕ) :
    partialFormalZero K φ d N =
      partialFormalZero K φ d ((N : ℤ) - 1) -
        ((formalPoly K d).eval (partialFormalZero K φ d ((N : ℤ) - L)) +
          ∑ k ∈ Finset.Ico 1 L,
            ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
              (partialFormalZero K φ d ((N : ℤ) - k) -
                partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
                ((Polynomial.hasseDeriv r (formalPoly K d)).eval
                  (partialFormalZero K φ d ((N : ℤ) - k - 1)))) *
          ((Polynomial.derivative (formalPoly K d)).eval
            (partialFormalZero K φ d ((N : ℤ) - 1)))⁻¹ := by
  have hkr := partialFormalZero_krsum_bounded K hd hφ_le N
  rw [add_assoc, tail_poly_rewrite K hd,
    Finset.sum_range_eq_add_Ico (fun k ↦ krsumTerm K φ d N k) hL,
    krsumTerm_zero_eq K hd hφ_zero N] at hkr
  have hico :
      ∑ k ∈ Finset.Ico 1 L, krsumTerm K φ d N k =
        (partialFormalZero K φ d ((N : ℤ) - 1) - partialFormalZero K φ d ((N : ℤ) - L)) -
          (∑ k ∈ Finset.Ico 1 L,
            ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
              (partialFormalZero K φ d ((N : ℤ) - k) -
                partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
                ((Polynomial.hasseDeriv r (formalPoly K d)).eval
                  (partialFormalZero K φ d ((N : ℤ) - k - 1)))) *
            (indetCoeff K d 1)⁻¹ := by
    have hrew :
        ∑ k ∈ Finset.Ico 1 L, krsumTerm K φ d N k =
          ∑ k ∈ Finset.Ico 1 L,
            ((partialFormalZero K φ d ((N : ℤ) - k) -
                partialFormalZero K φ d ((N : ℤ) - k - 1)) -
              (∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
                (partialFormalZero K φ d ((N : ℤ) - k) -
                  partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
                  ((Polynomial.hasseDeriv r (formalPoly K d)).eval
                    (partialFormalZero K φ d ((N : ℤ) - k - 1)))) *
                (indetCoeff K d 1)⁻¹) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact krsumTerm_pos_eq K hd hφ_zero N (Finset.mem_Ico.mp hk).1
    rw [hrew, Finset.sum_sub_distrib, sum_Ico_sub_prev_eq K (partialFormalZero K φ d) N hL,
      Finset.sum_mul]
  rw [hico] at hkr
  set ZN := partialFormalZero K φ d N
  set Zprev := partialFormalZero K φ d ((N : ℤ) - 1)
  set ZL := partialFormalZero K φ d ((N : ℤ) - L)
  set f' := (Polynomial.derivative (formalPoly K d)).eval Zprev
  set a₁ := indetCoeff K d 1
  set S := ∑ k ∈ Finset.Ico 1 L,
    ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
      (partialFormalZero K φ d ((N : ℤ) - k) -
        partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
        ((Polynomial.hasseDeriv r (formalPoly K d)).eval
          (partialFormalZero K φ d ((N : ℤ) - k - 1)))
  have hmul_a1 :
      ZN * f' * a₁⁻¹ =
        (Zprev * f' - ((formalPoly K d).eval ZL + S)) * a₁⁻¹ := by
    linear_combination hkr
  have hcancel_a1 : ZN * f' = Zprev * f' - ((formalPoly K d).eval ZL + S) := by
    calc
      ZN * f' = (ZN * f' * a₁⁻¹) * a₁ := by
        rw [mul_assoc, inv_mul_indetCoeff_one K hd, mul_one]
      _ = ((Zprev * f' - ((formalPoly K d).eval ZL + S)) * a₁⁻¹) * a₁ := by
        rw [hmul_a1]
      _ = Zprev * f' - ((formalPoly K d).eval ZL + S) := by
        rw [mul_assoc, inv_mul_indetCoeff_one K hd, mul_one]
  have hf'_inv : f' * f'⁻¹ = 1 :=
    eval_derivative_formalPoly_mul_inv K hd (constantCoeff_partialFormalZero K hd φ ((N : ℤ) - 1))
  calc
    ZN = (ZN * f') * f'⁻¹ := by
      rw [mul_assoc, hf'_inv, mul_one]
    _ = (Zprev * f' - ((formalPoly K d).eval ZL + S)) * f'⁻¹ := by
      rw [hcancel_a1]
    _ = Zprev * (f' * f'⁻¹) - ((formalPoly K d).eval ZL + S) * f'⁻¹ := by
      ring
    _ = Zprev - ((formalPoly K d).eval ZL + S) * f'⁻¹ := by
      rw [hf'_inv, mul_one]

/-- **Theorem (`\label{t main}`, Equation `\eqref{main}` over characteristic zero)**:
Suppose `CharZero K`, `L ≥ 1`, `φ : ℤ_{≥ 1} → [0, L]`, and `φ⁻¹({0}) = {1}`. Then for every `N : ℕ`,
`Z_N = Z_{N-1} - (f(Z_{N-L}) + ∑_{k=1}^{L-1} ∑_{r ∈ φ⁻¹([0, k])}
  (Z_{N-k} - Z_{N-k-1})^r (f^{(r)}(Z_{N-k-1}) * (r!)⁻¹)) * f'(Z_{N-1})⁻¹`. -/
theorem partialFormalZero_main_charZero [CharZero K] {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    {φ : ℕ → ℕ} (hφ_le : ∀ n, 1 ≤ n → φ n ≤ L) (hφ_zero : ∀ r, 1 ≤ r → (φ r = 0 ↔ r = 1))
    (N : ℕ) :
    partialFormalZero K φ d N =
      partialFormalZero K φ d ((N : ℤ) - 1) -
        ((formalPoly K d).eval (partialFormalZero K φ d ((N : ℤ) - L)) +
          ∑ k ∈ Finset.Ico 1 L,
            ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
              (partialFormalZero K φ d ((N : ℤ) - k) -
                partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
                (((Polynomial.derivative^[r] (formalPoly K d)).eval
                  (partialFormalZero K φ d ((N : ℤ) - k - 1))) *
                  (r.factorial : FormalRing K d)⁻¹)) *
          ((Polynomial.derivative (formalPoly K d)).eval
            (partialFormalZero K φ d ((N : ℤ) - 1)))⁻¹ := by
  rw [partialFormalZero_main_hasse K hd hL hφ_le hφ_zero N]
  simp_rw [hasseDeriv_formalPoly_eval_eq_mul_inv_factorial]

/-- Exact image formulation of **Theorem (`\label{t main}`, Equation `\eqref{main}`)**:
assuming `im(φ|_{ℤ_{≥ 1}}) = [0, L]` (`L ≥ 1`) and `φ⁻¹({0}) = {1}` over `CharZero K`. -/
theorem partialFormalZero_main_of_range_eq [CharZero K] {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    {φ : ℕ → ℕ} (hφ_im : Set.range (fun n : {n : ℕ // 1 ≤ n} ↦ φ n.1) = Set.Icc 0 L)
    (hφ_zero : ∀ r, 1 ≤ r → (φ r = 0 ↔ r = 1)) (N : ℕ) :
    partialFormalZero K φ d N =
      partialFormalZero K φ d ((N : ℤ) - 1) -
        ((formalPoly K d).eval (partialFormalZero K φ d ((N : ℤ) - L)) +
          ∑ k ∈ Finset.Ico 1 L,
            ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
              (partialFormalZero K φ d ((N : ℤ) - k) -
                partialFormalZero K φ d ((N : ℤ) - k - 1)) ^ r *
                (((Polynomial.derivative^[r] (formalPoly K d)).eval
                  (partialFormalZero K φ d ((N : ℤ) - k - 1))) *
                  (r.factorial : FormalRing K d)⁻¹)) *
          ((Polynomial.derivative (formalPoly K d)).eval
            (partialFormalZero K φ d ((N : ℤ) - 1)))⁻¹ := by
  refine partialFormalZero_main_charZero K hd hL (fun n hn ↦ ?_) hφ_zero N
  have hmem : φ n ∈ Set.Icc 0 L := hφ_im ▸ ⟨⟨n, hn⟩, rfl⟩
  exact (Set.mem_Icc.mp hmem).2

/-- **Section 1 Newton–Raphson–Simpson recurrence**: specializing Theorem `\label{t main}` to
`L = 1` and `φ = nrsPhi` yields `Z_N = Z_{N-1} - f(Z_{N-1}) * f'(Z_{N-1})⁻¹` for every `N : ℕ`. -/
theorem partialFormalZero_nrs_recurrence {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    partialFormalZero K nrsPhi d N =
      partialFormalZero K nrsPhi d ((N : ℤ) - 1) -
        ((formalPoly K d).eval (partialFormalZero K nrsPhi d ((N : ℤ) - 1))) *
          ((Polynomial.derivative (formalPoly K d)).eval
            (partialFormalZero K nrsPhi d ((N : ℤ) - 1)))⁻¹ := by
  have hmain := partialFormalZero_main_hasse K hd le_rfl
    (φ := nrsPhi)
    (fun n _ ↦ by
      rw [nrsPhi_def]
      split_ifs <;> omega)
    (fun r _ ↦ by
      rw [nrsPhi_def]
      split_ifs with h1 <;> simp [h1])
    N
  simpa only [Nat.cast_one, Finset.Ico_self, Finset.sum_empty, add_zero] using hmain

end MainTheorem

end Papers.arxiv_2608_12384
