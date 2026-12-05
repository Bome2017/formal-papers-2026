module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. A. Garmanova, I. A. Sheipak, "On Sharp
   Estimates of Derivatives of Even Order", arXiv:2606.22646, https://arxiv.org/abs/2606.22646.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22646.GlobalMax

import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exact Even-Order Embedding Constants and Extremal Spline Symmetry

Formalizes Sections 5, 6, and 7 of T. A. Garmanova and I. A. Sheipak, *On Sharp Estimates of
Derivatives of Even Order in Sobolev Spaces* (`arXiv:2606.22646`):

1. **Section 5, Theorem 5.1 (`[-1, 1]` exact embedding constant for all even `k = 2l < n`)**:
   `Λ^2_{n,k,[-1,1]} = A^2_{n,k,[-1,1]}(0)` equals
   `((k - 1)‼)^2 / (2^(2n - k - 1) ((n - k/2 - 1)!)^2 (2n - 2k - 1))`,
   proved by induction on `l` from the `[-1, 1]` recurrence and central Legendre values, together
   with Kalyabin's `k = 0` and `k = 2` specializations.
2. **Section 6 (`[0, 1]` exact embedding constant for all even `k = 2l < n` and minimal spectral
   eigenvalue)**:
   `Λ^2_{n,k,[0,1]} = A^2_{n,k,[0,1]}(1/2)` equals
   `((k - 1)‼)^2 / (2^(4n - 3k - 2) ((n - k/2 - 1)!)^2 (2n - 2k - 1))`,
   and the exact minimal eigenvalue `λ = (Λ^2_{n,k,[0,1]})⁻¹` of the weak spectral problem
   `\eqref{eq:krzad}`.
3. **Section 7 (Symmetry and non-symmetry of extremal splines)**:
   complete characterization of even symmetry (`a = 1/2 ∧ Even k`) and symmetry up to sign
   (`a = 1/2`), implying that the global extremal spline is symmetric for even `k` and neither
   symmetric nor antisymmetric for odd `k`.
4. **Concrete intended-domain witnesses**:
   explicit Sobolev verification for the even case `n = 5, k = 4` (`Λ^2_{5,4,[-1,1]} = 9/128`,
   `Λ^2_{5,4,[0,1]} = 9/256`, symmetric global extremal) and the odd case `n = 2, k = 1`
   (`Λ^2_{2,1,[0,1]} = 1/12` attained at `(1 ± 1/√3)/2`, non-symmetric global extremals).

## Main declarations

* `Papers.arxiv_2606_22646.pointConstSqIcc_zero_even`,
  `Papers.arxiv_2606_22646.embeddingConstSqIcc_even`,
  `Papers.arxiv_2606_22646.embeddingConstSqIcc_of_even`,
  `Papers.arxiv_2606_22646.embeddingConstSqIcc_zero`,
  `Papers.arxiv_2606_22646.embeddingConstSqIcc_two`.
* `Papers.arxiv_2606_22646.embeddingConstSqUnit_even`,
  `Papers.arxiv_2606_22646.embeddingConstSqUnit_of_even`,
  `Papers.arxiv_2606_22646.minimalEigenvalue_unit_even`.
* `Papers.arxiv_2606_22646.extremalSpline_not_antisymm_of_ne_half`,
  `Papers.arxiv_2606_22646.extremalSpline_evenSymm_iff`,
  `Papers.arxiv_2606_22646.extremalSpline_symm_or_antisymm_iff`,
  `Papers.arxiv_2606_22646.global_extremalSpline_symm_of_even`,
  `Papers.arxiv_2606_22646.global_extremalSpline_not_symm_of_odd`.
* `Papers.arxiv_2606_22646.witness_even_five_four`,
  `Papers.arxiv_2606_22646.witness_odd_two_one`.

## Source correspondence

* `glob_max_1-ENG.tex` (`arXiv:2606.22646`):
  - Section 5, Kalyabin formulas (lines 940–944) and Theorem 1 (lines 946–1103):
    `pointConstSqIcc_zero_even`, `embeddingConstSqIcc_even`, `embeddingConstSqIcc_of_even`,
    `embeddingConstSqIcc_zero`, `embeddingConstSqIcc_two`.
  - Section 6, exact `[0, 1]` constant and spectral problem `\eqref{eq:krzad}` (lines 1105–1142):
    `embeddingConstSqUnit_even`, `embeddingConstSqUnit_of_even`, `minimalEigenvalue_unit_even`.
  - Section 7, symmetry of the extremal function (lines 1144–1173):
    `extremalSpline_evenSymm_iff`, `extremalSpline_symm_or_antisymm_iff`,
    `global_extremalSpline_symm_of_even`, `global_extremalSpline_not_symm_of_odd`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2606_22646

section ExactConstantsIcc

private lemma doubleFactorial_two_mul_succ_sub_one (l : ℕ) :
    ((2 * (l + 1) - 1)‼ : ℝ) = (2 * (l : ℝ) + 1) * ((2 * l - 1)‼ : ℝ) := by
  cases l with
  | zero => simp
  | succ j =>
    have h := Nat.doubleFactorial_add_two (2 * j + 1)
    rw [show 2 * (j + 1 + 1) - 1 = (2 * j + 1) + 2 by omega,
      show 2 * (j + 1) - 1 = 2 * j + 1 by omega, h]
    push_cast; ring

/-- **Central value of `A^2_{n, 2l, [-1, 1]}(0)`**:
for every `l, n : ℕ` with `2 * l < n`,
`A^2_{n, 2l, [-1, 1]}(0) = ((2l - 1)‼)^2 / (2^(2n - 2l - 1) ((n - l - 1)!)^2 (2n - 4l - 1))`.
Here `(0 - 1)‼ = 0‼ = 1` matches the standard convention `(-1)‼ = 1`. -/
theorem pointConstSqIcc_zero_even :
    ∀ {l n : ℕ} (h : 2 * l < n),
      pointConstSqIcc n (2 * l) h 0 =
        (((2 * l - 1)‼ : ℝ) ^ 2) /
          ((2 : ℝ) ^ (2 * n - 2 * l - 1) * (((n - l - 1)! : ℝ) ^ 2) *
            (2 * (n : ℝ) - 4 * l - 1))
  | 0, n, hn => by
    have h0 : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    rw [← h0, pointConstSqIcc_two_mul_sub_one hn (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1),
      pointConstSqUnit_zero_right hn (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)]
    have hquarter : ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) ^ (2 * n - 1) =
        ((2 : ℝ) ^ (2 * n - 1))⁻¹ * ((2 : ℝ) ^ (2 * n - 1))⁻¹ := by
      rw [show (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ by norm_num, mul_pow,
        inv_pow]
    have hpow_ne : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hfac_ne : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - 1).factorial_ne_zero
    have hlin_ne : (2 * (n : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ n := mod_cast hn
      linarith
    have hdf0 : ((2 * 0 - 1 : ℕ)‼ : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
    rw [hdf0, hquarter]
    simp only [mul_zero, Nat.sub_zero, Nat.cast_zero, one_pow]
    field_simp [hpow_ne, hfac_ne, hlin_ne]
    ring
  | l + 1, n, h => by
    have h0mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 : pointConstSqIcc (m + 2) (2 * (l + 1)) h 0 =
        pointConstSqIcc (m + 1) (2 * l + 1) (by omega) 0 -
          ((m + 1 : ℕ) + 1 / 2 : ℝ) * ((legendreIccDeriv (m + 1) (2 * l + 1)).eval 0) ^ 2 :=
      pointConstSqIcc_succ (n := m + 1) (k := 2 * l + 1) (by omega) h0mem
    have h2 := pointConstSqIcc_succ (n := m) (k := 2 * l) (by omega) h0mem
    have hodd0 : (legendreIccDeriv (m + 1) (2 * l + 1)).eval 0 = 0 :=
      legendreIccDeriv_eval_zero_of_odd ⟨l, rfl⟩ (m + 1)
    rw [h1, hodd0, zero_pow two_ne_zero, mul_zero, sub_zero, h2]
    have hih := pointConstSqIcc_zero_even (l := l) (n := m) (by omega)
    have hP := legendreIccDeriv_sub_two_eval_zero_sq_mul (n := m + 2) (m := l) (by omega)
    rw [Nat.add_sub_cancel, mul_comm] at hP
    rw [hih, show (m : ℝ) + 1 / 2 = ((m + 2 : ℕ) : ℝ) - 3 / 2 by push_cast; ring, hP]
    have hfac_eq : m + 2 - (l + 1) - 1 = m - l := by omega
    have hfac_step2 : ((m - l)! : ℝ) = ((m : ℝ) - l) * ((m - l - 1)! : ℝ) := by
      have heq2 : m - l = (m - l - 1) + 1 := by omega
      conv_lhs => rw [heq2, Nat.factorial_succ]
      push_cast
      have hsub : ((m - l - 1 : ℕ) : ℝ) = (m : ℝ) - l - 1 := by
        have : m - l - 1 = m - (l + 1) := by omega
        rw [this, Nat.cast_sub (by omega : l + 1 ≤ m)]
        push_cast; ring
      rw [hsub]; ring
    rw [hfac_eq, hfac_step2, show 2 * (m + 2) - (2 * l + 2) - 1 = 2 * m - 2 * l + 1 by omega,
      show 2 * m - 2 * l + 1 = (2 * m - 2 * l - 1) + 2 by omega, pow_add,
      show (2 : ℝ) ^ 2 = 4 by norm_num,
      doubleFactorial_two_mul_succ_sub_one l,
      show 2 * (m + 2) - 2 * (l + 1) - 1 = (2 * m - 2 * l - 1) + 2 by omega, pow_add,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hne1 : (2 : ℝ) ^ (2 * m - 2 * l - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne2 : ((m - l - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - l - 1).factorial_ne_zero
    have hne3 : ((m : ℝ) - l) ≠ 0 := by
      have : (2 * l + 1 : ℝ) ≤ m := by exact_mod_cast (show 2 * l + 1 ≤ m by omega)
      linarith
    have hne4 : (2 * (m : ℝ) - 4 * l - 1) ≠ 0 := by
      have : (2 * l + 1 : ℝ) ≤ m := by exact_mod_cast (show 2 * l + 1 ≤ m by omega)
      linarith
    push_cast
    rw [show 2 * ((m : ℝ) + 2) - 4 * ((l : ℝ) + 1) - 1 = 2 * (m : ℝ) - 4 * l - 1 by ring]
    field_simp [hne1, hne2, hne3, hne4]
    ring

/-- **Exact embedding constant on `[-1, 1]` for `k = 2l < n`**:
`Λ^2_{n, 2l, [-1, 1]} = ((2l - 1)‼)^2 / (2^(2n - 2l - 1) ((n - l - 1)!)^2 (2n - 4l - 1))`. -/
theorem embeddingConstSqIcc_even {n l : ℕ} (h : 2 * l < n) :
    embeddingConstSqIcc n (2 * l) h =
      (((2 * l - 1)‼ : ℝ) ^ 2) /
        ((2 : ℝ) ^ (2 * n - 2 * l - 1) * (((n - l - 1)! : ℝ) ^ 2) *
          (2 * (n : ℝ) - 4 * l - 1)) := by
  rw [embeddingConstSqIcc_eq_zero_of_even h (even_two_mul l), pointConstSqIcc_zero_even h]

/-- **Exact embedding constant on `[-1, 1]` for even `k < n`**:
`Λ^2_{n, k, [-1, 1]} = ((k - 1)‼)^2 / (2^(2n - k - 1) ((n - k / 2 - 1)!)^2 (2n - 2k - 1))`. -/
theorem embeddingConstSqIcc_of_even {n k : ℕ} (hk : k < n) (heven : Even k) :
    embeddingConstSqIcc n k hk =
      (((k - 1)‼ : ℝ) ^ 2) /
        ((2 : ℝ) ^ (2 * n - k - 1) * (((n - k / 2 - 1)! : ℝ) ^ 2) *
          (2 * (n : ℝ) - 2 * k - 1)) := by
  rcases heven with ⟨l, hk_eq⟩
  rw [← two_mul] at hk_eq
  subst hk_eq
  rw [embeddingConstSqIcc_even hk, Nat.mul_div_right l (by omega)]
  push_cast; ring

/-- **Exact embedding constant on `[-1, 1]` for `k = 0`**:
`Λ^2_{n, 0, [-1, 1]} = 1 / (2^(2n - 1) ((n - 1)!)^2 (2n - 1))`. -/
theorem embeddingConstSqIcc_zero {n : ℕ} (hn : 0 < n) :
    embeddingConstSqIcc n 0 hn =
      1 / ((2 : ℝ) ^ (2 * n - 1) * (((n - 1)! : ℝ) ^ 2) * (2 * (n : ℝ) - 1)) := by
  have h := embeddingConstSqIcc_even (n := n) (l := 0) hn
  have hdf0 : ((2 * 0 - 1 : ℕ)‼ : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
  rw [h, hdf0]
  simp only [mul_zero, Nat.sub_zero, Nat.cast_zero, one_pow, sub_zero]

/-- **Exact embedding constant on `[-1, 1]` for `k = 2`**:
`Λ^2_{n, 2, [-1, 1]} = 1 / (2^(2n - 3) ((n - 2)!)^2 (2n - 5))`. -/
theorem embeddingConstSqIcc_two {n : ℕ} (hn : 2 < n) :
    embeddingConstSqIcc n 2 hn =
      1 / ((2 : ℝ) ^ (2 * n - 3) * (((n - 2)! : ℝ) ^ 2) * (2 * (n : ℝ) - 5)) := by
  have h : embeddingConstSqIcc n 2 hn =
      (((2 * 1 - 1)‼ : ℝ) ^ 2) /
        ((2 : ℝ) ^ (2 * n - 2 * 1 - 1) * (((n - 1 - 1)! : ℝ) ^ 2) *
          (2 * (n : ℝ) - 4 * (1 : ℕ) - 1)) :=
    embeddingConstSqIcc_even (n := n) (l := 1) hn
  rw [h, show 2 * n - 2 * 1 - 1 = 2 * n - 3 by omega, show n - 1 - 1 = n - 2 by omega]
  have hdf1 : ((2 * 1 - 1 : ℕ)‼ : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
  rw [hdf1, one_pow, show 2 * (n : ℝ) - 4 * ((1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) - 5 by
    push_cast; ring]

end ExactConstantsIcc

section ExactConstantsUnit

/-- **Exact embedding constant on `[0, 1]` for `k = 2l < n`**:
`Λ^2_{n, 2l, [0, 1]} = ((2l - 1)‼)^2 / (2^(4n - 6l - 2) ((n - l - 1)!)^2 (2n - 4l - 1))`. -/
theorem embeddingConstSqUnit_even {n l : ℕ} (h : 2 * l < n) :
    embeddingConstSqUnit n (2 * l) h =
      (((2 * l - 1)‼ : ℝ) ^ 2) /
        ((2 : ℝ) ^ (4 * n - 6 * l - 2) * (((n - l - 1)! : ℝ) ^ 2) *
          (2 * (n : ℝ) - 4 * l - 1)) := by
  have hscale := embeddingConstSqIcc_eq_two_pow_mul h
  rw [embeddingConstSqIcc_even h] at hscale
  have hpow_ne : (2 : ℝ) ^ (2 * n - 2 * (2 * l) - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hunit : embeddingConstSqUnit n (2 * l) h =
      (((2 * l - 1)‼ : ℝ) ^ 2) /
        ((2 : ℝ) ^ (2 * n - 2 * l - 1) * (((n - l - 1)! : ℝ) ^ 2) *
          (2 * (n : ℝ) - 4 * l - 1)) / (2 : ℝ) ^ (2 * n - 2 * (2 * l) - 1) :=
    eq_div_of_mul_eq hpow_ne (by linarith)
  rw [hunit, div_div]
  congr 1
  have hexp : (2 : ℝ) ^ (2 * n - 2 * l - 1) * (2 : ℝ) ^ (2 * n - 2 * (2 * l) - 1) =
      (2 : ℝ) ^ (4 * n - 6 * l - 2) := by
    rw [← pow_add, show 2 * n - 2 * l - 1 + (2 * n - 2 * (2 * l) - 1) = 4 * n - 6 * l - 2 by omega]
  linear_combination (((n - l - 1)! : ℝ) ^ 2) * (2 * (n : ℝ) - 4 * l - 1) * hexp

/-- **Exact embedding constant on `[0, 1]` for even `k < n`**:
`Λ^2_{n, k, [0, 1]} = ((k - 1)‼)^2 / (2^(4n - 3k - 2) ((n - k / 2 - 1)!)^2 (2n - 2k - 1))`. -/
theorem embeddingConstSqUnit_of_even {n k : ℕ} (hk : k < n) (heven : Even k) :
    embeddingConstSqUnit n k hk =
      (((k - 1)‼ : ℝ) ^ 2) /
        ((2 : ℝ) ^ (4 * n - 3 * k - 2) * (((n - k / 2 - 1)! : ℝ) ^ 2) *
          (2 * (n : ℝ) - 2 * k - 1)) := by
  rcases heven with ⟨l, hk_eq⟩
  rw [← two_mul] at hk_eq
  subst hk_eq
  rw [embeddingConstSqUnit_even hk, Nat.mul_div_right l (by omega),
    show 3 * (2 * l) = 6 * l by omega]
  push_cast; ring

/-- **Exact minimal weak eigenvalue at `a = 1/2` for even `k < n`**:
the extremal function `extremalSobolev n k hk (1/2) _` is a weak eigenfunction with minimal
eigenvalue `λ = (2^(4n - 3k - 2) ((n - k / 2 - 1)!)^2 (2n - 2k - 1)) / ((k - 1)‼)^2`. -/
theorem minimalEigenvalue_unit_even {n k : ℕ} (hk : k < n) (heven : Even k) :
    IsWeakEigenpair n k hk (1 / 2) (by norm_num)
      ((2 : ℝ) ^ (4 * n - 3 * k - 2) * (((n - k / 2 - 1)! : ℝ) ^ 2) *
        (2 * (n : ℝ) - 2 * k - 1) / (((k - 1)‼ : ℝ) ^ 2))
      (extremalSobolev n k hk (1 / 2) (by norm_num)) := by
  have heig := isWeakEigenpair_extremalSobolev hk (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  have hval : (pointConstSqUnit n k hk (1 / 2))⁻¹ =
      (2 : ℝ) ^ (4 * n - 3 * k - 2) * (((n - k / 2 - 1)! : ℝ) ^ 2) *
        (2 * (n : ℝ) - 2 * k - 1) / (((k - 1)‼ : ℝ) ^ 2) := by
    rw [← embeddingConstSqUnit_eq_half_of_even hk heven,
      embeddingConstSqUnit_of_even hk heven, inv_div]
  rwa [hval] at heig

end ExactConstantsUnit

section ExtremalSplineSymmetry

private lemma poly_eq_of_eventuallyEq_nhdsLT {P Q : ℝ[X]} {a : ℝ}
    (h : (fun x ↦ P.eval x) =ᶠ[𝓝[<] a] fun x ↦ Q.eval x) : P = Q := by
  refine eq_of_infinite_eval_eq P Q fun hfin ↦ ?_
  have hopen : IsOpen ({x : ℝ | P.eval x = Q.eval x} \ {a})ᶜ :=
    (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hmem : a ∈ ({x : ℝ | P.eval x = Q.eval x} \ {a})ᶜ := by simp
  have hev : ∀ᶠ x in 𝓝[<] a, P.eval x ≠ Q.eval x := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with x hx hlt
    intro heq
    exact hx ⟨heq, ne_of_lt hlt⟩
  exact (h.and hev).exists.elim fun _ hpair ↦ hpair.2 hpair.1

private lemma poly_eq_of_eventuallyEq_nhdsGT {P Q : ℝ[X]} {a : ℝ}
    (h : (fun x ↦ P.eval x) =ᶠ[𝓝[>] a] fun x ↦ Q.eval x) : P = Q := by
  refine eq_of_infinite_eval_eq P Q fun hfin ↦ ?_
  have hopen : IsOpen ({x : ℝ | P.eval x = Q.eval x} \ {a})ᶜ :=
    (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hmem : a ∈ ({x : ℝ | P.eval x = Q.eval x} \ {a})ᶜ := by simp
  have hev : ∀ᶠ x in 𝓝[>] a, P.eval x ≠ Q.eval x := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with x hx hgt
    intro heq
    exact hx ⟨heq, ne_of_gt hgt⟩
  exact (h.and hev).exists.elim fun _ hpair ↦ hpair.2 hpair.1

private lemma iterate_derivative_X_sub_C_pow_self'' (a : ℝ) :
    ∀ m : ℕ, derivative^[m] ((X - C a : ℝ[X]) ^ m) = C (m ! : ℝ)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply, derivative_pow_succ, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one, iterate_derivative_C_mul,
      iterate_derivative_X_sub_C_pow_self'' a m, ← C_mul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]

/-- **Non-antisymmetry of `g_{n,k}(\cdot, a)` whenever `a ∈ (0, 1)` and `a ≠ 1/2`**:
just as for even symmetry, a smooth reflection identity `g_{n,k}(1 - x, a) = -g_{n,k}(x, a)` on
`(0, 1)` would force the left and right spline pieces at `a` to agree, contradicting the nonzero
`(2n - 1 - k)`-th derivative jump. -/
theorem extremalSpline_not_antisymm_of_ne_half {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hne : a ≠ 1 / 2) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, extremalSpline n k a (1 - x) ≠ -extremalSpline n k a x := by
  by_contra hall
  push Not at hall
  have h1a_ne : 1 - a ≠ a := fun h ↦ hne (by linarith)
  have hsym_nb : (fun x ↦ -extremalSpline n k a (1 - x)) =ᶠ[𝓝 a]
      fun x ↦ extremalSpline n k a x := by
    filter_upwards [(eventually_gt_nhds ha.1).and (eventually_lt_nhds ha.2)] with x hx
    linarith [hall x hx]
  have hwithinL : (fun x ↦ extremalSpline n k a x) =ᶠ[𝓝[<] a]
      fun x ↦ (extremalSplineLeftPoly n k a).eval x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [extremalSpline_def]
    simp only [le_of_lt hx, ↓reduceIte]
  have hwithinR : (fun x ↦ extremalSpline n k a x) =ᶠ[𝓝[>] a]
      fun x ↦ (extremalSplineRightPoly n k a).eval x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [extremalSpline_def]
    simp only [not_le.mpr hx, ↓reduceIte]
  have hpoly_eq : extremalSplineRightPoly n k a = extremalSplineLeftPoly n k a := by
    rcases lt_or_gt_of_ne h1a_ne with hlt | hgt
    · have hrefL : (fun x ↦ -extremalSpline n k a (1 - x)) =ᶠ[𝓝 a]
          fun x ↦ (-((extremalSplineLeftPoly n k a).comp (1 - X))).eval x := by
        filter_upwards [eventually_gt_nhds (show 1 - a < a from hlt)] with x hx
        have hle : 1 - x ≤ a := by linarith
        rw [extremalSpline_def]
        simp only [hle, ↓reduceIte, eval_neg, eval_comp, eval_sub, eval_one, eval_X]
      have h1 := poly_eq_of_eventuallyEq_nhdsLT
        (((hrefL.symm.trans hsym_nb).filter_mono nhdsWithin_le_nhds).trans hwithinL)
      have h2 := poly_eq_of_eventuallyEq_nhdsGT
        (((hrefL.symm.trans hsym_nb).filter_mono nhdsWithin_le_nhds).trans hwithinR)
      exact h2.symm.trans h1
    · have hrefR : (fun x ↦ -extremalSpline n k a (1 - x)) =ᶠ[𝓝 a]
          fun x ↦ (-((extremalSplineRightPoly n k a).comp (1 - X))).eval x := by
        filter_upwards [eventually_lt_nhds (show a < 1 - a from hgt)] with x hx
        have hnotle : ¬ (1 - x ≤ a) := by linarith
        rw [extremalSpline_def]
        simp only [hnotle, ↓reduceIte, eval_neg, eval_comp, eval_sub, eval_one, eval_X]
      have h1 := poly_eq_of_eventuallyEq_nhdsLT
        (((hrefR.symm.trans hsym_nb).filter_mono nhdsWithin_le_nhds).trans hwithinL)
      have h2 := poly_eq_of_eventuallyEq_nhdsGT
        (((hrefR.symm.trans hsym_nb).filter_mono nhdsWithin_le_nhds).trans hwithinR)
      exact h2.symm.trans h1
  have hsub := extremalSplineRightPoly_sub_leftPoly hk a
  rw [hpoly_eq, sub_self] at hsub
  have hev := congrArg (fun p : ℝ[X] ↦ (derivative^[2 * n - 1 - k] p).eval a) hsub
  have hder0 : derivative^[2 * n - 1 - k] (0 : ℝ[X]) = 0 :=
    Function.iterate_fixed (map_zero derivative) _
  rw [hder0, eval_zero, iterate_derivative_C_mul, iterate_derivative_X_sub_C_pow_self'', eval_mul,
    eval_C, eval_C, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (2 * n - 1 - k).factorial_ne_zero)]
    at hev
  exact pow_ne_zero (n - k) (by norm_num : (-1 : ℝ) ≠ 0) hev.symm

/-- **Exact even-symmetry criterion for `g_{n,k}(\cdot, a)`**:
for `k < n` and `a ∈ (0, 1)`, `g_{n,k}(1 - x, a) = g_{n,k}(x, a)` for all `x ∈ (0, 1)` iff
`a = 1/2` and `k` is even. -/
theorem extremalSpline_evenSymm_iff {n k : ℕ} (hk : k < n) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, extremalSpline n k a (1 - x) = extremalSpline n k a x) ↔
      a = 1 / 2 ∧ Even k := by
  constructor
  · intro hsym
    have ha_half : a = 1 / 2 := by
      by_contra hne
      obtain ⟨x, hx, hneq⟩ := extremalSpline_not_symm_of_ne_half hk ha hne
      exact hneq (hsym x hx)
    refine ⟨ha_half, ?_⟩
    subst ha_half
    by_contra hnotEven
    have hodd : Odd k := Nat.not_even_iff_odd.mp hnotEven
    have hleft_zero : extremalSplineLeftPoly n k (1 / 2) = 0 := by
      refine poly_eq_of_eventuallyEq_nhdsLT (a := (1 / 2 : ℝ)) ?_
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)), self_mem_nhdsWithin] with x hxI hlt
      have h1 := hsym x hxI
      have h2 := extremalSpline_antisymm_half hk hodd x
      have hx0 : extremalSpline n k (1 / 2) x = 0 := by linarith
      rw [extremalSpline_def] at hx0
      simpa only [hlt.le, ↓reduceIte, eval_zero] using hx0
    have hpos := pointConstSqUnit_pos hk (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    rw [pointConstSqUnit_eq_extremalSplineDeriv hk (by norm_num), extremalSplineDeriv_def] at hpos
    simp only [le_refl, ↓reduceIte, hleft_zero, Function.iterate_fixed (map_zero derivative),
      eval_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨rfl, heven⟩ x _
    exact extremalSpline_symm_half hk heven x

/-- **Exact symmetry-up-to-sign criterion for `g_{n,k}(\cdot, a)`**:
for `k < n` and `a ∈ (0, 1)`, `g_{n,k}(\cdot, a)` is symmetric or antisymmetric about `x = 1/2` iff
`a = 1/2`. -/
theorem extremalSpline_symm_or_antisymm_iff {n k : ℕ} (hk : k < n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ((∀ x ∈ Set.Ioo (0 : ℝ) 1, extremalSpline n k a (1 - x) = extremalSpline n k a x) ∨
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, extremalSpline n k a (1 - x) = -extremalSpline n k a x)) ↔
      a = 1 / 2 := by
  constructor
  · rintro (hsym | hanti)
    · by_contra hne
      obtain ⟨x, hx, hneq⟩ := extremalSpline_not_symm_of_ne_half hk ha hne
      exact hneq (hsym x hx)
    · by_contra hne
      obtain ⟨x, hx, hneq⟩ := extremalSpline_not_antisymm_of_ne_half hk ha hne
      exact hneq (hanti x hx)
  · rintro rfl
    rcases Nat.even_or_odd k with heven | hodd
    · exact Or.inl fun x _ ↦ extremalSpline_symm_half hk heven x
    · exact Or.inr fun x _ ↦ extremalSpline_antisymm_half hk hodd x

/-- **Global extremal symmetry for even `k`**:
for even `k < n`, any global maximizer `a ∈ [0, 1]` of `A^2_{n,k,[0,1]}` equals `1/2`, and its
extremal spline satisfies `g_{n,k}(1 - x, a) = g_{n,k}(x, a)` for all `x ∈ ℝ`. -/
theorem global_extremalSpline_symm_of_even {n k : ℕ} (hk : k < n) (heven : Even k) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (pointConstSqUnit n k hk) (Set.Icc (0 : ℝ) 1) a) :
    a = 1 / 2 ∧ ∀ x : ℝ, extremalSpline n k a (1 - x) = extremalSpline n k a x := by
  have ha_half : a = 1 / 2 := by
    by_contra hne
    have hlt := pointConstSqUnit_lt_half_of_even hk heven ha hne
    have hle := isMaxOn_iff.mp hmax (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    linarith
  exact ⟨ha_half, fun x ↦ ha_half ▸ extremalSpline_symm_half hk heven x⟩

/-- **Global extremal non-symmetry for odd `k`**:
for odd `k < n`, any global maximizer `a ∈ [0, 1]` of `A^2_{n,k,[0,1]}` lies in `(0, 1) \ {1/2}`,
and its extremal spline `g_{n,k}(\cdot, a)` is neither symmetric nor antisymmetric on `(0, 1)`. -/
theorem global_extremalSpline_not_symm_of_odd {n k : ℕ} (hk : k < n) (hodd : Odd k) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (pointConstSqUnit n k hk) (Set.Icc (0 : ℝ) 1) a) :
    a ∈ Set.Ioo (0 : ℝ) 1 ∧ a ≠ 1 / 2 ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, extremalSpline n k a (1 - x) ≠ extremalSpline n k a x) ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, extremalSpline n k a (1 - x) ≠ -extremalSpline n k a x) := by
  have hnear := (isMaxOn_pointConstSqUnit_iff_nearest_half hk ha).mp hmax
  have ha_ne : a ≠ 1 / 2 := by
    rintro rfl
    have heven := (isLocalMax_pointConstSqUnit_half_iff hk).mp hnear.2.1
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  exact ⟨hnear.1, ha_ne, extremalSpline_not_symm_of_ne_half hk hnear.1 ha_ne,
    extremalSpline_not_antisymm_of_ne_half hk hnear.1 ha_ne⟩

end ExtremalSplineSymmetry

section ConcreteDomainWitnesses

/-- **Concrete intended-domain witness (even order `n = 5, k = 4`)**:
in `W^{5,2}_0`, `Λ^2_{5,4,[-1,1]} = 9 / 128`, `Λ^2_{5,4,[0,1]} = 9 / 256`, `1/2` is the unique
global maximizer on `[0, 1]`, and the Sobolev extremal `extremalSobolev 5 4 _ (1/2) _` is a nonzero
weak eigenfunction with eigenvalue `256 / 9` and an even-symmetric spline. -/
theorem witness_even_five_four :
    embeddingConstSqIcc 5 4 (by omega) = 9 / 128 ∧
      embeddingConstSqUnit 5 4 (by omega) = 9 / 256 ∧
      IsMaxOn (pointConstSqUnit 5 4 (by omega)) (Set.Icc (0 : ℝ) 1) (1 / 2) ∧
      IsWeakEigenpair (n := 5) (k := 4) (by omega) (1 / 2) (by norm_num) (256 / 9)
        (extremalSobolev 5 4 (by omega) (1 / 2) (by norm_num)) ∧
      (∀ x : ℝ, extremalSpline 5 4 (1 / 2) (1 - x) = extremalSpline 5 4 (1 / 2) x) := by
  have hIcc : embeddingConstSqIcc 5 4 (by omega) = 9 / 128 := by
    have h := embeddingConstSqIcc_even (n := 5) (l := 2) (by omega)
    rw [h]
    norm_num [Nat.doubleFactorial, Nat.factorial]
  have hUnit : embeddingConstSqUnit 5 4 (by omega) = 9 / 256 := by
    have h := embeddingConstSqUnit_even (n := 5) (l := 2) (by omega)
    rw [h]
    norm_num [Nat.doubleFactorial, Nat.factorial]
  have hMax : IsMaxOn (pointConstSqUnit 5 4 (by omega)) (Set.Icc (0 : ℝ) 1) (1 / 2) := by
    refine isMaxOn_iff.mpr fun y hy ↦ ?_
    by_cases hyh : y = 1 / 2
    · rw [hyh]
    · exact (pointConstSqUnit_lt_half_of_even (n := 5) (k := 4) (by omega) (by decide) hy hyh).le
  have hEig : IsWeakEigenpair (n := 5) (k := 4) (by omega) (1 / 2) (by norm_num) (256 / 9)
      (extremalSobolev 5 4 (by omega) (1 / 2) (by norm_num)) := by
    have h := minimalEigenvalue_unit_even (n := 5) (k := 4) (by omega) (by decide)
    convert h using 1
    norm_num [Nat.doubleFactorial, Nat.factorial]
  exact ⟨hIcc, hUnit, hMax, hEig, extremalSpline_symm_half (n := 5) (k := 4) (by omega) (by decide)⟩

/-- **Concrete intended-domain witness (odd order `n = 2, k = 1`)**:
in `W^{2,2}_0(0, 1)`, `1/2` is a strict local minimum (`A^2_{2,1}(1/2) = 1/16`), the exact global
embedding constant is `Λ^2_{2,1,[0,1]} = 1/12` attained at the two symmetric non-midpoint zeros
`x_± = (1 ± 1/√3)/2`, and the resulting global extremal spline is non-symmetric. -/
theorem witness_odd_two_one :
    let xL : ℝ := (1 - 1 / Real.sqrt 3) / 2
    IsLocalMin (pointConstSqUnit 2 1 (by omega)) (1 / 2) ∧
      pointConstSqUnit 2 1 (by omega) (1 / 2) = 1 / 16 ∧
      xL ∈ Set.Ioo (0 : ℝ) 1 ∧ xL ≠ 1 / 2 ∧
      IsMaxOn (pointConstSqUnit 2 1 (by omega)) (Set.Icc (0 : ℝ) 1) xL ∧
      embeddingConstSqUnit 2 1 (by omega) = 1 / 12 ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, extremalSpline 2 1 xL (1 - x) ≠ extremalSpline 2 1 xL x) := by
  intro xL
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1s3_lt : 1 / Real.sqrt 3 < 1 := by
    rw [div_lt_one hs3]
    have hsq : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsq3]; norm_num
    nlinarith
  have hxL_Ioo : xL ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [xL]
    have hpos : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr hs3
    exact ⟨by linarith, by linarith⟩
  have hxL_ne : xL ≠ 1 / 2 := by
    dsimp only [xL]
    have hpos : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr hs3
    linarith
  have hmin : IsLocalMin (pointConstSqUnit 2 1 (by omega)) (1 / 2) :=
    (isLocalMin_pointConstSqUnit_half_iff (n := 2) (k := 1) (by omega)).mpr (by decide)
  have hval_formula : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      pointConstSqUnit 2 1 (by omega) x = -(x ^ 2 - x) * (3 * (x ^ 2 - x) + 1) := by
    intro x hx
    rw [pointConstSqUnit_one_right (n := 2) (by omega) hx]
    norm_num [Nat.factorial]
  have hhalf : pointConstSqUnit 2 1 (by omega) (1 / 2) = 1 / 16 := by
    rw [hval_formula (1 / 2) (by norm_num)]; norm_num
  have htL : xL ^ 2 - xL = -(1 / 6) := by
    dsimp only [xL]
    have hinv : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hsq3]
    linear_combination (1 / 4 : ℝ) * hinv
  have hvalL : pointConstSqUnit 2 1 (by omega) xL = 1 / 12 := by
    rw [hval_formula xL (Ioo_subset_Icc_self hxL_Ioo), htL]; norm_num
  have hmaxL : IsMaxOn (pointConstSqUnit 2 1 (by omega)) (Set.Icc (0 : ℝ) 1) xL := by
    refine isMaxOn_iff.mpr fun y hy ↦ ?_
    rw [hval_formula y hy, hvalL]
    nlinarith [sq_nonneg (y ^ 2 - y + 1 / 6)]
  have hemb : embeddingConstSqUnit 2 1 (by omega) = 1 / 12 := by
    rw [embeddingConstSqUnit_eq_of_isMaxOn (by omega) (Ioo_subset_Icc_self hxL_Ioo)
      (isMaxOn_iff.mp hmaxL), hvalL]
  have hns := (global_extremalSpline_not_symm_of_odd (n := 2) (k := 1) (by omega) (by decide)
    (Ioo_subset_Icc_self hxL_Ioo) hmaxL).2.2.1
  exact ⟨hmin, hhalf, hxL_Ioo, hxL_ne, hmaxL, hemb, hns⟩

end ConcreteDomainWitnesses

end Papers.arxiv_2606_22646
