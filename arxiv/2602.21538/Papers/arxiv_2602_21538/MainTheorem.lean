module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendry M. Lim, "Normal-ordered equivalent
   of the Weyl ordering of $\hat{q}^j \hat{p}^k$", arXiv:2602.21538 (v1),
   https://arxiv.org/abs/2602.21538v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21538.Combinatorics
public import Papers.arxiv_2602_21538.Defs
public import Papers.arxiv_2602_21538.WeylModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem, Symmetry Relations, and Bivariate Quantization

This module proves the main results of Hendry M. Lim, *Normal-ordered equivalent of the Weyl
ordering of $\hat{q}^j \hat{p}^k$* (`arXiv:2602.21538v1`):

- **Normal ordering of `∏ (a† + t_r a)` (`Eqs. (157), (267)`)**: `generalSignProduct_eq_normalOrder`
  (general `CommRing R` weights `t : Fin n → R`), `weylOrderForced_eq_ladder_normalOrder`
  (general `0 < ℏ` and `ℏ = 1` forms), and the explicit `j + k = 3` expansion
  `generalSignProduct_three`.
- **Main Theorem (`Eqs. (196), (199)`)**: `weylOrderDistinct_eq_normalOrder` and
  `weylOrderForced_eq_normalOrder` (general `0 < ℏ`, repairing `\hbar^{(j+k)/2}`),
  their natural-units `ℏ = 1` specializations `*_unit`, the ladder-operator formulation
  `weylOrderDistinct_eq_normalOrder_of_ladder`, the `ℏ = 2` counterexample
  `weylOrderDistinct_hbar_two_ne_unit_normalOrder`, and PBW coefficient uniqueness in
  `WeylAlgebra ℂ Unit` (`weylOrderDistinct_normalOrder_coeff_unique`).
- **Symmetry relations and self-adjointness (`Eqs. (211), (214)`, `preprint_1.tex:218`)**:
  `zetaSum_symm`, `hCoeffUnit_symm`, `hCoeff_symm`, `hCoeffUnit_odd_mid_eq_zero`,
  `hCoeff_odd_mid_eq_zero`, `weylStar_weylOrderDistinct`, `star_hCoeff`, and
  `weylStar_normalOrder_pair`.
- **Bivariate polynomial quantization (`Eq. (125)`)**: `card_distinctOrderings`,
  `choose_mul_factorial_eq`, `weylQuantize_eq_normalOrder`, and `map_weylQuantize_eq_normalOrder`.

## Main declarations

- `Papers.arxiv_2602_21538.generalSignProduct_eq_normalOrder`,
  `Papers.arxiv_2602_21538.weylOrderForced_eq_ladder_normalOrder`: normal-ordered expansion of
  `∏ (a† + t_r a)`.
- `Papers.arxiv_2602_21538.weylOrderDistinct_eq_normalOrder`,
  `Papers.arxiv_2602_21538.weylOrderDistinct_eq_normalOrder_unit`,
  `Papers.arxiv_2602_21538.weylOrderDistinct_normalOrder_coeff_unique`: Main Theorem and PBW
  uniqueness.
- `Papers.arxiv_2602_21538.hCoeff_symm`, `Papers.arxiv_2602_21538.hCoeff_odd_mid_eq_zero`,
  `Papers.arxiv_2602_21538.weylStar_weylOrderDistinct`,
  `Papers.arxiv_2602_21538.weylStar_normalOrder_pair`: symmetry and self-adjointness.
- `Papers.arxiv_2602_21538.weylQuantize_eq_normalOrder`,
  `Papers.arxiv_2602_21538.map_weylQuantize_eq_normalOrder`: bivariate quantization in
  normal-ordered form.

## Source correspondence

- `preprint_1.tex:125-127` — `card_distinctOrderings`, `choose_mul_factorial_eq`,
  `weylQuantize_eq_normalOrder`, `map_weylQuantize_eq_normalOrder`.
- `preprint_1.tex:156-161,267-269` — `generalSignProduct_eq_normalOrder`,
  `weylOrderForced_eq_ladder_normalOrder`, `generalSignProduct_three`.
- `preprint_1.tex:196-200` — `weylOrderDistinct_eq_normalOrder`,
  `weylOrderDistinct_eq_normalOrder_unit`, `weylOrderDistinct_normalOrder_coeff_unique`.
- `preprint_1.tex:211-218` — `hCoeff_symm`, `hCoeff_odd_mid_eq_zero`, `weylStar_weylOrderDistinct`,
  `star_hCoeff`, `weylStar_normalOrder_pair`.

## Formalization Notes

- Eqs. (156) and (199) (`preprint_1.tex:156,199`) omit `\hbar^{(j+k)/2}` after defining
  `\hat{a} = (\hat{q} + i\hat{p})/\sqrt{2\hbar}` (`preprint_1.tex:135`); repaired via `hCoeff`
  and refuted for `\hbar = 2`, `(j, k) = (1, 0)` in
  `weylOrderDistinct_hbar_two_ne_unit_normalOrder`.
-/

public section

namespace Papers.arxiv_2602_21538

open scoped Nat

/-! ### 1. Normal Ordering of General Sign Products `∏ (a† + t_r a)` (`Eqs. (157), (267)`) -/

section GeneralSignProductNormalOrder

private lemma list_finRange_add_one_mt (N : ℕ) :
    List.finRange (N + 1) = (List.finRange N).map Fin.castSucc ++ [Fin.last N] := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  simp only [List.length_finRange] at hi1
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi1) with hi | rfl
  · rw [List.getElem_append_left (by simpa using hi)]
    simp
  · rw [List.getElem_append_right (by simp)]
    simp [Fin.ext_iff]

private lemma a_pow_mul_aDag_alg {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) (s : ℕ) :
    a ^ s * aDag = aDag * a ^ s + (s : R) • a ^ (s - 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have haa : a * aDag = aDag * a + 1 := sub_eq_iff_eq_add'.mp hccr
    calc
      a ^ (s + 1) * aDag = a ^ s * (a * aDag) := by rw [pow_succ, mul_assoc]
      _ = a ^ s * (aDag * a + 1) := by rw [haa]
      _ = (a ^ s * aDag) * a + a ^ s := by rw [mul_add, mul_one, mul_assoc]
      _ = (aDag * a ^ s + (s : R) • a ^ (s - 1)) * a + a ^ s := by rw [ih]
      _ = aDag * a ^ (s + 1) + (s : R) • (a ^ (s - 1) * a) + a ^ s := by
          rw [add_mul, mul_assoc, ← pow_succ, Algebra.smul_mul_assoc]
      _ = aDag * a ^ (s + 1) + ((s + 1 : ℕ) : R) • a ^ s := by
          cases s with
          | zero => simp
          | succ s =>
            rw [Nat.add_sub_cancel, ← pow_succ, add_assoc]
            congr 1
            simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]

private lemma generalSignProduct_succ {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (a aDag : A) (n : ℕ) (t : Fin (n + 1) → R) :
    generalSignProduct a aDag t =
      generalSignProduct a aDag (t ∘ Fin.castSucc) * (aDag + t (Fin.last n) • a) := by
  rw [generalSignProduct_def, generalSignProduct_def, list_finRange_add_one_mt, List.map_append,
    List.map_singleton, List.prod_append, List.prod_singleton, List.map_map]
  rfl

private lemma generalSignProduct_eq_normalOrder_aux {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {a aDag : A} (hccr : a * aDag - aDag * a = 1) :
    ∀ (n N : ℕ), n ≤ N → ∀ (t : Fin n → R),
      generalSignProduct a aDag t =
        ∑ u ∈ Finset.range (N + 1),
          ∑ v ∈ Finset.range (N + 1),
            (MvPolynomial.aeval t (etaPoly n u v)) • (aDag ^ (n - 2 * u - v) * a ^ v)
  | 0, N, _, t => by
    have hsum :
        (∑ u ∈ Finset.range (N + 1),
            ∑ v ∈ Finset.range (N + 1),
              (MvPolynomial.aeval t (etaPoly 0 u v)) •
                (aDag ^ (0 - 2 * u - v) * a ^ v)) =
          (MvPolynomial.aeval t (etaPoly 0 0 0)) • (aDag ^ (0 - 2 * 0 - 0) * a ^ 0) := by
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · intro v _ hv
          simp [etaPoly_zero, hv]
        · intro h0
          exact (h0 (Finset.mem_range.mpr (Nat.succ_pos N))).elim
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp [etaPoly_zero, hu]
      · intro h0
        exact (h0 (Finset.mem_range.mpr (Nat.succ_pos N))).elim
    rw [hsum]
    simp [generalSignProduct_def]
  | n + 1, N, hn, t => by
    have ih := generalSignProduct_eq_normalOrder_aux hccr n N (Nat.le_of_succ_le hn)
      (t ∘ Fin.castSucc)
    rw [generalSignProduct_succ, ih, Finset.sum_mul]
    have hsplit :
        (∑ u ∈ Finset.range (N + 1),
            (∑ v ∈ Finset.range (N + 1),
              (MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
                (aDag ^ (n - 2 * u - v) * a ^ v)) *
            (aDag + t (Fin.last n) • a)) =
          (∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.range (N + 1),
            (MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
              (aDag ^ (n + 1 - 2 * u - v) * a ^ v)) +
          (∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.range (N + 1),
            (((v : ℕ) : R) * MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
              (aDag ^ (n - 2 * u - v) * a ^ (v - 1))) +
          (∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.range (N + 1),
            (t (Fin.last n) * MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
              (aDag ^ (n - 2 * u - v) * a ^ (v + 1))) := by
      have hrow : ∀ u ∈ Finset.range (N + 1),
          (∑ v ∈ Finset.range (N + 1),
              (MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
                (aDag ^ (n - 2 * u - v) * a ^ v)) *
            (aDag + t (Fin.last n) • a) =
            (∑ v ∈ Finset.range (N + 1),
              (MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
                (aDag ^ (n + 1 - 2 * u - v) * a ^ v)) +
            (∑ v ∈ Finset.range (N + 1),
              (((v : ℕ) : R) * MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
                (aDag ^ (n - 2 * u - v) * a ^ (v - 1))) +
            (∑ v ∈ Finset.range (N + 1),
              (t (Fin.last n) * MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
                (aDag ^ (n - 2 * u - v) * a ^ (v + 1))) := by
        intro u _
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : 2 * u + v ≤ n
        · rw [Algebra.smul_mul_assoc, mul_add, mul_assoc (aDag ^ (n - 2 * u - v)),
            a_pow_mul_aDag_alg (R := R) hccr v, mul_add, ← mul_assoc, ← pow_succ,
            show n - 2 * u - v + 1 = n + 1 - 2 * u - v by omega,
            Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_assoc, ← pow_succ,
            smul_add, smul_add, smul_smul, smul_smul, mul_comm _ ((v : ℕ) : R),
            mul_comm _ (t (Fin.last n)), add_assoc]
        · have hlt : n < 2 * u + v := Nat.lt_of_not_ge huv
          simp [etaPoly_eq_zero_of_lt hlt]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hT1 :
        (∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.range (N + 1),
            (MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
              (aDag ^ (n + 1 - 2 * u - v) * a ^ v)) =
          ∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.range (N + 1),
            (MvPolynomial.aeval t (MvPolynomial.rename Fin.castSucc (etaPoly n u v))) •
              (aDag ^ (n + 1 - 2 * u - v) * a ^ v) := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [MvPolynomial.aeval_rename]
    have hT2 :
        (∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.range (N + 1),
            (((v : ℕ) : R) * MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
              (aDag ^ (n - 2 * u - v) * a ^ (v - 1))) =
          ∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.range (N + 1),
            (MvPolynomial.aeval t
              (if 1 ≤ u then
                ((v + 1 : ℕ) : MvPolynomial (Fin (n + 1)) ℤ) *
                  MvPolynomial.rename Fin.castSucc (etaPoly n (u - 1) (v + 1))
              else 0)) •
              (aDag ^ (n + 1 - 2 * u - v) * a ^ v) := by
      have hinner : ∀ u : ℕ,
          (∑ v ∈ Finset.range (N + 1),
              (((v : ℕ) : R) * MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
                (aDag ^ (n - 2 * u - v) * a ^ (v - 1))) =
            ∑ v ∈ Finset.range (N + 1),
              (((v + 1 : ℕ) : R) * MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u (v + 1))) •
                (aDag ^ (n - 2 * u - (v + 1)) * a ^ v) := by
        intro u
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        have htop : MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u (N + 1)) = 0 := by
          rw [etaPoly_eq_zero_of_lt (by omega : n < 2 * u + (N + 1)), map_zero]
        simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, htop, mul_zero,
          Nat.add_sub_cancel]
      simp_rw [hinner]
      rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ']
      have htop_u : ∀ v ∈ Finset.range (N + 1),
          (((v + 1 : ℕ) : R) * MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n N (v + 1))) =
            0 := by
        intro v _
        rw [etaPoly_eq_zero_of_lt (by omega : n < 2 * N + (v + 1)), map_zero, mul_zero]
      have htop_sum :
          (∑ v ∈ Finset.range (N + 1),
              (((v + 1 : ℕ) : R) *
                MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n N (v + 1))) •
                (aDag ^ (n - 2 * N - (v + 1)) * a ^ v)) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by rw [htop_u v hv, zero_smul]
      rw [htop_sum, add_zero]
      have hbot_sum :
          (∑ v ∈ Finset.range (N + 1),
              (MvPolynomial.aeval t
                (if 1 ≤ (0 : ℕ) then
                  ((v + 1 : ℕ) : MvPolynomial (Fin (n + 1)) ℤ) *
                    MvPolynomial.rename Fin.castSucc (etaPoly n (0 - 1) (v + 1))
                else 0)) •
                (aDag ^ (n + 1 - 2 * 0 - v) * a ^ v)) = 0 := by
        simp
      rw [hbot_sum, add_zero]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [show 1 ≤ u + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, map_mul, map_natCast,
        MvPolynomial.aeval_rename]
      have hexp : n - 2 * u - (v + 1) = n + 1 - 2 * (u + 1) - v := by omega
      rw [hexp]
    have hT3 :
        (∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.range (N + 1),
            (t (Fin.last n) * MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u v)) •
              (aDag ^ (n - 2 * u - v) * a ^ (v + 1))) =
          ∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.range (N + 1),
            (MvPolynomial.aeval t
              (if 1 ≤ v then
                MvPolynomial.X (Fin.last n) *
                  MvPolynomial.rename Fin.castSucc (etaPoly n u (v - 1))
              else 0)) •
              (aDag ^ (n + 1 - 2 * u - v) * a ^ v) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have htop : MvPolynomial.aeval (t ∘ Fin.castSucc) (etaPoly n u N) = 0 := by
        rw [etaPoly_eq_zero_of_lt (by omega : n < 2 * u + N), map_zero]
      simp only [htop, mul_zero, zero_smul, add_zero, show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte,
        map_zero]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [show 1 ≤ v + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, map_mul,
        MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
      have hexp : n - 2 * u - v = n + 1 - 2 * u - (v + 1) := by omega
      rw [hexp]
    rw [hsplit, hT1, hT2, hT3]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← add_smul, ← add_smul, ← map_add, ← map_add, ← etaPoly_succ]

/-- **Normal ordering of `∏_{r=0}^{n-1} (a† + t_r a)` (`Eq. (157)`)**: for any `[CommRing R]`,
`[Ring A]`, `[Algebra R A]` with `[a, a†] = 1` and weights `t : Fin n → R`, expanding the product
in normal-ordered form yields the polynomials `etaPoly n u v`. -/
theorem generalSignProduct_eq_normalOrder {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {a aDag : A} (hccr : a * aDag - aDag * a = 1) (n : ℕ) (t : Fin n → R) :
    generalSignProduct a aDag t =
      ∑ u ∈ Finset.range (n / 2 + 1),
        ∑ v ∈ Finset.range (n - 2 * u + 1),
          (MvPolynomial.aeval t (etaPoly n u v)) • (aDag ^ (n - 2 * u - v) * a ^ v) := by
  rw [generalSignProduct_eq_normalOrder_aux hccr n n le_rfl t]
  have houter :
      (∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
          (MvPolynomial.aeval t (etaPoly n u v)) • (aDag ^ (n - 2 * u - v) * a ^ v)) =
        ∑ u ∈ Finset.range (n / 2 + 1), ∑ v ∈ Finset.range (n + 1),
          (MvPolynomial.aeval t (etaPoly n u v)) • (aDag ^ (n - 2 * u - v) * a ^ v) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun u hu hnot ↦ ?_).symm
    simp only [Finset.mem_range, not_lt] at hu hnot
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [etaPoly_eq_zero_of_lt (by omega : n < 2 * u + v), map_zero, zero_smul]
  rw [houter]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_le : u ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun v hv hnot ↦ ?_).symm
  simp only [Finset.mem_range, not_lt] at hv hnot
  rw [etaPoly_eq_zero_of_lt (by omega : n < 2 * u + v), map_zero, zero_smul]

/-- **Normal-ordered forced-ordering expansion (`Eq. (156)`, general `0 < ℏ`)**: expresses
`weylOrderForced q p j k` as a sum over forced orderings `σ` of normal-ordered monomials weighted
by `etaPoly (j + k) u v`. -/
theorem weylOrderForced_eq_ladder_normalOrder {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) {q p : A} (hqp : q * p - p * q = (Complex.I * (ℏ : ℂ)) • 1)
    (j k : ℕ) :
    weylOrderForced q p j k =
      (((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k) /
          ((Real.sqrt 2 : ℂ) ^ (j + k) * ((j + k).factorial : ℂ))) •
        ∑ σ : Equiv.Perm (Fin (j + k)),
          ∑ u ∈ Finset.range ((j + k) / 2 + 1),
            ∑ v ∈ Finset.range (j + k - 2 * u + 1),
              (MvPolynomial.aeval (stdSign j k ∘ σ) (etaPoly (j + k) u v)) •
                (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v) := by
  rw [weylOrderForced_eq_ladderSignProduct hℏ q p j k]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod :
      ladderSignProduct (annihilationOfQP ℏ q p) (creationOfQP ℏ q p) j k σ =
        generalSignProduct (annihilationOfQP ℏ q p) (creationOfQP ℏ q p) (stdSign j k ∘ σ) := by
    rw [ladderSignProduct_def, generalSignProduct_def]
    rfl
  rw [hprod]
  exact generalSignProduct_eq_normalOrder (ccr_ladder_of_qp hℏ hqp) (j + k) (stdSign j k ∘ σ)

/-- Natural-units (`ℏ = 1`) specialization matching Eq. (156) verbatim. -/
theorem weylOrderForced_eq_ladder_normalOrder_unit {A : Type*} [Ring A] [Algebra ℂ A]
    {q p : A} (hqp : q * p - p * q = Complex.I • 1) (j k : ℕ) :
    weylOrderForced q p j k =
      (Complex.I ^ k / ((Real.sqrt 2 : ℂ) ^ (j + k) * ((j + k).factorial : ℂ))) •
        ∑ σ : Equiv.Perm (Fin (j + k)),
          ∑ u ∈ Finset.range ((j + k) / 2 + 1),
            ∑ v ∈ Finset.range (j + k - 2 * u + 1),
              (MvPolynomial.aeval (stdSign j k ∘ σ) (etaPoly (j + k) u v)) •
                (creationOfQP 1 q p ^ (j + k - 2 * u - v) * annihilationOfQP 1 q p ^ v) := by
  have hqp1 : q * p - p * q = (Complex.I * ((1 : ℝ) : ℂ)) • 1 := by simpa using hqp
  simpa using weylOrderForced_eq_ladder_normalOrder (show (0 : ℝ) < 1 by norm_num) hqp1 j k

/-- **Explicit `j + k = 3` expansion (`Eq. (267)`)**: for any `[CommRing R]` and `[Algebra R A]`
with `[a, a†] = 1`, `∏_{r=0}^2 (a† + s_r a)` expands explicitly as six normal-ordered terms. -/
theorem generalSignProduct_three {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {a aDag : A} (hccr : a * aDag - aDag * a = 1) (s : Fin 3 → R) :
    generalSignProduct a aDag s =
      aDag ^ 3 + (s 0 + s 1 + s 2) • (aDag ^ 2 * a) +
        (s 0 * s 1 + s 0 * s 2 + s 1 * s 2) • (aDag * a ^ 2) +
        (s 0 * s 1 * s 2) • a ^ 3 +
        (2 * s 0 + s 1) • aDag + (2 * s 0 * s 1 + s 0 * s 2) • a := by
  have h00 : MvPolynomial.aeval s (etaPoly 3 0 0) = 1 := by
    simp only [etaPoly_succ, etaPoly_zero]
    norm_num [MvPolynomial.aeval_rename]
  have h01 : MvPolynomial.aeval s (etaPoly 3 0 1) = s 0 + s 1 + s 2 := by
    simp only [etaPoly_succ, etaPoly_zero]
    norm_num [MvPolynomial.aeval_rename]
  have h02 : MvPolynomial.aeval s (etaPoly 3 0 2) = s 0 * s 1 + s 0 * s 2 + s 1 * s 2 := by
    simp only [etaPoly_succ, etaPoly_zero]
    norm_num [MvPolynomial.aeval_rename]
    ring
  have h03 : MvPolynomial.aeval s (etaPoly 3 0 3) = s 0 * s 1 * s 2 := by
    simp only [etaPoly_succ, etaPoly_zero]
    norm_num [MvPolynomial.aeval_rename]
    ring
  rw [generalSignProduct_eq_normalOrder hccr 3 s]
  norm_num [Finset.sum_range_succ]
  rw [h00, h01, h02, h03, aeval_etaPoly_three_one_zero, aeval_etaPoly_three_one_one]
  simp only [one_smul]
  abel

end GeneralSignProductNormalOrder

/-! ### 2. Main Theorem, `ℏ = 2` Counterexample, and PBW Uniqueness (`Eqs. (196), (199)`) -/

section MainTheoremSection

private lemma aeval_intCast_comp {n : ℕ} (f : Fin n → ℤ) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval (fun r ↦ (f r : ℂ)) p = ((MvPolynomial.aeval f p : ℤ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- **Main Theorem (`Eqs. (196), (199)`, general `0 < ℏ`)**: for any `[Ring A] [Algebra ℂ A]` and
canonical pair `q, p : A` with `[q, p] = i\hbar` (`0 < \hbar`), the Weyl ordering
`weylOrderDistinct q p j k` equals its normal-ordered expansion with coefficients `hCoeff ℏ j k u v`
(repairing Eq. (199) with the missing `\hbar^{(j+k)/2}` factor). -/
theorem weylOrderDistinct_eq_normalOrder {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) {q p : A} (hqp : q * p - p * q = (Complex.I * (ℏ : ℂ)) • 1)
    (j k : ℕ) :
    weylOrderDistinct q p j k =
      ∑ u ∈ Finset.range ((j + k) / 2 + 1),
        ∑ v ∈ Finset.range (j + k - 2 * u + 1),
          hCoeff ℏ j k u v •
            (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v) := by
  let a := annihilationOfQP ℏ q p
  let aDag := creationOfQP ℏ q p
  rw [← weylOrderForced_eq_weylOrderDistinct, weylOrderForced_eq_ladder_normalOrder hℏ hqp j k]
  have hswap1 :
      (∑ σ : Equiv.Perm (Fin (j + k)),
          ∑ u ∈ Finset.range ((j + k) / 2 + 1),
            ∑ v ∈ Finset.range (j + k - 2 * u + 1),
              (MvPolynomial.aeval (stdSign j k ∘ σ) (etaPoly (j + k) u v)) •
                (aDag ^ (j + k - 2 * u - v) * a ^ v)) =
        ∑ u ∈ Finset.range ((j + k) / 2 + 1),
          ∑ v ∈ Finset.range (j + k - 2 * u + 1),
            (∑ σ : Equiv.Perm (Fin (j + k)),
              MvPolynomial.aeval (stdSign j k ∘ σ) (etaPoly (j + k) u v)) •
              (aDag ^ (j + k - 2 * u - v) * a ^ v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_smul).symm
  rw [hswap1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hu_le : u ≤ (j + k) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hv_le : v ≤ j + k - 2 * u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have huv : 2 * u + v ≤ j + k := by omega
  have hsign : ∀ σ : Equiv.Perm (Fin (j + k)),
      stdSign j k ∘ σ = fun r ↦ ((stdSignInt j k (σ r) : ℤ) : ℂ) := by
    intro σ
    ext r
    simp [stdSign_def, stdSignInt_def]
  have hsum_sign :
      (∑ σ : Equiv.Perm (Fin (j + k)),
          MvPolynomial.aeval (stdSign j k ∘ σ) (etaPoly (j + k) u v)) =
        (lambdaCoeff j k u v : ℂ) * (xiCoeff j k u v : ℂ) * (zetaSum j k u v : ℂ) := by
    have heval : ∀ σ : Equiv.Perm (Fin (j + k)),
        MvPolynomial.aeval (stdSign j k ∘ σ) (etaPoly (j + k) u v) =
          ((MvPolynomial.aeval (stdSignInt j k ∘ σ) (etaPoly (j + k) u v) : ℤ) : ℂ) := by
      intro σ
      rw [hsign σ]
      exact aeval_intCast_comp (stdSignInt j k ∘ σ) (etaPoly (j + k) u v)
    simp_rw [heval, ← Int.cast_sum, sum_perm_aeval_etaPoly_stdSignInt huv]
    push_cast
    rfl
  rw [smul_smul, hsum_sign]
  congr 1
  rw [hCoeff_def, hCoeffUnit_eq_lambda_xi_zeta huv]
  ring

/-- Forced-ordering formulation of the Main Theorem (`Eq. (196)`, general `0 < ℏ`). -/
theorem weylOrderForced_eq_normalOrder {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) {q p : A} (hqp : q * p - p * q = (Complex.I * (ℏ : ℂ)) • 1)
    (j k : ℕ) :
    weylOrderForced q p j k =
      ∑ u ∈ Finset.range ((j + k) / 2 + 1),
        ∑ v ∈ Finset.range (j + k - 2 * u + 1),
          hCoeff ℏ j k u v •
            (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v) := by
  rw [weylOrderForced_eq_weylOrderDistinct, weylOrderDistinct_eq_normalOrder hℏ hqp j k]

/-- Natural-units (`ℏ = 1`) Main Theorem matching Eqs. (196) and (199) verbatim. -/
theorem weylOrderDistinct_eq_normalOrder_unit {A : Type*} [Ring A] [Algebra ℂ A]
    {q p : A} (hqp : q * p - p * q = Complex.I • 1) (j k : ℕ) :
    weylOrderDistinct q p j k =
      ∑ u ∈ Finset.range ((j + k) / 2 + 1),
        ∑ v ∈ Finset.range (j + k - 2 * u + 1),
          hCoeffUnit j k u v •
            (creationOfQP 1 q p ^ (j + k - 2 * u - v) * annihilationOfQP 1 q p ^ v) := by
  have hqp1 : q * p - p * q = (Complex.I * ((1 : ℝ) : ℂ)) • 1 := by simpa using hqp
  simpa using weylOrderDistinct_eq_normalOrder (show (0 : ℝ) < 1 by norm_num) hqp1 j k

/-- Natural-units (`ℏ = 1`) forced-ordering Main Theorem matching Eq. (196) verbatim. -/
theorem weylOrderForced_eq_normalOrder_unit {A : Type*} [Ring A] [Algebra ℂ A]
    {q p : A} (hqp : q * p - p * q = Complex.I • 1) (j k : ℕ) :
    weylOrderForced q p j k =
      ∑ u ∈ Finset.range ((j + k) / 2 + 1),
        ∑ v ∈ Finset.range (j + k - 2 * u + 1),
          hCoeffUnit j k u v •
            (creationOfQP 1 q p ^ (j + k - 2 * u - v) * annihilationOfQP 1 q p ^ v) := by
  rw [weylOrderForced_eq_weylOrderDistinct, weylOrderDistinct_eq_normalOrder_unit hqp j k]

/-- Ladder-operator formulation of the Main Theorem (`Eq. (196)`): given `[a, a†] = 1` and
`0 < ℏ`, the Weyl ordering of `qOfLadder ℏ a aDag ^ j * pOfLadder ℏ a aDag ^ k` has normal-ordered
coefficients `hCoeff ℏ j k u v`. -/
theorem weylOrderDistinct_eq_normalOrder_of_ladder {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) {a aDag : A} (hccr : a * aDag - aDag * a = 1) (j k : ℕ) :
    weylOrderDistinct (qOfLadder ℏ a aDag) (pOfLadder ℏ a aDag) j k =
      ∑ u ∈ Finset.range ((j + k) / 2 + 1),
        ∑ v ∈ Finset.range (j + k - 2 * u + 1),
          hCoeff ℏ j k u v • (aDag ^ (j + k - 2 * u - v) * a ^ v) := by
  have hqp := ccr_qp_of_ladder hℏ hccr
  simpa [annihilationOfQP_qOfLadder_pOfLadder hℏ, creationOfQP_qOfLadder_pOfLadder hℏ] using
    weylOrderDistinct_eq_normalOrder hℏ hqp j k

/-- Case-1 counterexample to literal Eq. (199) (`preprint_1.tex:199`) when `ℏ ≠ 1`: for `ℏ = 2`
and `(j, k) = (1, 0)` in `WeylAlgebra ℂ Unit`, `weylOrderDistinct (weylQ 2) (weylP 2) 1 0` differs
from the unscaled `hCoeffUnit 1 0 u v` formula. -/
theorem weylOrderDistinct_hbar_two_ne_unit_normalOrder :
    weylOrderDistinct (weylQ 2) (weylP 2) 1 0 ≠
      ∑ u ∈ Finset.range ((1 + 0) / 2 + 1),
        ∑ v ∈ Finset.range (1 + 0 - 2 * u + 1),
          hCoeffUnit 1 0 u v • (weylCreation ^ (1 + 0 - 2 * u - v) * weylAnnihilation ^ v) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hmain := weylOrderDistinct_eq_normalOrder h2 (weylQ_mul_weylP_sub h2) 1 0
  rw [annihilationOfQP_weylQP h2, creationOfQP_weylQP h2] at hmain
  intro hunit
  have heq :
      (∑ u ∈ Finset.range ((1 + 0) / 2 + 1),
          ∑ v ∈ Finset.range (1 + 0 - 2 * u + 1),
            hCoeff 2 1 0 u v • (weylCreation ^ (1 + 0 - 2 * u - v) * weylAnnihilation ^ v)) =
        ∑ u ∈ Finset.range ((1 + 0) / 2 + 1),
          ∑ v ∈ Finset.range (1 + 0 - 2 * u + 1),
            hCoeffUnit 1 0 u v • (weylCreation ^ (1 + 0 - 2 * u - v) * weylAnnihilation ^ v) :=
    hmain.symm.trans hunit
  simp only [Nat.add_zero, Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.mul_zero, Nat.sub_zero, Nat.reduceSub] at heq
  have hcomb :
      (hCoeff 2 1 0 0 0 - hCoeffUnit 1 0 0 0) • (weylCreation ^ 1 * weylAnnihilation ^ 0) +
        (hCoeff 2 1 0 0 1 - hCoeffUnit 1 0 0 1) •
          (weylCreation ^ 0 * weylAnnihilation ^ 1) = 0 := by
    have hsub := sub_eq_zero.mpr heq
    rw [sub_smul, sub_smul]
    abel_nf at hsub ⊢
    exact hsub
  have h00_ne : ((0 : ℕ), (0 : ℕ)) ≠ (1, 0) := by decide
  have hlin := linearIndependent_iff'.mp pbw_normalMonomial_linearIndependent {(1, 0), (0, 1)}
    (fun p ↦ if p = (1, 0) then hCoeff 2 1 0 0 0 - hCoeffUnit 1 0 0 0
      else hCoeff 2 1 0 0 1 - hCoeffUnit 1 0 0 1)
    (by
      rw [Finset.sum_pair (by decide)]
      simpa using hcomb)
    (1, 0) (by simp)
  simp only [↓reduceIte] at hlin
  have hcoef : hCoeff 2 1 0 0 0 = hCoeffUnit 1 0 0 0 := sub_eq_zero.mp hlin
  simp only [hCoeff_def, hCoeffUnit_def, Nat.sub_zero, Nat.choose_zero_right, Nat.factorial_zero,
    Nat.cast_one, pow_zero, one_div, inv_one, mul_one, pow_one, Polynomial.coeff_add,
    AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_X_zero, add_zero, Int.cast_one] at hcoef
  have hreal : (1 : ℝ) = Real.sqrt 2 / 2 := by
    simpa using congrArg Complex.re hcoef
  have hsq : (1 : ℝ) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := congrArg (· ^ 2) hreal
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- General PBW coefficient uniqueness for normal-ordered sums of degree `≤ n` in
`WeylAlgebra ℂ Unit`. -/
theorem normalOrder_coeff_eq_of_eq (n : ℕ) (c₁ c₂ : ℕ → ℕ → ℂ)
    (heq :
      (∑ u ∈ Finset.range (n / 2 + 1),
          ∑ v ∈ Finset.range (n - 2 * u + 1),
            c₁ u v • (weylCreation ^ (n - 2 * u - v) * weylAnnihilation ^ v)) =
        ∑ u ∈ Finset.range (n / 2 + 1),
          ∑ v ∈ Finset.range (n - 2 * u + 1),
            c₂ u v • (weylCreation ^ (n - 2 * u - v) * weylAnnihilation ^ v)) :
    ∀ u v, 2 * u + v ≤ n → c₁ u v = c₂ u v := by
  let s : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (n / 2 + 1)).sigma fun u ↦ Finset.range (n - 2 * u + 1)
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (n - 2 * p.1 - p.2, p.2)
  have hinj : Set.InjOn φ s := by
    intro p hp q hq hpq
    simp only [Finset.coe_sigma, Finset.coe_range, Set.mem_sigma_iff, Set.mem_Iio, s] at hp hq
    have hp2 : p.2 = q.2 := congrArg Prod.snd hpq
    have hp1 : n - 2 * p.1 - p.2 = n - 2 * q.1 - q.2 := congrArg Prod.fst hpq
    have h1 : p.1 = q.1 := by omega
    cases p
    cases q
    simp only at h1 hp2
    subst h1
    subst hp2
    rfl
  let f₁ : ℕ × ℕ → ℂ := fun x ↦ c₁ ((n - x.1 - x.2) / 2) x.2
  let f₂ : ℕ × ℕ → ℂ := fun x ↦ c₂ ((n - x.1 - x.2) / 2) x.2
  have hrew : ∀ (c : ℕ → ℕ → ℂ) (f : ℕ × ℕ → ℂ)
      (hf : ∀ u v, 2 * u + v ≤ n → f (n - 2 * u - v, v) = c u v),
      (∑ u ∈ Finset.range (n / 2 + 1),
          ∑ v ∈ Finset.range (n - 2 * u + 1),
            c u v • (weylCreation ^ (n - 2 * u - v) * weylAnnihilation ^ v)) =
        ∑ x ∈ s.image φ, f x • (weylCreation ^ x.1 * weylAnnihilation ^ x.2) := by
    intro c f hf
    have hsigma :
        (∑ u ∈ Finset.range (n / 2 + 1),
            ∑ v ∈ Finset.range (n - 2 * u + 1),
              c u v • (weylCreation ^ (n - 2 * u - v) * weylAnnihilation ^ v)) =
          ∑ p ∈ s, c p.1 p.2 • (weylCreation ^ (n - 2 * p.1 - p.2) * weylAnnihilation ^ p.2) :=
      Finset.sum_sigma' (Finset.range (n / 2 + 1)) (fun u ↦ Finset.range (n - 2 * u + 1))
        (fun u v ↦ c u v • (weylCreation ^ (n - 2 * u - v) * weylAnnihilation ^ v))
    rw [hsigma, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_sigma, Finset.mem_range, s] at hp
    have hp_le : 2 * p.1 + p.2 ≤ n := by omega
    rw [hf p.1 p.2 hp_le]
  have hf1 : ∀ u v, 2 * u + v ≤ n → f₁ (n - 2 * u - v, v) = c₁ u v := by
    intro u v huv
    dsimp [f₁]
    rw [show (n - (n - 2 * u - v) - v) / 2 = u by omega]
  have hf2 : ∀ u v, 2 * u + v ≤ n → f₂ (n - 2 * u - v, v) = c₂ u v := by
    intro u v huv
    dsimp [f₂]
    rw [show (n - (n - 2 * u - v) - v) / 2 = u by omega]
  rw [hrew c₁ f₁ hf1, hrew c₂ f₂ hf2] at heq
  intro u v huv
  have hmem : (⟨u, v⟩ : Σ _ : ℕ, ℕ) ∈ s := by
    simp only [Finset.mem_sigma, Finset.mem_range, s]
    omega
  have hres := linearIndependent_iff'ₛ.mp pbw_normalMonomial_linearIndependent (s.image φ) f₁ f₂
    heq (φ ⟨u, v⟩) (Finset.mem_image_of_mem φ hmem)
  simpa [φ, hf1 u v huv, hf2 u v huv] using hres

/-- PBW uniqueness of the normal-ordered coefficients `hCoeff ℏ j k u v` in `WeylAlgebra ℂ Unit`. -/
theorem weylOrderDistinct_normalOrder_coeff_unique {ℏ : ℝ} (hℏ : 0 < ℏ) (j k : ℕ)
    (c : ℕ → ℕ → ℂ)
    (hc :
      weylOrderDistinct (weylQ ℏ) (weylP ℏ) j k =
        ∑ u ∈ Finset.range ((j + k) / 2 + 1),
          ∑ v ∈ Finset.range (j + k - 2 * u + 1),
            c u v • (weylCreation ^ (j + k - 2 * u - v) * weylAnnihilation ^ v)) :
    ∀ u v, 2 * u + v ≤ j + k → c u v = hCoeff ℏ j k u v := by
  have hmain := weylOrderDistinct_eq_normalOrder hℏ (weylQ_mul_weylP_sub hℏ) j k
  rw [annihilationOfQP_weylQP hℏ, creationOfQP_weylQP hℏ] at hmain
  exact normalOrder_coeff_eq_of_eq (j + k) c (hCoeff ℏ j k) (hc.symm.trans hmain)

end MainTheoremSection

/-! ### 3. Symmetry Relations and Self-Adjointness (`Eqs. (211), (214)`, `preprint_1.tex:218`) -/

section Symmetry

/-- Complement symmetry of `\zeta_{jkuv}` under `v ↦ j + k - 2 * u - v` (`preprint_1.tex:218`). -/
theorem zetaSum_symm {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    zetaSum j k u v = (-1 : ℤ) ^ k * zetaSum j k u (j + k - 2 * u - v) := by
  classical
  have hprod_univ : (∏ r : Fin (j + k), stdSignInt j k r) = (-1 : ℤ) ^ k := by
    rw [Fin.prod_univ_add]
    have h1 : (∏ r : Fin j, stdSignInt j k (Fin.castAdd k r)) = 1 :=
      Finset.prod_eq_one fun r _ ↦ by simp [stdSignInt_def]
    have h2 : (∏ r : Fin k, stdSignInt j k (Fin.natAdd j r)) = (-1 : ℤ) ^ k := by
      trans ∏ _r : Fin k, (-1 : ℤ)
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [stdSignInt_def]
      · simp
    rw [h1, h2, one_mul]
  have hsq_sign : ∀ r : Fin (j + k), stdSignInt j k r * stdSignInt j k r = 1 := fun r ↦ by
    rw [stdSignInt_def]
    split_ifs <;> norm_num
  have hterm_compl : ∀ T : Finset (Fin (j + k)),
      (∏ r ∈ T, stdSignInt j k r) = (-1 : ℤ) ^ k * ∏ r ∈ Tᶜ, stdSignInt j k r := by
    intro T
    have hmul : (∏ r ∈ T, stdSignInt j k r) * (∏ r ∈ Tᶜ, stdSignInt j k r) = (-1 : ℤ) ^ k := by
      rw [Finset.prod_mul_prod_compl]
      exact hprod_univ
    have hsqTc : (∏ r ∈ Tᶜ, stdSignInt j k r) * (∏ r ∈ Tᶜ, stdSignInt j k r) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun r _ ↦ hsq_sign r
    calc
      (∏ r ∈ T, stdSignInt j k r)
          = ((∏ r ∈ T, stdSignInt j k r) * (∏ r ∈ Tᶜ, stdSignInt j k r)) *
              (∏ r ∈ Tᶜ, stdSignInt j k r) := by rw [mul_assoc, hsqTc, mul_one]
      _ = (-1 : ℤ) ^ k * ∏ r ∈ Tᶜ, stdSignInt j k r := by rw [hmul]
  rw [zetaSum_eq_sum_powersetCard, zetaSum_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_bij (fun T _ ↦ Tᶜ) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powersetCard] at hT ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hT.2]
    omega
  · intro T₁ _ T₂ _ h
    exact compl_injective h
  · intro U hU
    refine ⟨Uᶜ, ?_, compl_compl U⟩
    rw [Finset.mem_powersetCard] at hU ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hU.2]
    omega
  · intro T _
    exact hterm_compl T

/-- Coefficient symmetry `h_{jkuv} = (-1)^k h_{jk u (j+k-2u-v)}` for `ℏ = 1` (`Eq. (211)`). -/
theorem hCoeffUnit_symm {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    hCoeffUnit j k u v = (-1 : ℂ) ^ k * hCoeffUnit j k u (j + k - 2 * u - v) := by
  let v' := j + k - 2 * u - v
  have h1 : j + k - (u + v') = u + v := by omega
  have h2 : u + v' = j + k - (u + v) := by omega
  have hzeta : (zetaSum j k u v : ℂ) = (-1 : ℂ) ^ k * (zetaSum j k u v' : ℂ) := by
    exact_mod_cast zetaSum_symm huv
  rw [hCoeffUnit_def, hCoeffUnit_def, ← zetaSum_eq_coeff_poly, ← zetaSum_eq_coeff_poly]
  change _ = (-1 : ℂ) ^ k * (_ * _ * ((j + k - (u + v')).choose u : ℂ) *
    ((u + v').choose u : ℂ) * (zetaSum j k u v' : ℂ))
  rw [h1, h2, hzeta]
  ring

/-- General-`ℏ` coefficient symmetry `h_{jkuv}(ℏ) = (-1)^k h_{jk u (j+k-2u-v)}(ℏ)`
(`Eq. (211)`). -/
theorem hCoeff_symm (ℏ : ℝ) {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    hCoeff ℏ j k u v = (-1 : ℂ) ^ k * hCoeff ℏ j k u (j + k - 2 * u - v) := by
  rw [hCoeff_def, hCoeff_def, hCoeffUnit_symm huv]
  ring

/-- Vanishing of middle normal-ordered coefficients when `j` and `k` are both odd (`Eq. (214)`,
`ℏ = 1`). -/
theorem hCoeffUnit_odd_mid_eq_zero {j k u : ℕ} (hj : Odd j) (hk : Odd k) (hu : 2 * u ≤ j + k) :
    hCoeffUnit j k u ((j + k - 2 * u) / 2) = 0 := by
  obtain ⟨a, rfl⟩ := hj
  obtain ⟨b, rfl⟩ := hk
  have huv : 2 * u + (2 * a + 1 + (2 * b + 1) - 2 * u) / 2 ≤ 2 * a + 1 + (2 * b + 1) := by omega
  have hmid :
      2 * a + 1 + (2 * b + 1) - 2 * u - (2 * a + 1 + (2 * b + 1) - 2 * u) / 2 =
        (2 * a + 1 + (2 * b + 1) - 2 * u) / 2 := by omega
  have hsymm := hCoeffUnit_symm huv
  rw [hmid, Odd.neg_one_pow ⟨b, rfl⟩, neg_one_mul] at hsymm
  have h2 : (2 : ℂ) * hCoeffUnit (2 * a + 1) (2 * b + 1) u
      ((2 * a + 1 + (2 * b + 1) - 2 * u) / 2) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr hsymm
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Vanishing of middle normal-ordered coefficients when `j` and `k` are both odd (`Eq. (214)`,
general `ℏ`). -/
theorem hCoeff_odd_mid_eq_zero (ℏ : ℝ) {j k u : ℕ} (hj : Odd j) (hk : Odd k)
    (hu : 2 * u ≤ j + k) :
    hCoeff ℏ j k u ((j + k - 2 * u) / 2) = 0 := by
  rw [hCoeff_def, hCoeffUnit_odd_mid_eq_zero hj hk hu, mul_zero]

private lemma weylStar_pow (w : WeylAlgebra ℂ Unit) (n : ℕ) :
    weylStar (w ^ n) = weylStar w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, weylStar_mul, ih, pow_succ']

private lemma weylStar_zero : weylStar 0 = 0 := by
  simpa using weylStar_smul 0 (1 : WeylAlgebra ℂ Unit)

private lemma weylStar_sum {ι : Type*} (s : Finset ι) (f : ι → WeylAlgebra ℂ Unit) :
    weylStar (∑ i ∈ s, f i) = ∑ i ∈ s, weylStar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weylStar_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma weylStar_list_prod (l : List (WeylAlgebra ℂ Unit)) :
    weylStar l.prod = (l.reverse.map weylStar).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- In `WeylAlgebra ℂ Unit`, `weylOrderDistinct (weylQ ℏ) (weylP ℏ) j k` is self-adjoint under
`weylStar` (`preprint_1.tex:218`). -/
theorem weylStar_weylOrderDistinct (ℏ : ℝ) (j k : ℕ) :
    weylStar (weylOrderDistinct (weylQ ℏ) (weylP ℏ) j k) =
      weylOrderDistinct (weylQ ℏ) (weylP ℏ) j k := by
  classical
  rw [weylOrderDistinct_def, weylStar_smul, weylStar_sum]
  have hscalar : star ((((j + k).choose j : ℂ)⁻¹)) = (((j + k).choose j : ℂ)⁻¹) := by
    simp
  have hrev_list : (List.finRange (j + k)).reverse = (List.finRange (j + k)).map Fin.rev := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_reverse, List.length_finRange] at hi
    rw [List.getElem_reverse, List.getElem_map]
    simp only [List.length_finRange, List.getElem_finRange, Fin.ext_iff, Fin.val_rev, Fin.val_cast]
    omega
  have hword : ∀ S : Finset (Fin (j + k)),
      weylStar (weylDistinctWord (weylQ ℏ) (weylP ℏ) j k S) =
        weylDistinctWord (weylQ ℏ) (weylP ℏ) j k (S.map Fin.revPerm.toEmbedding) := by
    intro S
    rw [weylDistinctWord_def, weylDistinctWord_def, weylStar_list_prod, ← List.map_reverse,
      List.map_map, hrev_list, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    have hmem : r ∈ S.map Fin.revPerm.toEmbedding ↔ Fin.rev r ∈ S := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
      · intro h
        exact ⟨Fin.rev r, h, Fin.rev_involutive r⟩
    simp only [hmem]
    by_cases hr : Fin.rev r ∈ S <;> simp [hr]
  rw [hscalar]
  congr 1
  simp_rw [hword]
  refine Finset.sum_bij (fun S _ ↦ S.map Fin.revPerm.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
  · intro S₁ _ S₂ _ h
    ext r
    have hmem := Finset.ext_iff.mp h (Fin.rev r)
    simpa [Fin.rev_involutive] using hmem
  · intro T hT
    refine ⟨T.map Fin.revPerm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard] at hT ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
    · ext r
      simp
  · intro S _
    rfl

/-- Complex conjugation relates conjugate-transpose pair coefficients (`ℏ = 1`,
`preprint_1.tex:218`). -/
theorem star_hCoeffUnit {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    star (hCoeffUnit j k u v) = hCoeffUnit j k u (j + k - 2 * u - v) := by
  have hs : star (hCoeffUnit j k u v) = (-1 : ℂ) ^ k * hCoeffUnit j k u v := by
    rw [hCoeffUnit_def]
    simp only [star_mul, star_div₀, star_pow, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, map_natCast, map_intCast, map_ofNat]
    rw [neg_eq_neg_one_mul Complex.I, mul_pow]
    ring
  rw [hs, hCoeffUnit_symm huv, ← mul_assoc, ← mul_pow]
  norm_num

/-- Complex conjugation relates conjugate-transpose pair coefficients (general `ℏ`,
`preprint_1.tex:218`). -/
theorem star_hCoeff (ℏ : ℝ) {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    star (hCoeff ℏ j k u v) = hCoeff ℏ j k u (j + k - 2 * u - v) := by
  rw [hCoeff_def, hCoeff_def, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def, star_hCoeffUnit huv]
  ring

/-- In `WeylAlgebra ℂ Unit`, each normal-ordered term `h_{jkuv} (a†)^{j+k-2u-v} a^v` maps under
`weylStar` to its partner `h_{jk u (j+k-2u-v)} (a†)^v a^{j+k-2u-v}` (`preprint_1.tex:218`). -/
theorem weylStar_normalOrder_pair (ℏ : ℝ) {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    weylStar (hCoeff ℏ j k u v •
        (weylCreation ^ (j + k - 2 * u - v) * weylAnnihilation ^ v)) =
      hCoeff ℏ j k u (j + k - 2 * u - v) •
        (weylCreation ^ v * weylAnnihilation ^ (j + k - 2 * u - v)) := by
  rw [weylStar_smul, star_hCoeff ℏ huv, weylStar_mul, weylStar_pow, weylStar_pow,
    weylStar_annihilation, weylStar_creation]

end Symmetry

/-! ### 4. Distinct-Ordering Count and Bivariate Polynomial Quantization (`Eq. (125)`) -/

section BivariateQuantization

/-- Cardinality of distinct word orderings `N_{jk} = \binom{j+k}{j}` (`preprint_1.tex:127`). -/
theorem card_distinctOrderings (j k : ℕ) :
    ((Finset.univ : Finset (Fin (j + k))).powersetCard j).card = (j + k).choose j := by
  simp

/-- Factorial formula `N_{jk} = (j + k)! / (j! k!)` (`preprint_1.tex:127`). -/
theorem choose_mul_factorial_eq (j k : ℕ) :
    (j + k).choose j = (j + k).factorial / (j.factorial * k.factorial) := by
  refine Nat.eq_div_of_mul_eq_right (mul_ne_zero (Nat.factorial_ne_zero j)
    (Nat.factorial_ne_zero k)) ?_
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
  rw [Nat.add_sub_cancel_left] at h
  calc
    (j.factorial * k.factorial) * (j + k).choose j
        = (j + k).choose j * j.factorial * k.factorial := by ring
    _ = (j + k).factorial := h

/-- Normal-ordered Weyl quantization of any bivariate polynomial `P : MvPolynomial (Fin 2) ℂ`
(general `0 < ℏ`, `Eqs. (125), (196)`). -/
theorem weylQuantize_eq_normalOrder {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) {q p : A} (hqp : q * p - p * q = (Complex.I * (ℏ : ℂ)) • 1)
    (P : MvPolynomial (Fin 2) ℂ) :
    weylQuantize q p P =
      ∑ e ∈ P.support, P.coeff e •
        ∑ u ∈ Finset.range ((e 0 + e 1) / 2 + 1),
          ∑ v ∈ Finset.range (e 0 + e 1 - 2 * u + 1),
            hCoeff ℏ (e 0) (e 1) u v •
              (creationOfQP ℏ q p ^ (e 0 + e 1 - 2 * u - v) * annihilationOfQP ℏ q p ^ v) := by
  rw [weylQuantize_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [weylOrderDistinct_eq_normalOrder hℏ hqp (e 0) (e 1)]

/-- Natural-units (`ℏ = 1`) normal-ordered Weyl quantization of a bivariate polynomial. -/
theorem weylQuantize_eq_normalOrder_unit {A : Type*} [Ring A] [Algebra ℂ A]
    {q p : A} (hqp : q * p - p * q = Complex.I • 1) (P : MvPolynomial (Fin 2) ℂ) :
    weylQuantize q p P =
      ∑ e ∈ P.support, P.coeff e •
        ∑ u ∈ Finset.range ((e 0 + e 1) / 2 + 1),
          ∑ v ∈ Finset.range (e 0 + e 1 - 2 * u + 1),
            hCoeffUnit (e 0) (e 1) u v •
              (creationOfQP 1 q p ^ (e 0 + e 1 - 2 * u - v) * annihilationOfQP 1 q p ^ v) := by
  have hqp1 : q * p - p * q = (Complex.I * ((1 : ℝ) : ℂ)) • 1 := by simpa using hqp
  simpa using weylQuantize_eq_normalOrder (show (0 : ℝ) < 1 by norm_num) hqp1 P

/-- Expectation-value formulation `\expval{\hat{A}}_W` (`Eq. (125)`) expressed via normal-ordered
monomial expectation values and `hCoeff`. -/
theorem map_weylQuantize_eq_normalOrder {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) {q p : A} (hqp : q * p - p * q = (Complex.I * (ℏ : ℂ)) • 1)
    (expval : A →ₗ[ℂ] ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    expval (weylQuantize q p P) =
      ∑ e ∈ P.support, P.coeff e *
        ∑ u ∈ Finset.range ((e 0 + e 1) / 2 + 1),
          ∑ v ∈ Finset.range (e 0 + e 1 - 2 * u + 1),
            hCoeff ℏ (e 0) (e 1) u v *
              expval (creationOfQP ℏ q p ^ (e 0 + e 1 - 2 * u - v) *
                annihilationOfQP ℏ q p ^ v) := by
  rw [weylQuantize_eq_normalOrder hℏ hqp P, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, smul_eq_mul]

end BivariateQuantization

end Papers.arxiv_2602_21538

end
