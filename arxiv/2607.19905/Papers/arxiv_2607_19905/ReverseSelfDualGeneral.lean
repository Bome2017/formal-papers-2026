module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongchang Li, Zhihao Zhu, Weijun Fang, Jun
   Zhang, Sihuang Hu, "Duality and Reverse Self-Dual Constructions for Hyperderivative
   Reed-Solomon Codes", arXiv:2607.19905 (v1), https://arxiv.org/abs/2607.19905. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19905/README.md.
-/

public import Papers.arxiv_2607_19905.ReverseSelfDual

import PaperLib.FieldTheory.Finite.LinearizedPolynomial
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AdjoinRoot

/-!
# Reverse Self-Dual HRS Codes in General Multiplicity

This module formalizes Lucas' theorem in characteristic `p` and the Section IV.B additive
constructions of reverse self-dual Hyperderivative Reed–Solomon codes for general multiplicity `s`:

* **Lucas' Theorem** (`lucas_natCast_choose_step`, `lucas_natCast_choose_iter`,
  `lucas_natCast_choose_prod`): base-`p` binomial coefficient congruence in any ring of prime
  characteristic `p`.
* **Theorem 15** (`isReverseSelfDual_hrsCode_iff`): symmetric-multiplier moment criterion
  `C(m + s - 1, s - 1) ∑_{j = 1}^r λ_j α_j^m = 0` (`0 ≤ m ≤ rs - s - 1`) for reverse
  self-duality of `HRS_{rs/2}(A, V, s, r)`.
* **Theorem 16 & Example 7** (`isReverseSelfDual_hrsCode_twoPowAdditive`,
  `example7_twoPowAdditive_gf8`): `s = 2^u` affine `𝔽_2`-subspace construction in characteristic
  `2` and explicit `𝔽_8` verification.
* **Lemma 17** (`affineSubspace_choose_mul_sum_pow_eq_zero`): affine `𝔽_p`-subspace weighted
  moment vanishing for `s = p^u t` (`1 ≤ t ≤ p - 1`).
* **Theorem 18 & Example 8** (`isReverseSelfDual_hrsCode_affineAdditive`,
  `example8_affineAdditive_gf25`): affine additive coset construction for `s = p^u t` and
  explicit `𝔽_{25}` verification.

## Source correspondence

* `Duality_of_HRS_Codes.tex` (`arXiv:2607.19905v1`):
  Section IV.B, Lucas' Theorem (`\cite{Lucas78}`), Theorem 15,
  Theorem 16, Example 7, Lemma 17,
  Theorem 18, and Example 8.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19905

open Polynomial
open scoped BigOperators Matrix PowerSeries

/-! ### Lucas' Theorem in Characteristic `p` -/

section LucasTheorem

/-- **Lucas' Theorem (single base-`p` digit step)**: in any commutative ring `R` of prime
characteristic `p`, `C(n, k) = C(n % p, k % p) * C(n / p, k / p)` in `R`. -/
theorem lucas_natCast_choose_step (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n k : ℕ) :
    (Nat.choose n k : R) =
      (Nat.choose (n % p) (k % p) : R) * (Nat.choose (n / p) (k / p) : R) := by
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [← CharP.natCast_eq_natCast R p, Nat.cast_mul] at hmod
  exact hmod

/-- **Lucas' Theorem (iterated base-`p` expansion)**: for any `L : ℕ`,
`C(n, k) = (∏ i < L, C((n / p^i) % p, (k / p^i) % p)) * C(n / p^L, k / p^L)` in `R`. -/
theorem lucas_natCast_choose_iter (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (L n k : ℕ) :
    (Nat.choose n k : R) =
      (∏ i ∈ Finset.range L, (Nat.choose ((n / p ^ i) % p) ((k / p ^ i) % p) : R)) *
        (Nat.choose (n / p ^ L) (k / p ^ L) : R) := by
  induction L generalizing n k with
  | zero => simp
  | succ L ih =>
    rw [lucas_natCast_choose_step R p n k, ih (n / p) (k / p),
      Finset.prod_range_succ' (fun i ↦ (Nat.choose ((n / p ^ i) % p) ((k / p ^ i) % p) : R)) L]
    simp only [pow_zero, Nat.div_one]
    calc
      (Nat.choose (n % p) (k % p) : R) *
          ((∏ i ∈ Finset.range L,
              (Nat.choose ((n / p / p ^ i) % p) ((k / p / p ^ i) % p) : R)) *
            (Nat.choose (n / p / p ^ L) (k / p / p ^ L) : R))
        = (Nat.choose (n % p) (k % p) : R) *
            ((∏ i ∈ Finset.range L,
                (Nat.choose ((n / p ^ (i + 1)) % p) ((k / p ^ (i + 1)) % p) : R)) *
              (Nat.choose (n / p ^ (L + 1)) (k / p ^ (L + 1)) : R)) := by
            congr 2
            · refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [pow_succ', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
            · rw [pow_succ', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      _ = ((∏ i ∈ Finset.range L,
              (Nat.choose ((n / p ^ (i + 1)) % p) ((k / p ^ (i + 1)) % p) : R)) *
            (Nat.choose (n % p) (k % p) : R)) *
            (Nat.choose (n / p ^ (L + 1)) (k / p ^ (L + 1)) : R) := by ring

/-- **Lucas' Theorem (`\cite{Lucas78}`)**: when `n < p^L` and `k < p^L`,
`C(n, k) = ∏_{i = 0}^{L - 1} C(n_i, k_i)` in any ring `R` of characteristic `p`. -/
theorem lucas_natCast_choose_prod (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {L n k : ℕ} (hn : n < p ^ L) (hk : k < p ^ L) :
    (Nat.choose n k : R) =
      ∏ i ∈ Finset.range L, (Nat.choose ((n / p ^ i) % p) ((k / p ^ i) % p) : R) := by
  have hmod := Choose.choose_modEq_prod_range_choose_nat (p := p) hn hk
  rw [← CharP.natCast_eq_natCast R p, Nat.cast_prod] at hmod
  exact hmod

end LucasTheorem

/-! ### Section IV.B: Theorem 15 (General Multiplicity Moment Criterion) -/

section GeneralMultiplicityCriterion

variable {F : Type*} [Field F]

/-- Reverse bilinear pairing `[c^{(a)}, c^{(b)}]_rev` under the symmetric multiplier condition
`v_{i, j} v_{s - 1 - i, j} = λ_j`:
`[c^{(a)}, c^{(b)}]_rev = C(a + b, s - 1) ∑_{j = 0}^{r - 1} λ_j α_j^{a + b - s + 1}` for
`a + b ≥ s - 1`, and `0` for `a + b < s - 1`. -/
theorem reverseBilinearForm_monomialHRSCodeword {s r : ℕ} (hs : 1 ≤ s) (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (lam : Fin r → F)
    (hV : ∀ (i : Fin s) (j : Fin r), (V i j : F) * (V (Fin.rev i) j : F) = lam j)
    (k : ℕ) (a b : Fin k) :
    reverseBilinearForm (monomialHRSCodeword α V k a) (monomialHRSCodeword α V k b) =
      if s - 1 ≤ a.1 + b.1 then
        (Nat.choose (a.1 + b.1) (s - 1) : F) * ∑ j : Fin r, lam j * α j ^ (a.1 + b.1 - (s - 1))
      else 0 := by
  rw [reverseBilinearForm_eq_sum, Finset.sum_comm]
  have hcol : ∀ j : Fin r,
      (∑ i : Fin s,
        monomialHRSCodeword α V k a i j * monomialHRSCodeword α V k b (Fin.rev i) j) =
      lam j * (hyperderiv (s - 1) ((Polynomial.X : F[X]) ^ (a.1 + b.1))).eval (α j) := by
    intro j
    have hprod :
        (hyperderiv (s - 1) ((Polynomial.X : F[X]) ^ (a.1 + b.1))).eval (α j) =
          ∑ i : Fin s,
            (hyperderiv i.1 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) *
              (hyperderiv (Fin.rev i).1 ((Polynomial.X : F[X]) ^ b.1)).eval (α j) := by
      simp_rw [hyperderiv_def]
      rw [pow_add, Polynomial.hasseDeriv_mul, Polynomial.eval_finsetSum]
      refine (Finset.sum_bij (fun (i : Fin s) _ ↦ (i.1, s - 1 - i.1)) ?_ ?_ ?_ ?_).symm
      · intro i _
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        have hi_lt : i.1 < s := i.2
        omega
      · intro i₁ _ i₂ _ h
        exact Fin.ext (Prod.mk.inj h).1
      · intro uv huv
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        refine ⟨⟨uv.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        · rfl
        · dsimp; omega
      · intro i _
        rw [Polynomial.eval_mul, Fin.val_rev]
        have hsub : s - 1 - i.1 = s - (i.1 + 1) := by omega
        rw [hsub]
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [monomialHRSCodeword_apply]
    calc
      (V i j : F) * (hyperderiv i.1 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) *
          ((V (Fin.rev i) j : F) *
            (hyperderiv (Fin.rev i).1 ((Polynomial.X : F[X]) ^ b.1)).eval (α j))
        = ((V i j : F) * (V (Fin.rev i) j : F)) *
            ((hyperderiv i.1 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) *
              (hyperderiv (Fin.rev i).1 ((Polynomial.X : F[X]) ^ b.1)).eval (α j)) := by ring
      _ = lam j *
            ((hyperderiv i.1 ((Polynomial.X : F[X]) ^ a.1)).eval (α j) *
              (hyperderiv (Fin.rev i).1 ((Polynomial.X : F[X]) ^ b.1)).eval (α j)) := by
            rw [hV i j]
  simp_rw [hcol]
  have hX0 :
      (Polynomial.X : F[X]) ^ (a.1 + b.1) = (Polynomial.X - Polynomial.C 0) ^ (a.1 + b.1) := by
    simp
  rw [hX0, hyperderiv_X_sub_C_pow]
  by_cases hle : s - 1 ≤ a.1 + b.1
  · simp only [hle, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp [hle]

/-- **Theorem 15 (General Multiplicity Moment Criterion)**:
suppose `s * r` is even (`1 ≤ s`), `α : Fin r → F` is injective, and `V ∈ (F^*)^{s × r}` satisfies
the symmetric multiplier condition `v_{i, j} v_{s - 1 - i, j} = λ_j`. Then
`HRS_{s r / 2}(A, V, s, r)` is reverse self-dual if and only if
`C(m + s - 1, s - 1) ∑_{j = 0}^{r - 1} λ_j α_j^m = 0` for all `0 ≤ m ≤ s r - s - 1`. -/
theorem isReverseSelfDual_hrsCode_iff {s r : ℕ} (hs : 1 ≤ s) (heven : Even (s * r))
    {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) (lam : Fin r → F)
    (hV : ∀ (i : Fin s) (j : Fin r), (V i j : F) * (V (Fin.rev i) j : F) = lam j) :
    IsReverseSelfDual (hrsCode α V (s * r / 2)) ↔
      ∀ m < s * r - s,
        (Nat.choose (m + s - 1) (s - 1) : F) * ∑ j : Fin r, lam j * α j ^ m = 0 := by
  let k := s * r / 2
  have hsr : s * r = r * s := mul_comm s r
  have hk2 : 2 * k = r * s := by
    obtain ⟨t, ht⟩ := heven
    dsimp only [k]
    omega
  have hdim : 2 * Module.finrank F (hrsCode α V k) = r * s := by
    rw [finrank_hrsCode hα V (by omega : k ≤ r * s), hk2]
  rw [isReverseSelfDual_iff_isReverseSelfOrthogonal_of_two_mul_finrank _ hdim]
  have horth_iff :
      IsReverseSelfOrthogonal (hrsCode α V k) ↔
        ∀ a b : Fin k,
          reverseBilinearForm (monomialHRSCodeword α V k a) (monomialHRSCodeword α V k b) = 0 := by
    rw [isReverseSelfOrthogonal_def, ← span_range_monomialHRSCodeword α V k, Submodule.span_le]
    constructor
    · intro h a b
      have ha : monomialHRSCodeword α V k a ∈ matrixReverseDual (Submodule.span F _) :=
        h ⟨a, rfl⟩
      rw [reverseBilinearForm_comm]
      exact (mem_matrixReverseDual.mp ha) _ (Submodule.subset_span ⟨b, rfl⟩)
    · rintro h _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, mem_matrixReverseDual]
      intro B hB
      induction hB using Submodule.span_induction with
      | mem _ hb =>
        obtain ⟨b, rfl⟩ := hb
        rw [reverseBilinearForm_comm]
        exact h a b
      | zero =>
        rw [reverseBilinearForm_comm, reverseBilinearForm_def]
        simp [matrixInnerProduct_def]
      | add x y _ _ hx hy =>
        rw [reverseBilinearForm_add_left, hx, hy, add_zero]
      | smul c x _ hx =>
        rw [reverseBilinearForm_smul_left, hx, mul_zero]
  rw [horth_iff]
  constructor
  · intro h m hm
    have hk_pos : 1 ≤ k := by omega
    have hm_add : m + s ≤ r * s := by omega
    let n := m + s - 1
    let a0 := min n (k - 1)
    let b0 := n - a0
    have ha_lt : a0 < k := by omega
    have hb_lt : b0 < k := by omega
    have hab : a0 + b0 = n := by omega
    have h0 := h ⟨a0, ha_lt⟩ ⟨b0, hb_lt⟩
    rw [reverseBilinearForm_monomialHRSCodeword hs α V lam hV] at h0
    dsimp only at h0
    have hsn : s - 1 ≤ n := by omega
    simp only [hab, hsn, ↓reduceIte] at h0
    have hsub : n - (s - 1) = m := by omega
    rwa [hsub] at h0
  · intro h a b
    rw [reverseBilinearForm_monomialHRSCodeword hs α V lam hV]
    split_ifs with hle
    · have hm_lt : a.1 + b.1 - (s - 1) < s * r - s := by omega
      have h0 := h (a.1 + b.1 - (s - 1)) hm_lt
      have hadd : a.1 + b.1 - (s - 1) + s - 1 = a.1 + b.1 := by omega
      rwa [hadd] at h0
    · rfl

/-- **Existence of symmetric multiplier matrices**:
whenever `s` is even or `λ ∈ F^*` is a square in `F^*`, there exists an `s × r` unit matrix
`V ∈ (F^*)^{s × r}` satisfying `v_{i, j} v_{s - 1 - i, j} = λ` for all `i, j`. -/
theorem exists_symmetricMultiplierMatrix (s r : ℕ) (lam : Fˣ)
    (h : Even s ∨ IsSquare lam) :
    ∃ V : Matrix (Fin s) (Fin r) Fˣ,
      ∀ (i : Fin s) (j : Fin r), (V i j : F) * (V (Fin.rev i) j : F) = (lam : F) := by
  rcases h with ⟨m, hm⟩ | ⟨c, hc⟩
  · refine ⟨Matrix.of fun i _ ↦ if i.1 < s / 2 then 1 else lam, fun i _ ↦ ?_⟩
    have hi_lt : i.1 < s := i.2
    have hrev_val : (Fin.rev i).1 = s - (i.1 + 1) := Fin.val_rev i
    simp only [Matrix.of_apply]
    split_ifs with h1 h2 h2
    · omega
    · simp
    · simp
    · omega
  · refine ⟨Matrix.of fun _ _ ↦ c, fun _ _ ↦ ?_⟩
    simp only [Matrix.of_apply, hc, Units.val_mul]

/-- **Existence of column-dependent symmetric multiplier matrices**:
whenever `s` is even or every `λ_j ∈ F^*` is a square in `F^*`, there exists an `s × r` unit
matrix `V ∈ (F^*)^{s × r}` satisfying `v_{i, j} v_{s - 1 - i, j} = λ_j` for all `i, j`. -/
theorem exists_symmetricMultiplierMatrix_fun (s r : ℕ) (lam : Fin r → Fˣ)
    (h : Even s ∨ ∀ j : Fin r, IsSquare (lam j)) :
    ∃ V : Matrix (Fin s) (Fin r) Fˣ,
      ∀ (i : Fin s) (j : Fin r), (V i j : F) * (V (Fin.rev i) j : F) = (lam j : F) := by
  rcases h with ⟨m, hm⟩ | hsq
  · refine ⟨Matrix.of fun i j ↦ if i.1 < s / 2 then 1 else lam j, fun i j ↦ ?_⟩
    have hi_lt : i.1 < s := i.2
    have hrev_val : (Fin.rev i).1 = s - (i.1 + 1) := Fin.val_rev i
    simp only [Matrix.of_apply]
    split_ifs with h1 h2 h2
    · omega
    · simp
    · simp
    · omega
  · have hsq' : ∀ j : Fin r, ∃ c : Fˣ, lam j = c * c := fun j ↦ by
      obtain ⟨c, hc⟩ := hsq j
      exact ⟨c, hc⟩
    refine ⟨Matrix.of fun _ j ↦ Classical.choose (hsq' j), fun _ j ↦ ?_⟩
    have hspec := congrArg Units.val (Classical.choose_spec (hsq' j)).symm
    simpa [Matrix.of_apply, Units.val_mul] using hspec

end GeneralMultiplicityCriterion

/-! ### Vanishing Polynomials of Finite `𝔽_p`-Subspaces -/

section SubspaceLinearizedPolynomial

/-- Vanishing polynomial `L_U(y) = ∏_{w ∈ U} (y - w)` of a finite `𝔽_p`-subspace `U ≤ F` is a
`p`-linearized polynomial `∑_{i = 0}^d C(a_i) X^{p^i}` with `a_0 ≠ 0`. -/
theorem subspace_nodalPoly_eq_linearized {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (U : Submodule (ZMod p) F) [Fintype U] :
    ∃ (d : ℕ) (a : ℕ → F), a 0 ≠ 0 ∧
      (∏ w : U, (Polynomial.X - Polynomial.C (w : F))) =
        ∑ i ∈ Finset.range (d + 1), Polynomial.C (a i) * Polynomial.X ^ (p ^ i) := by
  have : Module.Finite (ZMod p) U :=
    ⟨⟨Finset.univ, Submodule.eq_top_iff'.mpr fun x ↦
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_univ x))⟩⟩
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  let P : F[X] := U.subspacePolynomial
  have hP_prod : P = ∏ w : U, (Polynomial.X - Polynomial.C (w : F)) :=
    U.subspacePolynomial_eq_prod
  have hP_lin : P.IsQLinearized p := by
    have h := U.isQLinearized_subspacePolynomial
    rwa [Nat.card_zmod] at h
  have hP_sep : P.Separable := U.separable_subspacePolynomial
  refine ⟨P.natDegree, fun i ↦ P.coeff (p ^ i), ?_, ?_⟩
  · intro ha0
    have hderiv0 : P.derivative = 0 := by
      ext m
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero]
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa using ha0
      · by_cases hcm : P.coeff (m + 1) = 0
        · simp [hcm]
        · obtain ⟨i, hi⟩ := hP_lin (m + 1) hcm
          have hi_ne0 : i ≠ 0 := by
            rintro rfl
            simp at hi
            omega
          have hp_dvd : p ∣ m + 1 := hi ▸ dvd_pow_self p hi_ne0
          have hcast0 : ((m + 1 : ℕ) : F) = 0 :=
            (CharP.cast_eq_zero_iff F p (m + 1)).mpr hp_dvd
          push_cast at hcast0
          exact mul_eq_zero.mpr (Or.inr hcast0)
    have hcop : IsCoprime P P.derivative := (Polynomial.separable_def P).mp hP_sep
    rw [hderiv0, isCoprime_zero_right] at hcop
    have hdeg0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
    have hdeg_pos : 1 ≤ P.natDegree := by
      rw [U.natDegree_subspacePolynomial, Nat.card_zmod]
      exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    omega
  · rw [← hP_prod]
    ext m
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hcm : P.coeff m = 0
    · rw [hcm]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hm_eq
      · rw [← hm_eq, hcm]
        simp
      · simp
    · obtain ⟨i, rfl⟩ := hP_lin m hcm
      have hi_le : i ≤ P.natDegree := by
        have hpow_le : p ^ i ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hcm
        have hi_lt : i < p ^ i := Nat.lt_pow_self hp_gt1
        omega
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : p ^ i ≠ p ^ j := (Nat.pow_right_injective hp_gt1).ne hji.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)) hnot

end SubspaceLinearizedPolynomial

/-! ### Theorem 16 & Example 7: `s = 2^u` Affine `𝔽_2`-Subspace Construction -/

section TwoPowerAdditiveConstruction

/-- **Theorem 16 (Additive affine construction for `s = 2^u`)**:
in characteristic `2`, let `U ≤ F` be a finite `𝔽_2`-subspace of size `r`, `a ∈ F`, `s = 2^u`
(`u ≥ 1`), `λ ∈ F^*`, and `V ∈ (F^*)^{s × r}` satisfy `v_{i, α} v_{s - 1 - i, α} = λ`. Then
`HRS_{r s / 2}(a + U, V, s, r)` is reverse self-dual. -/
theorem isReverseSelfDual_hrsCode_twoPowAdditive {F : Type*} [Field F] [CharP F 2]
    [Algebra (ZMod 2) F] (U : Submodule (ZMod 2) F) [Fintype U] (a : F) {u : ℕ} (hu : 1 ≤ u)
    (lam : Fˣ) (V : Matrix (Fin (2 ^ u)) (Fin (Fintype.card U)) Fˣ)
    (hV : ∀ (i : Fin (2 ^ u)) (j : Fin (Fintype.card U)),
      (V i j : F) * (V (Fin.rev i) j : F) = (lam : F)) :
    let e := Fintype.equivFin U
    let α : Fin (Fintype.card U) → F := fun j ↦ a + (e.symm j : F)
    IsReverseSelfDual (hrsCode α V (2 ^ u * Fintype.card U / 2)) := by
  intro e α
  let s := 2 ^ u
  let r := Fintype.card U
  have hs_pos : 1 ≤ s := Nat.one_le_two_pow
  have hs_even : Even s := ⟨2 ^ (u - 1), by
    dsimp only [s]
    conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
    ring⟩
  have heven : Even (s * r) := hs_even.mul_right r
  have hα : Function.Injective α := by
    intro j₁ j₂ h
    dsimp only [α] at h
    exact e.symm.injective (Subtype.ext (add_left_cancel h))
  rw [isReverseSelfDual_hrsCode_iff hs_pos heven hα V (fun _ ↦ (lam : F)) hV]
  have hH_const_deriv : ∃ η : F, η ≠ 0 ∧ (nodalPoly α).derivative = Polynomial.C η := by
    obtain ⟨d, c, hc0, hLU⟩ := subspace_nodalPoly_eq_linearized U
    have hH_eq : nodalPoly α =
        ∑ i ∈ Finset.range (d + 1),
          Polynomial.C (c i) * (Polynomial.X - Polynomial.C a) ^ (2 ^ i) := by
      rw [nodalPoly_def,
        Equiv.prod_comp e.symm (fun w : U ↦ Polynomial.X - Polynomial.C (a + (w : F)))]
      have hcomp :
          (∏ w : U, (Polynomial.X - Polynomial.C (w : F))).comp (Polynomial.X - Polynomial.C a) =
            ∏ w : U, (Polynomial.X - Polynomial.C (a + (w : F))) := by
        rw [Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add,
          sub_add_eq_sub_sub]
      rw [← hcomp, hLU, Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    refine ⟨c 0, hc0, ?_⟩
    rw [hH_eq, Polynomial.derivative_sum, Finset.sum_range_succ', pow_zero, pow_one,
      Polynomial.derivative_C_mul, Polynomial.derivative_X_sub_C, mul_one, add_comm]
    have htail0 :
        (∑ x ∈ Finset.range d,
          (Polynomial.C (c (x + 1)) * (Polynomial.X - Polynomial.C a) ^ (2 ^ (x + 1))).derivative) =
          0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]
      have h2_zero : ((2 : ℕ) : F) = 0 := CharTwo.two_eq_zero
      rw [pow_succ', Nat.cast_mul, h2_zero, zero_mul]
      simp
    rw [htail0, add_zero]
  obtain ⟨η, hη, hH_deriv⟩ := hH_const_deriv
  have hsum_pow_zero : ∀ l : ℕ, l < r - 1 → ∑ j : Fin r, α j ^ l = 0 := by
    intro l hl
    have hSm := lagrangeWeightedMoment_eq_zero_of_lt hα hl
    rw [lagrangeWeightedMoment_def] at hSm
    simp_rw [hH_deriv, Polynomial.eval_C, div_eq_mul_inv] at hSm
    rw [← Finset.sum_mul] at hSm
    exact (mul_eq_zero.mp hSm).resolve_right (inv_ne_zero hη)
  have hsum_sq : ∀ (S : Finset (Fin r)) (f : Fin r → F),
      (∑ j ∈ S, f j) ^ 2 = ∑ j ∈ S, f j ^ 2 := by
    classical
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, add_pow_char, ih]
  have hfrob_pow : ∀ (k u : ℕ),
      (∑ j : Fin r, α j ^ (2 ^ u * k)) = (∑ j : Fin r, α j ^ k) ^ (2 ^ u) := by
    intro k u
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ, mul_assoc, pow_mul, ← ih, hsum_sq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pow_mul]
      congr 1
      ring
  intro m hm
  by_cases hdvd : s ∣ m
  · obtain ⟨l, rfl⟩ := hdvd
    have hl_lt : l < r - 1 := by
      have hm_lt : s * (l + 1) < s * r := by
        rw [mul_add, mul_one]
        omega
      have hlt : l + 1 < r := Nat.lt_of_mul_lt_mul_left hm_lt
      omega
    have hfrob :
        (∑ j : Fin r, (lam : F) * α j ^ (s * l)) =
          (lam : F) * (∑ j : Fin r, α j ^ l) ^ s := by
      rw [← Finset.mul_sum, hfrob_pow]
    rw [hfrob, hsum_pow_zero l hl_lt, zero_pow (Nat.ne_of_gt hs_pos), mul_zero, mul_zero]
  · have hchoose0 : (Nat.choose (m + s - 1) (s - 1) : F) = 0 := by
      have hmod_ne : m % s ≠ 0 := fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)
      have hmod_lt : m % s < 2 ^ u := Nat.mod_lt m hs_pos
      have hexists_bit : ∃ i < u, ((m % s) / 2 ^ i) % 2 = 1 := by
        by_contra hall
        push Not at hall
        have hzero : ∀ i ≤ u, (m % s) % 2 ^ i = 0 := by
          intro i hi
          induction i with
          | zero => simp [Nat.mod_one]
          | succ i ih =>
            have hbi : ((m % s) / 2 ^ i) % 2 = 0 := by
              have hlt2 := Nat.mod_lt ((m % s) / 2 ^ i) (by decide : 0 < 2)
              have hne1 := hall i (by omega)
              omega
            have hdiv_mod :
                (m % s) % 2 ^ (i + 1) = 2 ^ i * (((m % s) / 2 ^ i) % 2) + (m % s) % 2 ^ i := by
              rw [Nat.mod_pow_succ]
              ring
            rw [hdiv_mod, hbi, ih (by omega)]
            ring
        have hms0 : m % s = 0 := by
          rw [← Nat.mod_eq_of_lt hmod_lt, hzero u le_rfl]
        exact hmod_ne hms0
      let i₀ := Nat.find hexists_bit
      have hi₀_spec : i₀ < u ∧ ((m % s) / 2 ^ i₀) % 2 = 1 := Nat.find_spec hexists_bit
      have hi₀_min : ∀ j < i₀, ((m % s) / 2 ^ j) % 2 = 0 := by
        intro j hj
        have hnot := Nat.find_min hexists_bit hj
        push Not at hnot
        have hlt2 := Nat.mod_lt ((m % s) / 2 ^ j) (by decide : 0 < 2)
        have hne1 := hnot (by omega)
        omega
      have hmod_2i₀ : (m % s) % 2 ^ i₀ = 0 := by
        have haux : ∀ j ≤ i₀, (m % s) % 2 ^ j = 0 := by
          intro j hj
          induction j with
          | zero => simp [Nat.mod_one]
          | succ j ih =>
            rw [Nat.mod_pow_succ, hi₀_min j (by omega), ih (by omega)]
            ring
        exact haux i₀ le_rfl
      have hdiv_2i₀ : 2 ^ i₀ ∣ m := by
        have hd1 : 2 ^ i₀ ∣ m % s := Nat.dvd_of_mod_eq_zero hmod_2i₀
        have hd2 : 2 ^ i₀ ∣ s := Nat.pow_dvd_pow 2 (by omega)
        have hmod_div := Nat.mod_add_div m s
        rw [← hmod_div]
        exact dvd_add hd1 (dvd_mul_of_dvd_left hd2 _)
      have hdigit_top : (((m + s - 1) / 2 ^ i₀) % 2) = 0 := by
        obtain ⟨q₀, hq₀⟩ := hdiv_2i₀
        have h2i₀_pos : 0 < 2 ^ i₀ := Nat.one_le_two_pow
        have hpow_split : s = 2 ^ i₀ * 2 ^ (u - i₀) := by
          dsimp only [s]
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have hsub_eq : m + s - 1 = 2 ^ i₀ * (q₀ + 2 ^ (u - i₀) - 1) + (2 ^ i₀ - 1) := by
          have hge1 : 1 ≤ q₀ + 2 ^ (u - i₀) := by
            have : 1 ≤ 2 ^ (u - i₀) := Nat.one_le_two_pow
            omega
          calc
            m + s - 1 = 2 ^ i₀ * q₀ + 2 ^ i₀ * 2 ^ (u - i₀) - 1 := by rw [hq₀, hpow_split]
            _ = 2 ^ i₀ * (q₀ + 2 ^ (u - i₀)) - 1 := by rw [← mul_add]
            _ = 2 ^ i₀ * ((q₀ + 2 ^ (u - i₀) - 1) + 1) - 1 := by
                congr 2; omega
            _ = 2 ^ i₀ * (q₀ + 2 ^ (u - i₀) - 1) + (2 ^ i₀ - 1) := by
                rw [mul_add, mul_one]; omega
        have hdiv_eq : (m + s - 1) / 2 ^ i₀ = q₀ + 2 ^ (u - i₀) - 1 := by
          rw [hsub_eq, Nat.mul_add_div h2i₀_pos,
            Nat.div_eq_of_lt (by omega : 2 ^ i₀ - 1 < 2 ^ i₀), add_zero]
        have hq₀_odd : q₀ % 2 = 1 := by
          have h1 : m / 2 ^ i₀ = q₀ := by
            rw [hq₀, mul_comm, Nat.mul_div_cancel _ h2i₀_pos]
          have h2 : (m % s) / 2 ^ i₀ = q₀ % 2 ^ (u - i₀) := by
            have hmod_eq : m % s = 2 ^ i₀ * (q₀ % 2 ^ (u - i₀)) := by
              rw [hq₀, hpow_split, Nat.mul_mod_mul_left]
            rw [hmod_eq, mul_comm, Nat.mul_div_cancel _ h2i₀_pos]
          have h2_dvd : 2 ∣ 2 ^ (u - i₀) := dvd_pow_self 2 (by omega)
          have hmod2 : (q₀ % 2 ^ (u - i₀)) % 2 = q₀ % 2 := Nat.mod_mod_of_dvd q₀ h2_dvd
          rw [← hmod2, ← h2]
          exact hi₀_spec.2
        have hpow_even : (2 ^ (u - i₀)) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
        rw [hdiv_eq]
        omega
      have hdigit_bot : (((s - 1) / 2 ^ i₀) % 2) = 1 := by
        have h2i₀_pos : 0 < 2 ^ i₀ := Nat.one_le_two_pow
        have hpow_split : s = 2 ^ i₀ * 2 ^ (u - i₀) := by
          dsimp only [s]
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have hge1 : 1 ≤ 2 ^ (u - i₀) := Nat.one_le_two_pow
        have hsub_eq : s - 1 = 2 ^ i₀ * (2 ^ (u - i₀) - 1) + (2 ^ i₀ - 1) := by
          calc
            s - 1 = 2 ^ i₀ * ((2 ^ (u - i₀) - 1) + 1) - 1 := by
              rw [hpow_split]; congr 2; omega
            _ = 2 ^ i₀ * (2 ^ (u - i₀) - 1) + (2 ^ i₀ - 1) := by
              rw [mul_add, mul_one]; omega
        have hdiv_eq : (s - 1) / 2 ^ i₀ = 2 ^ (u - i₀) - 1 := by
          rw [hsub_eq, Nat.mul_add_div h2i₀_pos,
            Nat.div_eq_of_lt (by omega : 2 ^ i₀ - 1 < 2 ^ i₀), add_zero]
        have hpow_even : (2 ^ (u - i₀)) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
        rw [hdiv_eq]
        omega
      rw [lucas_natCast_choose_iter F 2 u (m + s - 1) (s - 1),
        Finset.prod_eq_zero (Finset.mem_range.mpr hi₀_spec.1)]
      · simp
      · rw [hdigit_top, hdigit_bot]
        simp
    rw [hchoose0, zero_mul]

/-- **Example 7 (`𝔽_8`, `s = 4`, `k = 4`, `r = 2`)**:
over `𝔽_8 = GaloisField 2 3` with `U = span {1}` (`|U| = 2`, `s = 4 = 2^2`), `a = 0`, `λ = 1`,
`V = 1`, `HRS_4({0, 1}, V, 4, 2)` is reverse self-dual. -/
theorem example7_twoPowAdditive_gf8 (U : Submodule (ZMod 2) (GaloisField 2 3)) [Fintype U]
    (hU : U = Submodule.span (ZMod 2) {(1 : GaloisField 2 3)}) :
    let e := Fintype.equivFin U
    let α : Fin (Fintype.card U) → GaloisField 2 3 := fun j ↦ (e.symm j : GaloisField 2 3)
    let V : Matrix (Fin 4) (Fin (Fintype.card U)) (GaloisField 2 3)ˣ := Matrix.of fun _ _ ↦ 1
    IsReverseSelfDual (hrsCode α V 4) := by
  intro e α V
  have : NeZero 2 := ⟨by decide⟩
  have hfin : Module.finrank (ZMod 2) U = 1 := by
    rw [hU, finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 3) ≠ 0)]
  have hcard : Fintype.card U = 2 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := U), hfin, ZMod.card, pow_one]
  have hk : 2 ^ 2 * Fintype.card U / 2 = 4 := by omega
  have h := isReverseSelfDual_hrsCode_twoPowAdditive (F := GaloisField 2 3) U 0
    (by decide : 1 ≤ 2) 1 (Matrix.of fun _ _ ↦ 1) (fun _ _ ↦ by simp)
  dsimp only at h
  simp only [zero_add] at h
  convert h using 2
  exact hk.symm

/-- **Example 7 (Concrete instantiation over `𝔽_8`)**:
instantiation of `example7_twoPowAdditive_gf8` with `U = span {1} ≤ 𝔽_8`. -/
theorem example7_twoPowAdditive_gf8_concrete :
    let U : Submodule (ZMod 2) (GaloisField 2 3) :=
      Submodule.span (ZMod 2) {(1 : GaloisField 2 3)}
    let instFinU : Fintype U := Fintype.ofFinite U
    let e := @Fintype.equivFin U instFinU
    let α : Fin (@Fintype.card U instFinU) → GaloisField 2 3 :=
      fun j ↦ (e.symm j : GaloisField 2 3)
    let V : Matrix (Fin 4) (Fin (@Fintype.card U instFinU)) (GaloisField 2 3)ˣ :=
      Matrix.of fun _ _ ↦ 1
    IsReverseSelfDual (hrsCode α V 4) := by
  intro U instFinU
  exact @example7_twoPowAdditive_gf8 U instFinU rfl

end TwoPowerAdditiveConstruction

/-! ### Lemma 17 & Theorem 18 & Example 8: Affine `𝔽_p`-Subspace Construction (`s = p^u t`) -/

section AffineFpConstruction

/-- **Lemma 17 (Affine `𝔽_p`-subspace moment identity)**:
let `U ≤ F` be a finite `𝔽_p`-linear subspace of size `r`, `a ∈ F`, `s = p^u t` with `u ≥ 0`
and `1 ≤ t ≤ p - 1`. Then for every `0 ≤ m ≤ r s - s - 1`,
`C(m + s - 1, s - 1) ∑_{x ∈ U} (a + x)^m = 0`. -/
theorem affineSubspace_choose_mul_sum_pow_eq_zero {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (U : Submodule (ZMod p) F) [Fintype U]
    (a : F) (u : ℕ) {t : ℕ} (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    {m : ℕ} (hm : m < Fintype.card U * (p ^ u * t) - (p ^ u * t)) :
    (Nat.choose (m + (p ^ u * t) - 1) (p ^ u * t - 1) : F) *
      ∑ x : U, (a + (x : F)) ^ m = 0 := by
  have : CharP (PowerSeries F) p :=
    charP_of_injective_algebraMap (PowerSeries.C_injective (R := F)) p
  have hchar_pu : ∀ (Z : PowerSeries F) (k : ℕ), (1 + Z) ^ (p ^ k) = 1 + Z ^ (p ^ k) := by
    intro Z k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char, one_pow, ← pow_mul]
  let s := p ^ u * t
  let r := Fintype.card U
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hs_pos : 1 ≤ s := Nat.mul_pos (Nat.pow_pos hp_pos) ht1
  let e := Fintype.equivFin U
  let α : Fin r → F := fun j ↦ a + (e.symm j : F)
  have hα : Function.Injective α := by
    intro j₁ j₂ h
    dsimp only [α] at h
    exact e.symm.injective (Subtype.ext (add_left_cancel h))
  obtain ⟨d, c, hc0, hLU⟩ := subspace_nodalPoly_eq_linearized U
  let L_U : F[X] := ∏ w : U, (Polynomial.X - Polynomial.C (w : F))
  have hLU_linearized :
      L_U = ∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ (p ^ i) := hLU
  have hLU_comp_add :
      ∀ y : F, L_U.comp (Polynomial.X + Polynomial.C y) = L_U + Polynomial.C (L_U.eval y) := by
    intro y
    rw [hLU_linearized, Polynomial.sum_comp, Polynomial.eval_finsetSum, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      add_pow_char_pow, mul_add, map_mul, map_pow]
  have hLU_eval_mem : ∀ w : U, L_U.eval (w : F) = 0 := by
    intro w
    dsimp only [L_U]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp)
  have hH_eq_LU : nodalPoly α = L_U.comp (Polynomial.X - Polynomial.C a) := by
    rw [nodalPoly_def,
      Equiv.prod_comp e.symm (fun w : U ↦ Polynomial.X - Polynomial.C (a + (w : F)))]
    dsimp only [L_U]
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add,
      sub_add_eq_sub_sub]
  have hH_taylor : ∀ j : Fin r, (nodalPoly α).taylor (α j) = L_U := by
    intro j
    rw [hH_eq_LU, Polynomial.taylor_apply, Polynomial.comp_assoc]
    have hshift :
        (Polynomial.X - Polynomial.C a : F[X]).comp (Polynomial.X + Polynomial.C (α j)) =
          Polynomial.X + Polynomial.C (e.symm j : F) := by
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, α, map_add]
      ring
    rw [hshift, hLU_comp_add, hLU_eval_mem, map_zero, add_zero]
  let Q₀ : F[X] :=
    ∑ i ∈ Finset.range d, Polynomial.C (c (i + 1) * (c 0)⁻¹) * Polynomial.X ^ (p ^ (i + 1) - p)
  have hLU_factor :
      L_U = Polynomial.C (c 0) * Polynomial.X * (1 + Polynomial.X ^ (p - 1) * Q₀) := by
    rw [hLU_linearized, Finset.sum_range_succ', pow_zero, pow_one, add_comm]
    have htail :
        (∑ x ∈ Finset.range d, Polynomial.C (c (x + 1)) * Polynomial.X ^ (p ^ (x + 1))) =
          Polynomial.C (c 0) * Polynomial.X * (Polynomial.X ^ (p - 1) * Q₀) := by
      have hq :
          Polynomial.C (c 0) * Polynomial.X * (Polynomial.X ^ (p - 1) * Q₀) =
            ∑ i ∈ Finset.range d,
              Polynomial.C (c 0) * Polynomial.X *
                (Polynomial.X ^ (p - 1) *
                  (Polynomial.C (c (i + 1) * (c 0)⁻¹) * Polynomial.X ^ (p ^ (i + 1) - p))) := by
        simp only [Q₀, Finset.mul_sum]
      rw [hq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hpow_ge : p ≤ p ^ (x + 1) := by
        conv_lhs => rw [← pow_one p]
        exact Nat.pow_le_pow_right hp_pos (by omega)
      have hpow_eq :
          (Polynomial.X : F[X]) *
              ((Polynomial.X : F[X]) ^ (p - 1) * (Polynomial.X : F[X]) ^ (p ^ (x + 1) - p)) =
            (Polynomial.X : F[X]) ^ (p ^ (x + 1)) := by
        rw [← pow_add]
        conv_lhs => lhs; rw [← pow_one (Polynomial.X : F[X])]
        rw [← pow_add, ← add_assoc, Nat.add_sub_cancel' hp_pos, Nat.add_sub_of_le hpow_ge]
      calc
        Polynomial.C (c (x + 1)) * Polynomial.X ^ (p ^ (x + 1))
          = Polynomial.C (c 0 * (c (x + 1) * (c 0)⁻¹)) *
              (Polynomial.X * (Polynomial.X ^ (p - 1) * Polynomial.X ^ (p ^ (x + 1) - p))) := by
              rw [mul_left_comm (c 0), mul_inv_cancel₀ hc0, mul_one, hpow_eq]
        _ = Polynomial.C (c 0) * Polynomial.X *
              (Polynomial.X ^ (p - 1) *
                (Polynomial.C (c (x + 1) * (c 0)⁻¹) * Polynomial.X ^ (p ^ (x + 1) - p))) := by
              rw [map_mul]; ring
    rw [htail]
    ring
  have hAj_taylor : ∀ j : Fin r,
      (nodalPowPuncturedPoly α s j).taylor (α j) =
        Polynomial.C ((c 0) ^ s) * (1 + Polynomial.X ^ (p - 1) * Q₀) ^ s := by
    intro j
    have hprod_split :
        (nodalPoly α).taylor (α j) =
          Polynomial.X *
            ((∏ l ∈ (Finset.univ : Finset (Fin r)).erase j,
              (Polynomial.X - Polynomial.C (α l))).taylor (α j)) := by
      have h1 : nodalPoly α =
          (Polynomial.X - Polynomial.C (α j)) *
            ∏ l ∈ (Finset.univ : Finset (Fin r)).erase j, (Polynomial.X - Polynomial.C (α l)) := by
        rw [nodalPoly_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [h1, Polynomial.taylor_mul, Polynomial.taylor_apply, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    rw [hH_taylor j, hLU_factor, mul_assoc, mul_left_comm] at hprod_split
    have hAj1 :
        (∏ l ∈ (Finset.univ : Finset (Fin r)).erase j,
          (Polynomial.X - Polynomial.C (α l))).taylor (α j) =
        Polynomial.C (c 0) * (1 + Polynomial.X ^ (p - 1) * Q₀) :=
      mul_left_cancel₀ Polynomial.X_ne_zero hprod_split.symm
    have hpow_s :
        nodalPowPuncturedPoly α s j =
          (∏ l ∈ (Finset.univ : Finset (Fin r)).erase j,
            (Polynomial.X - Polynomial.C (α l))) ^ s := by
      rw [nodalPowPuncturedPoly_def, Finset.prod_pow]
    rw [hpow_s, Polynomial.taylor_pow, hAj1, mul_pow, ← map_pow]
  -- Power series expansion `(1 + X^{p-1} Q₀)^s = 1 + X^s G` in `PowerSeries F`.
  have hps_pow : ∃ G : PowerSeries F,
      ((1 + (PowerSeries.X : PowerSeries F) ^ (p - 1) * (Q₀ : PowerSeries F)) ^ s) =
        1 + (PowerSeries.X : PowerSeries F) ^ s * G := by
    have hpow_s :
        ((1 + (PowerSeries.X : PowerSeries F) ^ (p - 1) * (Q₀ : PowerSeries F)) ^ s) =
          (1 + (PowerSeries.X : PowerSeries F) ^ ((p - 1) * p ^ u) *
            (Q₀ : PowerSeries F) ^ (p ^ u)) ^ t := by
      dsimp only [s]
      rw [pow_mul, hchar_pu, mul_pow, ← pow_mul]
    have hge_s : s ≤ (p - 1) * p ^ u := by
      dsimp only [s]
      rw [mul_comm (p ^ u) t]
      exact Nat.mul_le_mul_right (p ^ u) htp
    have hsplit_pow :
        (PowerSeries.X : PowerSeries F) ^ ((p - 1) * p ^ u) =
          (PowerSeries.X : PowerSeries F) ^ s *
            (PowerSeries.X : PowerSeries F) ^ ((p - 1) * p ^ u - s) := by
      rw [← pow_add, Nat.add_sub_cancel' hge_s]
    let Y : PowerSeries F :=
      (PowerSeries.X : PowerSeries F) ^ ((p - 1) * p ^ u - s) * (Q₀ : PowerSeries F) ^ (p ^ u)
    rw [hpow_s, hsplit_pow, mul_assoc ((PowerSeries.X : PowerSeries F) ^ s),
      add_comm (1 : PowerSeries F), add_pow, Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one]
    refine ⟨∑ i ∈ Finset.range t,
      (PowerSeries.X : PowerSeries F) ^ (s * i) * Y ^ (i + 1) *
        (1 : PowerSeries F) ^ (t - (i + 1)) * PowerSeries.C (Nat.choose t (i + 1) : F), ?_⟩
    rw [add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Y]
    rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul,
      ← map_natCast (PowerSeries.C : F →+* PowerSeries F)]
    ring
  obtain ⟨G, hG⟩ := hps_pow
  -- Residue theorem on `R(x) = x^{m + s - 1} / H(x)^s` gives `∑ j, resAt (α j) R = 0`.
  have hdeg_le : m + s - 1 + 2 ≤ r * s := by
    have hrs_eq : r * s = Fintype.card U * (p ^ u * t) := rfl
    have hs_eq : s = p ^ u * t := rfl
    omega
  have hres_sum :=
    residue_sum_eq_zero_of_deg_le hα (fun _ : Fin r ↦ s)
      (A := (Polynomial.X : F[X]) ^ (m + s - 1))
      (by
        have hdegB :
            (∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ s).degree =
              ((r * s : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_prod]
          simp [Polynomial.degree_X_sub_C]
        rw [hdegB, Polynomial.degree_X_pow]
        exact WithBot.coe_le_coe.mpr hdeg_le)
  have hres_each : ∀ j : Fin r,
      resAt (α j) (algebraMap F[X] (RatFunc F) ((Polynomial.X : F[X]) ^ (m + s - 1)) /
        algebraMap F[X] (RatFunc F) (∏ l : Fin r, (Polynomial.X - Polynomial.C (α l)) ^ s)) =
      (c 0)⁻¹ ^ s * (Nat.choose (m + s - 1) (s - 1) : F) * α j ^ m := by
    intro j
    rw [← nodalPowPoly_def, resAt_div_nodalPowPoly hα hs_pos j _,
      ratHasseDerivAt_of_eval_ne_zero _ (α j) _ _ (nodalPowPuncturedPoly_eval_ne_zero hα s j)]
    have htaylor_ps :
        taylorPowerSeriesAlgHom (α j) (nodalPowPuncturedPoly α s j) =
          PowerSeries.C ((c 0) ^ s) * (1 + (PowerSeries.X : PowerSeries F) ^ s * G) := by
      rw [taylorPowerSeriesAlgHom_def, hAj_taylor j]
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
        Polynomial.coe_C, Polynomial.coe_X, hG]
    let S := regularSeriesAt (α j) ((Polynomial.X : F[X]) ^ (m + s - 1))
      (nodalPowPuncturedPoly α s j) (nodalPowPuncturedPoly_eval_ne_zero hα s j)
    have hAj_ne : nodalPowPuncturedPoly α s j ≠ 0 := fun h0 ↦
      nodalPowPuncturedPoly_eval_ne_zero hα s j (by simp [h0])
    have hS_mul :
        S * taylorPowerSeriesAlgHom (α j) (nodalPowPuncturedPoly α s j) =
          taylorPowerSeriesAlgHom (α j) ((Polynomial.X : F[X]) ^ (m + s - 1)) := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [PowerSeries.coe_mul, coe_regularSeriesAt,
        ← laurentAt_algebraMap (α j) (nodalPowPuncturedPoly α s j),
        ← laurentAt_algebraMap (α j) ((Polynomial.X : F[X]) ^ (m + s - 1)),
        ← map_mul, div_mul_cancel₀]
      exact (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hAj_ne
    rw [htaylor_ps, mul_left_comm, ← mul_assoc, mul_add, mul_one] at hS_mul
    have hcoeff_s :
        (PowerSeries.C ((c 0) ^ s) * S +
          (PowerSeries.X : PowerSeries F) ^ s * (G * (PowerSeries.C ((c 0) ^ s) * S))).coeff
            (s - 1) =
          (taylorPowerSeriesAlgHom (α j) ((Polynomial.X : F[X]) ^ (m + s - 1))).coeff (s - 1) := by
      have hrew :
          PowerSeries.C ((c 0) ^ s) * S +
              PowerSeries.C ((c 0) ^ s) * S * ((PowerSeries.X : PowerSeries F) ^ s * G) =
            PowerSeries.C ((c 0) ^ s) * S +
              (PowerSeries.X : PowerSeries F) ^ s * (G * (PowerSeries.C ((c 0) ^ s) * S)) := by
        ring
      rw [← hrew, hS_mul]
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (fun h ↦ absurd h (by omega : ¬ s ≤ s - 1)), add_zero,
      taylorPowerSeriesAlgHom_coeff] at hcoeff_s
    have hX0 : (Polynomial.X : F[X]) ^ (m + s - 1) =
        (Polynomial.X - Polynomial.C 0) ^ (m + s - 1) := by simp
    have hsm : s - 1 ≤ m + s - 1 := by omega
    rw [hX0, ← hyperderiv_def, hyperderiv_X_sub_C_pow] at hcoeff_s
    simp only [hsm, ↓reduceIte] at hcoeff_s
    have hsub_m : m + s - 1 - (s - 1) = m := by omega
    rw [hsub_m] at hcoeff_s
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, sub_zero] at hcoeff_s
    have hc_pow_ne : (c 0) ^ s ≠ 0 := pow_ne_zero s hc0
    calc
      S.coeff (s - 1) = ((c 0) ^ s)⁻¹ * ((c 0) ^ s * S.coeff (s - 1)) := by
        rw [inv_mul_cancel_left₀ hc_pow_ne]
      _ = ((c 0) ^ s)⁻¹ * ((Nat.choose (m + s - 1) (s - 1) : F) * α j ^ m) := by rw [hcoeff_s]
      _ = (c 0)⁻¹ ^ s * (Nat.choose (m + s - 1) (s - 1) : F) * α j ^ m := by
        rw [inv_pow]; ring
  have hsum2 := hres_sum.2
  simp_rw [hres_each, mul_assoc] at hsum2
  rw [← Finset.mul_sum] at hsum2
  have hc_inv_ne : (c 0)⁻¹ ^ s ≠ 0 := pow_ne_zero s (inv_ne_zero hc0)
  have hzero := (mul_eq_zero.mp hsum2).resolve_left hc_inv_ne
  rw [← Finset.mul_sum] at hzero
  rw [← Equiv.sum_comp e.symm]
  exact hzero

/-- **Theorem 18 (Affine additive coset construction for `s = p^u t`)**:
let `U ≤ F` be a finite `𝔽_p`-subspace of size `r`, `a ∈ F`, `s = p^u t` with `u ≥ 0` and
`1 ≤ t ≤ p - 1`, `r s` even, `λ ∈ F^*`, and `V ∈ (F^*)^{s × r}` satisfy
`v_{i, α} v_{s - 1 - i, α} = λ`. Then `HRS_{r s / 2}(a + U, V, s, r)` is reverse self-dual. -/
theorem isReverseSelfDual_hrsCode_affineAdditive {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (U : Submodule (ZMod p) F) [Fintype U]
    (a : F) (u : ℕ) {t : ℕ} (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (heven : Even ((p ^ u * t) * Fintype.card U)) (lam : Fˣ)
    (V : Matrix (Fin (p ^ u * t)) (Fin (Fintype.card U)) Fˣ)
    (hV : ∀ (i : Fin (p ^ u * t)) (j : Fin (Fintype.card U)),
      (V i j : F) * (V (Fin.rev i) j : F) = (lam : F)) :
    let e := Fintype.equivFin U
    let α : Fin (Fintype.card U) → F := fun j ↦ a + (e.symm j : F)
    IsReverseSelfDual (hrsCode α V ((p ^ u * t) * Fintype.card U / 2)) := by
  intro e α
  let s := p ^ u * t
  let r := Fintype.card U
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hs_pos : 1 ≤ s := Nat.mul_pos (Nat.pow_pos hp_pos) ht1
  have hα : Function.Injective α := by
    intro j₁ j₂ h
    dsimp only [α] at h
    exact e.symm.injective (Subtype.ext (add_left_cancel h))
  rw [isReverseSelfDual_hrsCode_iff hs_pos heven hα V (fun _ ↦ (lam : F)) hV]
  intro m hm
  have hm' : m < Fintype.card U * s - s := by
    have hsr : s * Fintype.card U = Fintype.card U * s := mul_comm s _
    omega
  have hlem := affineSubspace_choose_mul_sum_pow_eq_zero U a u ht1 htp hm'
  rw [← Equiv.sum_comp e.symm] at hlem
  calc
    (Nat.choose (m + s - 1) (s - 1) : F) * ∑ j : Fin r, (lam : F) * α j ^ m
      = (lam : F) * ((Nat.choose (m + s - 1) (s - 1) : F) * ∑ j : Fin r, α j ^ m) := by
          rw [← Finset.mul_sum]; ring
    _ = 0 := by rw [hlem, mul_zero]

/-- **Theorem 18 (Existential form for `s = p^u t`)**:
let `U ≤ F` be a finite `𝔽_p`-subspace of size `r`, `a ∈ F`, `s = p^u t` (`u ≥ 0`, `1 ≤ t ≤ p - 1`),
`r s` even, and `λ ∈ F^*`. If `s` is even or `λ` is a square in `F^*`, then there exists a
symmetric multiplier matrix `V ∈ (F^*)^{s × r}` with `v_{i, α} v_{s - 1 - i, α} = λ` such that
`HRS_{r s / 2}(a + U, V, s, r)` is reverse self-dual. -/
theorem exists_isReverseSelfDual_hrsCode_affineAdditive {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (U : Submodule (ZMod p) F) [Fintype U]
    (a : F) (u : ℕ) {t : ℕ} (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (heven : Even ((p ^ u * t) * Fintype.card U)) (lam : Fˣ)
    (hsq : Even (p ^ u * t) ∨ IsSquare lam) :
    let e := Fintype.equivFin U
    let α : Fin (Fintype.card U) → F := fun j ↦ a + (e.symm j : F)
    ∃ V : Matrix (Fin (p ^ u * t)) (Fin (Fintype.card U)) Fˣ,
      (∀ (i : Fin (p ^ u * t)) (j : Fin (Fintype.card U)),
        (V i j : F) * (V (Fin.rev i) j : F) = (lam : F)) ∧
      IsReverseSelfDual (hrsCode α V ((p ^ u * t) * Fintype.card U / 2)) := by
  obtain ⟨V, hV⟩ := exists_symmetricMultiplierMatrix (p ^ u * t) (Fintype.card U) lam hsq
  exact ⟨V, hV, isReverseSelfDual_hrsCode_affineAdditive U a u ht1 htp heven lam V hV⟩

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma exists_gf25_root_X_sq_add_two :
    ∃ a : GaloisField 5 2, a ^ 2 + 2 = 0 := by
  have : NeZero 5 := ⟨by decide⟩
  let P : (ZMod 5)[X] := Polynomial.X ^ 2 + Polynomial.C 2
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add_C 2 (by decide : 2 ≠ 0)
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  have hP_irred : Irreducible P := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hP_deg]; decide) ?_
    intro x hx
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hx
    have h5 : ∀ n < 5, (n * n % 5 + 2) % 5 ≠ 0 := by decide
    have hval := congrArg ZMod.val hx
    rw [sq, ZMod.val_add, ZMod.val_mul, ZMod.val_zero,
      show (2 : ZMod 5).val = 2 from ZMod.val_natCast 5 2] at hval
    exact h5 x.val (ZMod.val_lt x) hval
  have : Fact (Irreducible P) := ⟨hP_irred⟩
  have hdvd :
      Module.finrank (ZMod 5) (AdjoinRoot P) ∣
        Module.finrank (ZMod 5) (GaloisField 5 2) := by
    rw [(AdjoinRoot.powerBasis hP_monic.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim hP_monic.ne_zero, hP_deg, GaloisField.finrank 5 (by decide)]
  obtain ⟨ψ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod 5) (K := AdjoinRoot P) (L := GaloisField 5 2) hdvd
  refine ⟨ψ (AdjoinRoot.root P), ?_⟩
  have hroot : (AdjoinRoot.root P) ^ 2 + 2 = 0 := by
    have h0 := AdjoinRoot.eval₂_root P
    simp only [P, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    rwa [show (AdjoinRoot.of P) 2 = 2 from map_ofNat (AdjoinRoot.of P) 2] at h0
  calc
    ψ (AdjoinRoot.root P) ^ 2 + 2 = ψ ((AdjoinRoot.root P) ^ 2 + 2) := by
      simp only [map_add, map_pow, map_ofNat]
    _ = 0 := by rw [hroot, map_zero]

/-- **Example 8 (`𝔽_{25}`, `s = 4`, `k = 10`, `r = 5`)**:
over `𝔽_{25} = GaloisField 5 2` (`p = 5`, `s = 5^0 * 4 = 4`, `1 ≤ 4 ≤ 4`), with `U = span {1}`
(`|U| = 5`), `a ∈ 𝔽_{25}`, `λ = 2`, and `V` satisfying `v_{i, α} v_{3 - i, α} = 2`,
`HRS_{10}(a + 𝔽_5, V, 4, 5)` is reverse self-dual. -/
theorem example8_affineAdditive_gf25
    (U : Submodule (ZMod 5) (GaloisField 5 2)) [Fintype U]
    (hU : U = Submodule.span (ZMod 5) {(1 : GaloisField 5 2)})
    (a : GaloisField 5 2)
    (V : Matrix (Fin 4) (Fin (Fintype.card U)) (GaloisField 5 2)ˣ)
    (hV : ∀ i j, (V i j : GaloisField 5 2) * (V (Fin.rev i) j : GaloisField 5 2) = 2) :
    let e := Fintype.equivFin U
    let α : Fin (Fintype.card U) → GaloisField 5 2 := fun j ↦ a + (e.symm j : GaloisField 5 2)
    IsReverseSelfDual (hrsCode α V 10) := by
  intro e α
  have : NeZero 5 := ⟨by decide⟩
  have hfin : Module.finrank (ZMod 5) U = 1 := by
    rw [hU, finrank_span_singleton (one_ne_zero : (1 : GaloisField 5 2) ≠ 0)]
  have hcard : Fintype.card U = 5 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 5) (V := U), hfin, ZMod.card, pow_one]
  have hk : (5 ^ 0 * 4) * Fintype.card U / 2 = 10 := by omega
  have h2_ne : (2 : GaloisField 5 2) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod 5) (GaloisField 5 2)) 2]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
      (mem_nonZeroDivisors_iff_ne_zero.mpr (by decide : (2 : ZMod 5) ≠ 0))
  have h2_unit : IsUnit (2 : GaloisField 5 2) := isUnit_iff_ne_zero.mpr h2_ne
  have heven : Even ((5 ^ 0 * 4) * Fintype.card U) := ⟨2 * Fintype.card U, by ring⟩
  have h := isReverseSelfDual_hrsCode_affineAdditive (F := GaloisField 5 2) (p := 5)
    U a 0 (by decide : 1 ≤ 4) (by decide : 4 ≤ 5 - 1) heven h2_unit.unit V hV
  dsimp only at h
  convert h using 2
  exact hk.symm

/-- **Example 8 (Concrete instantiation over `𝔽_{25}`)**:
over `𝔽_{25} = GaloisField 5 2` with `U = span {1} ≤ 𝔽_{25}`, there exist a root `a ∈ 𝔽_{25}` of
`X^2 + 2 = 0` and a symmetric multiplier matrix `V ∈ (𝔽_{25}^*)^{4 × |U|}` with
`v_{i, j} v_{3 - i, j} = 2` such that `HRS_{10}(a + U, V, 4, 5)` is reverse self-dual. -/
theorem example8_affineAdditive_gf25_concrete :
    let U : Submodule (ZMod 5) (GaloisField 5 2) :=
      Submodule.span (ZMod 5) {(1 : GaloisField 5 2)}
    let instFinU : Fintype U := Fintype.ofFinite U
    let e := @Fintype.equivFin U instFinU
    ∃ (a : GaloisField 5 2)
      (V : Matrix (Fin 4) (Fin (@Fintype.card U instFinU)) (GaloisField 5 2)ˣ),
      a ^ 2 + 2 = 0 ∧
      (∀ i j, (V i j : GaloisField 5 2) * (V (Fin.rev i) j : GaloisField 5 2) = 2) ∧
      let α : Fin (@Fintype.card U instFinU) → GaloisField 5 2 :=
        fun j ↦ a + (e.symm j : GaloisField 5 2)
      IsReverseSelfDual (hrsCode α V 10) := by
  intro U instFinU e
  obtain ⟨a, ha⟩ := exists_gf25_root_X_sq_add_two
  have h2_ne : (2 : GaloisField 5 2) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod 5) (GaloisField 5 2)) 2]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
      (mem_nonZeroDivisors_iff_ne_zero.mpr (by decide : (2 : ZMod 5) ≠ 0))
  let lam2 : (GaloisField 5 2)ˣ := (isUnit_iff_ne_zero.mpr h2_ne).unit
  obtain ⟨V, hV⟩ := exists_symmetricMultiplierMatrix (F := GaloisField 5 2) 4
    (@Fintype.card U instFinU) lam2 (Or.inl ⟨2, rfl⟩)
  have hV2 : ∀ i j, (V i j : GaloisField 5 2) * (V (Fin.rev i) j : GaloisField 5 2) = 2 := by
    intro i j
    simpa [lam2] using hV i j
  exact ⟨a, V, ha, hV2, @example8_affineAdditive_gf25 U instFinU rfl a V hV2⟩

/-- **Example 8 (Explicit `4 × 5` matrix over `𝔽_{25}`)**:
concrete verification of Example 8 with `α_j = a + j` (`j ∈ Fin 5`, `a^2 + 2 = 0`) and the explicit
multiplier matrix `V = !![1, 2, 3, 4, 1; 2, 1, 4, 3, 2; 1, 2, 3, 4, 1; 2, 1, 4, 3, 2]` lifted from
`(ZMod 5)ˣ` to `(GaloisField 5 2)ˣ`: `v_{i, j} v_{3 - i, j} = 2` and
`HRS_{10}(a + 𝔽_5, V, 4, 5)` is reverse self-dual. -/
theorem example8_affineAdditive_gf25_explicitMatrix :
    let V₀ : Matrix (Fin 4) (Fin 5) (ZMod 5) :=
      Matrix.of ![![1, 2, 3, 4, 1], ![2, 1, 4, 3, 2], ![1, 2, 3, 4, 1], ![2, 1, 4, 3, 2]]
    let Vz : Matrix (Fin 4) (Fin 5) (ZMod 5)ˣ :=
      Matrix.of fun i j ↦ Units.mk0 (V₀ i j) (by fin_cases i <;> fin_cases j <;> decide)
    let V : Matrix (Fin 4) (Fin 5) (GaloisField 5 2)ˣ :=
      Matrix.of fun i j ↦
        Units.map (algebraMap (ZMod 5) (GaloisField 5 2)).toMonoidHom (Vz i j)
    ∃ a : GaloisField 5 2,
      a ^ 2 + 2 = 0 ∧
      (∀ i j, (V i j : GaloisField 5 2) * (V (Fin.rev i) j : GaloisField 5 2) = 2) ∧
      let α : Fin 5 → GaloisField 5 2 := fun j ↦ a + (j.1 : GaloisField 5 2)
      IsReverseSelfDual (hrsCode α V 10) := by
  intro V₀ Vz V
  obtain ⟨a, ha⟩ := exists_gf25_root_X_sq_add_two
  have hV₀ : ∀ (i : Fin 4) (j : Fin 5), V₀ i j * V₀ (Fin.rev i) j = 2 := by
    intro i j
    apply ZMod.val_injective 5
    rw [ZMod.val_mul, show (2 : ZMod 5).val = 2 from ZMod.val_natCast 5 2]
    fin_cases i <;> fin_cases j <;> decide
  have hV : ∀ (i : Fin 4) (j : Fin 5),
      (V i j : GaloisField 5 2) * (V (Fin.rev i) j : GaloisField 5 2) = 2 := by
    intro i j
    have hmap : ∀ (r : Fin 4) (s : Fin 5), (V r s : GaloisField 5 2) =
        algebraMap (ZMod 5) (GaloisField 5 2) (V₀ r s) := by
      intro r s
      dsimp only [V, Vz]
      rw [Matrix.of_apply, Units.coe_map, Matrix.of_apply, Units.val_mk0]
      rfl
    rw [hmap i j, hmap (Fin.rev i) j, ← map_mul, hV₀ i j, map_ofNat]
  refine ⟨a, ha, hV, ?_⟩
  let α : Fin 5 → GaloisField 5 2 := fun j ↦ a + (j.1 : GaloisField 5 2)
  have hα : Function.Injective α := by
    intro j₁ j₂ h
    dsimp only [α] at h
    have hcast : ((j₁.1 : ℕ) : GaloisField 5 2) = ((j₂.1 : ℕ) : GaloisField 5 2) :=
      add_left_cancel h
    have hmod := (CharP.natCast_eq_natCast (GaloisField 5 2) 5).mp hcast
    rw [Nat.ModEq, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
    exact Fin.ext hmod
  have hs : 1 ≤ 4 := by decide
  have heven : Even (4 * 5) := ⟨10, rfl⟩
  change IsReverseSelfDual (hrsCode α V (4 * 5 / 2))
  rw [isReverseSelfDual_hrsCode_iff hs heven hα V (fun _ ↦ (2 : GaloisField 5 2)) hV]
  have : NeZero 5 := ⟨by decide⟩
  let U : Submodule (ZMod 5) (GaloisField 5 2) :=
    Submodule.span (ZMod 5) {(1 : GaloisField 5 2)}
  let instFinU : Fintype U := Fintype.ofFinite U
  have hfin : Module.finrank (ZMod 5) U = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : GaloisField 5 2) ≠ 0)
  have hcard : @Fintype.card U instFinU = 5 := by
    rw [@Module.card_eq_pow_finrank (ZMod 5) U _ _ _ _ instFinU, hfin, ZMod.card, pow_one]
  let φ : Fin 5 → U := fun j ↦ ⟨(j.1 : GaloisField 5 2), by
    have hmem : (j.1 : ZMod 5) • (1 : GaloisField 5 2) ∈ U :=
      Submodule.smul_mem U _ (Submodule.subset_span rfl)
    simpa [Algebra.smul_def, map_natCast] using hmem⟩
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ h
    have hcast : ((j₁.1 : ℕ) : GaloisField 5 2) = ((j₂.1 : ℕ) : GaloisField 5 2) :=
      congrArg Subtype.val h
    have hmod := (CharP.natCast_eq_natCast (GaloisField 5 2) 5).mp hcast
    rw [Nat.ModEq, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
    exact Fin.ext hmod
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hcard]⟩
  intro m hm
  have hm' : m < @Fintype.card U instFinU * (5 ^ 0 * 4) - (5 ^ 0 * 4) := by
    omega
  have hlem := @affineSubspace_choose_mul_sum_pow_eq_zero (GaloisField 5 2) _ 5 _ _ _ U instFinU
    a 0 4 (by decide : 1 ≤ 4) (by decide : 4 ≤ 5 - 1) m hm'
  have hsum : (∑ j : Fin 5, α j ^ m) =
      ∑ x ∈ @Finset.univ U instFinU, (a + (x : GaloisField 5 2)) ^ m :=
    @Fintype.sum_bijective (Fin 5) U (GaloisField 5 2) _ instFinU _ φ hφ_bij
      (fun j ↦ α j ^ m) (fun x ↦ (a + (x : GaloisField 5 2)) ^ m) (fun _ ↦ rfl)
  calc
    (Nat.choose (m + 4 - 1) (4 - 1) : GaloisField 5 2) * ∑ j : Fin 5, 2 * α j ^ m
      = 2 * ((Nat.choose (m + 4 - 1) (4 - 1) : GaloisField 5 2) * ∑ j : Fin 5, α j ^ m) := by
          rw [← Finset.mul_sum]; ring
    _ = 2 * ((Nat.choose (m + (5 ^ 0 * 4) - 1) (5 ^ 0 * 4 - 1) : GaloisField 5 2) *
          ∑ x ∈ @Finset.univ U instFinU, (a + (x : GaloisField 5 2)) ^ m) := by
          rw [hsum]; norm_num
    _ = 0 := by rw [hlem, mul_zero]

end AffineFpConstruction

end Papers.arxiv_2607_19905
