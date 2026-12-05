module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2607_28785.Defs

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Local Intersection Multiplicity, Jet Lower Bounds, and Conjugate Zeros

This module develops local intersection multiplicities for bivariate complex polynomials and
applies them to the three-charge Maxwell contact system `QPoly = RPoly = 0`:

1. **Local intersection multiplicity**: defines the maximal ideal `maxIdealAt p`, the local
   quotient algebra `localQuotient F G p`, the intersection multiplicity `localMult F G p`, and
   isolated common zeros `IsIsolatedCommonZero F G p`, together with jet-vanishing
   characterizations (`mem_maxIdealAt_iff`, `mem_maxIdealAt_pow_iff_pderiv`), positivity at isolated
   common zeros (`localMult_pos_of_isIsolatedCommonZero`), and ideal-generator invariance
   (`localMult_eq_of_sub_mul`).
2. **Universal jet-order lower bound**: computes
   `finrank_quotient_maxIdeal_pow p k = k * (k + 1) / 2` and proves
   `le_localMult_of_mem_maxIdeal_pow`: if `F ∈ maxIdealAt p ^ m` and `G ∈ maxIdealAt p ^ n` at
   an isolated common zero `p`, then `m * n ≤ localMult F G p`.
3. **Nonreal conjugate common zeros of multiplicity `≥ 6`**: defines `conjZeroPlus θ` and
   `conjZeroMinus θ`, shows that at both points `QPoly θ ∈ maxIdealAt p ^ 2` and
   `RPoly θ - C c_± * QPoly θ ∈ maxIdealAt p ^ 3`, and deduces
   `exists_conjugate_zeros_mult_ge_six`.

## Main declarations

* `maxIdealAt`, `maxIdealAt_def`, `maxIdealAt_isMaximal`, `mem_maxIdealAt_iff`,
  `mem_maxIdealAt_pow_iff_pderiv`.
* `localQuotient`, `localMult`, `localMult_def`, `IsIsolatedCommonZero`,
  `localMult_pos_of_isIsolatedCommonZero`, `localMult_eq_of_sub_mul`.
* `quotientEquivLocQuotient`, `localQuotientEquivOfIdealEq`, `localQuotientEquivOfAlgEquiv`.
* `finrank_quotient_maxIdeal_pow`, `le_localMult_of_mem_maxIdeal_pow`.
* `conjZero`, `conjZeroPlus`, `conjZeroMinus`, `exists_conjugate_zeros_mult_ge_six`.

## Source correspondence

* Section `\label{sec:reduction}` (`\eqref{eq:def-Q}`--`\eqref{eq:old-bound}`): `localMult`,
  `le_localMult_of_mem_maxIdeal_pow`, `conjZeroPlus`, `conjZeroMinus`,
  `exists_conjugate_zeros_mult_ge_six`.

## Formalization Notes

None.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2607_28785

/-! ### 1. Maximal ideals, jet vanishing, and local intersection multiplicity -/

/-- Maximal ideal `(X₀ - p₀, X₁ - p₁)` in `ℂ[X₀, X₁]` at `p : Fin 2 → ℂ`. -/
@[expose]
noncomputable def maxIdealAt (p : Fin 2 → ℂ) : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span {X 0 - C (p 0), X 1 - C (p 1)}

theorem maxIdealAt_def (p : Fin 2 → ℂ) :
    maxIdealAt p = Ideal.span {X 0 - C (p 0), X 1 - C (p 1)} := rfl

/-- Coordinate translation `Xᵢ ↦ Xᵢ + pᵢ` on `ℂ[X₀, X₁]`. -/
noncomputable def shiftEquiv (p : Fin 2 → ℂ) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun := MvPolynomial.aeval (fun i ↦ X i + C (p i))
  invFun := MvPolynomial.aeval (fun i ↦ X i - C (p i))
  left_inv F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | mul_X P i hP => simp [map_mul, hP]
  right_inv F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | mul_X P i hP => simp [map_mul, hP]
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' := AlgHom.commutes _

@[simp, grind =]
theorem shiftEquiv_X (p : Fin 2 → ℂ) (i : Fin 2) :
    shiftEquiv p (X i) = X i + C (p i) := by simp [shiftEquiv]

@[simp, grind =]
theorem shiftEquiv_C (p : Fin 2 → ℂ) (a : ℂ) :
    shiftEquiv p (C a) = C a := by simp [shiftEquiv]

theorem eval_zero_shiftEquiv (p : Fin 2 → ℂ) (F : MvPolynomial (Fin 2) ℂ) :
    eval 0 (shiftEquiv p F) = eval p F := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [shiftEquiv_C, eval_C, eval_C]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, shiftEquiv_X, map_add, eval_X, eval_C, hP, Pi.zero_apply, zero_add]

theorem pderiv_shiftEquiv (j : Fin 2) (p : Fin 2 → ℂ) (F : MvPolynomial (Fin 2) ℂ) :
    pderiv j (shiftEquiv p F) = shiftEquiv p (pderiv j F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp only [shiftEquiv_C, pderiv_C, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    rcases eq_or_ne i j with rfl | hij
    · simp only [map_mul, shiftEquiv_X, pderiv_mul, map_add, pderiv_X_self, pderiv_C,
        map_one, add_zero, hP]
    · simp only [map_mul, shiftEquiv_X, pderiv_mul, map_add, pderiv_X_of_ne hij, pderiv_C,
        map_zero, add_zero, hP]

private theorem iterate_pderiv_shiftEquiv (p : Fin 2 → ℂ) (i j : ℕ)
    (F : MvPolynomial (Fin 2) ℂ) :
    (pderiv 0)^[i] ((pderiv 1)^[j] (shiftEquiv p F)) =
      shiftEquiv p ((pderiv 0)^[i] ((pderiv 1)^[j] F)) := by
  have hiter : ∀ (k : Fin 2) (n : ℕ) (G : MvPolynomial (Fin 2) ℂ),
      (pderiv k)^[n] (shiftEquiv p G) = shiftEquiv p ((pderiv k)^[n] G) := by
    intro k n; induction n with
    | zero => intro G; rfl
    | succ n ih =>
      intro G
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_shiftEquiv]
  rw [hiter 1 j F, hiter 0 i]

theorem map_shiftEquiv_maxIdealAt (p : Fin 2 → ℂ) :
    Ideal.map (shiftEquiv p : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
      (maxIdealAt p) = Ideal.span {X 0, X 1} := by
  rw [maxIdealAt_def, Ideal.map_span]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, RingHom.coe_coe]
  constructor
  · rintro ⟨x, rfl | rfl, rfl⟩
    · left; rw [map_sub, shiftEquiv_X, shiftEquiv_C, add_sub_cancel_right]
    · right; rw [map_sub, shiftEquiv_X, shiftEquiv_C, add_sub_cancel_right]
  · rintro (rfl | rfl)
    · exact ⟨X 0 - C (p 0), Or.inl rfl,
        by rw [map_sub, shiftEquiv_X, shiftEquiv_C, add_sub_cancel_right]⟩
    · exact ⟨X 1 - C (p 1), Or.inr rfl,
        by rw [map_sub, shiftEquiv_X, shiftEquiv_C, add_sub_cancel_right]⟩

private theorem monomial_eq_C_mul_X_pow (m : Fin 2 →₀ ℕ) (c : ℂ) :
    monomial m c = C c * X 0 ^ (m 0) * X 1 ^ (m 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, mul_assoc]

private theorem mem_span_X_pow_iff (k : ℕ) (G : MvPolynomial (Fin 2) ℂ) :
    G ∈ (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℂ)) ^ k ↔
      ∀ m ∈ G.support, k ≤ m 0 + m 1 := by
  constructor
  · intro hG; induction k generalizing G with
    | zero => intro m _; exact Nat.zero_le _
    | succ k ih =>
      rw [pow_succ] at hG
      refine Submodule.mul_induction_on hG ?_ ?_
      · intro a ha b hb m hm
        rcases Ideal.mem_span_pair.mp hb with ⟨p, q, rfl⟩
        rw [show a * (p * X 0 + q * X 1) = a * p * X 0 + a * q * X 1 by ring] at hm
        rcases Finset.mem_union.mp (support_add hm) with hm0 | hm1'
        · obtain ⟨m1, hm1, m0, hm0', rfl⟩ :=
            Finset.mem_add.mp (MvPolynomial.support_mul (a * p) (X 0) hm0)
          obtain ⟨ma, hma, _, _, rfl⟩ :=
            Finset.mem_add.mp (MvPolynomial.support_mul a p hm1)
          have hx0 : m0 = Finsupp.single 0 1 := by symm; simpa [X] using hm0'
          subst hx0; have hka := ih a ha ma hma; simp; omega
        · obtain ⟨m1, hm1, m1', hm1'', rfl⟩ :=
            Finset.mem_add.mp (MvPolynomial.support_mul (a * q) (X 1) hm1')
          obtain ⟨ma, hma, _, _, rfl⟩ :=
            Finset.mem_add.mp (MvPolynomial.support_mul a q hm1)
          have hx1 : m1' = Finsupp.single 1 1 := by symm; simpa [X] using hm1''
          subst hx1; have hka := ih a ha ma hma; simp; omega
      · intro x y hx hy m hm
        rcases Finset.mem_union.mp (support_add hm) with hmx | hmy
        · exact hx m hmx
        · exact hy m hmy
  · intro hG
    have hsum : G =
        ∑ m ∈ G.support, C (G.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1) := by
      conv_lhs => rw [G.as_sum]
      exact Finset.sum_congr rfl fun m _ ↦ monomial_eq_C_mul_X_pow m (G.coeff m)
    rw [hsum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hpow : X 0 ^ (m 0) * X 1 ^ (m 1) ∈
        (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℂ)) ^ (m 0 + m 1) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
        (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (hG m hm) hpow)

private theorem iterate_pderiv_monomial (k : Fin 2) (n : ℕ) (m : Fin 2 →₀ ℕ) (c : ℂ) :
    (pderiv k)^[n] (monomial m c) =
      if n ≤ m k then monomial (m - Finsupp.single k n) (c * ((m k).descFactorial n : ℂ))
      else 0 := by
  induction n generalizing m c with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h1 h2 h2
    · rw [pderiv_monomial]
      have hsub : m - Finsupp.single k n - Finsupp.single k 1 =
          m - Finsupp.single k (n + 1) := by
        ext i; simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hsub, show ((m - Finsupp.single k n) k : ℂ) = ((m k - n : ℕ) : ℂ) by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same],
        mul_assoc, ← Nat.cast_mul, mul_comm ((m k).descFactorial n), ← Nat.descFactorial_succ]
    · rw [pderiv_monomial, show ((m - Finsupp.single k n) k : ℂ) = 0 by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same, show m k = n by omega,
            Nat.sub_self, Nat.cast_zero],
        mul_zero, monomial_zero]
    · omega
    · simp

private theorem iterate_pderiv_add (k : Fin 2) (n : ℕ) (A B : MvPolynomial (Fin 2) ℂ) :
    (pderiv k)^[n] (A + B) = (pderiv k)^[n] A + (pderiv k)^[n] B := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem iterate_pderiv_zero (k : Fin 2) (n : ℕ) :
    (pderiv k)^[n] (0 : MvPolynomial (Fin 2) ℂ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem eval_zero_iterate_pderiv (i j : ℕ) (G : MvPolynomial (Fin 2) ℂ) :
    eval 0 ((pderiv 0)^[i] ((pderiv 1)^[j] G)) =
      G.coeff (Finsupp.single 0 i + Finsupp.single 1 j) *
        (j.factorial : ℂ) * (i.factorial : ℂ) := by
  have hsum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℂ)
      (n : ℕ) (k : Fin 2), (pderiv k)^[n] (∑ m ∈ s, f m) = ∑ m ∈ s, (pderiv k)^[n] (f m) := by
    intro s f n k; induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty, iterate_pderiv_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_pderiv_add, ih]
  conv_lhs => rw [G.as_sum, hsum _ _ j 1, hsum _ _ i 0, map_sum]
  have hterm : ∀ m : Fin 2 →₀ ℕ,
      eval 0 ((pderiv 0)^[i] ((pderiv 1)^[j] (monomial m (G.coeff m)))) =
        if m = Finsupp.single 0 i + Finsupp.single 1 j then
          G.coeff (Finsupp.single 0 i + Finsupp.single 1 j) *
            (j.factorial : ℂ) * (i.factorial : ℂ)
        else 0 := by
    intro m; rw [iterate_pderiv_monomial 1 j m (G.coeff m)]
    by_cases hj : j ≤ m 1
    · simp only [hj, ↓reduceIte, iterate_pderiv_monomial]
      have hsub1_0 : (m - Finsupp.single (1 : Fin 2) j) 0 = m 0 := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne zero_ne_one, Nat.sub_zero]
      by_cases hi : i ≤ m 0
      · have hi' : i ≤ (m - Finsupp.single (1 : Fin 2) j) 0 := hsub1_0 ▸ hi
        simp only [hi', ↓reduceIte, eval_monomial]
        by_cases hm : m = Finsupp.single 0 i + Finsupp.single 1 j
        · subst hm
          simp only [↓reduceIte, add_tsub_cancel_right, tsub_self]
          have h1j : (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) 1 = j := by
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne one_ne_zero, Finsupp.single_eq_same,
              zero_add]
          simp [h1j, Nat.descFactorial_self]
        · simp only [hm, ↓reduceIte]
          set d : Fin 2 →₀ ℕ := m - Finsupp.single 1 j - Finsupp.single 0 i
          have hd0 : d 0 = m 0 - i := by
            rw [Finsupp.tsub_apply, hsub1_0, Finsupp.single_eq_same]
          have hd1 : d 1 = m 1 - j := by
            rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne one_ne_zero, Nat.sub_zero]
          have hne : m 0 ≠ i ∨ m 1 ≠ j := by
            by_contra! heq
            apply hm; ext k; fin_cases k
            · simp [heq.1]
            · simp [heq.2]
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
          rcases hne with hne0 | hne1
          · have hnz : d 0 ≠ 0 := by omega
            simp [zero_pow hnz]
          · have hnz : d 1 ≠ 0 := by omega
            simp [zero_pow hnz]
      · have hi' : ¬ i ≤ (m - Finsupp.single (1 : Fin 2) j) 0 := hsub1_0 ▸ hi
        simp only [hi', ↓reduceIte, map_zero]
        have hm : m ≠ Finsupp.single 0 i + Finsupp.single 1 j := by
          intro hm; apply hi; rw [hm]; simp
        simp [hm]
    · simp only [hj, ↓reduceIte, iterate_pderiv_zero, map_zero]
      have hm : m ≠ Finsupp.single 0 i + Finsupp.single 1 j := by
        intro hm; apply hj; rw [hm]; simp
      simp [hm]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' G.support (Finsupp.single 0 i + Finsupp.single 1 j)
    (fun _ ↦ G.coeff (Finsupp.single 0 i + Finsupp.single 1 j) *
      (j.factorial : ℂ) * (i.factorial : ℂ))]
  split_ifs with hmem
  · rfl
  · rw [notMem_support_iff.mp hmem, zero_mul, zero_mul]

/-- A polynomial belongs to `maxIdealAt p ^ k` iff all partial derivatives of total order `< k`
vanish at `p`. -/
theorem mem_maxIdealAt_pow_iff_pderiv (p : Fin 2 → ℂ) (k : ℕ) (F : MvPolynomial (Fin 2) ℂ) :
    F ∈ maxIdealAt p ^ k ↔
      ∀ i j : ℕ, i + j < k → eval p ((pderiv 0)^[i] ((pderiv 1)^[j] F)) = 0 := by
  have hmem : F ∈ maxIdealAt p ^ k ↔
      shiftEquiv p F ∈ (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℂ)) ^ k := by
    rw [← map_shiftEquiv_maxIdealAt p, ← Ideal.map_pow,
      Ideal.mem_map_iff_of_surjective
        (shiftEquiv p : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
        (shiftEquiv p).surjective]
    exact ⟨fun h ↦ ⟨F, h, rfl⟩, fun ⟨y, hy, heq⟩ ↦ (shiftEquiv p).injective heq ▸ hy⟩
  rw [hmem, mem_span_X_pow_iff]
  constructor
  · intro h i j hij
    rw [← eval_zero_shiftEquiv p, ← iterate_pderiv_shiftEquiv, eval_zero_iterate_pderiv]
    have hzero : (shiftEquiv p F).coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := by
      by_contra hne; have hle := h _ (mem_support_iff.mpr hne); simp at hle; omega
    simp [hzero]
  · intro h m hm; by_contra! hlt
    have hzero := h (m 0) (m 1) hlt
    rw [← eval_zero_shiftEquiv p, ← iterate_pderiv_shiftEquiv, eval_zero_iterate_pderiv] at hzero
    rw [show Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) = m by
      ext a; fin_cases a <;> simp] at hzero
    have hc : (shiftEquiv p F).coeff m = 0 := by
      rcases mul_eq_zero.mp hzero with h01 | h0
      · exact (mul_eq_zero.mp h01).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      · exact False.elim ((Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) h0)
    exact (mem_support_iff.mp hm) hc

/-- Membership in `maxIdealAt p` is equivalent to vanishing at `p`. -/
@[simp, grind =]
theorem mem_maxIdealAt_iff {p : Fin 2 → ℂ} (F : MvPolynomial (Fin 2) ℂ) :
    F ∈ maxIdealAt p ↔ eval p F = 0 := by
  have h1 := mem_maxIdealAt_pow_iff_pderiv p 1 F
  rw [pow_one] at h1
  refine h1.trans ⟨fun h ↦ h 0 0 (by omega), fun h i j hij ↦ ?_⟩
  rcases (by omega : i = 0) with rfl
  rcases (by omega : j = 0) with rfl
  exact h

/-- `maxIdealAt p` is a maximal ideal in `ℂ[X₀, X₁]`. -/
theorem maxIdealAt_isMaximal (p : Fin 2 → ℂ) : (maxIdealAt p).IsMaximal := by
  have hker : maxIdealAt p = RingHom.ker (eval p : MvPolynomial (Fin 2) ℂ →+* ℂ) := by
    ext F; exact mem_maxIdealAt_iff F
  rw [hker]; exact RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, eval_C c⟩

/-- `maxIdealAt p` is a prime ideal in `ℂ[X₀, X₁]`. -/
instance instIsPrimeMaxIdealAt (p : Fin 2 → ℂ) : (maxIdealAt p).IsPrime :=
  (maxIdealAt_isMaximal p).isPrime

/-- Local quotient ring `𝒪_{ℂ², p} / (F, G)` at `p : Fin 2 → ℂ`. -/
@[expose, reducible]
noncomputable def localQuotient (F G : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) : Type :=
  Localization.AtPrime (maxIdealAt p) ⧸
    Ideal.span
      {algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) F,
       algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) G}

/-- Local intersection multiplicity `dim_ℂ 𝒪_{ℂ², p} / (F, G)` of two bivariate polynomials at
`p : Fin 2 → ℂ`. -/
@[expose]
noncomputable def localMult (F G : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) : ℕ :=
  Module.finrank ℂ (localQuotient F G p)

theorem localMult_def (F G : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) :
    localMult F G p = Module.finrank ℂ (localQuotient F G p) := rfl

/-- `p` is an isolated common zero of `F` and `G` when `F(p) = G(p) = 0` and the local quotient
ring is finite-dimensional over `ℂ`. -/
@[expose]
def IsIsolatedCommonZero (F G : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) : Prop :=
  eval p F = 0 ∧ eval p G = 0 ∧ FiniteDimensional ℂ (localQuotient F G p)

@[simp, grind =]
theorem isIsolatedCommonZero_iff (F G : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) :
    IsIsolatedCommonZero F G p ↔
      eval p F = 0 ∧ eval p G = 0 ∧ FiniteDimensional ℂ (localQuotient F G p) := Iff.rfl

/-- At an isolated common zero, the local intersection multiplicity is at least `1`. -/
theorem localMult_pos_of_isIsolatedCommonZero {F G : MvPolynomial (Fin 2) ℂ} {p : Fin 2 → ℂ}
    (h : IsIsolatedCommonZero F G p) : 1 ≤ localMult F G p := by
  rcases h with ⟨hpF, hpG, hfin⟩
  let R := MvPolynomial (Fin 2) ℂ
  let A := Localization.AtPrime (maxIdealAt p)
  let evA : A →+* ℂ :=
    IsLocalization.lift (M := (maxIdealAt p).primeCompl) (g := (eval p : R →+* ℂ)) fun s ↦ by
      have hs : (s : R) ∉ maxIdealAt p := s.2
      rw [mem_maxIdealAt_iff] at hs; exact Ne.isUnit hs
  have hevA_map : ∀ r : R, evA (algebraMap R A r) = eval p r := fun r ↦
    IsLocalization.lift_eq _ r
  let I : Ideal A := Ideal.span {algebraMap R A F, algebraMap R A G}
  have hI : ∀ a ∈ I, evA a = 0 := by
    intro a ha
    change a ∈ RingHom.ker evA
    refine (Ideal.span_le.mpr ?_) ha
    rintro x (rfl | rfl)
    · change evA (algebraMap R A F) = 0; rw [hevA_map, hpF]
    · change evA (algebraMap R A G) = 0; rw [hevA_map, hpG]
  let evQ : localQuotient F G p →ₗ[ℂ] ℂ :=
    { toFun := Ideal.Quotient.lift I evA hI
      map_add' := map_add _
      map_smul' := fun c x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.lift I evA hI (c • Ideal.Quotient.mk I a) =
          c * Ideal.Quotient.lift I evA hI (Ideal.Quotient.mk I a)
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ A (A ⧸ I),
          Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.lift_mk,
          Ideal.Quotient.lift_mk, map_mul, IsScalarTower.algebraMap_apply ℂ R A c,
          hevA_map, MvPolynomial.algebraMap_eq, eval_C] }
  have hsurj : Function.Surjective evQ := fun c ↦
    ⟨algebraMap ℂ (localQuotient F G p) c, by
      change Ideal.Quotient.lift I evA hI (algebraMap ℂ (A ⧸ I) c) = c
      rw [IsScalarTower.algebraMap_apply ℂ A (A ⧸ I), Ideal.Quotient.algebraMap_eq,
        IsScalarTower.algebraMap_apply ℂ R A c, Ideal.Quotient.lift_mk, hevA_map,
        MvPolynomial.algebraMap_eq, eval_C]⟩
  simpa [localMult_def] using LinearMap.finrank_le_finrank_of_surjective hsurj

/-- Local quotients with equal localized ideals are `ℂ`-algebra isomorphic. -/
noncomputable def localQuotientEquivOfIdealEq {F₁ G₁ F₂ G₂ : MvPolynomial (Fin 2) ℂ}
    {p : Fin 2 → ℂ}
    (h : Ideal.span
        {algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) F₁,
         algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) G₁} =
      Ideal.span
        {algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) F₂,
         algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) G₂}) :
    localQuotient F₁ G₁ p ≃ₐ[ℂ] localQuotient F₂ G₂ p :=
  { toRingEquiv := Ideal.quotEquivOfEq h
    commutes' := fun c ↦ by
      rw [IsScalarTower.algebraMap_apply ℂ (Localization.AtPrime (maxIdealAt p))
          (localQuotient F₁ G₁ p),
        IsScalarTower.algebraMap_apply ℂ (Localization.AtPrime (maxIdealAt p))
          (localQuotient F₂ G₂ p),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
      rfl }

theorem span_sub_mul_eq (F G H : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) :
    Ideal.span
        {algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) F,
         algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) (G - H * F)} =
      Ideal.span
        {algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) F,
         algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) G} := by
  refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le]
  · rintro x (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · rw [map_sub, map_mul]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rintro x (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · rw [show algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) G =
          algebraMap _ _ (G - H * F) + algebraMap _ _ H * algebraMap _ _ F by
        simp only [map_sub, map_mul]; ring]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- Subtracting a polynomial multiple of `F` from `G` preserves `localMult F G p`. -/
theorem localMult_eq_of_sub_mul (F G H : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) :
    localMult F (G - H * F) p = localMult F G p :=
  (localQuotientEquivOfIdealEq (span_sub_mul_eq F G H p)).toLinearEquiv.finrank_eq

/-! ### 2. Universal jet-order lower bound `m * n ≤ localMult F G p` -/

private def jetIndexEquiv (k : ℕ) :
    {ij : Fin (k + 1) × Fin (k + 1) // (ij.1 : ℕ) + (ij.2 : ℕ) < k + 1} ≃
      {ij : Fin k × Fin k // (ij.1 : ℕ) + (ij.2 : ℕ) < k} ⊕ Fin (k + 1) where
  toFun ij :=
    if h : (ij.1.1 : ℕ) + (ij.1.2 : ℕ) < k then
      Sum.inl ⟨(⟨ij.1.1, by omega⟩, ⟨ij.1.2, by omega⟩), h⟩
    else Sum.inr ij.1.1
  invFun
    | Sum.inl ij => ⟨(ij.1.1.castSucc, ij.1.2.castSucc), Nat.lt_succ_of_lt ij.2⟩
    | Sum.inr i => ⟨(i, ⟨k - i, by omega⟩), by simp; omega⟩
  left_inv ij := by
    rcases ij with ⟨⟨i, j⟩, hij⟩
    have hij' : (i : ℕ) + (j : ℕ) < k + 1 := hij
    dsimp only; split_ifs with h
    · rfl
    · refine Subtype.ext (Prod.ext rfl (Fin.ext ?_))
      change k - (i : ℕ) = (j : ℕ)
      omega
  right_inv x := by
    rcases x with ⟨⟨i, j⟩, hij⟩ | i
    · exact dite_eq_left hij
    · have hnot : ¬ ((i : ℕ) + ((⟨k - i, by omega⟩ : Fin (k + 1)) : ℕ) < k) := by
        dsimp only [Fin.val_mk]; omega
      exact dite_eq_right hnot

private theorem card_jetIndex (k : ℕ) :
    Fintype.card {ij : Fin k × Fin k // (ij.1 : ℕ) + (ij.2 : ℕ) < k} = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fintype.card_congr (jetIndexEquiv k), Fintype.card_sum, ih, Fintype.card_fin]
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]

private noncomputable def originQuotientBasis (k : ℕ) :
    Module.Basis {ij : Fin k × Fin k // (ij.1 : ℕ) + (ij.2 : ℕ) < k} ℂ
      (MvPolynomial (Fin 2) ℂ ⧸
        (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℂ)) ^ k) := by
  let I₀ : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {X 0, X 1}
  let ι := {ij : Fin k × Fin k // (ij.1 : ℕ) + (ij.2 : ℕ) < k}
  refine Module.Basis.mk
    (v := fun ij : ι ↦ Ideal.Quotient.mk (I₀ ^ k) (X 0 ^ (ij.1.1 : ℕ) * X 1 ^ (ij.1.2 : ℕ)))
    ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro c hc ij
    have hmem : (∑ ab : ι, C (c ab) * X 0 ^ (ab.1.1 : ℕ) * X 1 ^ (ab.1.2 : ℕ)) ∈ I₀ ^ k := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hc]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ)
        (MvPolynomial (Fin 2) ℂ ⧸ I₀ ^ k), Ideal.Quotient.algebraMap_eq, ← map_mul, mul_assoc]
      rfl
    rw [mem_span_X_pow_iff] at hmem
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 (ij.1.1 : ℕ) + Finsupp.single 1 (ij.1.2 : ℕ)
    have hcoeff : ((∑ ab : ι, C (c ab) * X 0 ^ (ab.1.1 : ℕ) * X 1 ^ (ab.1.2 : ℕ)) :
        MvPolynomial (Fin 2) ℂ).coeff m = c ij := by
      rw [coeff_sum]
      have hterm : ∀ ab : ι,
          ((C (c ab) * X 0 ^ (ab.1.1 : ℕ) * X 1 ^ (ab.1.2 : ℕ) : MvPolynomial (Fin 2) ℂ)).coeff m =
            if ab = ij then c ij else 0 := by
        intro ab
        rw [C_mul_X_pow_eq_monomial, ← one_mul (X 1 ^ (ab.1.2 : ℕ)), ← map_one C,
          C_mul_X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial]
        have heq_iff :
            Finsupp.single 0 (ab.1.1 : ℕ) + Finsupp.single 1 (ab.1.2 : ℕ) = m ↔ ab = ij := by
          refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
          ext
          · simpa [m] using DFunLike.congr_fun heq 0
          · simpa [m] using DFunLike.congr_fun heq 1
        simp only [heq_iff]
        split_ifs with hab
        · subst hab; rfl
        · rfl
      simp_rw [hterm]
      simp
    by_contra hne
    have hle := hmem m (mem_support_iff.mpr (hcoeff ▸ hne))
    have hij := ij.2
    simp [m] at hle; omega
  · intro x _
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [F.as_sum, map_sum]; refine Submodule.sum_mem _ fun m _ ↦ ?_
    have hsmul : Ideal.Quotient.mk (I₀ ^ k) (C (F.coeff m) * (X 0 ^ m 0 * X 1 ^ m 1)) =
        F.coeff m • Ideal.Quotient.mk (I₀ ^ k) (X 0 ^ m 0 * X 1 ^ m 1) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ)
        (MvPolynomial (Fin 2) ℂ ⧸ I₀ ^ k), Ideal.Quotient.algebraMap_eq, ← map_mul]
      rfl
    rw [monomial_eq_C_mul_X_pow, mul_assoc, hsmul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hlt : m 0 + m 1 < k
    · exact Submodule.subset_span ⟨⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩), hlt⟩, rfl⟩
    · have hpow0 : X 0 ^ (m 0) ∈ I₀ ^ (m 0) :=
        Ideal.pow_mem_pow (Ideal.subset_span (by simp)) (m 0)
      have hpow1 : X 1 ^ (m 1) ∈ I₀ ^ (m 1) :=
        Ideal.pow_mem_pow (Ideal.subset_span (by simp)) (m 1)
      have hpow : X 0 ^ (m 0) * X 1 ^ (m 1) ∈ I₀ ^ k :=
        Ideal.pow_le_pow_right (show k ≤ m 0 + m 1 by omega)
          (pow_add I₀ (m 0) (m 1) ▸ Ideal.mul_mem_mul hpow0 hpow1)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hpow]; exact Submodule.zero_mem _

private noncomputable def quotientAlgEquivOfAlgEquiv {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (e : R ≃ₐ[ℂ] S) {I : Ideal R} {J : Ideal S}
    (hIJ : Ideal.map (e : R →+* S) I = J) :
    (R ⧸ I) ≃ₐ[ℂ] (S ⧸ J) :=
  { toRingEquiv := Ideal.quotientEquiv I J e.toRingEquiv hIJ.symm
    commutes' := fun c ↦ by
      rw [IsScalarTower.algebraMap_apply ℂ R (R ⧸ I),
        IsScalarTower.algebraMap_apply ℂ S (S ⧸ J),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
      change Ideal.Quotient.mk J (e (algebraMap ℂ R c)) = Ideal.Quotient.mk J (algebraMap ℂ S c)
      rw [e.commutes] }

/-- Dimension of `ℂ[X₀, X₁] / maxIdealAt p ^ k` is `k * (k + 1) / 2`. -/
theorem finrank_quotient_maxIdeal_pow (p : Fin 2 → ℂ) (k : ℕ) :
    Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ maxIdealAt p ^ k) = k * (k + 1) / 2 := by
  have heq : Ideal.map (shiftEquiv p : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
      (maxIdealAt p ^ k) = (Ideal.span {X 0, X 1}) ^ k := by
    rw [Ideal.map_pow, map_shiftEquiv_maxIdealAt]
  have e := quotientAlgEquivOfAlgEquiv (shiftEquiv p) heq
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_eq_card_basis (originQuotientBasis k),
    card_jetIndex]

private theorem finiteDimensional_quotient_maxIdeal_pow (p : Fin 2 → ℂ) (k : ℕ) :
    FiniteDimensional ℂ (MvPolynomial (Fin 2) ℂ ⧸ maxIdealAt p ^ k) := by
  have := (originQuotientBasis k).finiteDimensional_of_finite
  exact Module.Finite.equiv
    (quotientAlgEquivOfAlgEquiv (shiftEquiv p)
      (by rw [Ideal.map_pow, map_shiftEquiv_maxIdealAt])).symm.toLinearEquiv

private noncomputable def algEquivOfKerEqOfSurjective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) {I : Ideal R}
    (hker : RingHom.ker φ = I) (hsurj : Function.Surjective φ) :
    (R ⧸ I) ≃ₐ[ℂ] S :=
  { toRingEquiv :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    commutes' := fun c ↦ by
      rw [IsScalarTower.algebraMap_apply ℂ R (R ⧸ I), Ideal.Quotient.algebraMap_eq]
      exact φ.commutes c }

private theorem poly_inv_mod_pow (p : Fin 2 → ℂ) (k : ℕ) {s : MvPolynomial (Fin 2) ℂ}
    (hs : s ∉ maxIdealAt p) :
    ∃ t : MvPolynomial (Fin 2) ℂ, 1 - s * t ∈ maxIdealAt p ^ k := by
  let c : ℂ := eval p s
  have hc : c ≠ 0 := fun h ↦ hs ((mem_maxIdealAt_iff s).mpr h)
  let v : MvPolynomial (Fin 2) ℂ := 1 - C c⁻¹ * s
  have hv : v ∈ maxIdealAt p := by rw [mem_maxIdealAt_iff]; simp [v, c, inv_mul_cancel₀ hc]
  refine ⟨C c⁻¹ * ∑ j ∈ Finset.range k, v ^ j, ?_⟩
  have hid : 1 - s * (C c⁻¹ * ∑ j ∈ Finset.range k, v ^ j) = v ^ k := by
    have hsu : s * C c⁻¹ = 1 - v := by simp [v, mul_comm]
    calc 1 - s * (C c⁻¹ * ∑ j ∈ Finset.range k, v ^ j)
          = 1 - (s * C c⁻¹) * ∑ j ∈ Finset.range k, v ^ j := by ring
      _ = 1 + (v - 1) * ∑ j ∈ Finset.range k, v ^ j := by rw [hsu]; ring
      _ = 1 + (v ^ k - 1) := by rw [mul_geom_sum]
      _ = v ^ k := by ring
  rw [hid]; exact Ideal.pow_mem_pow hv k

private theorem mem_map_localization_iff_of_pow_le (p : Fin 2 → ℂ) (k : ℕ)
    {L : Ideal (MvPolynomial (Fin 2) ℂ)} (hL : maxIdealAt p ^ k ≤ L)
    (r : MvPolynomial (Fin 2) ℂ) :
    algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) r ∈
      Ideal.map (algebraMap _ _) L ↔ r ∈ L := by
  let R := MvPolynomial (Fin 2) ℂ
  let A := Localization.AtPrime (maxIdealAt p)
  constructor
  · intro hr
    rcases (IsLocalization.mem_map_algebraMap_iff (maxIdealAt p).primeCompl A).mp hr with
      ⟨x, hrs⟩
    have hinj : Function.Injective (algebraMap R A) :=
      IsLocalization.injective (M := (maxIdealAt p).primeCompl) A
        (maxIdealAt p).primeCompl_le_nonZeroDivisors
    have hrs' : r * (x.2 : R) = x.1.1 :=
      hinj (by rw [map_mul]; simpa [A, IsLocalization.mk'_eq_iff_eq_mul] using hrs)
    obtain ⟨t, ht⟩ := poly_inv_mod_pow p k x.2.2
    rw [show r = (r * (x.2 : R)) * t + r * (1 - (x.2 : R) * t) by ring, hrs']
    exact Ideal.add_mem L (Ideal.mul_mem_right t L x.1.2) (Ideal.mul_mem_left L r (hL ht))
  · exact Ideal.mem_map_of_mem _

private theorem exists_algebraMap_sub_mem_map_pow (p : Fin 2 → ℂ) (k : ℕ)
    (x : Localization.AtPrime (maxIdealAt p)) :
    ∃ r : MvPolynomial (Fin 2) ℂ,
      x - algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)) r ∈
        Ideal.map (algebraMap _ _) (maxIdealAt p ^ k) := by
  let A := Localization.AtPrime (maxIdealAt p)
  obtain ⟨r, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (maxIdealAt p).primeCompl x
  obtain ⟨t, ht⟩ := poly_inv_mod_pow p k hs
  refine ⟨r * t, ?_⟩
  have hdiff : IsLocalization.mk' A r ⟨s, hs⟩ - algebraMap _ A (r * t) =
      IsLocalization.mk' A 1 ⟨s, hs⟩ * algebraMap _ A (r * (1 - s * t)) := by
    rw [sub_eq_iff_eq_add, IsLocalization.mk'_eq_iff_eq_mul, add_mul, mul_assoc,
      ← map_mul (algebraMap _ A) (r * (1 - s * t)) s, mul_comm (r * (1 - s * t)) s,
      map_mul (algebraMap _ A) s (r * (1 - s * t)),
      ← mul_assoc (IsLocalization.mk' A 1 ⟨s, hs⟩), IsLocalization.mk'_spec,
      map_one (algebraMap _ A), one_mul, ← map_mul (algebraMap _ A), ← map_add (algebraMap _ A)]
    congr 1; ring
  rw [hdiff]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ r ht))

/-- Isomorphism between `ℂ[X₀, X₁] / L` and the localized quotient when `maxIdealAt p ^ k ≤ L`. -/
noncomputable def quotientEquivLocQuotient (p : Fin 2 → ℂ) (k : ℕ)
    (L : Ideal (MvPolynomial (Fin 2) ℂ)) (hL : maxIdealAt p ^ k ≤ L) :
    (MvPolynomial (Fin 2) ℂ ⧸ L) ≃ₐ[ℂ]
      (Localization.AtPrime (maxIdealAt p) ⧸
        Ideal.map (algebraMap (MvPolynomial (Fin 2) ℂ)
          (Localization.AtPrime (maxIdealAt p))) L) := by
  let R := MvPolynomial (Fin 2) ℂ
  let A := Localization.AtPrime (maxIdealAt p)
  let J := Ideal.map (algebraMap R A) L
  let φ : R →ₐ[ℂ] A ⧸ J :=
    { toRingHom := (Ideal.Quotient.mk J).comp (algebraMap R A)
      commutes' := fun c ↦ by
        change Ideal.Quotient.mk J (algebraMap R A (algebraMap ℂ R c)) = algebraMap ℂ (A ⧸ J) c
        rw [IsScalarTower.algebraMap_apply ℂ A (A ⧸ J), Ideal.Quotient.algebraMap_eq,
          IsScalarTower.algebraMap_apply ℂ R A c] }
  have hker : RingHom.ker φ = L := by
    ext r
    simp only [φ, RingHom.mem_ker, AlgHom.coe_mk, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    exact mem_map_localization_iff_of_pow_le p k hL r
  have hsurj : Function.Surjective φ := by
    intro y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := exists_algebraMap_sub_mem_map_pow p k x
    refine ⟨r, ?_⟩
    change Ideal.Quotient.mk J (algebraMap R A r) = Ideal.Quotient.mk J x
    rw [eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.map_mono hL hr
  exact algEquivOfKerEqOfSurjective φ hker hsurj

private noncomputable def mulRightQuotientMap (I J : Ideal (MvPolynomial (Fin 2) ℂ))
    (H : MvPolynomial (Fin 2) ℂ) (hIJ : ∀ r ∈ I, r * H ∈ J) :
    (MvPolynomial (Fin 2) ℂ ⧸ I) →ₗ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ J) :=
  Submodule.liftQ (I.restrictScalars ℂ)
    { toFun := fun r ↦ Ideal.Quotient.mk J (r * H)
      map_add' := fun x y ↦ by rw [add_mul, map_add]
      map_smul' := fun c x ↦ by
        rw [Algebra.smul_def, Algebra.smul_def,
          IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ)
            (MvPolynomial (Fin 2) ℂ ⧸ J),
          Ideal.Quotient.algebraMap_eq, ← map_mul, mul_assoc]
        rfl }
    fun r hr ↦ by
      change Ideal.Quotient.mk J (r * H) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact hIJ r hr

/-- Universal jet-order lower bound: if `F ∈ maxIdealAt p ^ m` and `G ∈ maxIdealAt p ^ n` at an
isolated common zero `p`, then `m * n ≤ localMult F G p`. -/
theorem le_localMult_of_mem_maxIdeal_pow {F G : MvPolynomial (Fin 2) ℂ} {p : Fin 2 → ℂ}
    {m n : ℕ} (hF : F ∈ maxIdealAt p ^ m) (hG : G ∈ maxIdealAt p ^ n)
    (hfin : FiniteDimensional ℂ (localQuotient F G p)) :
    m * n ≤ localMult F G p := by
  let R := MvPolynomial (Fin 2) ℂ
  let M := maxIdealAt p
  let A := Localization.AtPrime M
  let ι : R →+* A := algebraMap R A
  let I : Ideal A := Ideal.span {ι F, ι G}
  let J : Ideal A := Ideal.map ι (M ^ (m + n))
  let KQ : Ideal (localQuotient F G p) := Ideal.map (Ideal.Quotient.mk I) J
  have hle_quot : Module.finrank ℂ (localQuotient F G p ⧸ KQ) ≤ localMult F G p := by
    rw [localMult_def]; exact Submodule.finrank_quotient_le (KQ.restrictScalars ℂ)
  let L : Ideal R := Ideal.span {F, G} ⊔ M ^ (m + n)
  let ψ : R →ₐ[ℂ] localQuotient F G p ⧸ KQ :=
    { toRingHom := (Ideal.Quotient.mk KQ).comp ((Ideal.Quotient.mk I).comp ι)
      commutes' := fun c ↦ by
        change Ideal.Quotient.mk KQ (Ideal.Quotient.mk I (ι (algebraMap ℂ R c))) =
          (algebraMap ℂ (localQuotient F G p ⧸ KQ)) c
        rw [IsScalarTower.algebraMap_apply ℂ (localQuotient F G p) (localQuotient F G p ⧸ KQ),
          Ideal.Quotient.algebraMap_eq,
          IsScalarTower.algebraMap_apply ℂ A (localQuotient F G p),
          Ideal.Quotient.algebraMap_eq,
          IsScalarTower.algebraMap_apply ℂ R A c] }
  have hIJ : I ⊔ J = Ideal.map ι L := by
    have hI : I = Ideal.map ι (Ideal.span {F, G}) := by
      rw [Ideal.map_span, Set.image_pair]
    rw [hI, Ideal.map_sup]
  have hker_ψ : RingHom.ker ψ = L := by
    ext r
    simp only [ψ, RingHom.mem_ker, AlgHom.coe_mk, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    have hmem_map : Ideal.Quotient.mk I (ι r) ∈ KQ ↔ ι r ∈ I ⊔ J := by
      rw [Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
      constructor
      · rintro ⟨b, hb, hbeq⟩
        have hsub : ι r - b ∈ I := Ideal.Quotient.eq.mp hbeq.symm
        rw [show ι r = (ι r - b) + b by ring]
        exact Ideal.add_mem _ (Ideal.mem_sup_left hsub) (Ideal.mem_sup_right hb)
      · intro hr; rcases Submodule.mem_sup.mp hr with ⟨a, ha, b, hb, hab⟩
        refine ⟨b, hb, ?_⟩
        rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
    rw [hmem_map, hIJ]
    exact mem_map_localization_iff_of_pow_le p (m + n) le_sup_right r
  have hsurj_ψ : Function.Surjective ψ := by
    intro y; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨r, hr⟩ := exists_algebraMap_sub_mem_map_pow p (m + n) x
    refine ⟨r, ?_⟩
    change Ideal.Quotient.mk KQ (Ideal.Quotient.mk I (ι r)) =
      Ideal.Quotient.mk KQ (Ideal.Quotient.mk I x)
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hr
  have eRL : (R ⧸ L) ≃ₐ[ℂ] (localQuotient F G p ⧸ KQ) :=
    algEquivOfKerEqOfSurjective ψ hker_ψ hsurj_ψ
  have hfin_mn := finiteDimensional_quotient_maxIdeal_pow p (m + n)
  have hfin_n := finiteDimensional_quotient_maxIdeal_pow p n
  have hfin_m := finiteDimensional_quotient_maxIdeal_pow p m
  let π : (R ⧸ M ^ (m + n)) →ₗ[ℂ] (R ⧸ L) :=
    mulRightQuotientMap (M ^ (m + n)) L 1 fun r hr ↦ by rw [mul_one]; exact Ideal.mem_sup_right hr
  have hπ_mk : ∀ r : R, π (Ideal.Quotient.mk (M ^ (m + n)) r) = Ideal.Quotient.mk L r := fun r ↦ by
    change Ideal.Quotient.mk L (r * 1) = Ideal.Quotient.mk L r; rw [mul_one]
  have hπ_range : LinearMap.range π = ⊤ := by
    rw [LinearMap.range_eq_top]; intro y; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ r, hπ_mk r⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hπ_range, finrank_top] at hrn
  let Φ₁ : (R ⧸ M ^ n) →ₗ[ℂ] (R ⧸ M ^ (m + n)) :=
    mulRightQuotientMap (M ^ n) (M ^ (m + n)) F fun r hr ↦ by
      have hmul : r * F ∈ M ^ n * M ^ m := Ideal.mul_mem_mul hr hF
      rwa [← pow_add, add_comm] at hmul
  let Φ₂ : (R ⧸ M ^ m) →ₗ[ℂ] (R ⧸ M ^ (m + n)) :=
    mulRightQuotientMap (M ^ m) (M ^ (m + n)) G fun r hr ↦ by
      have hmul : r * G ∈ M ^ m * M ^ n := Ideal.mul_mem_mul hr hG
      rwa [← pow_add] at hmul
  let Φ : ((R ⧸ M ^ n) × (R ⧸ M ^ m)) →ₗ[ℂ] (R ⧸ M ^ (m + n)) := Φ₁.coprod Φ₂
  have hker_eq : LinearMap.ker π = LinearMap.range Φ := by
    ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker, hπ_mk, Ideal.Quotient.eq_zero_iff_mem, LinearMap.mem_range, Prod.exists]
    constructor
    · intro hr; rcases Submodule.mem_sup.mp hr with ⟨u, hu, v, hv, huv⟩
      rcases Ideal.mem_span_pair.mp hu with ⟨a, b, rfl⟩
      refine ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b, ?_⟩
      change Ideal.Quotient.mk (M ^ (m + n)) (a * F) +
        Ideal.Quotient.mk (M ^ (m + n)) (b * G) = Ideal.Quotient.mk (M ^ (m + n)) r
      rw [← map_add, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      rw [show r - (a * F + b * G) = v by linear_combination huv.symm]; exact hv
    · rintro ⟨qa, qb, hq⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective qa
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective qb
      change Ideal.Quotient.mk (M ^ (m + n)) (a * F) +
        Ideal.Quotient.mk (M ^ (m + n)) (b * G) = Ideal.Quotient.mk (M ^ (m + n)) r at hq
      rw [← map_add] at hq
      have hmem : r - (a * F + b * G) ∈ M ^ (m + n) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hq, sub_self]
      rw [show r = (a * F + b * G) + (r - (a * F + b * G)) by ring]
      exact Ideal.add_mem L
        (Ideal.mem_sup_left (Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩)) (Ideal.mem_sup_right hmem)
  have hker_le : Module.finrank ℂ (LinearMap.ker π) ≤
      Module.finrank ℂ (R ⧸ M ^ n) + Module.finrank ℂ (R ⧸ M ^ m) := by
    rw [hker_eq]; exact (LinearMap.finrank_range_le Φ).trans (Module.finrank_prod.le)
  have hdim_mn := finrank_quotient_maxIdeal_pow p (m + n)
  have hdim_n := finrank_quotient_maxIdeal_pow p n
  have hdim_m := finrank_quotient_maxIdeal_pow p m
  have hdim_RL : Module.finrank ℂ (R ⧸ L) = Module.finrank ℂ (localQuotient F G p ⧸ KQ) :=
    eRL.toLinearEquiv.finrank_eq
  have hm2 : m * (m + 1) / 2 * 2 = m * (m + 1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
  have hn2 : n * (n + 1) / 2 * 2 = n * (n + 1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  have hid : (m + n) * (m + n + 1) = (n * (n + 1) / 2 + m * (m + 1) / 2 + m * n) * 2 := by
    calc (m + n) * (m + n + 1) = n * (n + 1) + m * (m + 1) + 2 * (m * n) := by ring
      _ = n * (n + 1) / 2 * 2 + m * (m + 1) / 2 * 2 + 2 * (m * n) := by rw [hn2, hm2]
      _ = (n * (n + 1) / 2 + m * (m + 1) / 2 + m * n) * 2 := by ring
  rw [Nat.div_eq_of_eq_mul_left (by norm_num) hid] at hdim_mn
  dsimp only [R, M] at hker_le hrn hdim_mn hdim_n hdim_m hdim_RL
  have hle_mn : n * (n + 1) / 2 + m * (m + 1) / 2 + m * n ≤
      Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ L) +
        (Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ maxIdealAt p ^ n) +
          Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ maxIdealAt p ^ m)) := by
    rw [← hdim_mn, ← hrn]
    exact Nat.add_le_add_left hker_le _
  omega

/-! ### 3. Nonreal conjugate common zeros of multiplicity `≥ 6` -/

/-- Parametrized common zero of `ξ₁, ξ₂, ξ₃` over `ℂ` for `s² = -1`. -/
@[expose]
noncomputable def conjZero (s : ℂ) (θ : ChargeParams ℂ) : Fin 2 → ℂ :=
  ![-(θ.zeta1 * (θ.a - s * θ.b)) / (θ.zeta2 * ((θ.a - 1) - s * θ.b)),
    θ.zeta1 / ((θ.a - 1) - s * θ.b)]

/-- First nonreal conjugate common zero `(f₊, g₊)` of `ξ₁, ξ₂, ξ₃` over `ℂ`. -/
@[expose]
noncomputable def conjZeroPlus (θ : ChargeParams ℂ) : Fin 2 → ℂ :=
  conjZero Complex.I θ

/-- Second nonreal conjugate common zero `(f₋, g₋)` of `ξ₁, ξ₂, ξ₃` over `ℂ`. -/
@[expose]
noncomputable def conjZeroMinus (θ : ChargeParams ℂ) : Fin 2 → ℂ :=
  conjZero (-Complex.I) θ

@[simp, grind =]
theorem conjZeroPlus_zero (θ : ChargeParams ℂ) :
    conjZeroPlus θ 0 =
      -(θ.zeta1 * (θ.a - Complex.I * θ.b)) / (θ.zeta2 * ((θ.a - 1) - Complex.I * θ.b)) := rfl

@[simp, grind =]
theorem conjZeroPlus_one (θ : ChargeParams ℂ) :
    conjZeroPlus θ 1 = θ.zeta1 / ((θ.a - 1) - Complex.I * θ.b) := rfl

@[simp, grind =]
theorem conjZeroMinus_zero (θ : ChargeParams ℂ) :
    conjZeroMinus θ 0 =
      -(θ.zeta1 * (θ.a + Complex.I * θ.b)) / (θ.zeta2 * ((θ.a - 1) + Complex.I * θ.b)) := by
  simp only [conjZeroMinus, conjZero, Matrix.cons_val_zero]
  ring

@[simp, grind =]
theorem conjZeroMinus_one (θ : ChargeParams ℂ) :
    conjZeroMinus θ 1 = θ.zeta1 / ((θ.a - 1) + Complex.I * θ.b) := by
  simp only [conjZeroMinus, conjZero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem factor_ne_zero_of_sq_add_sq_ne_zero {x y s : ℂ} (hs : s ^ 2 = -1)
    (hxy : x ^ 2 + y ^ 2 ≠ 0) : x - s * y ≠ 0 := by
  intro h
  have hsq : x ^ 2 + y ^ 2 = (x - s * y) * (x + s * y) := by
    calc x ^ 2 + y ^ 2 = x ^ 2 - (-1) * y ^ 2 := by ring
      _ = x ^ 2 - s ^ 2 * y ^ 2 := by rw [hs]
      _ = (x - s * y) * (x + s * y) := by ring
  rw [h, zero_mul] at hsq; exact hxy hsq

private theorem eval_conjZero_xi1Poly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ)
    {s : ℂ} (hs : s ^ 2 = -1) : eval (conjZero s θ) (xi1Poly θ) = 0 := by
  set d : ℂ := (θ.a - 1) - s * θ.b
  have hd : d ≠ 0 := factor_ne_zero_of_sq_add_sq_ne_zero hs hθ.2.2.2.2.2.2.1
  have hz2 : θ.zeta2 ≠ 0 := hθ.2.2.1
  rw [xi1Poly_def]
  simp only [conjZero, map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change (θ.a * (θ.zeta1 / d) + θ.zeta2 * (-(θ.zeta1 * (θ.a - s * θ.b)) / (θ.zeta2 * d))) ^ 2 +
    θ.b ^ 2 * (θ.zeta1 / d) ^ 2 = 0
  have h1 : θ.a * (θ.zeta1 / d) + θ.zeta2 * (-(θ.zeta1 * (θ.a - s * θ.b)) / (θ.zeta2 * d)) =
      θ.zeta1 * (s * θ.b) / d := by field_simp; ring
  rw [h1]
  calc (θ.zeta1 * (s * θ.b) / d) ^ 2 + θ.b ^ 2 * (θ.zeta1 / d) ^ 2
        = θ.zeta1 ^ 2 * θ.b ^ 2 * (s ^ 2 + 1) / d ^ 2 := by field_simp
    _ = 0 := by rw [hs]; ring

private theorem eval_conjZero_xi2Poly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ)
    {s : ℂ} (hs : s ^ 2 = -1) : eval (conjZero s θ) (xi2Poly θ) = 0 := by
  set d : ℂ := (θ.a - 1) - s * θ.b
  have hd : d ≠ 0 := factor_ne_zero_of_sq_add_sq_ne_zero hs hθ.2.2.2.2.2.2.1
  rw [xi2Poly_def]
  simp only [conjZero, map_add, map_sub, map_mul, map_pow, map_one, eval_C, eval_X,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change ((θ.a - 1) * (θ.zeta1 / d) - θ.zeta1) ^ 2 + θ.b ^ 2 * (θ.zeta1 / d) ^ 2 = 0
  dsimp only [d] at hd ⊢
  have h1 : (θ.a - 1) * (θ.zeta1 / ((θ.a - 1) - s * θ.b)) - θ.zeta1 =
      θ.zeta1 * (s * θ.b) / ((θ.a - 1) - s * θ.b) := by field_simp; ring
  rw [h1]
  calc (θ.zeta1 * (s * θ.b) / ((θ.a - 1) - s * θ.b)) ^ 2 +
          θ.b ^ 2 * (θ.zeta1 / ((θ.a - 1) - s * θ.b)) ^ 2
        = θ.zeta1 ^ 2 * θ.b ^ 2 * (s ^ 2 + 1) / ((θ.a - 1) - s * θ.b) ^ 2 := by field_simp
    _ = 0 := by rw [hs]; ring

private theorem eval_conjZero_xi3Poly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ)
    {s : ℂ} (hs : s ^ 2 = -1) : eval (conjZero s θ) (xi3Poly θ) = 0 := by
  set d : ℂ := (θ.a - 1) - s * θ.b
  have hd : d ≠ 0 := factor_ne_zero_of_sq_add_sq_ne_zero hs hθ.2.2.2.2.2.2.1
  have hz2 : θ.zeta2 ≠ 0 := hθ.2.2.1
  rw [xi3Poly_def]
  simp only [conjZero, map_add, map_sub, map_mul, map_pow, map_one, eval_C, eval_X,
    Matrix.cons_val_zero]
  change ((θ.a - 1) * θ.zeta2 * (-(θ.zeta1 * (θ.a - s * θ.b)) / (θ.zeta2 * d)) +
      θ.a * θ.zeta1) ^ 2 +
    θ.b ^ 2 * (θ.zeta2 * (-(θ.zeta1 * (θ.a - s * θ.b)) / (θ.zeta2 * d)) + θ.zeta1) ^ 2 = 0
  dsimp only [d] at hd ⊢
  have h1 : (θ.a - 1) * θ.zeta2 *
        (-(θ.zeta1 * (θ.a - s * θ.b)) / (θ.zeta2 * ((θ.a - 1) - s * θ.b))) +
      θ.a * θ.zeta1 = -(θ.zeta1 * (s * θ.b)) / ((θ.a - 1) - s * θ.b) := by
    field_simp; ring
  have h2 : θ.zeta2 * (-(θ.zeta1 * (θ.a - s * θ.b)) / (θ.zeta2 * ((θ.a - 1) - s * θ.b))) +
      θ.zeta1 = -θ.zeta1 / ((θ.a - 1) - s * θ.b) := by
    field_simp; ring
  rw [h1, h2]
  calc (-(θ.zeta1 * (s * θ.b)) / ((θ.a - 1) - s * θ.b)) ^ 2 +
          θ.b ^ 2 * (-θ.zeta1 / ((θ.a - 1) - s * θ.b)) ^ 2
        = θ.zeta1 ^ 2 * θ.b ^ 2 * (s ^ 2 + 1) / ((θ.a - 1) - s * θ.b) ^ 2 := by field_simp
    _ = 0 := by rw [hs]; ring

/-- `xi1Poly θ` vanishes at `conjZeroPlus θ`. -/
theorem eval_conjZeroPlus_xi1Poly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroPlus θ) (xi1Poly θ) = 0 :=
  eval_conjZero_xi1Poly hθ Complex.I_sq

/-- `xi2Poly θ` vanishes at `conjZeroPlus θ`. -/
theorem eval_conjZeroPlus_xi2Poly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroPlus θ) (xi2Poly θ) = 0 :=
  eval_conjZero_xi2Poly hθ Complex.I_sq

/-- `xi3Poly θ` vanishes at `conjZeroPlus θ`. -/
theorem eval_conjZeroPlus_xi3Poly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroPlus θ) (xi3Poly θ) = 0 :=
  eval_conjZero_xi3Poly hθ Complex.I_sq

/-- `xi1Poly θ` vanishes at `conjZeroMinus θ`. -/
theorem eval_conjZeroMinus_xi1Poly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroMinus θ) (xi1Poly θ) = 0 :=
  eval_conjZero_xi1Poly hθ (by rw [neg_sq, Complex.I_sq])

/-- `xi2Poly θ` vanishes at `conjZeroMinus θ`. -/
theorem eval_conjZeroMinus_xi2Poly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroMinus θ) (xi2Poly θ) = 0 :=
  eval_conjZero_xi2Poly hθ (by rw [neg_sq, Complex.I_sq])

/-- `xi3Poly θ` vanishes at `conjZeroMinus θ`. -/
theorem eval_conjZeroMinus_xi3Poly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroMinus θ) (xi3Poly θ) = 0 :=
  eval_conjZero_xi3Poly hθ (by rw [neg_sq, Complex.I_sq])

private theorem eval_QPoly_eq_zero_of_xi_eq_zero {θ : ChargeParams ℂ} {p : Fin 2 → ℂ}
    (h1 : eval p (xi1Poly θ) = 0) (h2 : eval p (xi2Poly θ) = 0)
    (h3 : eval p (xi3Poly θ) = 0) : eval p (QPoly θ) = 0 := by
  rw [QPoly_def]; simp only [map_sub, map_mul, h1, h2, h3, mul_zero, zero_mul, sub_zero]

private theorem eval_pderiv_zero_QPoly_eq_zero_of_xi_eq_zero {θ : ChargeParams ℂ} {p : Fin 2 → ℂ}
    (h1 : eval p (xi1Poly θ) = 0) (h2 : eval p (xi2Poly θ) = 0)
    (h3 : eval p (xi3Poly θ) = 0) : eval p (pderiv 0 (QPoly θ)) = 0 := by
  rw [QPoly_def, piPoly_def, sigmaPoly_def]
  simp only [map_add, map_sub, map_neg, map_mul, pderiv_mul, pderiv_C, pderiv_zero_xi2Poly,
    pderiv_X_self, pderiv_X_of_ne one_ne_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one]
  rw [h1, h2, h3]; ring

private theorem eval_pderiv_one_QPoly_eq_zero_of_xi_eq_zero {θ : ChargeParams ℂ} {p : Fin 2 → ℂ}
    (h1 : eval p (xi1Poly θ) = 0) (h2 : eval p (xi2Poly θ) = 0)
    (h3 : eval p (xi3Poly θ) = 0) : eval p (pderiv 1 (QPoly θ)) = 0 := by
  rw [QPoly_def, piPoly_def, sigmaPoly_def]
  simp only [map_add, map_sub, map_neg, map_mul, pderiv_mul, pderiv_C, pderiv_one_xi3Poly,
    pderiv_X_self, pderiv_X_of_ne zero_ne_one, zero_mul, mul_zero, add_zero, zero_add, mul_one]
  rw [h1, h2, h3]; ring

private theorem QPoly_mem_maxIdealAt_sq_of_xi_eq_zero {θ : ChargeParams ℂ} {p : Fin 2 → ℂ}
    (h1 : eval p (xi1Poly θ) = 0) (h2 : eval p (xi2Poly θ) = 0)
    (h3 : eval p (xi3Poly θ) = 0) : QPoly θ ∈ maxIdealAt p ^ 2 := by
  rw [mem_maxIdealAt_pow_iff_pderiv]; intro i j hij
  rcases (by omega : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact eval_QPoly_eq_zero_of_xi_eq_zero h1 h2 h3
  · exact eval_pderiv_zero_QPoly_eq_zero_of_xi_eq_zero h1 h2 h3
  · exact eval_pderiv_one_QPoly_eq_zero_of_xi_eq_zero h1 h2 h3

private theorem coeff_X_mul_pderiv (i : Fin 2) (G : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    (X i * pderiv i G).coeff m = G.coeff m * (m i : ℂ) := by
  have hX : ∀ (n : Fin 2 →₀ ℕ) (c : ℂ),
      (X i * pderiv i (monomial n c)).coeff m = (monomial n c).coeff m * (m i : ℂ) := by
    intro n c
    by_cases hni : n i = 0
    · rw [pderiv_monomial, hni, Nat.cast_zero, mul_zero, monomial_zero, mul_zero, coeff_monomial]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hm
      · subst hm; simp [hni]
      · simp
    · rw [pderiv_monomial, X, monomial_mul_monomial, one_mul]
      have hadd : Finsupp.single i 1 + (n - Finsupp.single i 1) = n := by
        ext k
        rcases eq_or_ne k i with rfl | hki
        · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hki,
            zero_add, Nat.sub_zero]
      rw [hadd, coeff_monomial, coeff_monomial]
      split_ifs with hm
      · subst hm; rfl
      · simp
  have hsum : ∀ s : Finset (Fin 2 →₀ ℕ),
      (X i * pderiv i (∑ n ∈ s, monomial n (G.coeff n))).coeff m =
        (∑ n ∈ s, monomial n (G.coeff n)).coeff m * (m i : ℂ) := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, mul_add]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
      rw [add_mul, hX, ih]
  simpa only [← G.as_sum] using hsum G.support

private theorem euler_quadratic_jet_mem_maxIdealAt_cube {p : Fin 2 → ℂ}
    {P : MvPolynomial (Fin 2) ℂ} (hP : P ∈ maxIdealAt p ^ 2) :
    (X 0 - C (p 0)) * pderiv 0 P + (X 1 - C (p 1)) * pderiv 1 P - 2 * P ∈
      maxIdealAt p ^ 3 := by
  let G := shiftEquiv p P
  have hG : G ∈ (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℂ)) ^ 2 := by
    rw [← map_shiftEquiv_maxIdealAt p, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hP
  have hmem : shiftEquiv p
      ((X 0 - C (p 0)) * pderiv 0 P + (X 1 - C (p 1)) * pderiv 1 P - 2 * P) ∈
      (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℂ)) ^ 3 := by
    rw [show shiftEquiv p ((X 0 - C (p 0)) * pderiv 0 P +
        (X 1 - C (p 1)) * pderiv 1 P - 2 * P) =
        X 0 * pderiv 0 G + X 1 * pderiv 1 G - 2 * G by
      simp only [map_sub, map_add, map_mul, map_ofNat, shiftEquiv_X, shiftEquiv_C,
        add_sub_cancel_right, ← pderiv_shiftEquiv, G]]
    rw [mem_span_X_pow_iff]; intro m hm; by_contra! hlt
    have hcoeff : (X 0 * pderiv 0 G + X 1 * pderiv 1 G - 2 * G).coeff m =
        G.coeff m * ((m 0 : ℂ) + (m 1 : ℂ) - 2) := by
      simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
        Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
      rw [coeff_X_mul_pderiv, coeff_X_mul_pderiv, ← map_ofNat C 2, coeff_C_mul]
      ring
    have hne : G.coeff m ≠ 0 := fun hz ↦
      (mem_support_iff.mp hm) (by rw [hcoeff, hz, zero_mul])
    have hge2 := (mem_span_X_pow_iff 2 G).mp hG m (mem_support_iff.mpr hne)
    have hzero : (m 0 : ℂ) + (m 1 : ℂ) - 2 = 0 := by
      rw [← Nat.cast_add, show m 0 + m 1 = 2 by omega]; norm_num
    exact (mem_support_iff.mp hm) (by rw [hcoeff, hzero, mul_zero])
  rw [← map_shiftEquiv_maxIdealAt p, ← Ideal.map_pow] at hmem
  exact (Ideal.mem_map_iff_of_surjective
    (shiftEquiv p : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
    (shiftEquiv p).surjective).mp hmem |> fun ⟨y, hy, heq⟩ ↦ (shiftEquiv p).injective heq ▸ hy

private theorem RPoly_sub_mem_maxIdealAt_cube_of_xi_eq_zero {θ : ChargeParams ℂ} {p : Fin 2 → ℂ}
    (h1 : eval p (xi1Poly θ) = 0) (h2 : eval p (xi2Poly θ) = 0)
    (h3 : eval p (xi3Poly θ) = 0) :
    RPoly θ - C (-2 * (θ.alpha + 1) * p 0 * p 1 *
      eval p (pderiv 1 (xi2Poly θ)) * eval p (pderiv 0 (xi3Poly θ))) * QPoly θ ∈
      maxIdealAt p ^ 3 := by
  let M := maxIdealAt p; let Q := QPoly θ; let Qf := pderiv 0 Q; let Qg := pderiv 1 Q
  let ξ₂ := xi2Poly θ; let ξ₃ := xi3Poly θ
  let ξ₂g := eval p (pderiv 1 ξ₂); let ξ₃f := eval p (pderiv 0 ξ₃)
  let dx : MvPolynomial (Fin 2) ℂ := X 0 - C (p 0)
  let dy : MvPolynomial (Fin 2) ℂ := X 1 - C (p 1)
  let A : MvPolynomial (Fin 2) ℂ := X 0 * (-sigmaPoly θ)
  let a₀ : ℂ := p 0 * (-eval p (sigmaPoly θ))
  let B : MvPolynomial (Fin 2) ℂ := -X 1 * piPoly θ
  let b₀ : ℂ := -p 1 * eval p (piPoly θ)
  have hQ2 : Q ∈ M ^ 2 := QPoly_mem_maxIdealAt_sq_of_xi_eq_zero h1 h2 h3
  have hQf : Qf ∈ M :=
    (mem_maxIdealAt_iff Qf).mpr (eval_pderiv_zero_QPoly_eq_zero_of_xi_eq_zero h1 h2 h3)
  have hQg : Qg ∈ M :=
    (mem_maxIdealAt_iff Qg).mpr (eval_pderiv_one_QPoly_eq_zero_of_xi_eq_zero h1 h2 h3)
  have hA : A - C a₀ ∈ M := by rw [mem_maxIdealAt_iff]; simp [A, a₀]
  have hB : B - C b₀ ∈ M := by rw [mem_maxIdealAt_iff]; simp [B, b₀]
  have hξ₃_lin : ξ₃ - C ξ₃f * dx ∈ M ^ 2 := by
    rw [mem_maxIdealAt_pow_iff_pderiv]; intro i j hij
    rcases (by omega : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [dx, ξ₃f, ξ₃, h3, pderiv_one_xi3Poly]
  have hξ₂_lin : ξ₂ - C ξ₂g * dy ∈ M ^ 2 := by
    rw [mem_maxIdealAt_pow_iff_pderiv]; intro i j hij
    rcases (by omega : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [dy, ξ₂g, ξ₂, h2, pderiv_zero_xi2Poly]
  have ha₀ : a₀ = -(θ.alpha + 1) * p 0 * p 1 * ξ₂g := by
    dsimp only [a₀]; rw [sigmaPoly_def]; simp only [map_sub, map_mul, eval_C, eval_X, h2]; ring
  have hb₀ : b₀ = -(θ.alpha + 1) * p 0 * p 1 * ξ₃f := by
    dsimp only [b₀]; rw [piPoly_def]; simp only [map_sub, map_mul, eval_C, eval_X, h3]; ring
  have hk_eq : a₀ * ξ₃f = b₀ * ξ₂g := by rw [ha₀, hb₀]; ring
  have hc_eq : -2 * (θ.alpha + 1) * p 0 * p 1 * ξ₂g * ξ₃f = 2 * (a₀ * ξ₃f) := by
    rw [ha₀]; ring
  have h1_mem : (A - C a₀) * Qf * ξ₃ ∈ M ^ 3 := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hA hQf) ((mem_maxIdealAt_iff ξ₃).mpr h3)
  have h2_mem : (B - C b₀) * Qg * ξ₂ ∈ M ^ 3 := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hB hQg) ((mem_maxIdealAt_iff ξ₂).mpr h2)
  have h3_mem : C a₀ * (Qf * (ξ₃ - C ξ₃f * dx)) ∈ M ^ 3 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hQf hξ₃_lin)
  have h4_mem : C b₀ * (Qg * (ξ₂ - C ξ₂g * dy)) ∈ M ^ 3 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hQg hξ₂_lin)
  have h5_mem : C (a₀ * ξ₃f) * (dx * Qf + dy * Qg - 2 * Q) ∈ M ^ 3 :=
    Ideal.mul_mem_left _ _ (euler_quadratic_jet_mem_maxIdealAt_cube hQ2)
  have hR_eq : RPoly θ - C (-2 * (θ.alpha + 1) * p 0 * p 1 * ξ₂g * ξ₃f) * QPoly θ =
      (A - C a₀) * Qf * ξ₃ + (B - C b₀) * Qg * ξ₂ +
        C a₀ * (Qf * (ξ₃ - C ξ₃f * dx)) + C b₀ * (Qg * (ξ₂ - C ξ₂g * dy)) +
        C (a₀ * ξ₃f) * (dx * Qf + dy * Qg - 2 * Q) := by
    rw [RPoly_def, hc_eq]; simp only [map_mul, map_ofNat]
    have hba : (C b₀ * C ξ₂g : MvPolynomial (Fin 2) ℂ) = C a₀ * C ξ₃f := by
      rw [← map_mul, ← map_mul, hk_eq]
    dsimp only [A, B, Q, Qf, Qg, ξ₂, ξ₃, dx, dy]
    linear_combination (X 1 - C (p 1)) * pderiv 1 (QPoly θ) * hba
  rw [hR_eq]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ h1_mem h2_mem) h3_mem)
    h4_mem) h5_mem

/-- `QPoly θ` vanishes at `conjZeroPlus θ` for nondegenerate complex parameters. -/
theorem eval_conjZeroPlus_QPoly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroPlus θ) (QPoly θ) = 0 :=
  eval_QPoly_eq_zero_of_xi_eq_zero (eval_conjZeroPlus_xi1Poly hθ)
    (eval_conjZeroPlus_xi2Poly hθ) (eval_conjZeroPlus_xi3Poly hθ)

/-- `pderiv 0 (QPoly θ)` vanishes at `conjZeroPlus θ` for nondegenerate complex parameters. -/
theorem eval_conjZeroPlus_pderiv_zero_QPoly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroPlus θ) (pderiv 0 (QPoly θ)) = 0 :=
  eval_pderiv_zero_QPoly_eq_zero_of_xi_eq_zero (eval_conjZeroPlus_xi1Poly hθ)
    (eval_conjZeroPlus_xi2Poly hθ) (eval_conjZeroPlus_xi3Poly hθ)

/-- `pderiv 1 (QPoly θ)` vanishes at `conjZeroPlus θ` for nondegenerate complex parameters. -/
theorem eval_conjZeroPlus_pderiv_one_QPoly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroPlus θ) (pderiv 1 (QPoly θ)) = 0 :=
  eval_pderiv_one_QPoly_eq_zero_of_xi_eq_zero (eval_conjZeroPlus_xi1Poly hθ)
    (eval_conjZeroPlus_xi2Poly hθ) (eval_conjZeroPlus_xi3Poly hθ)

/-- `QPoly θ` lies in `maxIdealAt (conjZeroPlus θ) ^ 2` for nondegenerate complex parameters. -/
theorem QPoly_mem_maxIdealAt_conjZeroPlus_sq {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    QPoly θ ∈ maxIdealAt (conjZeroPlus θ) ^ 2 :=
  QPoly_mem_maxIdealAt_sq_of_xi_eq_zero (eval_conjZeroPlus_xi1Poly hθ)
    (eval_conjZeroPlus_xi2Poly hθ) (eval_conjZeroPlus_xi3Poly hθ)

/-- `RPoly θ - C c₊ * QPoly θ` lies in `maxIdealAt (conjZeroPlus θ) ^ 3` for nondegenerate
complex parameters. -/
theorem RPoly_sub_mem_maxIdealAt_conjZeroPlus_cube {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    RPoly θ - C (-2 * (θ.alpha + 1) * conjZeroPlus θ 0 * conjZeroPlus θ 1 *
      eval (conjZeroPlus θ) (pderiv 1 (xi2Poly θ)) *
      eval (conjZeroPlus θ) (pderiv 0 (xi3Poly θ))) * QPoly θ ∈
      maxIdealAt (conjZeroPlus θ) ^ 3 :=
  RPoly_sub_mem_maxIdealAt_cube_of_xi_eq_zero (eval_conjZeroPlus_xi1Poly hθ)
    (eval_conjZeroPlus_xi2Poly hθ) (eval_conjZeroPlus_xi3Poly hθ)

/-- `QPoly θ` vanishes at `conjZeroMinus θ` for nondegenerate complex parameters. -/
theorem eval_conjZeroMinus_QPoly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroMinus θ) (QPoly θ) = 0 :=
  eval_QPoly_eq_zero_of_xi_eq_zero (eval_conjZeroMinus_xi1Poly hθ)
    (eval_conjZeroMinus_xi2Poly hθ) (eval_conjZeroMinus_xi3Poly hθ)

/-- `pderiv 0 (QPoly θ)` vanishes at `conjZeroMinus θ` for nondegenerate complex parameters. -/
theorem eval_conjZeroMinus_pderiv_zero_QPoly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroMinus θ) (pderiv 0 (QPoly θ)) = 0 :=
  eval_pderiv_zero_QPoly_eq_zero_of_xi_eq_zero (eval_conjZeroMinus_xi1Poly hθ)
    (eval_conjZeroMinus_xi2Poly hθ) (eval_conjZeroMinus_xi3Poly hθ)

/-- `pderiv 1 (QPoly θ)` vanishes at `conjZeroMinus θ` for nondegenerate complex parameters. -/
theorem eval_conjZeroMinus_pderiv_one_QPoly {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    eval (conjZeroMinus θ) (pderiv 1 (QPoly θ)) = 0 :=
  eval_pderiv_one_QPoly_eq_zero_of_xi_eq_zero (eval_conjZeroMinus_xi1Poly hθ)
    (eval_conjZeroMinus_xi2Poly hθ) (eval_conjZeroMinus_xi3Poly hθ)

/-- `QPoly θ` lies in `maxIdealAt (conjZeroMinus θ) ^ 2` for nondegenerate complex parameters. -/
theorem QPoly_mem_maxIdealAt_conjZeroMinus_sq {θ : ChargeParams ℂ} (hθ : IsNondegComplex θ) :
    QPoly θ ∈ maxIdealAt (conjZeroMinus θ) ^ 2 :=
  QPoly_mem_maxIdealAt_sq_of_xi_eq_zero (eval_conjZeroMinus_xi1Poly hθ)
    (eval_conjZeroMinus_xi2Poly hθ) (eval_conjZeroMinus_xi3Poly hθ)

/-- `RPoly θ - C c₋ * QPoly θ` lies in `maxIdealAt (conjZeroMinus θ) ^ 3` for nondegenerate
complex parameters. -/
theorem RPoly_sub_mem_maxIdealAt_conjZeroMinus_cube {θ : ChargeParams ℂ}
    (hθ : IsNondegComplex θ) :
    RPoly θ - C (-2 * (θ.alpha + 1) * conjZeroMinus θ 0 * conjZeroMinus θ 1 *
      eval (conjZeroMinus θ) (pderiv 1 (xi2Poly θ)) *
      eval (conjZeroMinus θ) (pderiv 0 (xi3Poly θ))) * QPoly θ ∈
      maxIdealAt (conjZeroMinus θ) ^ 3 :=
  RPoly_sub_mem_maxIdealAt_cube_of_xi_eq_zero (eval_conjZeroMinus_xi1Poly hθ)
    (eval_conjZeroMinus_xi2Poly hθ) (eval_conjZeroMinus_xi3Poly hθ)

private theorem eval_RPoly_eq_zero_of_xi_eq_zero {θ : ChargeParams ℂ} {p : Fin 2 → ℂ}
    (h2 : eval p (xi2Poly θ) = 0) (h3 : eval p (xi3Poly θ) = 0) :
    eval p (RPoly θ) = 0 := by
  rw [RPoly_def]; simp only [map_sub, map_mul, h2, h3, mul_zero, sub_zero]

private theorem six_le_localMult_of_sq_cube {θ : ChargeParams ℂ} {p : Fin 2 → ℂ}
    (hQ : QPoly θ ∈ maxIdealAt p ^ 2)
    (hR : ∃ c : ℂ, RPoly θ - C c * QPoly θ ∈ maxIdealAt p ^ 3)
    (hfin : FiniteDimensional ℂ (localQuotient (QPoly θ) (RPoly θ) p)) :
    6 ≤ localMult (QPoly θ) (RPoly θ) p := by
  rcases hR with ⟨c, hc⟩
  have hfin' : FiniteDimensional ℂ
      (localQuotient (QPoly θ) (RPoly θ - C c * QPoly θ) p) :=
    Module.Finite.equiv
      (localQuotientEquivOfIdealEq
        (span_sub_mul_eq (QPoly θ) (RPoly θ) (C c) p)).symm.toLinearEquiv
  have hle := le_localMult_of_mem_maxIdeal_pow hQ hc hfin'
  rwa [localMult_eq_of_sub_mul] at hle

private theorem conjZero_notMem_real {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {s : ℝ} (hs : s ^ 2 = 1) :
    conjZero ((s : ℂ) * Complex.I) θ.toComplex ∉
      Set.range (fun z : Fin 2 → ℝ ↦ Complex.ofReal ∘ z) := by
  have hc := hθ.isNondegComplex
  have hsI : ((s : ℂ) * Complex.I) ^ 2 = -1 := by
    calc ((s : ℂ) * Complex.I) ^ 2 = ((s ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 := by push_cast; ring
      _ = -1 := by rw [hs, Complex.I_sq]; norm_num
  have hd := factor_ne_zero_of_sq_add_sq_ne_zero hsI hc.2.2.2.2.2.2.1
  rintro ⟨z, hz⟩
  have h1 := congr_fun hz 1
  simp only [Function.comp_apply, conjZero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ChargeParams.toComplex_zeta1, ChargeParams.toComplex_a, ChargeParams.toComplex_b] at h1
  simp only [ChargeParams.toComplex_a, ChargeParams.toComplex_b] at hd
  have hmul : (z 1 : ℂ) * ((θ.a : ℂ) - 1 - (s : ℂ) * Complex.I * θ.b) = θ.zeta1 := by
    calc (z 1 : ℂ) * ((θ.a : ℂ) - 1 - (s : ℂ) * Complex.I * θ.b)
          = (θ.zeta1 / ((θ.a : ℂ) - 1 - (s : ℂ) * Complex.I * θ.b)) *
              ((θ.a : ℂ) - 1 - (s : ℂ) * Complex.I * θ.b) := by rw [h1]
      _ = θ.zeta1 := div_mul_cancel₀ _ hd
  have him := congrArg Complex.im hmul
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.sub_im, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero,
    zero_sub, mul_one] at him
  have hzero : z 1 * (s * θ.b) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hz1 | hsb
  · rw [hz1] at hmul; simp only [Complex.ofReal_zero, zero_mul] at hmul
    exact hθ.2.1.ne' (Complex.ofReal_inj.mp hmul.symm)
  · rcases mul_eq_zero.mp hsb with hs0 | hb
    · rw [hs0] at hs; norm_num at hs
    · exact hθ.1 hb

/-- For admissible real parameters `θ`, `ξ₁ = ξ₂ = ξ₃ = 0` has two distinct nonreal
complex-conjugate solutions in `(ℂ*)²`, each of which solves `Q = R = 0` with local intersection
multiplicity at least `6` whenever isolated. -/
theorem exists_conjugate_zeros_mult_ge_six {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    ∃ pPlus pMinus : Fin 2 → ℂ,
      pPlus ≠ pMinus ∧
      pMinus = (fun i ↦ starRingEnd ℂ (pPlus i)) ∧
      pPlus 0 ≠ 0 ∧ pPlus 1 ≠ 0 ∧ pMinus 0 ≠ 0 ∧ pMinus 1 ≠ 0 ∧
      pPlus ∉ Set.range (fun z : Fin 2 → ℝ ↦ Complex.ofReal ∘ z) ∧
      pMinus ∉ Set.range (fun z : Fin 2 → ℝ ↦ Complex.ofReal ∘ z) ∧
      eval pPlus (xi1Poly θ.toComplex) = 0 ∧
      eval pPlus (xi2Poly θ.toComplex) = 0 ∧
      eval pPlus (xi3Poly θ.toComplex) = 0 ∧
      eval pMinus (xi1Poly θ.toComplex) = 0 ∧
      eval pMinus (xi2Poly θ.toComplex) = 0 ∧
      eval pMinus (xi3Poly θ.toComplex) = 0 ∧
      eval pPlus (QPoly θ.toComplex) = 0 ∧
      eval pPlus (RPoly θ.toComplex) = 0 ∧
      eval pMinus (QPoly θ.toComplex) = 0 ∧
      eval pMinus (RPoly θ.toComplex) = 0 ∧
      ∀ p ∈ ({pPlus, pMinus} : Set (Fin 2 → ℂ)),
        FiniteDimensional ℂ (localQuotient (QPoly θ.toComplex) (RPoly θ.toComplex) p) →
          6 ≤ localMult (QPoly θ.toComplex) (RPoly θ.toComplex) p := by
  have hc : IsNondegComplex θ.toComplex := hθ.isNondegComplex
  have hdp := factor_ne_zero_of_sq_add_sq_ne_zero Complex.I_sq hc.2.2.2.2.2.2.1
  have hnsI : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have hdm : (θ.toComplex.a - 1) + Complex.I * θ.toComplex.b ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using
      factor_ne_zero_of_sq_add_sq_ne_zero hnsI hc.2.2.2.2.2.2.1
  have hnp := factor_ne_zero_of_sq_add_sq_ne_zero Complex.I_sq hc.2.2.2.2.2.2.2
  have hnm : θ.toComplex.a + Complex.I * θ.toComplex.b ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using
      factor_ne_zero_of_sq_add_sq_ne_zero hnsI hc.2.2.2.2.2.2.2
  let pPlus := conjZeroPlus θ.toComplex
  let pMinus := conjZeroMinus θ.toComplex
  refine ⟨pPlus, pMinus, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    eval_conjZeroPlus_xi1Poly hc, eval_conjZeroPlus_xi2Poly hc, eval_conjZeroPlus_xi3Poly hc,
    eval_conjZeroMinus_xi1Poly hc, eval_conjZeroMinus_xi2Poly hc, eval_conjZeroMinus_xi3Poly hc,
    eval_conjZeroPlus_QPoly hc,
    eval_RPoly_eq_zero_of_xi_eq_zero (eval_conjZeroPlus_xi2Poly hc) (eval_conjZeroPlus_xi3Poly hc),
    eval_conjZeroMinus_QPoly hc,
    eval_RPoly_eq_zero_of_xi_eq_zero (eval_conjZeroMinus_xi2Poly hc)
      (eval_conjZeroMinus_xi3Poly hc), ?_⟩
  · intro heq
    have h1 := congr_fun heq 1
    simp only [pPlus, pMinus, conjZeroPlus_one, conjZeroMinus_one] at h1
    rw [div_eq_div_iff hdp hdm] at h1
    have hsub : θ.toComplex.zeta1 * (2 * Complex.I * θ.toComplex.b) = 0 := by
      calc θ.toComplex.zeta1 * (2 * Complex.I * θ.toComplex.b)
            = θ.toComplex.zeta1 * (θ.toComplex.a - 1 + Complex.I * θ.toComplex.b) -
                θ.toComplex.zeta1 * (θ.toComplex.a - 1 - Complex.I * θ.toComplex.b) := by ring
        _ = 0 := sub_eq_zero.mpr h1
    rcases mul_eq_zero.mp hsub with hz | h2ib
    · exact hc.2.1 hz
    · rcases mul_eq_zero.mp h2ib with h2i | hb
      · exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) h2i
      · exact hc.1 hb
  · ext i
    fin_cases i
    · change conjZeroMinus θ.toComplex 0 = starRingEnd ℂ (conjZeroPlus θ.toComplex 0)
      rw [conjZeroPlus_zero, conjZeroMinus_zero]
      simp [ChargeParams.toComplex_def]
    · change conjZeroMinus θ.toComplex 1 = starRingEnd ℂ (conjZeroPlus θ.toComplex 1)
      rw [conjZeroPlus_one, conjZeroMinus_one]
      simp [ChargeParams.toComplex_def]
  · simp only [pPlus, conjZeroPlus_zero, ne_eq, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, not_or]
    exact ⟨⟨hc.2.1, hnp⟩, hc.2.2.1, hdp⟩
  · simp only [pPlus, conjZeroPlus_one, ne_eq, div_eq_zero_iff, not_or]; exact ⟨hc.2.1, hdp⟩
  · simp only [pMinus, conjZeroMinus_zero, ne_eq, div_eq_zero_iff, neg_eq_zero, mul_eq_zero,
      not_or]
    exact ⟨⟨hc.2.1, hnm⟩, hc.2.2.1, hdm⟩
  · simp only [pMinus, conjZeroMinus_one, ne_eq, div_eq_zero_iff, not_or]; exact ⟨hc.2.1, hdm⟩
  · simpa [pPlus, conjZeroPlus] using conjZero_notMem_real hθ (s := 1) (one_pow 2)
  · simpa [pMinus, conjZeroMinus] using conjZero_notMem_real hθ (s := -1) (by norm_num)
  · intro p hp hfin
    rcases hp with rfl | rfl
    · exact six_le_localMult_of_sq_cube (QPoly_mem_maxIdealAt_conjZeroPlus_sq hc)
        ⟨_, RPoly_sub_mem_maxIdealAt_conjZeroPlus_cube hc⟩ hfin
    · exact six_le_localMult_of_sq_cube (QPoly_mem_maxIdealAt_conjZeroMinus_sq hc)
        ⟨_, RPoly_sub_mem_maxIdealAt_conjZeroMinus_cube hc⟩ hfin

end Papers.arxiv_2607_28785

end
