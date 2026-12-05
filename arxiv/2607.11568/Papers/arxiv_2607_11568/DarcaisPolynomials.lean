module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, Błażej Żmija, "Submultiplicative Polynomials in Combinatorics", arXiv:2607.11568,
   https://arxiv.org/abs/2607.11568. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Generalized D'Arcais Polynomials, Submultiplicativity, and Laguerre Connections

This module formalizes the foundational definitions and Section 2 preliminaries of
Krystian Gajdzica, Bernhard Heim, Markus Neuhauser, and Błażej Żmija,
*Submultiplicative Polynomials in Combinatorics* (`arXiv:2607.11568`), built directly over
Mathlib's `Polynomial` and `Polynomial.genLaguerre`.

## Main declarations

* `Combinatorics.IsSubmultiplicativeSeq`, `Combinatorics.isSubmultiplicativeSeq_def`,
  `Combinatorics.isSubmultiplicativeSeq_iff`, `Combinatorics.IsSubmultiplicativeSeq.congr`:
  submultiplicative real sequences (`c (a + b) ≤ c a * c b` for `1 ≤ a, b`).
* `Combinatorics.darcaisPoly`, `Combinatorics.darcaisPoly_def`, `Combinatorics.darcaisPoly_zero`,
  `Combinatorics.darcaisPoly_succ`, `Combinatorics.darcaisPoly_one`,
  `Combinatorics.darcaisPoly_two`, `Combinatorics.darcaisPoly_three`,
  `Combinatorics.darcaisPoly_congr`, `Combinatorics.map_darcaisPoly`,
  `Combinatorics.darcaisPoly_smul_eq_comp`, `Combinatorics.eval_darcaisPoly_smul`:
  recursive definition, low-degree expansions, congruence, functoriality, and scaling invariance
  of generalized D'Arcais polynomials `P_n^g(X) ∈ A[X]`.
* `Combinatorics.coeff_darcaisPoly_nonneg`, `Combinatorics.eval_darcaisPoly_nonneg`,
  `Combinatorics.eval_darcaisPoly_pos`, `Combinatorics.eval_darcaisPoly_monoOn`,
  `Combinatorics.eval_darcaisPoly_le_of_le`: nonnegativity, positivity, monotonicity, and
  comparison in `g`.
* `Combinatorics.coeff_darcaisPoly_of_gt`, `Combinatorics.coeff_darcaisPoly_self`,
  `Combinatorics.degree_darcaisPoly`, `Combinatorics.natDegree_darcaisPoly`,
  `Combinatorics.leadingCoeff_darcaisPoly`, `Combinatorics.degree_darcaisPoly_of_ne_zero`,
  `Combinatorics.natDegree_darcaisPoly_of_ne_zero`,
  `Combinatorics.leadingCoeff_darcaisPoly_of_ne_zero`: exact degree and leading coefficient.
* `Combinatorics.derivative_darcaisPoly`, `Combinatorics.hasDerivAt_eval_darcaisPoly`:
  differential recurrence for `P_n^g(X)` and its real `HasDerivAt` evaluation form.
* `Combinatorics.psiSeq`, `Combinatorics.psiSeq_def`, `Combinatorics.psiSeq_apply`,
  `Combinatorics.psiSeq_zero`, `Combinatorics.psiSeq_one`,
  `Combinatorics.darcaisPoly_psiSeq_zero`, `Combinatorics.eval_darcaisPoly_psiSeq_zero_eq_choose`,
  `Combinatorics.eval_darcaisPoly_psiSeq_zero_natCast`,
  `Combinatorics.darcaisPoly_psiSeq_zero_submultiplicative`,
  `Combinatorics.isSubmultiplicativeSeq_eval_darcaisPoly_psiSeq_zero`,
  `Combinatorics.darcaisPoly_psiSeq_zero_mul_eq_iff`, `Combinatorics.darcaisPoly_psiSeq_zero_le`,
  `Combinatorics.eval_darcaisPoly_eq_psiSeq_zero_iff`,
  `Combinatorics.forall_eval_darcaisPoly_eq_psiSeq_zero_iff`,
  `Combinatorics.eval_darcaisPoly_one_eq_psiSeq_zero_not_global`: power sequences `ψ_ℓ(n) = n^ℓ`,
  rising-factorial and binomial formulas for `P_n^{ψ₀}`, submultiplicativity with `x = 1`
  equality characterization, and lower bound by `P_n^{ψ₀}` for `1 ≤ g`.
* `Combinatorics.genLaguerre_mul_add_two`, `Combinatorics.eval_genLaguerre_mul_add_two`,
  `Combinatorics.genLaguerre_mul_of_two_le`, `Combinatorics.eval_genLaguerre_mul_of_two_le`,
  `Combinatorics.darcaisPoly_psiSeq_one_eq_sum`,
  `Combinatorics.eval_darcaisPoly_psiSeq_one_eq_sum`,
  `Combinatorics.darcaisPoly_psiSeq_one_eq_genLaguerre`,
  `Combinatorics.eval_darcaisPoly_psiSeq_one_eq_genLaguerre`: three-term recurrence for
  `Polynomial.genLaguerre` and explicit Laguerre representation of `P_n^{ψ₁}`.

## Source correspondence

`GHNZ_09072026.tex`:

* Section 1 (`\label{def:submultiplicative}`, lines 159–184) and Section 2 (lines 257–268):
  `Combinatorics.IsSubmultiplicativeSeq`, `Combinatorics.darcaisPoly`,
  `Combinatorics.degree_darcaisPoly`, `Combinatorics.natDegree_darcaisPoly`,
  `Combinatorics.leadingCoeff_darcaisPoly`.
* Section 2, Lemma 2.1 (`\label{Lemma: Recurrence for P_n^g}`, lines 271–278):
  `Combinatorics.derivative_darcaisPoly`, `Combinatorics.hasDerivAt_eval_darcaisPoly`.
* Section 2 (`\label{def: poly n^l}`, lines 284–292): `Combinatorics.psiSeq`.
* Subsection 2.1 (`\label{Formula for g_1(n)}`, `\label{Corollary: g_1(n)}`,
  `\label{Lemma: P_n^g>f_{g_1,n}}`, lines 294–319):
  `Combinatorics.darcaisPoly_psiSeq_zero`, `Combinatorics.eval_darcaisPoly_psiSeq_zero_eq_choose`,
  `Combinatorics.darcaisPoly_psiSeq_zero_submultiplicative`,
  `Combinatorics.darcaisPoly_psiSeq_zero_mul_eq_iff`,
  `Combinatorics.darcaisPoly_psiSeq_zero_le`, `Combinatorics.eval_darcaisPoly_eq_psiSeq_zero_iff`,
  `Combinatorics.forall_eval_darcaisPoly_eq_psiSeq_zero_iff`.
* Subsection 2.2 (lines 321–333): `Combinatorics.genLaguerre_mul_add_two`,
  `Combinatorics.eval_genLaguerre_mul_add_two`, `Combinatorics.genLaguerre_mul_of_two_le`,
  `Combinatorics.eval_genLaguerre_mul_of_two_le`, `Combinatorics.darcaisPoly_psiSeq_one_eq_sum`,
  `Combinatorics.eval_darcaisPoly_psiSeq_one_eq_sum`,
  `Combinatorics.darcaisPoly_psiSeq_one_eq_genLaguerre`,
  `Combinatorics.eval_darcaisPoly_psiSeq_one_eq_genLaguerre`.

-/

@[expose] public section

open Finset Polynomial
open scoped Nat

namespace Papers.«arxiv_2607_11568»

/-! ### Submultiplicative Sequences -/

section Submultiplicative

/-- A real sequence `c : ℕ → ℝ` is submultiplicative if `c (a + b) ≤ c a * c b` for all
`a ≥ 1` and `b ≥ 1`. -/
def IsSubmultiplicativeSeq (c : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → c (a + b) ≤ c a * c b

/-- Definitional expansion of `IsSubmultiplicativeSeq`. -/
theorem isSubmultiplicativeSeq_def (c : ℕ → ℝ) :
    IsSubmultiplicativeSeq c = (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → c (a + b) ≤ c a * c b) :=
  rfl

/-- Logical unfolding of `IsSubmultiplicativeSeq`. -/
@[simp, grind =]
theorem isSubmultiplicativeSeq_iff (c : ℕ → ℝ) :
    IsSubmultiplicativeSeq c ↔ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → c (a + b) ≤ c a * c b :=
  Iff.rfl

/-- Submultiplicativity is invariant under modifying values at `0` or preserving values on
`1 ≤ n`. -/
theorem IsSubmultiplicativeSeq.congr {c₁ c₂ : ℕ → ℝ} (hc : IsSubmultiplicativeSeq c₁)
    (h : ∀ n : ℕ, 1 ≤ n → c₁ n = c₂ n) : IsSubmultiplicativeSeq c₂ := by
  intro a b ha hb
  rw [← h a ha, ← h b hb, ← h (a + b) (by omega)]
  exact hc a b ha hb

end Submultiplicative

/-! ### Generalized D'Arcais Polynomials -/

section DarcaisPoly

/-- The `n`-th generalized D'Arcais polynomial `P_n^g(X) ∈ A[X]` associated with a sequence
`g : ℕ → A` over a commutative `ℚ`-algebra `A`, defined recursively by `P_0^g(X) = 1` and
`P_{n+1}^g(X) = ((n + 1)⁻¹) * X * ∑ k ∈ Finset.Icc 1 (n + 1), g k * P_{n + 1 - k}^g(X)`. -/
noncomputable def darcaisPoly {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) (n : ℕ) :
    A[X] :=
  WellFounded.fix (C := fun _ ↦ A[X]) Nat.lt_wfRel.wf
    (fun m ih ↦ match m with
      | 0 => 1
      | m + 1 =>
        C (algebraMap ℚ A ((m + 1 : ℚ)⁻¹)) * X *
          ∑ k ∈ Finset.range (m + 1),
            C (g (k + 1)) * ih (m - k) (Nat.lt_succ_of_le (Nat.sub_le m k)))
    n

/-- Value of `darcaisPoly` at `n = 0`. -/
@[simp, grind =]
theorem darcaisPoly_zero {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) :
    darcaisPoly g 0 = 1 := by
  rw [darcaisPoly, WellFounded.fix_eq]

private lemma darcaisPoly_succ_range {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A)
    (n : ℕ) :
    darcaisPoly g (n + 1) =
      C (algebraMap ℚ A ((n + 1 : ℚ)⁻¹)) * X *
        ∑ k ∈ Finset.range (n + 1), C (g (k + 1)) * darcaisPoly g (n - k) := by
  rw [darcaisPoly, WellFounded.fix_eq]
  rfl

/-- Recursive formula for `darcaisPoly g (n + 1)`. -/
theorem darcaisPoly_succ {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) (n : ℕ) :
    darcaisPoly g (n + 1) =
      C (algebraMap ℚ A ((n + 1 : ℚ)⁻¹)) * X *
        ∑ k ∈ Finset.Icc 1 (n + 1), C (g k) * darcaisPoly g (n + 1 - k) := by
  rw [darcaisPoly_succ_range]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩
  · intro k₁ _ k₂ _ h; omega
  · intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [show n + 1 - (k + 1) = n - k by omega]

/-- Definitional characterization of `darcaisPoly g n`. -/
theorem darcaisPoly_def {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) (n : ℕ) :
    darcaisPoly g n =
      if n = 0 then 1
      else C (algebraMap ℚ A ((n : ℚ)⁻¹)) * X *
        ∑ k ∈ Finset.Icc 1 n, C (g k) * darcaisPoly g (n - k) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), darcaisPoly_succ]
    push_cast
    rfl

/-- Explicit formula for `darcaisPoly g 1`. -/
@[simp]
theorem darcaisPoly_one {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) :
    darcaisPoly g 1 = C (g 1) * X := by
  rw [darcaisPoly_succ]
  simp

/-- Explicit formula for `darcaisPoly g 2`. -/
theorem darcaisPoly_two {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) :
    darcaisPoly g 2 =
      C (algebraMap ℚ A (1 / 2 : ℚ) * g 2) * X +
        C (algebraMap ℚ A (1 / 2 : ℚ) * g 1 ^ 2) * X ^ 2 := by
  rw [darcaisPoly_succ, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  rw [show 1 + 1 - 1 = 1 by rfl, show 1 + 1 - 2 = 0 by rfl, darcaisPoly_one, darcaisPoly_zero,
    mul_one]
  have hhalf : algebraMap ℚ A (((1 : ℕ) : ℚ) + 1)⁻¹ = algebraMap ℚ A (1 / 2 : ℚ) :=
    congrArg (algebraMap ℚ A) (by norm_num)
  rw [hhalf]
  simp only [map_mul, map_pow]
  ring

/-- Explicit formula for `darcaisPoly g 3`. -/
theorem darcaisPoly_three {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) :
    darcaisPoly g 3 =
      C (algebraMap ℚ A (1 / 3 : ℚ) * g 3) * X +
        C (algebraMap ℚ A (1 / 2 : ℚ) * g 1 * g 2) * X ^ 2 +
        C (algebraMap ℚ A (1 / 6 : ℚ) * g 1 ^ 3) * X ^ 3 := by
  rw [darcaisPoly_succ, show Finset.Icc 1 3 = insert 1 {2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [show 2 + 1 - 1 = 2 by rfl, show 2 + 1 - 2 = 1 by rfl, show 2 + 1 - 3 = 0 by rfl,
    darcaisPoly_two, darcaisPoly_one, darcaisPoly_zero, mul_one]
  have hthird : (((2 : ℕ) : ℚ) + 1)⁻¹ = (1 / 3 : ℚ) := by norm_num
  have hhalf : algebraMap ℚ A (1 / 3 : ℚ) * (algebraMap ℚ A (1 / 2 : ℚ) + 1) =
      algebraMap ℚ A (1 / 2 : ℚ) := by
    rw [← map_one (algebraMap ℚ A), ← map_add, ← map_mul]
    norm_num
  have hsixth : algebraMap ℚ A (1 / 3 : ℚ) * algebraMap ℚ A (1 / 2 : ℚ) =
      algebraMap ℚ A (1 / 6 : ℚ) := by
    rw [← map_mul]
    norm_num
  rw [hthird]
  simp only [map_mul, map_pow]
  have hC1 : C (algebraMap ℚ A (1 / 3 : ℚ)) * (C (algebraMap ℚ A (1 / 2 : ℚ)) + 1) =
      C (algebraMap ℚ A (1 / 2 : ℚ)) := by
    rw [← map_one C, ← map_add, ← map_mul, hhalf]
  have hC2 : C (algebraMap ℚ A (1 / 3 : ℚ)) * C (algebraMap ℚ A (1 / 2 : ℚ)) =
      C (algebraMap ℚ A (1 / 6 : ℚ)) := by
    rw [← map_mul, hsixth]
  linear_combination (C (g 1) * C (g 2) * X ^ 2) * hC1 + (C (g 1) ^ 3 * X ^ 3) * hC2

/-- `darcaisPoly g n` depends only on the values of `g` on `Finset.Icc 1 n`. -/
theorem darcaisPoly_congr {A : Type*} [CommRing A] [Algebra ℚ A] {g₁ g₂ : ℕ → A} {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, g₁ k = g₂ k) : darcaisPoly g₁ n = darcaisPoly g₂ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [darcaisPoly_succ, darcaisPoly_succ]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [h k hk, ih (m + 1 - k) (by omega)
        (fun j hj ↦ h j (Finset.Icc_subset_Icc_right (by omega) hj))]

/-- Functoriality of `darcaisPoly` under ring homomorphisms between commutative `ℚ`-algebras. -/
@[simp]
theorem map_darcaisPoly {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →+* B) (g : ℕ → A) (n : ℕ) :
    (darcaisPoly g n).map f = darcaisPoly (fun k ↦ f (g k)) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [darcaisPoly_succ, darcaisPoly_succ, Polynomial.map_mul, Polynomial.map_mul, map_C,
        RingHom.map_rat_algebraMap, map_X, Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [Polynomial.map_mul, map_C, ih (m + 1 - k) (by omega)]

/-- Scaling the generating sequence `g` by `c : A` corresponds to precomposing `P_n^g` with
`C c * X`. -/
theorem darcaisPoly_smul_eq_comp {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) (g : ℕ → A)
    (n : ℕ) :
    darcaisPoly (fun k ↦ c * g k) n = (darcaisPoly g n).comp (C c * X) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [darcaisPoly_succ, darcaisPoly_succ, mul_comp, mul_comp, C_comp, X_comp,
        Polynomial.sum_comp]
      have hsum : ∑ k ∈ Finset.Icc 1 (m + 1),
          C (c * g k) * darcaisPoly (fun k ↦ c * g k) (m + 1 - k) =
          C c * ∑ k ∈ Finset.Icc 1 (m + 1),
            (C (g k) * darcaisPoly g (m + 1 - k)).comp (C c * X) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [ih (m + 1 - k) (by omega), mul_comp, C_comp, map_mul]
        ring
      rw [hsum]
      ring

/-- Evaluation form of scaling invariance: `P_n^{c • g}(x) = P_n^g(c * x)`. -/
theorem eval_darcaisPoly_smul {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) (g : ℕ → A)
    (n : ℕ) (x : A) :
    (darcaisPoly (fun k ↦ c * g k) n).eval x = (darcaisPoly g n).eval (c * x) := by
  rw [darcaisPoly_smul_eq_comp, eval_comp, eval_mul, eval_C, eval_X]

/-- Every generalized D'Arcais polynomial of positive index has zero constant term. -/
theorem coeff_darcaisPoly_zero_of_pos {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A)
    {n : ℕ} (hn : 1 ≤ n) : (darcaisPoly g n).coeff 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [darcaisPoly_succ, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]

/-- Evaluating `darcaisPoly g n` at `0` yields `0` for `1 ≤ n`. -/
theorem eval_zero_darcaisPoly_of_pos {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A)
    {n : ℕ} (hn : 1 ≤ n) : (darcaisPoly g n).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_darcaisPoly_zero_of_pos g hn]

section Order

private lemma algebraMap_rat_inv_nat_pos {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] {n : ℕ} (hn : 0 < n) :
    (0 : A) < algebraMap ℚ A ((n : ℚ)⁻¹) := by
  have hmul : (n : A) * algebraMap ℚ A ((n : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
      map_one]
  have hnpos : (0 : A) < (n : A) := Nat.cast_pos.mpr hn
  by_contra hle
  rw [not_lt] at hle
  have hbad : (1 : A) ≤ 0 := hmul ▸ mul_nonpos_of_nonneg_of_nonpos hnpos.le hle
  exact absurd hbad (not_le.mpr zero_lt_one)

/-- All coefficients of `darcaisPoly g n` are nonnegative whenever `0 ≤ g k` for `1 ≤ k ≤ n`. -/
theorem coeff_darcaisPoly_nonneg {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] {g : ℕ → A} {n : ℕ}
    (hg : ∀ k ∈ Finset.Icc 1 n, 0 ≤ g k) (j : ℕ) :
    0 ≤ (darcaisPoly g n).coeff j := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    cases n with
    | zero =>
      rw [darcaisPoly_zero, coeff_one]
      split_ifs <;> simp
    | succ m =>
      rw [darcaisPoly_succ, mul_assoc, coeff_C_mul]
      have hpos : (0 : A) ≤ algebraMap ℚ A ((m + 1 : ℚ)⁻¹) := by
        simpa using (algebraMap_rat_inv_nat_pos (A := A) (Nat.succ_pos m)).le
      refine mul_nonneg hpos ?_
      cases j with
      | zero => simp
      | succ j' =>
        rw [coeff_X_mul, finsetSum_coeff]
        refine Finset.sum_nonneg fun k hk ↦ ?_
        rw [coeff_C_mul]
        have hk1 := (Finset.mem_Icc.mp hk).1
        exact mul_nonneg (hg k hk)
          (ih (m + 1 - k) (by omega)
            (fun i hi ↦ hg i (Finset.Icc_subset_Icc_right (by omega) hi)) j')

/-- `darcaisPoly g n` evaluates to a nonnegative value at `0 ≤ x` when `0 ≤ g k` for
`1 ≤ k ≤ n`. -/
theorem eval_darcaisPoly_nonneg {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] {g : ℕ → A} {n : ℕ}
    (hg : ∀ k ∈ Finset.Icc 1 n, 0 ≤ g k) {x : A} (hx : 0 ≤ x) :
    0 ≤ (darcaisPoly g n).eval x := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (coeff_darcaisPoly_nonneg hg j) (pow_nonneg hx j)

/-- `darcaisPoly g n` is strictly positive at `0 < x` when `0 < g k` for `1 ≤ k ≤ n`. -/
theorem eval_darcaisPoly_pos {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] {g : ℕ → A} {n : ℕ}
    (hg : ∀ k ∈ Finset.Icc 1 n, 0 < g k) {x : A} (hx : 0 < x) :
    0 < (darcaisPoly g n).eval x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum]
      have hpos : (0 : A) < algebraMap ℚ A ((m + 1 : ℚ)⁻¹) := by
        simpa using algebraMap_rat_inv_nat_pos (A := A) (Nat.succ_pos m)
      refine mul_pos (mul_pos hpos hx) ?_
      refine Finset.sum_pos (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩⟩
      rw [eval_mul, eval_C]
      have hk1 := (Finset.mem_Icc.mp hk).1
      exact mul_pos (hg k hk)
        (ih (m + 1 - k) (by omega)
          (fun i hi ↦ hg i (Finset.Icc_subset_Icc_right (by omega) hi)))

/-- `(darcaisPoly g n).eval` is monotone on `[0, ∞)` whenever `0 ≤ g k` for `1 ≤ k ≤ n`. -/
theorem eval_darcaisPoly_monoOn {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] {g : ℕ → A} {n : ℕ}
    (hg : ∀ k ∈ Finset.Icc 1 n, 0 ≤ g k) :
    MonotoneOn (darcaisPoly g n).eval (Set.Ici 0) := by
  intro x hx y _ hxy
  dsimp only
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy j) (coeff_darcaisPoly_nonneg hg j)

/-- Pointwise comparison of generalized D'Arcais polynomials at `0 ≤ x`: if `0 ≤ g₁ k ≤ g₂ k`
for all `1 ≤ k ≤ n`, then `P_n^{g₁}(x) ≤ P_n^{g₂}(x)`. -/
theorem eval_darcaisPoly_le_of_le {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] {g₁ g₂ : ℕ → A} {n : ℕ}
    (hg : ∀ k ∈ Finset.Icc 1 n, 0 ≤ g₁ k ∧ g₁ k ≤ g₂ k) {x : A} (hx : 0 ≤ x) :
    (darcaisPoly g₁ n).eval x ≤ (darcaisPoly g₂ n).eval x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [darcaisPoly_succ, darcaisPoly_succ, eval_mul, eval_mul, eval_mul, eval_mul, eval_C,
        eval_X, eval_finsetSum, eval_finsetSum]
      have hpos : (0 : A) ≤ algebraMap ℚ A ((m + 1 : ℚ)⁻¹) := by
        simpa using (algebraMap_rat_inv_nat_pos (A := A) (Nat.succ_pos m)).le
      have hfac : 0 ≤ algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * x := mul_nonneg hpos hx
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hfac
      rw [eval_mul, eval_C, eval_mul, eval_C]
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hsub12 : ∀ i ∈ Finset.Icc 1 (m + 1 - k), 0 ≤ g₁ i ∧ g₁ i ≤ g₂ i := fun i hi ↦
        hg i (Finset.Icc_subset_Icc_right (by omega) hi)
      exact mul_le_mul (hg k hk).2 (ih (m + 1 - k) (by omega) hsub12)
        (eval_darcaisPoly_nonneg (fun i hi ↦ (hsub12 i hi).1) hx) ((hg k hk).1.trans (hg k hk).2)

end Order

end DarcaisPoly

/-! ### Degree, Leading Coefficient, and Derivative Recurrence -/

section DegreeAndDerivative

/-- All coefficients of `darcaisPoly g n` above index `n` vanish. -/
theorem coeff_darcaisPoly_of_gt {A : Type*} [CommRing A] [Algebra ℚ A] {g : ℕ → A} {n k : ℕ}
    (hnk : n < k) : (darcaisPoly g n).coeff k = 0 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      rw [darcaisPoly_zero, coeff_one, ite_eq_right hnk.ne']
    | succ m =>
      rw [darcaisPoly_succ, mul_assoc, coeff_C_mul]
      cases k with
      | zero => exact absurd hnk (Nat.not_lt_zero _)
      | succ k' =>
        rw [coeff_X_mul, finsetSum_coeff]
        have hzero : ∑ j ∈ Finset.Icc 1 (m + 1),
            (C (g j) * darcaisPoly g (m + 1 - j)).coeff k' = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [coeff_C_mul]
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hlt : m + 1 - j < k' := by omega
          rw [ih (m + 1 - j) (by omega) hlt, mul_zero]
        rw [hzero, mul_zero]

/-- Exact `n`-th coefficient of `darcaisPoly g n`. -/
theorem coeff_darcaisPoly_self {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) (n : ℕ) :
    (darcaisPoly g n).coeff n = algebraMap ℚ A ((n ! : ℚ)⁻¹) * g 1 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [darcaisPoly_succ, mul_assoc, coeff_C_mul, coeff_X_mul, finsetSum_coeff]
    have hsingle : ∑ k ∈ Finset.Icc 1 (m + 1),
        (C (g k) * darcaisPoly g (m + 1 - k)).coeff m = g 1 * (darcaisPoly g m).coeff m := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k hk hk1
        have hk1' := (Finset.mem_Icc.mp hk).1
        have hkm := (Finset.mem_Icc.mp hk).2
        rw [coeff_C_mul, coeff_darcaisPoly_of_gt (by omega), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩) hnot
    rw [hsingle, ih, Nat.factorial_succ, Nat.cast_mul, mul_inv, map_mul, pow_succ']
    push_cast
    ring

private lemma algebraMap_rat_inv_factorial_ne_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    [Nontrivial A] (n : ℕ) :
    algebraMap ℚ A ((n ! : ℚ)⁻¹) ≠ 0 := by
  intro h
  have hmul : algebraMap ℚ A (n ! : ℚ) * algebraMap ℚ A ((n ! : ℚ)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), map_one]
  rw [h, mul_zero] at hmul
  exact zero_ne_one hmul

/-- When `g 1 = 1` over a nontrivial commutative `ℚ`-algebra, `darcaisPoly g n` has degree `n`. -/
theorem degree_darcaisPoly {A : Type*} [CommRing A] [Algebra ℚ A] [Nontrivial A] {g : ℕ → A}
    (hg1 : g 1 = 1) (n : ℕ) :
    (darcaisPoly g n).degree = n := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro k hk
    norm_cast at hk
    exact coeff_darcaisPoly_of_gt hk
  · rw [coeff_darcaisPoly_self, hg1, one_pow, mul_one]
    exact algebraMap_rat_inv_factorial_ne_zero n

/-- When `g 1 = 1` over a nontrivial commutative `ℚ`-algebra, `darcaisPoly g n` has `natDegree`
`n`. -/
theorem natDegree_darcaisPoly {A : Type*} [CommRing A] [Algebra ℚ A] [Nontrivial A] {g : ℕ → A}
    (hg1 : g 1 = 1) (n : ℕ) :
    (darcaisPoly g n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_darcaisPoly hg1 n)

/-- When `g 1 = 1` over a nontrivial commutative `ℚ`-algebra, `darcaisPoly g n` has leading
coefficient `(n !)⁻¹`. -/
theorem leadingCoeff_darcaisPoly {A : Type*} [CommRing A] [Algebra ℚ A] [Nontrivial A] {g : ℕ → A}
    (hg1 : g 1 = 1) (n : ℕ) :
    (darcaisPoly g n).leadingCoeff = algebraMap ℚ A ((n ! : ℚ)⁻¹) := by
  rw [leadingCoeff, natDegree_darcaisPoly hg1 n, coeff_darcaisPoly_self, hg1, one_pow, mul_one]

/-- Over an integral domain `ℚ`-algebra with `g 1 ≠ 0`, `darcaisPoly g n` has degree `n`. -/
theorem degree_darcaisPoly_of_ne_zero {A : Type*} [CommRing A] [Algebra ℚ A] [IsDomain A]
    {g : ℕ → A} (hg1 : g 1 ≠ 0) (n : ℕ) :
    (darcaisPoly g n).degree = n := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro k hk
    norm_cast at hk
    exact coeff_darcaisPoly_of_gt hk
  · rw [coeff_darcaisPoly_self]
    exact mul_ne_zero (algebraMap_rat_inv_factorial_ne_zero n) (pow_ne_zero n hg1)

/-- Over an integral domain `ℚ`-algebra with `g 1 ≠ 0`, `darcaisPoly g n` has `natDegree` `n`. -/
theorem natDegree_darcaisPoly_of_ne_zero {A : Type*} [CommRing A] [Algebra ℚ A] [IsDomain A]
    {g : ℕ → A} (hg1 : g 1 ≠ 0) (n : ℕ) :
    (darcaisPoly g n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_darcaisPoly_of_ne_zero hg1 n)

/-- Over an integral domain `ℚ`-algebra with `g 1 ≠ 0`, `darcaisPoly g n` has leading
coefficient `(n !)⁻¹ * g 1 ^ n`. -/
theorem leadingCoeff_darcaisPoly_of_ne_zero {A : Type*} [CommRing A] [Algebra ℚ A] [IsDomain A]
    {g : ℕ → A} (hg1 : g 1 ≠ 0) (n : ℕ) :
    (darcaisPoly g n).leadingCoeff = algebraMap ℚ A ((n ! : ℚ)⁻¹) * g 1 ^ n := by
  rw [leadingCoeff, natDegree_darcaisPoly_of_ne_zero hg1 n, coeff_darcaisPoly_self]

private lemma C_natCast_mul_darcaisPoly_succ {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ → A) (r : ℕ) :
    C ((r + 1 : ℕ) : A) * darcaisPoly g (r + 1) =
      X * ∑ k ∈ Finset.Icc 1 (r + 1), C (g k) * darcaisPoly g (r + 1 - k) := by
  have hinv : C ((r + 1 : ℕ) : A) * C (algebraMap ℚ A ((r + 1 : ℚ)⁻¹)) = 1 := by
    rw [← C_mul, ← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_add, Nat.cast_one,
      mul_inv_cancel₀ (by positivity : (r : ℚ) + 1 ≠ 0), map_one, map_one]
  rw [darcaisPoly_succ, ← mul_assoc, ← mul_assoc, hinv, one_mul]

/-- Derivative recurrence for generalized D'Arcais polynomials:
`(P_n^g)' = ∑ j ∈ Finset.Icc 1 n, (j⁻¹ * g j) * P_{n - j}^g`. -/
theorem derivative_darcaisPoly {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) (n : ℕ) :
    (darcaisPoly g n).derivative =
      ∑ j ∈ Finset.Icc 1 n, C (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) * darcaisPoly g (n - j) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [darcaisPoly_zero, derivative_one, show Finset.Icc 1 0 = ∅ by decide,
        Finset.sum_empty]
    | succ m =>
      set S : A[X] := ∑ k ∈ Finset.Icc 1 (m + 1), C (g k) * darcaisPoly g (m + 1 - k)
      have hmul : C ((m + 1 : ℕ) : A) * darcaisPoly g (m + 1) = X * S :=
        C_natCast_mul_darcaisPoly_succ g m
      have hderiv_mul : C ((m + 1 : ℕ) : A) * (darcaisPoly g (m + 1)).derivative =
          S + X * S.derivative := by
        have hd := congrArg Polynomial.derivative hmul
        rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_mul, derivative_X,
          one_mul] at hd
        exact hd
      have hSderiv : X * S.derivative =
          ∑ k ∈ Finset.Icc 1 (m + 1), ∑ j ∈ Finset.Icc 1 (m + 1),
            if k + j ≤ m + 1 then
              C (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) *
                (X * (C (g k) * darcaisPoly g (m + 1 - k - j)))
            else 0 := by
        simp only [S, derivative_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [derivative_mul, derivative_C, zero_mul, zero_add, ih (m + 1 - k) (by omega),
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun j _ ↦ ?_
        · ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
        · ring
      have hswap : X * S.derivative =
          ∑ j ∈ Finset.Icc 1 (m + 1),
            C (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) *
              C ((m + 1 - j : ℕ) : A) * darcaisPoly g (m + 1 - j) := by
        rw [hSderiv, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hjm := (Finset.mem_Icc.mp hj).2
        have hinner : ∑ k ∈ Finset.Icc 1 (m + 1),
            (if k + j ≤ m + 1 then
              C (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) *
                (X * (C (g k) * darcaisPoly g (m + 1 - k - j)))
            else 0) =
            C (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) *
              (X * ∑ k ∈ Finset.Icc 1 (m + 1 - j),
                C (g k) * darcaisPoly g (m + 1 - j - k)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun k _ ↦ ?_
          · ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          · rw [show m + 1 - k - j = m + 1 - j - k by omega]
        rw [hinner]
        rcases eq_or_lt_of_le hjm with rfl | hjlt
        · simp only [Nat.sub_self, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, mul_zero,
            Nat.cast_zero, map_zero, darcaisPoly_zero, mul_one]
        · obtain ⟨r, hr⟩ : ∃ r : ℕ, m + 1 - j = r + 1 := ⟨m - j, by omega⟩
          rw [hr, ← C_natCast_mul_darcaisPoly_succ g r]
          ring
      rw [hswap, ← Finset.sum_add_distrib] at hderiv_mul
      have hcleared : C ((m + 1 : ℕ) : A) * (darcaisPoly g (m + 1)).derivative =
          C ((m + 1 : ℕ) : A) * ∑ j ∈ Finset.Icc 1 (m + 1),
            C (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) * darcaisPoly g (m + 1 - j) := by
        rw [hderiv_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm := (Finset.mem_Icc.mp hj).2
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hcoeff : g j + (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) * ((m + 1 - j : ℕ) : A) =
            ((m + 1 : ℕ) : A) * (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) := by
          have hrat : (1 : ℚ) + (j : ℚ)⁻¹ * ((m + 1 - j : ℕ) : ℚ) =
              ((m + 1 : ℕ) : ℚ) * (j : ℚ)⁻¹ := by
            have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_sub hjm]
            field_simp [hjq]
            push_cast
            ring
          have hmap := congrArg (algebraMap ℚ A) hrat
          simp only [map_add, map_one, map_mul, map_natCast] at hmap
          linear_combination g j * hmap
        calc C (g j) * darcaisPoly g (m + 1 - j) +
              C (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) * C ((m + 1 - j : ℕ) : A) *
                darcaisPoly g (m + 1 - j)
            = C (g j + (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) * ((m + 1 - j : ℕ) : A)) *
                darcaisPoly g (m + 1 - j) := by simp only [map_add, map_mul]; ring
          _ = C (((m + 1 : ℕ) : A) * (algebraMap ℚ A ((j : ℚ)⁻¹) * g j)) *
                darcaisPoly g (m + 1 - j) := by rw [hcoeff]
          _ = C ((m + 1 : ℕ) : A) *
                (C (algebraMap ℚ A ((j : ℚ)⁻¹) * g j) * darcaisPoly g (m + 1 - j)) := by
              rw [map_mul, mul_assoc]
      have hres := congrArg (C (algebraMap ℚ A ((m + 1 : ℚ)⁻¹)) * ·) hcleared
      have hinv : C (algebraMap ℚ A ((m + 1 : ℚ)⁻¹)) * C ((m + 1 : ℕ) : A) = 1 := by
        rw [← C_mul, ← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_add, Nat.cast_one,
          inv_mul_cancel₀ (by positivity : (m : ℚ) + 1 ≠ 0), map_one, map_one]
      simpa only [← mul_assoc, hinv, one_mul] using hres

/-- Real analytic derivative of `(darcaisPoly g n).eval` at `x : ℝ`. -/
theorem hasDerivAt_eval_darcaisPoly (g : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ (darcaisPoly g n).eval t)
      (∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ * g j * (darcaisPoly g (n - j)).eval x) x := by
  have hd := (darcaisPoly g n).hasDerivAt x
  rw [derivative_darcaisPoly, eval_finsetSum] at hd
  simpa only [eval_mul, eval_C, eq_ratCast, Rat.cast_inv, Rat.cast_natCast] using hd

end DegreeAndDerivative

/-! ### Power Sequences `ψ_ℓ`, `P_n^{ψ₀}`, Submultiplicativity, and Lower Bounds -/

section PsiZero

/-- The power sequence `ψ_ℓ(n) = n ^ ℓ` in any semiring `A`. -/
def psiSeq {A : Type*} [Semiring A] (ℓ n : ℕ) : A :=
  (n : A) ^ ℓ

/-- Definitional expansion of `psiSeq`. -/
theorem psiSeq_def {A : Type*} [Semiring A] (ℓ n : ℕ) : psiSeq ℓ n = (n : A) ^ ℓ :=
  rfl

/-- Evaluation formula for `psiSeq`. -/
@[simp]
theorem psiSeq_apply {A : Type*} [Semiring A] (ℓ n : ℕ) : (psiSeq ℓ n : A) = (n : A) ^ ℓ :=
  rfl

/-- The constant sequence `ψ₀(n) = 1`. -/
@[simp high]
theorem psiSeq_zero {A : Type*} [Semiring A] (n : ℕ) : (psiSeq 0 n : A) = 1 := by
  simp

/-- The linear sequence `ψ₁(n) = n`. -/
theorem psiSeq_one {A : Type*} [Semiring A] (n : ℕ) : (psiSeq 1 n : A) = n := by
  simp

private lemma X_mul_sum_range_rising {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) :
    X * ∑ j ∈ Finset.range (n + 1),
      C (algebraMap ℚ A ((j ! : ℚ)⁻¹)) * ∏ i ∈ Finset.range j, (X + C (i : A)) =
      C (algebraMap ℚ A ((n ! : ℚ)⁻¹)) * ∏ i ∈ Finset.range (n + 1), (X + C (i : A)) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, map_one, Finset.range_zero, Finset.prod_empty, mul_one, Finset.prod_singleton,
      Nat.cast_zero, map_zero, add_zero, one_mul]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hprod : ∏ i ∈ Finset.range (m + 2), (X + C (i : A)) =
        (X + C ((m + 1 : ℕ) : A)) * ∏ i ∈ Finset.range (m + 1), (X + C (i : A)) := by
      rw [Finset.prod_range_succ, mul_comm]
    have hrat : (m ! : ℚ)⁻¹ = ((m + 1)! : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ) := by
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hm1, hmf]
    have hfac := congrArg (algebraMap ℚ A) hrat
    rw [map_mul, map_natCast] at hfac
    rw [hprod, hfac, map_mul]
    ring

/-- Rising-factorial product formula for `P_n^{ψ₀}(X)`:
`P_n^{ψ₀}(X) = (n !)⁻¹ * ∏ i ∈ Finset.range n, (X + C (i : A))`. -/
theorem darcaisPoly_psiSeq_zero {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) :
    darcaisPoly (psiSeq 0 : ℕ → A) n =
      C (algebraMap ℚ A ((n ! : ℚ)⁻¹)) * ∏ i ∈ Finset.range n, (X + C (i : A)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [darcaisPoly_succ]
      have hsum : ∑ k ∈ Finset.Icc 1 (m + 1),
          C (psiSeq 0 k : A) * darcaisPoly (psiSeq 0 : ℕ → A) (m + 1 - k) =
          ∑ j ∈ Finset.range (m + 1),
            C (algebraMap ℚ A ((j ! : ℚ)⁻¹)) * ∏ i ∈ Finset.range j, (X + C (i : A)) := by
        refine Finset.sum_bij (fun k _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
        · intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h
          have hk12 := (Finset.mem_Icc.mp hk₁).2
          have hk22 := (Finset.mem_Icc.mp hk₂).2
          omega
        · intro j hj
          have hjm := Finset.mem_range.mp hj
          exact ⟨m + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [psiSeq_zero, map_one, one_mul, ih (m + 1 - k) (by omega)]
      rw [mul_assoc, hsum, X_mul_sum_range_rising, ← mul_assoc, ← C_mul, ← map_mul,
        Nat.factorial_succ, Nat.cast_mul, mul_inv]
      push_cast
      ring

private lemma prod_range_X_add_natCast {A : Type*} [CommRing A] (n : ℕ) :
    ∏ i ∈ Finset.range n, (X + C (i : A)) = ascPochhammer A n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ascPochhammer_succ_right, C_eq_natCast]

/-- Binomial-coefficient evaluation of `P_n^{ψ₀}(x)` in any binomial `ℚ`-algebra `A`. -/
theorem eval_darcaisPoly_psiSeq_zero_eq_choose {A : Type*} [CommRing A] [Algebra ℚ A]
    [BinomialRing A] (n : ℕ) (x : A) :
    (darcaisPoly (psiSeq 0 : ℕ → A) n).eval x = Ring.choose (x + n - 1) n := by
  rw [darcaisPoly_psiSeq_zero, prod_range_X_add_natCast, eval_mul, eval_C]
  have h1 : (n ! : A) * Ring.choose (x + n - 1) n = (ascPochhammer A n).eval x := by
    rw [← nsmul_eq_mul, ← Ring.multichoose_eq, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      ascPochhammer_smeval_eq_eval]
  have h2 := congrArg (algebraMap ℚ A ((n ! : ℚ)⁻¹) * ·) h1
  have hinv : algebraMap ℚ A ((n ! : ℚ)⁻¹) * (n ! : A) = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), map_one]
  rwa [← mul_assoc, hinv, one_mul, eq_comm] at h2

/-- Natural-number evaluation of `P_n^{ψ₀}`: `P_n^{ψ₀}(m) = (m + n - 1).choose n`. -/
theorem eval_darcaisPoly_psiSeq_zero_natCast {A : Type*} [CommRing A] [Algebra ℚ A] (m n : ℕ) :
    (darcaisPoly (psiSeq 0 : ℕ → A) n).eval (m : A) = ((m + n - 1).choose n : A) := by
  rw [darcaisPoly_psiSeq_zero, prod_range_X_add_natCast, eval_mul, eval_C,
    ascPochhammer_nat_eq_natCast_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), map_one, one_mul]

private lemma factorial_add_eq_mul_prod {A : Type*} [CommRing A] (a b : ℕ) :
    ((a + b)! : A) = (a ! : A) * ∏ j ∈ Finset.range b, ((a + 1 + j : ℕ) : A) := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    push_cast
    ring

private lemma factorial_eq_prod_one_add {A : Type*} [CommRing A] (b : ℕ) :
    (b ! : A) = ∏ j ∈ Finset.range b, ((1 + j : ℕ) : A) := by
  simpa using factorial_add_eq_mul_prod (A := A) 0 b

private lemma prod_mul_eval_darcaisPoly_psiSeq_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    (a b : ℕ) (x : A) :
    (b ! : A) * ((a + b)! : A) * (darcaisPoly (psiSeq 0 : ℕ → A) (a + b)).eval x =
      (∏ i ∈ Finset.range a, (x + i)) *
        ∏ j ∈ Finset.range b, (((1 + j : ℕ) : A) * (x + ((a + j : ℕ) : A))) ∧
    (b ! : A) * ((a + b)! : A) *
        ((darcaisPoly (psiSeq 0 : ℕ → A) a).eval x *
          (darcaisPoly (psiSeq 0 : ℕ → A) b).eval x) =
      (∏ i ∈ Finset.range a, (x + i)) *
        ∏ j ∈ Finset.range b, (((a + 1 + j : ℕ) : A) * (x + j)) := by
  have hinv : ∀ k : ℕ, (k ! : A) * algebraMap ℚ A ((k ! : ℚ)⁻¹) = 1 := fun k ↦ by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), map_one]
  rw [darcaisPoly_psiSeq_zero, darcaisPoly_psiSeq_zero, darcaisPoly_psiSeq_zero]
  simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X]
  constructor
  · rw [Finset.prod_range_add]
    calc (b ! : A) * ((a + b)! : A) *
          (algebraMap ℚ A (((a + b)! : ℚ)⁻¹) *
            ((∏ i ∈ Finset.range a, (x + i)) *
              ∏ j ∈ Finset.range b, (x + ((a + j : ℕ) : A))))
        = (((a + b)! : A) * algebraMap ℚ A (((a + b)! : ℚ)⁻¹)) *
            (∏ i ∈ Finset.range a, (x + i)) *
            ((b ! : A) * ∏ j ∈ Finset.range b, (x + ((a + j : ℕ) : A))) := by ring
      _ = (∏ i ∈ Finset.range a, (x + i)) *
            ∏ j ∈ Finset.range b, (((1 + j : ℕ) : A) * (x + ((a + j : ℕ) : A))) := by
          rw [hinv (a + b), one_mul, factorial_eq_prod_one_add, Finset.prod_mul_distrib]
  · rw [factorial_add_eq_mul_prod (A := A) a b]
    calc (b ! : A) * ((a ! : A) * ∏ j ∈ Finset.range b, ((a + 1 + j : ℕ) : A)) *
          ((algebraMap ℚ A ((a ! : ℚ)⁻¹) * ∏ i ∈ Finset.range a, (x + i)) *
            (algebraMap ℚ A ((b ! : ℚ)⁻¹) * ∏ j ∈ Finset.range b, (x + j)))
        = ((a ! : A) * algebraMap ℚ A ((a ! : ℚ)⁻¹)) *
            ((b ! : A) * algebraMap ℚ A ((b ! : ℚ)⁻¹)) *
            (∏ i ∈ Finset.range a, (x + i)) *
            ((∏ j ∈ Finset.range b, ((a + 1 + j : ℕ) : A)) *
              ∏ j ∈ Finset.range b, (x + j)) := by ring
      _ = (∏ i ∈ Finset.range a, (x + i)) *
            ∏ j ∈ Finset.range b, (((a + 1 + j : ℕ) : A) * (x + j)) := by
          rw [hinv a, hinv b, one_mul, one_mul, Finset.prod_mul_distrib]

/-- Submultiplicativity of `P_n^{ψ₀}(x)` for `x ≥ 1` and all `a, b : ℕ`. -/
theorem darcaisPoly_psiSeq_zero_submultiplicative {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] (a b : ℕ) {x : A}
    (hx : 1 ≤ x) :
    (darcaisPoly (psiSeq 0 : ℕ → A) (a + b)).eval x ≤
      (darcaisPoly (psiSeq 0 : ℕ → A) a).eval x * (darcaisPoly (psiSeq 0 : ℕ → A) b).eval x := by
  have hscale_pos : (0 : A) < (b ! : A) * ((a + b)! : A) :=
    mul_pos (Nat.cast_pos.mpr b.factorial_pos) (Nat.cast_pos.mpr (a + b).factorial_pos)
  refine le_of_mul_le_mul_left ?_ hscale_pos
  obtain ⟨hleft, hright⟩ := prod_mul_eval_darcaisPoly_psiSeq_zero a b x
  rw [hleft, hright]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)) ?_
  · exact mul_nonneg (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := A) (a + j)])
  · have hdiff : ((a + 1 + j : ℕ) : A) * (x + j) - ((1 + j : ℕ) : A) * (x + ((a + j : ℕ) : A)) =
        (a : A) * (x - 1) := by
      push_cast
      ring
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx)
  · exact Finset.prod_nonneg fun i _ ↦ by linarith [Nat.cast_nonneg (α := A) i]

/-- For `x ≥ 1`, the sequence `n ↦ P_n^{ψ₀}(x)` is submultiplicative. -/
theorem isSubmultiplicativeSeq_eval_darcaisPoly_psiSeq_zero {x : ℝ} (hx : 1 ≤ x) :
    IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly (psiSeq 0 : ℕ → ℝ) n).eval x) :=
  fun a b _ _ ↦ darcaisPoly_psiSeq_zero_submultiplicative a b hx

/-- For `a, b ≥ 1` and `x ≥ 1`, equality `P_a^{ψ₀}(x) * P_b^{ψ₀}(x) = P_{a+b}^{ψ₀}(x)` holds
if and only if `x = 1`. -/
theorem darcaisPoly_psiSeq_zero_mul_eq_iff {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {x : A}
    (hx : 1 ≤ x) :
    (darcaisPoly (psiSeq 0 : ℕ → A) a).eval x * (darcaisPoly (psiSeq 0 : ℕ → A) b).eval x =
      (darcaisPoly (psiSeq 0 : ℕ → A) (a + b)).eval x ↔ x = 1 := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hx with rfl | hxgt
    · rfl
    · exfalso
      obtain ⟨hleft, hright⟩ := prod_mul_eval_darcaisPoly_psiSeq_zero a b x
      have hne : (b ! : A) * ((a + b)! : A) *
          (darcaisPoly (psiSeq 0 : ℕ → A) (a + b)).eval x <
          (b ! : A) * ((a + b)! : A) *
          ((darcaisPoly (psiSeq 0 : ℕ → A) a).eval x *
            (darcaisPoly (psiSeq 0 : ℕ → A) b).eval x) := by
        rw [hleft, hright]
        have hpa : 0 < ∏ i ∈ Finset.range a, (x + i) :=
          Finset.prod_pos fun i _ ↦ by linarith [Nat.cast_nonneg (α := A) i]
        refine mul_lt_mul_of_pos_left
          (Finset.prod_lt_prod_of_nonempty₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
            ⟨0, Finset.mem_range.mpr hb⟩) hpa
        · refine mul_pos (Nat.cast_pos.mpr (by omega : 0 < 1 + j)) ?_
          linarith [Nat.cast_nonneg (α := A) (a + j)]
        · have hdiff : ((a + 1 + j : ℕ) : A) * (x + j) -
              ((1 + j : ℕ) : A) * (x + ((a + j : ℕ) : A)) = (a : A) * (x - 1) := by
            push_cast
            ring
          rw [← sub_pos, hdiff]
          exact mul_pos (Nat.cast_pos.mpr ha) (sub_pos.mpr hxgt)
      rw [heq] at hne
      exact hne.false
  · rintro rfl
    have heval1 : ∀ n : ℕ, (darcaisPoly (psiSeq 0 : ℕ → A) n).eval 1 = 1 := fun n ↦ by
      simpa using eval_darcaisPoly_psiSeq_zero_natCast (A := A) 1 n
    rw [heval1, heval1, heval1, mul_one]

/-- Lower bound by `P_n^{ψ₀}(x)`: if `1 ≤ g k` for `1 ≤ k ≤ n` and `0 < x`, then
`P_n^{ψ₀}(x) ≤ P_n^g(x)`. -/
theorem darcaisPoly_psiSeq_zero_le {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] {g : ℕ → A} {n : ℕ}
    (hg : ∀ k ∈ Finset.Icc 1 n, 1 ≤ g k) {x : A} (hx : 0 < x) :
    (darcaisPoly (psiSeq 0 : ℕ → A) n).eval x ≤ (darcaisPoly g n).eval x :=
  eval_darcaisPoly_le_of_le (fun k hk ↦ ⟨by simp, by simpa using hg k hk⟩) hx.le

/-- Fixed-`n` equality characterization: for `1 ≤ n`, `0 < x`, and `1 ≤ g k` on `1 ≤ k ≤ n`,
`P_n^g(x) = P_n^{ψ₀}(x)` if and only if `g k = 1` for all `k ∈ Finset.Icc 1 n`. -/
theorem eval_darcaisPoly_eq_psiSeq_zero_iff {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] {g : ℕ → A} {n : ℕ} (hn : 1 ≤ n)
    (hg : ∀ k ∈ Finset.Icc 1 n, 1 ≤ g k) {x : A} (hx : 0 < x) :
    (darcaisPoly g n).eval x = (darcaisPoly (psiSeq 0 : ℕ → A) n).eval x ↔
      ∀ k ∈ Finset.Icc 1 n, g k = 1 := by
  constructor
  · intro heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [darcaisPoly_succ, darcaisPoly_succ, eval_mul, eval_mul, eval_mul, eval_mul, eval_C,
      eval_X, eval_finsetSum, eval_finsetSum] at heq
    have hpos : (0 : A) < algebraMap ℚ A ((m + 1 : ℚ)⁻¹) := by
      simpa using algebraMap_rat_inv_nat_pos (A := A) (Nat.succ_pos m)
    have hfac_pos : 0 < algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * x := mul_pos hpos hx
    have hsum_eq : ∑ k ∈ Finset.Icc 1 (m + 1), g k * (darcaisPoly g (m + 1 - k)).eval x =
        ∑ k ∈ Finset.Icc 1 (m + 1), (darcaisPoly (psiSeq 0 : ℕ → A) (m + 1 - k)).eval x := by
      have h := mul_left_cancel₀ hfac_pos.ne' heq
      simpa [eval_mul, eval_C] using h
    have hsub_le : ∀ k ∈ Finset.Icc 1 (m + 1),
        (darcaisPoly (psiSeq 0 : ℕ → A) (m + 1 - k)).eval x ≤
          (darcaisPoly g (m + 1 - k)).eval x := fun k hk ↦ by
      have hk1 := (Finset.mem_Icc.mp hk).1
      exact darcaisPoly_psiSeq_zero_le (fun i hi ↦ hg i (Finset.Icc_subset_Icc_right (by omega) hi))
        hx
    have hpos_p : ∀ k : ℕ, 0 < (darcaisPoly (psiSeq 0 : ℕ → A) k).eval x := fun _ ↦
      eval_darcaisPoly_pos (fun _ _ ↦ by simp) hx
    have hterm_le : ∀ k ∈ Finset.Icc 1 (m + 1),
        (darcaisPoly (psiSeq 0 : ℕ → A) (m + 1 - k)).eval x ≤
          g k * (darcaisPoly g (m + 1 - k)).eval x := fun k hk ↦
      calc (darcaisPoly (psiSeq 0 : ℕ → A) (m + 1 - k)).eval x
          ≤ (darcaisPoly g (m + 1 - k)).eval x := hsub_le k hk
        _ = 1 * (darcaisPoly g (m + 1 - k)).eval x := (one_mul _).symm
        _ ≤ g k * (darcaisPoly g (m + 1 - k)).eval x :=
            mul_le_mul_of_nonneg_right (hg k hk)
              ((hpos_p (m + 1 - k)).le.trans (hsub_le k hk))
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq.symm
    intro k hk
    have hpos_g : 0 < (darcaisPoly g (m + 1 - k)).eval x :=
      lt_of_lt_of_le (hpos_p (m + 1 - k)) (hsub_le k hk)
    by_contra hgne
    have hgt : 1 < g k := lt_of_le_of_ne (hg k hk) (Ne.symm hgne)
    have hlt : (darcaisPoly (psiSeq 0 : ℕ → A) (m + 1 - k)).eval x <
        g k * (darcaisPoly g (m + 1 - k)).eval x :=
      lt_of_le_of_lt (hsub_le k hk) (by simpa using mul_lt_mul_of_pos_right hgt hpos_g)
    exact hlt.ne (hterm_eq k hk)
  · intro h1
    congr 1
    exact darcaisPoly_congr (fun k hk ↦ by rw [h1 k hk, psiSeq_zero])

/-- Global equality characterization: for `0 < x` and `1 ≤ g k` for all `k ≥ 1`,
`P_n^g(x) = P_n^{ψ₀}(x)` for all `n ≥ 1` if and only if `g k = 1` for all `k ≥ 1`. -/
theorem forall_eval_darcaisPoly_eq_psiSeq_zero_iff {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra ℚ A] {g : ℕ → A} (hg : ∀ k : ℕ, 1 ≤ k → 1 ≤ g k)
    {x : A} (hx : 0 < x) :
    (∀ n : ℕ, 1 ≤ n →
        (darcaisPoly g n).eval x = (darcaisPoly (psiSeq 0 : ℕ → A) n).eval x) ↔
      ∀ k : ℕ, 1 ≤ k → g k = 1 := by
  constructor
  · intro h k hk
    exact (eval_darcaisPoly_eq_psiSeq_zero_iff hk (fun j hj ↦ hg j (Finset.mem_Icc.mp hj).1) hx).mp
      (h k hk) k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  · intro h n hn
    congr 1
    exact darcaisPoly_congr (fun k hk ↦ by rw [h k (Finset.mem_Icc.mp hk).1, psiSeq_zero])

/-- Counterexample showing fixed-`n` equality `P_n^g(x) = P_n^{ψ₀}(x)` does not determine
`g k` for `k > n`: at `n = 1` and `x = 1`, `g(k) = if k = 2 then 2 else 1` satisfies
`1 ≤ g(k)` everywhere and `P_1^g(1) = P_1^{ψ₀}(1)`, yet `g(2) ≠ ψ₀(2)`. -/
theorem eval_darcaisPoly_one_eq_psiSeq_zero_not_global :
    let g : ℕ → ℝ := fun k ↦ if k = 2 then 2 else 1
    (∀ k : ℕ, 1 ≤ k → 1 ≤ g k) ∧
      (darcaisPoly g 1).eval 1 = (darcaisPoly (psiSeq 0 : ℕ → ℝ) 1).eval 1 ∧
      g 2 ≠ psiSeq 0 2 := by
  intro g
  refine ⟨fun k _ ↦ ?_, ?_, ?_⟩
  · dsimp only [g]
    split_ifs <;> norm_num
  · simp [g]
  · norm_num [g]

end PsiZero

/-! ### `P_n^{ψ₁}` and Generalized Laguerre Polynomials -/

section PsiOneLaguerre

private lemma mul_ring_choose_eq_mul_pred {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose (a + 1) (k + 1) = (a + 1) * Ring.choose a k := by
  have h := Ring.choose_smul_choose (a + 1) (show 1 ≤ k + 1 from Nat.succ_le_succ k.zero_le)
  rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right, Nat.add_sub_cancel] at h
  exact h

private lemma genLaguerre_succ_param {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ) :
    genLaguerre K α (n + 1) = genLaguerre K (α + 1) (n + 1) - genLaguerre K (α + 1) n := by
  ext i
  rw [coeff_sub, coeff_genLaguerre, coeff_genLaguerre, coeff_genLaguerre]
  by_cases hi : i ≤ n
  · have hi' : i ≤ n + 1 := hi.trans (Nat.le_succ n)
    rw [ite_eq_left hi', ite_eq_left hi', ite_eq_left hi]
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    have hpas := Ring.choose_succ_succ (α + (n : K) + 1) (n - i)
    have harg1 : (α + 1) + ((n + 1 : ℕ) : K) = (α + (n : K) + 1) + 1 := by push_cast; ring
    have harg2 : α + ((n + 1 : ℕ) : K) = α + (n : K) + 1 := by push_cast; ring
    have harg3 : (α + 1) + (n : K) = α + (n : K) + 1 := by ring
    rw [hsub, harg1, harg2, harg3, hpas]
    ring
  · rcases eq_or_ne i (n + 1) with rfl | hne
    · simp
    · have hi' : ¬ i ≤ n + 1 := by omega
      simp [hi, hi']

private lemma X_mul_derivative_genLaguerre_succ_aux {K : Type*} [Field K] [CharZero K]
    (α : K) (n : ℕ) :
    X * (genLaguerre K α (n + 1)).derivative =
      C ((n : K) + 1) * genLaguerre K α (n + 1) - C ((n : K) + α + 1) * genLaguerre K α n := by
  ext i
  cases i with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_sub, coeff_C_mul, coeff_genLaguerre, Nat.zero_le,
      ↓reduceIte, Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
    have h := mul_ring_choose_eq_mul_pred (α + (n : K)) n
    have harg : α + ((n + 1 : ℕ) : K) = α + (n : K) + 1 := by push_cast; ring
    rw [harg]
    linear_combination -h
  | succ m =>
    rw [coeff_X_mul, coeff_derivative, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_genLaguerre, coeff_genLaguerre]
    by_cases hm : m + 1 ≤ n
    · have hm' : m + 1 ≤ n + 1 := hm.trans (Nat.le_succ n)
      rw [ite_eq_left hm', ite_eq_left hm]
      have hsub : n + 1 - (m + 1) = (n - (m + 1)) + 1 := by omega
      have habs := mul_ring_choose_eq_mul_pred (α + (n : K)) (n - (m + 1))
      have harg : α + ((n + 1 : ℕ) : K) = α + (n : K) + 1 := by push_cast; ring
      have hcast : ((n - (m + 1) : ℕ) : K) + 1 = (n : K) + 1 - ((m : K) + 1) := by
        rw [Nat.cast_sub hm]; push_cast; ring
      have hcomb : ((m : K) + 1) * Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) =
          ((n : K) + 1) * Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) -
            ((n : K) + α + 1) * Ring.choose (α + (n : K)) (n - (m + 1)) := by
        linear_combination Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) * hcast - habs
      rw [harg, hsub]
      calc (-1 : K) ^ (m + 1) * Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) /
            ((m + 1)! : K) * ((m : K) + 1)
          = ((-1 : K) ^ (m + 1) / ((m + 1)! : K)) *
              (((m : K) + 1) * Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1)) := by ring
        _ = ((-1 : K) ^ (m + 1) / ((m + 1)! : K)) *
              (((n : K) + 1) * Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) -
                ((n : K) + α + 1) * Ring.choose (α + (n : K)) (n - (m + 1))) := by rw [hcomb]
        _ = ((n : K) + 1) * ((-1 : K) ^ (m + 1) *
              Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) / ((m + 1)! : K)) -
            ((n : K) + α + 1) * ((-1 : K) ^ (m + 1) *
              Ring.choose (α + (n : K)) (n - (m + 1)) / ((m + 1)! : K)) := by ring
    · rcases eq_or_ne (m + 1) (n + 1) with heq | hne
      · have hmn : m = n := Nat.succ.inj heq
        subst hmn
        simp
        ring
      · have hm' : ¬ m + 1 ≤ n + 1 := by omega
        simp [hm, hm']

/-- Three-term recurrence for generalized Laguerre polynomials in cleared-denominator polynomial
form: `(n + 2) * L_{n+2}^{(α)} = (2n + α + 3 - X) * L_{n+1}^{(α)} - (n + α + 1) * L_n^{(α)}`. -/
theorem genLaguerre_mul_add_two {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ) :
    C ((n : K) + 2) * genLaguerre K α (n + 2) =
      (C (2 * (n : K) + α + 3) - X) * genLaguerre K α (n + 1) -
        C ((n : K) + α + 1) * genLaguerre K α n := by
  have hd : (genLaguerre K α (n + 2)).derivative =
      (genLaguerre K α (n + 1)).derivative - genLaguerre K α (n + 1) := by
    rw [derivative_genLaguerre_succ, derivative_genLaguerre_succ, genLaguerre_succ_param α n]
    ring
  have hXd := congrArg (X * ·) hd
  rw [mul_sub] at hXd
  have h1 := X_mul_derivative_genLaguerre_succ_aux α (n + 1)
  have h0 := X_mul_derivative_genLaguerre_succ_aux α n
  simp only [Nat.cast_add, Nat.cast_one] at h1
  linear_combination (norm := (simp only [map_add, map_mul, map_ofNat, map_one]; ring_nf))
    hXd - h1 + h0

/-- Evaluation form of the three-term recurrence for generalized Laguerre polynomials. -/
theorem eval_genLaguerre_mul_add_two {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ) (x : K) :
    ((n : K) + 2) * (genLaguerre K α (n + 2)).eval x =
      (2 * (n : K) + α + 3 - x) * (genLaguerre K α (n + 1)).eval x -
        ((n : K) + α + 1) * (genLaguerre K α n).eval x := by
  have h := congrArg (eval x) (genLaguerre_mul_add_two α n)
  simpa only [eval_sub, eval_mul, eval_C, eval_X] using h

/-- Shifted three-term recurrence for `2 ≤ n`:
`n * L_n^{(α)} = (2n + α - 1 - X) * L_{n-1}^{(α)} - (n + α - 1) * L_{n-2}^{(α)}`. -/
theorem genLaguerre_mul_of_two_le {K : Type*} [Field K] [CharZero K] (α : K) {n : ℕ}
    (hn : 2 ≤ n) :
    C (n : K) * genLaguerre K α n =
      (C (2 * (n : K) + α - 1) - X) * genLaguerre K α (n - 1) -
        C ((n : K) + α - 1) * genLaguerre K α (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := genLaguerre_mul_add_two α m
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, Nat.cast_add,
    Nat.cast_ofNat] at h ⊢
  convert h using 3 <;> ring_nf

/-- Shifted evaluation three-term recurrence for `2 ≤ n`. -/
theorem eval_genLaguerre_mul_of_two_le {K : Type*} [Field K] [CharZero K] (α : K) {n : ℕ}
    (hn : 2 ≤ n) (x : K) :
    (n : K) * (genLaguerre K α n).eval x =
      (2 * (n : K) + α - 1 - x) * (genLaguerre K α (n - 1)).eval x -
        ((n : K) + α - 1) * (genLaguerre K α (n - 2)).eval x := by
  have h := congrArg (eval x) (genLaguerre_mul_of_two_le α hn)
  simpa only [eval_sub, eval_mul, eval_C, eval_X] using h

private lemma eq_of_derivative_eq_of_coeff_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    {p q : A[X]} (hd : p.derivative = q.derivative) (h0 : p.coeff 0 = q.coeff 0) : p = q := by
  ext k
  cases k with
  | zero => exact h0
  | succ m =>
    have hcoeff := congrArg (fun r : A[X] ↦ r.coeff m) hd
    simp only [coeff_derivative] at hcoeff
    have hmul := congrArg (algebraMap ℚ A (((m + 1 : ℕ) : ℚ)⁻¹) * ·) hcoeff
    have hrat : ((m + 1 : ℕ) : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    have hinv : algebraMap ℚ A (((m + 1 : ℕ) : ℚ)⁻¹) * ((m : A) + 1) = 1 := by
      have hmap := congrArg (algebraMap ℚ A) hrat
      simpa using hmap
    have hmul' : (algebraMap ℚ A (((m + 1 : ℕ) : ℚ)⁻¹) * ((m : A) + 1)) * p.coeff (m + 1) =
        (algebraMap ℚ A (((m + 1 : ℕ) : ℚ)⁻¹) * ((m : A) + 1)) * q.coeff (m + 1) := by
      linear_combination hmul
    rwa [hinv, one_mul, one_mul] at hmul'

private noncomputable def psiOneTarget {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) : A[X] :=
  if n = 0 then 1
  else ∑ k ∈ Finset.Icc 1 n,
    C (algebraMap ℚ A ((k ! : ℚ)⁻¹ * ((n - 1).choose (k - 1) : ℚ))) * X ^ k

private lemma psiOneTarget_zero {A : Type*} [CommRing A] [Algebra ℚ A] :
    psiOneTarget (A := A) 0 = 1 := rfl

private lemma psiOneTarget_succ {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) :
    psiOneTarget (A := A) (n + 1) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        C (algebraMap ℚ A ((k ! : ℚ)⁻¹ * (n.choose (k - 1) : ℚ))) * X ^ k := by
  rw [psiOneTarget, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]

private lemma derivative_psiOneTarget_succ {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) :
    (psiOneTarget (A := A) (n + 1)).derivative =
      ∑ m ∈ Finset.range (n + 1), psiOneTarget (A := A) m := by
  have hL : (psiOneTarget (A := A) (n + 1)).derivative =
      ∑ j ∈ Finset.range (n + 1),
        C (algebraMap ℚ A ((j ! : ℚ)⁻¹ * (n.choose j : ℚ))) * X ^ j := by
    rw [psiOneTarget_succ, derivative_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := (Finset.mem_Icc.mp hk₁).1
      have h2 := (Finset.mem_Icc.mp hk₂).1
      omega
    · intro j hj
      have hjn := Finset.mem_range.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩, by omega⟩
    · intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
        ← map_natCast (algebraMap ℚ A), ← mul_assoc, ← C_mul, ← map_mul]
      have hrat : (k ! : ℚ)⁻¹ * (n.choose (k - 1) : ℚ) * (k : ℚ) =
          (((k - 1)! : ℚ)⁻¹ * (n.choose (k - 1) : ℚ)) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hj1]
      rw [hrat]
  rw [hL]
  cases n with
  | zero =>
    simp only [show 0 + 1 = 1 by rfl, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one,
      inv_one, Nat.choose_zero_right, mul_one, map_one, pow_zero, psiOneTarget_zero]
  | succ r =>
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ']
    rw [psiOneTarget_zero]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, Nat.choose_zero_right, mul_one,
      map_one, pow_zero, add_left_inj]
    have hL' : ∑ j ∈ Finset.range (r + 1),
        C (algebraMap ℚ A (((j + 1)! : ℚ)⁻¹ * ((r + 1).choose (j + 1) : ℚ))) * X ^ (j + 1) =
        ∑ k ∈ Finset.Icc 1 (r + 1),
          C (algebraMap ℚ A ((k ! : ℚ)⁻¹ * ((r + 1).choose k : ℚ))) * X ^ k := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩
      · intro j₁ _ j₂ _ h; omega
      · intro k hk
        obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    have hR' : ∑ m ∈ Finset.range (r + 1), psiOneTarget (A := A) (m + 1) =
        ∑ m ∈ Finset.Icc 1 (r + 1), ∑ k ∈ Finset.Icc 1 (r + 1),
          if k ≤ m then
            C (algebraMap ℚ A ((k ! : ℚ)⁻¹ * ((m - 1).choose (k - 1) : ℚ))) * X ^ k
          else 0 := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Finset.mem_range.mp hm⟩
      · intro m₁ _ m₂ _ h; omega
      · intro m hm
        obtain ⟨hm1, hmr⟩ := Finset.mem_Icc.mp hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm
        have hmr := Finset.mem_range.mp hm
        rw [psiOneTarget_succ, Nat.add_sub_cancel, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun k _ ↦ rfl
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
    rw [hL', hR', Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hfilter : Finset.filter (fun m ↦ k ≤ m) (Finset.Icc 1 (r + 1)) =
        Finset.Icc k (r + 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilter]
    have hhockey : ∑ m ∈ Finset.Icc k (r + 1), ((m - 1).choose (k - 1) : ℚ) =
        ((r + 1).choose k : ℚ) := by
      have hnat : ∑ m ∈ Finset.Icc k (r + 1), (m - 1).choose (k - 1) = (r + 1).choose k := by
        have hbij : ∑ m ∈ Finset.Icc k (r + 1), (m - 1).choose (k - 1) =
            ∑ i ∈ Finset.Icc (k - 1) r, i.choose (k - 1) := by
          refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
          · intro m hm
            obtain ⟨hkm, hmr⟩ := Finset.mem_Icc.mp hm
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro m₁ hm₁ m₂ hm₂ h
            have h1 := (Finset.mem_Icc.mp hm₁).1
            have h2 := (Finset.mem_Icc.mp hm₂).1
            omega
          · intro i hi
            obtain ⟨hki, hir⟩ := Finset.mem_Icc.mp hi
            exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m _; rfl
        rw [hbij, Nat.sum_Icc_choose, show k - 1 + 1 = k by omega]
      exact_mod_cast hnat
    rw [← map_sum C, ← map_sum (algebraMap ℚ A), ← Finset.mul_sum, hhockey]

private lemma darcaisPoly_psiSeq_one_eq_target {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) :
    darcaisPoly (psiSeq 1 : ℕ → A) n = psiOneTarget n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [psiOneTarget_zero]
    | succ m =>
      refine eq_of_derivative_eq_of_coeff_zero ?_ ?_
      · rw [derivative_darcaisPoly, derivative_psiOneTarget_succ]
        have hL : ∑ j ∈ Finset.Icc 1 (m + 1),
            C (algebraMap ℚ A ((j : ℚ)⁻¹) * (psiSeq 1 j : A)) *
              darcaisPoly (psiSeq 1 : ℕ → A) (m + 1 - j) =
            ∑ r ∈ Finset.range (m + 1), darcaisPoly (psiSeq 1 : ℕ → A) r := by
          refine Finset.sum_bij (fun j _ ↦ m + 1 - j) ?_ ?_ ?_ ?_
          · intro j hj
            have hj1 := (Finset.mem_Icc.mp hj).1
            exact Finset.mem_range.mpr (by omega)
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := (Finset.mem_Icc.mp hj₁).2
            have h2 := (Finset.mem_Icc.mp hj₂).2
            omega
          · intro r hr
            have hrm := Finset.mem_range.mp hr
            exact ⟨m + 1 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj
            have hj1 := (Finset.mem_Icc.mp hj).1
            have hmul : algebraMap ℚ A ((j : ℚ)⁻¹) * (psiSeq 1 j : A) = 1 := by
              rw [psiSeq_one, ← map_natCast (algebraMap ℚ A), ← map_mul,
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one]
            rw [hmul, map_one, one_mul]
        rw [hL]
        exact Finset.sum_congr rfl fun r hr ↦ ih r (Finset.mem_range.mp hr)
      · rw [coeff_darcaisPoly_zero_of_pos _ (Nat.succ_pos m), psiOneTarget_succ, finsetSum_coeff]
        refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- Explicit binomial-factorial polynomial expansion of `P_n^{ψ₁}(X)` for `1 ≤ n`. -/
theorem darcaisPoly_psiSeq_one_eq_sum {A : Type*} [CommRing A] [Algebra ℚ A] {n : ℕ}
    (hn : 1 ≤ n) :
    darcaisPoly (psiSeq 1 : ℕ → A) n =
      ∑ k ∈ Finset.Icc 1 n,
        C (algebraMap ℚ A ((k ! : ℚ)⁻¹ * ((n - 1).choose (k - 1) : ℚ))) * X ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [darcaisPoly_psiSeq_one_eq_target, psiOneTarget_succ, Nat.add_sub_cancel]

/-- Evaluation form of `P_n^{ψ₁}(x)` for `1 ≤ n`. -/
theorem eval_darcaisPoly_psiSeq_one_eq_sum {A : Type*} [CommRing A] [Algebra ℚ A] {n : ℕ}
    (hn : 1 ≤ n) (x : A) :
    (darcaisPoly (psiSeq 1 : ℕ → A) n).eval x =
      ∑ k ∈ Finset.Icc 1 n,
        algebraMap ℚ A ((k ! : ℚ)⁻¹ * ((n - 1).choose (k - 1) : ℚ)) * x ^ k := by
  rw [darcaisPoly_psiSeq_one_eq_sum hn, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]

/-- Explicit representation of `P_n^{ψ₁}(X)` via `Polynomial.genLaguerre K 1 (n - 1)` for `1 ≤ n`
over any characteristic-zero field `K`:
`P_n^{ψ₁}(X) = n⁻¹ * X * L_{n-1}^{(1)}(-X)`. -/
theorem darcaisPoly_psiSeq_one_eq_genLaguerre {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    darcaisPoly (psiSeq 1 : ℕ → K) n =
      C ((n : K)⁻¹) * X * (genLaguerre K 1 (n - 1)).comp (-X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [darcaisPoly_psiSeq_one_eq_sum hn, Nat.add_sub_cancel, genLaguerre_def, Polynomial.sum_comp,
    Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    have h1 := (Finset.mem_Icc.mp hk₁).1
    have h2 := (Finset.mem_Icc.mp hk₂).1
    omega
  · intro j hj
    have hjm := Finset.mem_range.mp hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩, by omega⟩
  · intro k hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    rw [mul_comp, C_comp, pow_comp, X_comp, neg_pow (X : K[X]) (k - 1)]
    have hsq : (-1 : K) ^ (k - 1) * (-1 : K) ^ (k - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hchoose : Ring.choose ((1 : K) + m) (m - (k - 1)) = ((m + 1).choose k : K) := by
      rw [show (1 : K) + m = ((m + 1 : ℕ) : K) by push_cast; ring, Ring.choose_natCast,
        ← Nat.choose_symm (by omega : m - (k - 1) ≤ m + 1),
        show m + 1 - (m - (k - 1)) = k by omega]
    have hrat_id : (((k ! : ℚ)⁻¹ * (m.choose (k - 1) : ℚ))) =
        ((m + 1 : ℚ)⁻¹ * ((m + 1).choose k : ℚ) / ((k - 1)! : ℚ)) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [Nat.add_sub_cancel]
      have hnat : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq m j
      have hq : ((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ) =
          ((m + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
      have hjf : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast at hq ⊢
      field_simp [hm1, hj1, hjf]
      linear_combination hq
    have hK_id : algebraMap ℚ K ((k ! : ℚ)⁻¹ * (m.choose (k - 1) : ℚ)) =
        (((m + 1 : ℕ) : K)⁻¹ * ((m + 1).choose k : K) / ((k - 1)! : K)) := by
      rw [hrat_id]
      simp [map_div₀, map_mul, map_inv₀]
    rw [hK_id, hchoose, show X ^ k = X * X ^ (k - 1) by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [Nat.add_sub_cancel, pow_succ']]
    have hneg : ((-1 : K[X]) ^ (k - 1)) = C ((-1 : K) ^ (k - 1)) := by
      rw [← map_one C, ← map_neg, ← map_pow]
    rw [hneg]
    have hcoeff : ((-1 : K) ^ (k - 1) * ((m + 1).choose k : K) / ((k - 1)! : K)) *
          (-1 : K) ^ (k - 1) =
        ((m + 1).choose k : K) / ((k - 1)! : K) := by
      calc ((-1 : K) ^ (k - 1) * ((m + 1).choose k : K) / ((k - 1)! : K)) * (-1 : K) ^ (k - 1)
          = ((-1 : K) ^ (k - 1) * (-1 : K) ^ (k - 1)) *
              (((m + 1).choose k : K) / ((k - 1)! : K)) := by ring
        _ = ((m + 1).choose k : K) / ((k - 1)! : K) := by rw [hsq, one_mul]
    rw [← mul_assoc (C ((-1 : K) ^ (k - 1) * ((m + 1).choose k : K) / ((k - 1)! : K))),
      ← C_mul, hcoeff]
    simp only [div_eq_mul_inv, map_mul]
    ring

/-- Evaluation form of the Laguerre representation of `P_n^{ψ₁}(x)` for `1 ≤ n`:
`P_n^{ψ₁}(x) = (x / n) * L_{n-1}^{(1)}(-x)`. -/
theorem eval_darcaisPoly_psiSeq_one_eq_genLaguerre {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (x : K) :
    (darcaisPoly (psiSeq 1 : ℕ → K) n).eval x =
      (x / (n : K)) * (genLaguerre K 1 (n - 1)).eval (-x) := by
  rw [darcaisPoly_psiSeq_one_eq_genLaguerre hn, eval_mul, eval_mul, eval_C, eval_X, eval_comp,
    eval_neg, eval_X, div_eq_inv_mul]

end PsiOneLaguerre

end Papers.«arxiv_2607_11568»
