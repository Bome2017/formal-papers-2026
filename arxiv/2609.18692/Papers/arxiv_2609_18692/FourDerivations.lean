module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Papers.arxiv_2609_18692.FormalIntegration
public import Papers.arxiv_2609_18692.Operators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Four Derivations and Strang Closed-Loop Identity

This module formalizes Section 4.1 (`prop:triangularity` and `lem:strang-identity`) of Antoine
Vinciguerra, *An Operator Approach to Register Programs for Catalytic Computing*
(`arXiv:2609.18692`).

## Main definitions

* `Papers.arxiv_2609_18692.monicStatePoly`: the monic degree-`a` state polynomial
  `P(u) = u^a + y_1 u^{a-1} + ⋯ + y_a` encoding `a = r - 1` work registers.
* `Papers.arxiv_2609_18692.B_deriv`, `L_deriv`, `A_deriv`, `D_deriv`, `Ahalf_deriv`,
  `negD_deriv`: the derivations defined by `B(P) = -P'(u)`, `L(P) = a u^{a-1}`, `A = L - 2B`,
  `D = L - B`.
* `Papers.arxiv_2609_18692.expDerivMvEnd`: the `K[X]`-algebra endomorphism `exp(x δ)` on
  `MvPolynomial (Fin a) K[X]`.

## Main results

* `Papers.arxiv_2609_18692.prop_triangularity` (**Proposition 4.1** / `prop:triangularity`).
* `Papers.arxiv_2609_18692.strang_identity` (**Lemma 4.2** / `lem:strang-identity`).

Shared polynomial-coefficient helpers `poly_coeff_sum` and `poly_ext` are also exported here for
the downstream centered-coordinate and transgression modules.
-/

namespace Papers.arxiv_2609_18692

open scoped BigOperators Polynomial

public section FourDerivations

variable (K : Type*) [Field K] [CharZero K]

omit [CharZero K] in
/-- Coefficient of a finite sum of polynomials. -/
theorem poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

omit [CharZero K] in
/-- Coefficientwise extensionality for `Polynomial R`. -/
theorem poly_ext {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

/-! ### Monic state polynomial and the four derivations (Section 4.1) -/

/-- The monic degree-`a` polynomial `P(u) = u^a + ∑_{j : Fin a} y_j u^{a - 1 - j}` encoding
`a = r - 1` work registers (`y_j` corresponds to `y_{j+1}` in the paper's 1-based indexing). -/
noncomputable def monicStatePoly (a : ℕ) : Polynomial (MvPolynomial (Fin a) K) :=
  Polynomial.X ^ a +
    ∑ j : Fin a, Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1)

omit [CharZero K] in
theorem coeff_monicStatePoly_of_lt (a k : ℕ) (hk : k < a) :
    (monicStatePoly K a).coeff k = MvPolynomial.X ⟨a - 1 - k, by omega⟩ := by
  classical
  unfold monicStatePoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
    show (if k = a then (1 : MvPolynomial (Fin a) K) else 0) = 0 by simp [show k ≠ a by omega],
    zero_add, poly_coeff_sum]
  rw [Finset.sum_eq_single (⟨a - 1 - k, by omega⟩ : Fin a)]
  · rw [Polynomial.coeff_C_mul_X_pow]
    have hEq : a - 1 - (a - 1 - k) = k := by omega
    simp [hEq]
  · intro j _ hj
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : k ≠ a - 1 - j.1 := by
      intro heq; apply hj; ext; dsimp; omega
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [CharZero K] in
theorem coeff_monicStatePoly_self (a : ℕ) :
    (monicStatePoly K a).coeff a = 1 := by
  unfold monicStatePoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
    show (if a = a then (1 : MvPolynomial (Fin a) K) else 0) = 1 by simp, poly_coeff_sum]
  have h0 : ∑ j : Fin a, (Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin a) K) *
      Polynomial.X ^ (a - 1 - j.1)).coeff a = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [show a ≠ a - 1 - j.1 by omega]
  rw [h0, add_zero]

omit [CharZero K] in
theorem coeff_monicStatePoly_of_gt (a k : ℕ) (hk : a < k) :
    (monicStatePoly K a).coeff k = 0 := by
  unfold monicStatePoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
    show (if k = a then (1 : MvPolynomial (Fin a) K) else 0) = 0 by simp [show k ≠ a by omega],
    zero_add, poly_coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  simp [show k ≠ a - 1 - j.1 by omega]

omit [CharZero K] in
theorem coeff_monicStatePoly_sub (a : ℕ) (j : Fin a) :
    (monicStatePoly K a).coeff (a - 1 - j.1) = MvPolynomial.X j := by
  rw [coeff_monicStatePoly_of_lt K a (a - 1 - j.1) (by omega)]
  congr 1; ext; dsimp; omega

/-- The derivation `B` on `K[y_1, …, y_a]` defined by `B(P) = -P'(u)`, i.e.
`B(y_1) = -a` and `B(y_{k+1}) = -(a - k) y_k` (in 0-indexed coordinates: `B(X 0) = -a`,
`B(X (k+1)) = -(a - (k+1)) X k`). -/
noncomputable def B_deriv (a : ℕ) :
    Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
  MvPolynomial.mkDerivation K fun j : Fin a =>
    match h : j.1 with
    | 0 => MvPolynomial.C (-(a : K))
    | k + 1 => MvPolynomial.C (-((a - (k + 1) : ℕ) : K)) * MvPolynomial.X ⟨k, by omega⟩

/-- The derivation `L` on `K[y_1, …, y_a]` defined by `L(P) = a u^{a-1}`, i.e.
`L(y_1) = a` and `L(y_j) = 0` for `j ≥ 2`. -/
noncomputable def L_deriv (a : ℕ) :
    Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
  MvPolynomial.mkDerivation K fun j : Fin a =>
    if j.1 = 0 then MvPolynomial.C (a : K) else 0

/-- `A = L - 2 B`. -/
noncomputable def A_deriv (a : ℕ) :
    Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
  L_deriv K a - (2 : K) • B_deriv K a

/-- `D = L - B`. -/
noncomputable def D_deriv (a : ℕ) :
    Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
  L_deriv K a - B_deriv K a

/-- `A / 2 = (1 / 2) • A`. -/
noncomputable def Ahalf_deriv (a : ℕ) :
    Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
  ((2 : K)⁻¹) • A_deriv K a

/-- `-D`. -/
noncomputable def negD_deriv (a : ℕ) :
    Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
  -D_deriv K a

omit [CharZero K] in
@[simp] theorem B_deriv_X_zero {a : ℕ} (ha : 0 < a) :
    B_deriv K a (MvPolynomial.X ⟨0, ha⟩) = MvPolynomial.C (-(a : K)) := by
  simp [B_deriv]

omit [CharZero K] in
theorem B_deriv_X_succ {a k : ℕ} (hk : k + 1 < a) :
    B_deriv K a (MvPolynomial.X ⟨k + 1, hk⟩) =
      MvPolynomial.C (-((a - (k + 1) : ℕ) : K)) * MvPolynomial.X ⟨k, by omega⟩ := by
  simp [B_deriv]

omit [CharZero K] in
@[simp] theorem L_deriv_X_zero {a : ℕ} (ha : 0 < a) :
    L_deriv K a (MvPolynomial.X ⟨0, ha⟩) = MvPolynomial.C (a : K) := by
  simp [L_deriv]

omit [CharZero K] in
theorem L_deriv_X_of_ne_zero {a : ℕ} {j : Fin a} (hj : j.1 ≠ 0) :
    L_deriv K a (MvPolynomial.X j) = 0 := by
  simp [L_deriv, hj]

omit [CharZero K] in
theorem B_deriv_strictlyTriangular (a : ℕ) : IsStrictlyTriangular (B_deriv K a) := by
  intro j i hi
  cases hj : j.1 with
  | zero =>
    have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj', B_deriv_X_zero, MvPolynomial.vars_C] at hi
    simp at hi
  | succ k =>
    have hj' : j = ⟨k + 1, by omega⟩ := Fin.ext hj
    rw [hj', B_deriv_X_succ] at hi
    have hsub := Finset.mem_of_subset (MvPolynomial.vars_mul _ _) hi
    rw [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X] at hsub
    have hEq : i = ⟨k, by omega⟩ := Finset.mem_singleton.mp hsub
    rw [hEq]; dsimp; omega

omit [CharZero K] in
theorem L_deriv_strictlyTriangular (a : ℕ) : IsStrictlyTriangular (L_deriv K a) := by
  intro j i hi
  by_cases hj : j.1 = 0
  · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj', L_deriv_X_zero, MvPolynomial.vars_C] at hi; simp at hi
  · rw [L_deriv_X_of_ne_zero K hj, MvPolynomial.vars_0] at hi; simp at hi

omit [CharZero K] in
private theorem isStrictlyTriangular_sub {a : ℕ}
    {δ₁ δ₂ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K)}
    (h1 : IsStrictlyTriangular δ₁) (h2 : IsStrictlyTriangular δ₂) :
    IsStrictlyTriangular (δ₁ - δ₂) := by
  intro j i hi
  have hsub : (δ₁ - δ₂) (MvPolynomial.X j) =
      δ₁ (MvPolynomial.X j) + -(δ₂ (MvPolynomial.X j)) := sub_eq_add_neg _ _
  rw [hsub] at hi
  have hm := Finset.mem_of_subset (MvPolynomial.vars_add_subset _ _) hi
  rcases Finset.mem_union.mp hm with h | h
  · exact h1 j i h
  · rw [MvPolynomial.vars_neg] at h
    exact h2 j i h

omit [CharZero K] in
private theorem isStrictlyTriangular_smul {a : ℕ} (c : K)
    {δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K)}
    (h : IsStrictlyTriangular δ) : IsStrictlyTriangular (c • δ) := by
  intro j i hi
  have hs : (c • δ) (MvPolynomial.X j) = MvPolynomial.C c * δ (MvPolynomial.X j) := by
    change c • δ (MvPolynomial.X j) = _
    rw [MvPolynomial.smul_eq_C_mul]
  rw [hs] at hi
  have hm := Finset.mem_of_subset (MvPolynomial.vars_mul _ _) hi
  rw [MvPolynomial.vars_C, Finset.empty_union] at hm
  exact h j i hm

omit [CharZero K] in
private theorem isStrictlyTriangular_neg {a : ℕ}
    {δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K)}
    (h : IsStrictlyTriangular δ) : IsStrictlyTriangular (-δ) := by
  have : -δ = (-1 : K) • δ := by ext x; simp
  rw [this]; exact isStrictlyTriangular_smul K (-1) h

omit [CharZero K] in
theorem A_deriv_strictlyTriangular (a : ℕ) : IsStrictlyTriangular (A_deriv K a) :=
  isStrictlyTriangular_sub K (L_deriv_strictlyTriangular K a)
    (isStrictlyTriangular_smul K 2 (B_deriv_strictlyTriangular K a))

omit [CharZero K] in
theorem D_deriv_strictlyTriangular (a : ℕ) : IsStrictlyTriangular (D_deriv K a) :=
  isStrictlyTriangular_sub K (L_deriv_strictlyTriangular K a) (B_deriv_strictlyTriangular K a)

omit [CharZero K] in
theorem Ahalf_deriv_strictlyTriangular (a : ℕ) : IsStrictlyTriangular (Ahalf_deriv K a) :=
  isStrictlyTriangular_smul K (2 : K)⁻¹ (A_deriv_strictlyTriangular K a)

omit [CharZero K] in
theorem negD_deriv_strictlyTriangular (a : ℕ) : IsStrictlyTriangular (negD_deriv K a) :=
  isStrictlyTriangular_neg K (D_deriv_strictlyTriangular K a)

omit [CharZero K] in
theorem B_deriv_locallyNilpotent (a : ℕ) : IsLocallyNilpotent (B_deriv K a) :=
  isLocallyNilpotent_of_strictlyTriangular (B_deriv_strictlyTriangular K a)

omit [CharZero K] in
theorem A_deriv_locallyNilpotent (a : ℕ) : IsLocallyNilpotent (A_deriv K a) :=
  isLocallyNilpotent_of_strictlyTriangular (A_deriv_strictlyTriangular K a)

omit [CharZero K] in
theorem Ahalf_deriv_locallyNilpotent (a : ℕ) : IsLocallyNilpotent (Ahalf_deriv K a) :=
  isLocallyNilpotent_of_strictlyTriangular (Ahalf_deriv_strictlyTriangular K a)

omit [CharZero K] in
theorem D_deriv_locallyNilpotent (a : ℕ) : IsLocallyNilpotent (D_deriv K a) :=
  isLocallyNilpotent_of_strictlyTriangular (D_deriv_strictlyTriangular K a)

omit [CharZero K] in
theorem negD_deriv_locallyNilpotent (a : ℕ) : IsLocallyNilpotent (negD_deriv K a) :=
  isLocallyNilpotent_of_strictlyTriangular (negD_deriv_strictlyTriangular K a)

/-- **Proposition 4.1** (`prop:triangularity` of `arXiv:2609.18692`):
for `a = r - 1 ≥ 2`, the derivations `B`, `A/2`, and `-D` are strictly triangular and locally
nilpotent, and their evaluations on `y_1` (`X 0`) are the nonzero constants `-a`, `3a/2`, and
`-2a`. -/
theorem prop_triangularity {a : ℕ} (ha : 2 ≤ a) :
    IsStrictlyTriangular (B_deriv K a) ∧ IsLocallyNilpotent (B_deriv K a) ∧
    IsStrictlyTriangular (Ahalf_deriv K a) ∧ IsLocallyNilpotent (Ahalf_deriv K a) ∧
    IsStrictlyTriangular (negD_deriv K a) ∧ IsLocallyNilpotent (negD_deriv K a) ∧
    B_deriv K a (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.C (-(a : K)) ∧
    Ahalf_deriv K a (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.C (3 * (a : K) / 2) ∧
    negD_deriv K a (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.C (-2 * (a : K)) ∧
    (-(a : K) ≠ 0) ∧ (3 * (a : K) / 2 ≠ 0) ∧ (-2 * (a : K) ≠ 0) := by
  have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨B_deriv_strictlyTriangular K a, B_deriv_locallyNilpotent K a,
    Ahalf_deriv_strictlyTriangular K a, Ahalf_deriv_locallyNilpotent K a,
    negD_deriv_strictlyTriangular K a, negD_deriv_locallyNilpotent K a,
    B_deriv_X_zero K (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · change ((2 : K)⁻¹) • (L_deriv K a (MvPolynomial.X ⟨0, by omega⟩) -
      (2 : K) • B_deriv K a (MvPolynomial.X ⟨0, by omega⟩)) = _
    rw [L_deriv_X_zero, B_deriv_X_zero, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      ← map_mul, ← map_sub, ← map_mul]
    congr 1; ring
  · change -(L_deriv K a (MvPolynomial.X ⟨0, by omega⟩) -
      B_deriv K a (MvPolynomial.X ⟨0, by omega⟩)) = _
    rw [L_deriv_X_zero, B_deriv_X_zero, ← map_sub, ← map_neg]
    congr 1; ring
  · exact neg_ne_zero.mpr ha0
  · have h3 : (3 : K) ≠ 0 := by norm_num
    have h2 : (2 : K) ≠ 0 := by norm_num
    exact div_ne_zero (mul_ne_zero h3 ha0) h2
  · have hm2 : (-2 : K) ≠ 0 := by norm_num
    exact mul_ne_zero hm2 ha0

/-! ### Action of `B, L, A/2, D` on `monicStatePoly` and Taylor's formula -/

omit [CharZero K] in
theorem B_deriv_monicStatePoly (a : ℕ) :
    polyMapAdd (B_deriv K a).toAddMonoidHom (monicStatePoly K a) =
      -(monicStatePoly K a).derivative := by
  refine poly_ext fun k => ?_
  rw [coeff_polyMapAdd, Polynomial.coeff_neg, Polynomial.coeff_derivative]
  by_cases hlt : k < a
  · rw [coeff_monicStatePoly_of_lt K a k hlt]
    by_cases htop : k + 1 = a
    · have h0 : a - 1 - k = 0 := by omega
      have hX : (⟨a - 1 - k, by omega⟩ : Fin a) = ⟨0, by omega⟩ := Fin.ext h0
      change B_deriv K a (MvPolynomial.X ⟨a - 1 - k, by omega⟩) = _
      rw [hX, B_deriv_X_zero, htop, coeff_monicStatePoly_self, one_mul, map_neg, ← htop]
      push_cast; simp
    · have hlt' : k + 1 < a := by omega
      rw [coeff_monicStatePoly_of_lt K a (k + 1) hlt']
      have hidx : (⟨a - 1 - k, by omega⟩ : Fin a) = ⟨(a - 2 - k) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      change B_deriv K a (MvPolynomial.X ⟨a - 1 - k, by omega⟩) = _
      rw [hidx, B_deriv_X_succ]
      have hsub : a - (a - 2 - k + 1) = k + 1 := by omega
      have hidx2 : (⟨a - 2 - k, by omega⟩ : Fin a) = ⟨a - 1 - (k + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsub, hidx2, map_neg, neg_mul]
      simp [mul_comm]
  · by_cases heq : k = a
    · rw [heq, coeff_monicStatePoly_self, coeff_monicStatePoly_of_gt K a (a + 1) (by omega)]
      change B_deriv K a 1 = _
      rw [(B_deriv K a).map_one_eq_zero]; simp
    · rw [coeff_monicStatePoly_of_gt K a k (by omega),
        coeff_monicStatePoly_of_gt K a (k + 1) (by omega)]
      simp

omit [CharZero K] in
theorem L_deriv_monicStatePoly {a : ℕ} (ha : 1 ≤ a) :
    polyMapAdd (L_deriv K a).toAddMonoidHom (monicStatePoly K a) =
      Polynomial.C (MvPolynomial.C (a : K)) * Polynomial.X ^ (a - 1) := by
  refine poly_ext fun k => ?_
  rw [coeff_polyMapAdd, Polynomial.coeff_C_mul_X_pow]
  by_cases hlt : k < a
  · rw [coeff_monicStatePoly_of_lt K a k hlt]
    by_cases hk : k = a - 1
    · have hX : (⟨a - 1 - k, by omega⟩ : Fin a) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      change L_deriv K a (MvPolynomial.X ⟨a - 1 - k, by omega⟩) = _
      rw [hX, L_deriv_X_zero, hk]
      simp
    · rw [show (if k = a - 1 then MvPolynomial.C (a : K) else 0) = 0 by simp [hk]]
      change L_deriv K a (MvPolynomial.X ⟨a - 1 - k, by omega⟩) = 0
      exact L_deriv_X_of_ne_zero K (by dsimp; omega)
  · rw [show (if k = a - 1 then MvPolynomial.C (a : K) else 0) = 0 by
      simp [show k ≠ a - 1 by omega]]
    by_cases heq : k = a
    · rw [heq, coeff_monicStatePoly_self]
      exact (L_deriv K a).map_one_eq_zero
    · rw [coeff_monicStatePoly_of_gt K a k (by omega)]
      exact map_zero (L_deriv K a).toAddMonoidHom

omit [CharZero K] in
theorem polyMapAdd_smul_deriv {A : Type*} [CommRing A] [Algebra K A] (c : K)
    (δ : Derivation K A A) (p : Polynomial A) :
    polyMapAdd (c • δ).toAddMonoidHom p =
      Polynomial.C (algebraMap K A c) * polyMapAdd δ.toAddMonoidHom p := by
  refine poly_ext fun n => ?_
  rw [coeff_polyMapAdd, Polynomial.coeff_C_mul, coeff_polyMapAdd]
  change (c • δ) (p.coeff n) = algebraMap K A c * δ (p.coeff n)
  rw [smul_apply, Algebra.smul_def]

theorem Ahalf_deriv_monicStatePoly {a : ℕ} (ha : 1 ≤ a) :
    polyMapAdd (Ahalf_deriv K a).toAddMonoidHom (monicStatePoly K a) =
      (monicStatePoly K a).derivative +
        Polynomial.C (MvPolynomial.C ((2 : K)⁻¹)) * (Polynomial.X ^ a).derivative := by
  have hA : Ahalf_deriv K a = ((2 : K)⁻¹) • L_deriv K a - B_deriv K a := by
    apply Derivation.ext; intro x
    change (2 : K)⁻¹ • (L_deriv K a x - (2 : K) • B_deriv K a x) =
      (2 : K)⁻¹ • L_deriv K a x - B_deriv K a x
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := K)), one_smul]
  rw [hA]
  have hsub : polyMapAdd (((2 : K)⁻¹) • L_deriv K a - B_deriv K a).toAddMonoidHom
      (monicStatePoly K a) =
      polyMapAdd (((2 : K)⁻¹) • L_deriv K a).toAddMonoidHom (monicStatePoly K a) -
      polyMapAdd (B_deriv K a).toAddMonoidHom (monicStatePoly K a) := by
    refine poly_ext fun n => ?_; simp [coeff_polyMapAdd]
  rw [hsub, polyMapAdd_smul_deriv, L_deriv_monicStatePoly K ha, B_deriv_monicStatePoly K a,
    Polynomial.derivative_X_pow]
  change Polynomial.C (MvPolynomial.C (2 : K)⁻¹) *
      (Polynomial.C (MvPolynomial.C (a : K)) * Polynomial.X ^ (a - 1)) -
      -(monicStatePoly K a).derivative =
    (monicStatePoly K a).derivative +
      Polynomial.C (MvPolynomial.C (2 : K)⁻¹) * (Polynomial.C (a : MvPolynomial (Fin a) K) *
        Polynomial.X ^ (a - 1))
  rw [show (a : MvPolynomial (Fin a) K) = MvPolynomial.C (a : K) by simp]
  ring

omit [CharZero K] in
theorem D_deriv_monicStatePoly {a : ℕ} (ha : 1 ≤ a) :
    polyMapAdd (D_deriv K a).toAddMonoidHom (monicStatePoly K a) =
      (monicStatePoly K a).derivative + (Polynomial.X ^ a).derivative := by
  have hsub : polyMapAdd (D_deriv K a).toAddMonoidHom (monicStatePoly K a) =
      polyMapAdd (L_deriv K a).toAddMonoidHom (monicStatePoly K a) -
      polyMapAdd (B_deriv K a).toAddMonoidHom (monicStatePoly K a) := by
    refine poly_ext fun n => ?_; simp [D_deriv, coeff_polyMapAdd]
  rw [hsub, L_deriv_monicStatePoly K ha, B_deriv_monicStatePoly K a, Polynomial.derivative_X_pow,
    show (a : MvPolynomial (Fin a) K) = MvPolynomial.C (a : K) by simp]
  ring

/-- Iterated derivative of `X^k`: `∂^n (X^k) = (k.descFactorial n) • X^{k - n}`. -/
theorem iterate_derivative_X_pow {A : Type*} [CommRing A] (k n : ℕ) :
    (Polynomial.derivative : Polynomial A → Polynomial A)^[n] (Polynomial.X ^ k) =
      Polynomial.C ((k.descFactorial n : ℕ) : A) * Polynomial.X ^ (k - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    by_cases hkn : n < k
    · have hsub : k - n - 1 = k - (n + 1) := by omega
      rw [hsub, Nat.descFactorial_succ]
      push_cast
      rw [← mul_assoc, ← map_mul, mul_comm ((k.descFactorial n : ℕ) : A)]
    · have h0 : k - n = 0 := by omega
      have hdesc : k.descFactorial (n + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0, hdesc]; simp

/-- Formal Taylor shift identity over any commutative `K`-algebra `A` (`CharZero K`):
`f(X + h) = ∑_{n=0}^{deg f} (n!⁻¹ • h^n) * ∂^n f(X)`. -/
theorem poly_taylor_shift {A : Type*} [CommRing A] [Algebra K A] (f : Polynomial A) (h : A)
    {N : ℕ} (hN : f.natDegree < N) :
    f.comp (Polynomial.X + Polynomial.C h) =
      ∑ n ∈ Finset.range N,
        Polynomial.C (((n.factorial : K)⁻¹) • (h ^ n)) *
          ((Polynomial.derivative : Polynomial A → Polynomial A)^[n] f) := by
  have hderiv_C : ∀ (c : A) (m : ℕ) (p : Polynomial A),
      (Polynomial.derivative : Polynomial A → Polynomial A)^[m] (Polynomial.C c * p) =
        Polynomial.C c * (Polynomial.derivative : Polynomial A → Polynomial A)^[m] p := by
    intro c m
    induction m with
    | zero => intro p; simp
    | succ m ihm =>
      intro p
      rw [Function.iterate_succ_apply', ihm, Polynomial.derivative_C_mul,
        ← Function.iterate_succ_apply' (Polynomial.derivative : Polynomial A → Polynomial A) m p]
  have hmono : ∀ (k : ℕ) (c : A), k < N →
      (Polynomial.C c * Polynomial.X ^ k).comp (Polynomial.X + Polynomial.C h) =
        ∑ n ∈ Finset.range N,
          Polynomial.C (((n.factorial : K)⁻¹) • (h ^ n)) *
            ((Polynomial.derivative : Polynomial A → Polynomial A)^[n]
              (Polynomial.C c * Polynomial.X ^ k)) := by
    intro k c hkN
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      add_pow, Finset.mul_sum]
    have hsum_sub :
        ∑ n ∈ Finset.range N,
          Polynomial.C (((n.factorial : K)⁻¹) • (h ^ n)) *
            ((Polynomial.derivative : Polynomial A → Polynomial A)^[n]
              (Polynomial.C c * Polynomial.X ^ k)) =
        ∑ n ∈ Finset.range (k + 1),
          Polynomial.C (((n.factorial : K)⁻¹) • (h ^ n)) *
            ((Polynomial.derivative : Polynomial A → Polynomial A)^[n]
              (Polynomial.C c * Polynomial.X ^ k)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot => ?_
      have hkn : k < n := by simp only [Finset.mem_range, not_lt] at hnot; omega
      rw [hderiv_C, iterate_derivative_X_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hkn]
      simp
    rw [hsum_sub]
    rw [← Finset.sum_range_reflect (fun m => Polynomial.C c *
      (Polynomial.X ^ m * Polynomial.C h ^ (k - m) * (k.choose m : Polynomial A))) (k + 1)]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hsub1 : k + 1 - 1 - n = k - n := by omega
    have hsub2 : k - (k - n) = n := by omega
    rw [hsub1, hsub2, hderiv_C, iterate_derivative_X_pow]
    have hcho : (k.choose (k - n) : K) = (k.descFactorial n : K) * (n.factorial : K)⁻¹ := by
      rw [Nat.choose_symm hnk, Nat.descFactorial_eq_factorial_mul_choose]
      have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast
      field_simp [hfn]
    have hCcho : (k.choose (k - n) : Polynomial A) =
        Polynomial.C (algebraMap K A (k.choose (k - n) : K)) := by
      simp
    rw [hCcho, hcho, map_mul, ← Polynomial.C_pow, Algebra.smul_def, map_mul, map_mul]
    have hdescA : ((k.descFactorial n : ℕ) : A) = algebraMap K A (k.descFactorial n : K) := by
      simp
    rw [hdescA]
    ring
  rw [f.as_sum_range_C_mul_X_pow, Polynomial.sum_comp]
  have hlin : ∀ (n : ℕ) (s : Finset ℕ) (g : ℕ → Polynomial A),
      (Polynomial.derivative : Polynomial A → Polynomial A)^[n] (∑ i ∈ s, g i) =
        ∑ i ∈ s, (Polynomial.derivative : Polynomial A → Polynomial A)^[n] (g i) := by
    intro n s g
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Function.iterate_succ_apply', ihn, Polynomial.derivative_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.iterate_succ_apply']
  trans ∑ i ∈ Finset.range (f.natDegree + 1),
      ∑ n ∈ Finset.range N,
        Polynomial.C (((n.factorial : K)⁻¹) • (h ^ n)) *
          ((Polynomial.derivative : Polynomial A → Polynomial A)^[n]
            (Polynomial.C (f.coeff i) * Polynomial.X ^ i))
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i < N := by have := Finset.mem_range.mp hi; omega
    exact hmono i (f.coeff i) hiN
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hlin, Finset.mul_sum]

/-! ### Lemma 4.2 (`lem:strang-identity`): Explicit exponentials and closed-loop identity -/

/-- Lift `monicStatePoly K a` into `Polynomial (MvPolynomial (Fin a) K[X])` via
`MvPolynomial.map C`. -/
noncomputable def monicStatePolyLift (a : ℕ) : Polynomial (MvPolynomial (Fin a) K[X]) :=
  (monicStatePoly K a).map (MvPolynomial.map Polynomial.C)

/-- Polynomial shift helper for `exp(x B)`: `P(u - x)`. -/
noncomputable def shiftB {R : Type*} [CommRing R] (x : R) (P : Polynomial R) : Polynomial R :=
  P.comp (Polynomial.X - Polynomial.C x)

/-- Polynomial shift helper for `exp(x A/2)`: `P(u + x) + ((u + x)^a - u^a) / 2`. -/
noncomputable def shiftAhalf {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R)
    (P : Polynomial R) : Polynomial R :=
  P.comp (Polynomial.X + Polynomial.C x) +
    Polynomial.C (algebraMap K R (2 : K)⁻¹) *
      ((Polynomial.X + Polynomial.C x) ^ a - Polynomial.X ^ a)

/-- Polynomial shift helper for `exp(x D)`: `P(u + x) + (u + x)^a - u^a`. -/
noncomputable def shiftD {R : Type*} [CommRing R] (a : ℕ) (x : R) (P : Polynomial R) :
    Polynomial R :=
  P.comp (Polynomial.X + Polynomial.C x) + ((Polynomial.X + Polynomial.C x) ^ a - Polynomial.X ^ a)

theorem shift_strang_loop {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R)
    (P : Polynomial R) :
    shiftAhalf K a x (shiftB x (shiftAhalf K a x P)) = shiftD a x P := by
  have h2 : algebraMap K R (2 : K)⁻¹ + algebraMap K R (2 : K)⁻¹ = 1 := by
    rw [← map_add]
    have h2K : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
      have hne : (2 : K) ≠ 0 := two_ne_zero
      field_simp [hne]; ring
    rw [h2K, map_one]
  unfold shiftAhalf shiftB shiftD
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.comp_assoc]
  have h2' : (Polynomial.X + Polynomial.C x) - Polynomial.C x = Polynomial.X := by ring
  rw [h2']
  have hC2 : Polynomial.C (algebraMap K R (2 : K)⁻¹) +
      Polynomial.C (algebraMap K R (2 : K)⁻¹) = 1 := by
    rw [← map_add, h2, map_one]
  linear_combination ((Polynomial.X + Polynomial.C x) ^ a - Polynomial.X ^ a) * hC2

omit [CharZero K] in
theorem shiftD_neg_cancel {R : Type*} [CommRing R] (a : ℕ) (x : R) (P : Polynomial R) :
    shiftD a (-x) (shiftD a x P) = P := by
  unfold shiftD
  simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_comp, Polynomial.comp_assoc, map_neg]
  have h1 : Polynomial.X + -Polynomial.C x + Polynomial.C x = Polynomial.X := by ring
  rw [h1, Polynomial.comp_X]
  ring

omit [CharZero K] in
/-- Helper: `polyMapAdd` commutes with `Polynomial.derivative`. -/
private theorem polyMapAdd_derivative {A : Type*} [CommRing A] (f : A →+ A) (p : Polynomial A) :
    polyMapAdd f p.derivative = (polyMapAdd f p).derivative := by
  refine poly_ext fun n => ?_
  rw [coeff_polyMapAdd, Polynomial.coeff_derivative, Polynomial.coeff_derivative, coeff_polyMapAdd]
  rw [← Nat.cast_succ, mul_comm (p.coeff (n + 1)), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
    mul_comm]

omit [CharZero K] in
/-- Helper: applying `δ^n` coefficientwise to `monicStatePoly` for `B_deriv`. -/
private theorem iter_B_monicStatePoly (a n : ℕ) :
    polyMapAdd ((B_deriv K a).toLinearMap ^ n).toAddMonoidHom (monicStatePoly K a) =
      Polynomial.C (MvPolynomial.C ((-1 : K) ^ n)) *
        (Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K) → _)^[n]
          (monicStatePoly K a) := by
  induction n with
  | zero =>
    refine poly_ext fun k => ?_; simp [coeff_polyMapAdd]
  | succ n ih =>
    have hcomp : polyMapAdd ((B_deriv K a).toLinearMap ^ (n + 1)).toAddMonoidHom
        (monicStatePoly K a) =
        polyMapAdd ((B_deriv K a).toLinearMap ^ n).toAddMonoidHom
          (polyMapAdd (B_deriv K a).toAddMonoidHom (monicStatePoly K a)) := by
      refine poly_ext fun k => ?_
      rw [coeff_polyMapAdd, coeff_polyMapAdd, coeff_polyMapAdd, pow_succ]
      rfl
    rw [hcomp, B_deriv_monicStatePoly, polyMapAdd_neg, polyMapAdd_derivative, ih]
    rw [Function.iterate_succ_apply', Polynomial.derivative_C_mul, pow_succ]
    simp only [map_mul, map_neg, map_one]
    ring

omit [CharZero K] in
/-- Helper: applying `δ^n` coefficientwise to `monicStatePoly` for `δ = α • L - B` (`n ≥ 1`). -/
private theorem iter_lin_monicStatePoly {a : ℕ} (ha : 1 ≤ a) (α : K) :
    ∀ n : ℕ, 1 ≤ n →
      polyMapAdd ((α • L_deriv K a - B_deriv K a).toLinearMap ^ n).toAddMonoidHom
          (monicStatePoly K a) =
        (Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K) → _)^[n]
          (monicStatePoly K a) +
        Polynomial.C (MvPolynomial.C α) *
          (Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K) → _)^[n]
            (Polynomial.X ^ a) := by
  let δ := α • L_deriv K a - B_deriv K a
  have h1 : polyMapAdd δ.toAddMonoidHom (monicStatePoly K a) =
      (monicStatePoly K a).derivative +
        Polynomial.C (MvPolynomial.C α) * (Polynomial.X ^ a).derivative := by
    have hsub : polyMapAdd δ.toAddMonoidHom (monicStatePoly K a) =
        polyMapAdd (α • L_deriv K a).toAddMonoidHom (monicStatePoly K a) -
        polyMapAdd (B_deriv K a).toAddMonoidHom (monicStatePoly K a) := by
      refine poly_ext fun k => ?_; simp [δ, coeff_polyMapAdd]
    rw [hsub, polyMapAdd_smul_deriv, L_deriv_monicStatePoly K ha, B_deriv_monicStatePoly K a,
      Polynomial.derivative_X_pow,
      show (a : MvPolynomial (Fin a) K) = MvPolynomial.C (a : K) by simp]
    change Polynomial.C (MvPolynomial.C α) *
        (Polynomial.C (MvPolynomial.C (a : K)) * Polynomial.X ^ (a - 1)) -
        -(monicStatePoly K a).derivative = _
    ring
  have hconst : ∀ (p : Polynomial (MvPolynomial (Fin a) K)),
      (∀ k, ∃ c : K, p.coeff k = MvPolynomial.C c) →
      polyMapAdd δ.toAddMonoidHom p = 0 := by
    intro p hp
    refine poly_ext fun k => ?_
    rw [coeff_polyMapAdd, Polynomial.coeff_zero]
    rcases hp k with ⟨c, hc⟩
    rw [hc]
    exact MvPolynomial.derivation_C δ c
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa [δ] using h1
    | succ n =>
      have hstep : polyMapAdd (δ.toLinearMap ^ (n + 2)).toAddMonoidHom (monicStatePoly K a) =
          polyMapAdd δ.toAddMonoidHom
            (polyMapAdd (δ.toLinearMap ^ (n + 1)).toAddMonoidHom (monicStatePoly K a)) := by
        refine poly_ext fun k => ?_
        rw [coeff_polyMapAdd, coeff_polyMapAdd, coeff_polyMapAdd, pow_succ']
        rfl
      rw [hstep, ih (by omega), polyMapAdd_add]
      have h0 : polyMapAdd δ.toAddMonoidHom
          (Polynomial.C (MvPolynomial.C α) *
            (Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K) → _)^[n + 1]
              (Polynomial.X ^ a)) = 0 := by
        refine hconst _ fun k => ?_
        rw [iterate_derivative_X_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact ⟨α * ((a.descFactorial (n + 1) : ℕ) : K), by simp⟩
        · exact ⟨0, by simp⟩
      rw [h0, add_zero]
      have hcomm : ∀ (m : ℕ) (p : Polynomial (MvPolynomial (Fin a) K)),
          polyMapAdd δ.toAddMonoidHom
            ((Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K) → _)^[m] p) =
          (Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K) → _)^[m]
            (polyMapAdd δ.toAddMonoidHom p) := by
        intro m
        induction m with
        | zero => intro p; rfl
        | succ m ihm =>
          intro p
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            polyMapAdd_derivative, ihm]
      rw [hcomm, h1]
      have hlin : ∀ (m : ℕ) (p q : Polynomial (MvPolynomial (Fin a) K)),
          (Polynomial.derivative : _ → _)^[m] (p + Polynomial.C (MvPolynomial.C α) * q) =
            (Polynomial.derivative : _ → _)^[m] p +
            Polynomial.C (MvPolynomial.C α) * (Polynomial.derivative : _ → _)^[m] q := by
        intro m
        induction m with
        | zero => intro p q; rfl
        | succ m ihm =>
          intro p q
          rw [Function.iterate_succ_apply', ihm, Polynomial.derivative_add,
            Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative m,
            ← Function.iterate_succ_apply' Polynomial.derivative m]
      rw [hlin (n + 1), ← Function.iterate_succ_apply Polynomial.derivative (n + 1),
        ← Function.iterate_succ_apply Polynomial.derivative (n + 1)]

omit [CharZero K] in
/-- Helper: `natDegree (monicStatePoly K a) ≤ a`. -/
theorem natDegree_monicStatePoly_le (a : ℕ) : (monicStatePoly K a).natDegree ≤ a := by
  rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
  intro n hn
  exact coeff_monicStatePoly_of_gt K a n (WithBot.coe_lt_coe.mp hn)

/-- `expDerivMvPoly` extended as a `K[X]`-algebra endomorphism of `MvPolynomial (Fin a) K[X]`. -/
noncomputable def expDerivMvEnd {a : ℕ}
    (δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
    (hln : IsLocallyNilpotent δ) :
    MvPolynomial (Fin a) K[X] →ₐ[K[X]] MvPolynomial (Fin a) K[X] :=
  MvPolynomial.aeval fun j => expDerivMvPoly δ hln (MvPolynomial.X j)

theorem expDerivMvEnd_map_C {a : ℕ}
    (δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
    (hln : IsLocallyNilpotent δ) (p : MvPolynomial (Fin a) K) :
    expDerivMvEnd K δ hln (MvPolynomial.map Polynomial.C p) = expDerivMvPoly δ hln p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, expDerivMvPoly_C]
    change MvPolynomial.aeval _ (MvPolynomial.C (Polynomial.C c)) = _
    rw [MvPolynomial.aeval_C]; rfl
  | add p q ihp ihq => rw [map_add, map_add, expDerivMvPoly_add, ihp, ihq]
  | mul_X p j ih =>
    rw [map_mul, MvPolynomial.map_X, map_mul, expDerivMvPoly_mul, ih]
    simp [expDerivMvEnd]

omit [CharZero K] in
theorem expDerivMvEnd_C_X {a : ℕ}
    (δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
    (hln : IsLocallyNilpotent δ) :
    expDerivMvEnd K δ hln (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X := by
  simp [expDerivMvEnd]

/-- `expDerivMvPoly` packaged as a ring homomorphism
`MvPolynomial (Fin a) K →+* MvPolynomial (Fin a) K[X]`. -/
noncomputable def expDerivMvPolyHom {a : ℕ}
    (δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
    (hln : IsLocallyNilpotent δ) :
    MvPolynomial (Fin a) K →+* MvPolynomial (Fin a) K[X] :=
  (expDerivMvEnd K δ hln).toRingHom.comp (MvPolynomial.map Polynomial.C)

theorem expDerivMvPolyHom_apply {a : ℕ}
    (δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
    (hln : IsLocallyNilpotent δ) (p : MvPolynomial (Fin a) K) :
    expDerivMvPolyHom K δ hln p = expDerivMvPoly δ hln p :=
  expDerivMvEnd_map_C K δ hln p

/-- Coefficientwise `expDerivMvPoly` on `monicStatePoly` for `B_deriv`, `Ahalf_deriv`,
and `D_deriv` (first part of **Lemma 4.2** / `lem:strang-identity`). -/
theorem expDerivMvPoly_state_formulas {a : ℕ} (ha : 1 ≤ a) :
    (monicStatePoly K a).map (expDerivMvPolyHom K (B_deriv K a) (B_deriv_locallyNilpotent K a)) =
      shiftB (MvPolynomial.C Polynomial.X) (monicStatePolyLift K a) ∧
    (monicStatePoly K a).map
        (expDerivMvPolyHom K (Ahalf_deriv K a) (Ahalf_deriv_locallyNilpotent K a)) =
      shiftAhalf K a (MvPolynomial.C Polynomial.X) (monicStatePolyLift K a) ∧
    (monicStatePoly K a).map (expDerivMvPolyHom K (D_deriv K a) (D_deriv_locallyNilpotent K a)) =
      shiftD a (MvPolynomial.C Polynomial.X) (monicStatePolyLift K a) := by
  let emb : MvPolynomial (Fin a) K →+* MvPolynomial (Fin a) K[X] :=
    MvPolynomial.map Polynomial.C
  have hdeg : (monicStatePolyLift K a).natDegree < a + 1 := by
    have hle : ((monicStatePoly K a).map emb).natDegree ≤ (monicStatePoly K a).natDegree :=
      Polynomial.natDegree_map_le
    have h2 := natDegree_monicStatePoly_le K a
    exact Nat.lt_succ_of_le (hle.trans h2)
  have hderiv_map : ∀ (m : ℕ) (p : Polynomial (MvPolynomial (Fin a) K)),
      ((Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K) → _)^[m] p).map emb =
        (Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K[X]) → _)^[m] (p.map emb) := by
    intro m
    induction m with
    | zero => intro p; rfl
    | succ m ihm =>
      intro p
      rw [Function.iterate_succ_apply', ← Polynomial.derivative_map, ihm,
        ← Function.iterate_succ_apply' Polynomial.derivative m]
  have hexp_map : ∀ (δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
      (hln : IsLocallyNilpotent δ)
      (hvan : ∀ k, (δ.toLinearMap ^ (a + 1)) ((monicStatePoly K a).coeff k) = 0),
      (monicStatePoly K a).map (expDerivMvPolyHom K δ hln) =
        ∑ n ∈ Finset.range (a + 1),
          Polynomial.C (MvPolynomial.C (Polynomial.monomial n ((n.factorial : K)⁻¹))) *
            (polyMapAdd (δ.toLinearMap ^ n).toAddMonoidHom (monicStatePoly K a)).map emb := by
    intro δ hln hvan
    refine poly_ext fun k => ?_
    rw [Polynomial.coeff_map, poly_coeff_sum, expDerivMvPolyHom_apply,
      expDerivMvPoly_eq_sum δ hln (hvan k)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, coeff_polyMapAdd]
    rfl
  have hBvan : ∀ k, ((B_deriv K a).toLinearMap ^ (a + 1)) ((monicStatePoly K a).coeff k) = 0 := by
    intro k
    have h := congrArg (fun p : Polynomial (MvPolynomial (Fin a) K) => p.coeff k)
      (iter_B_monicStatePoly K a (a + 1))
    rw [coeff_polyMapAdd] at h
    change ((B_deriv K a).toLinearMap ^ (a + 1)) ((monicStatePoly K a).coeff k) = _ at h
    rw [h]
    have h0 : (Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K) → _)^[a + 1]
        (monicStatePoly K a) = 0 :=
      Polynomial.iterate_derivative_eq_zero (by have := natDegree_monicStatePoly_le K a; omega)
    rw [h0, mul_zero, Polynomial.coeff_zero]
  have hLinvan : ∀ (α : K) (k : ℕ),
      ((α • L_deriv K a - B_deriv K a).toLinearMap ^ (a + 1))
        ((monicStatePoly K a).coeff k) = 0 := by
    intro α k
    have h := congrArg (fun p : Polynomial (MvPolynomial (Fin a) K) => p.coeff k)
      (iter_lin_monicStatePoly K ha α (a + 1) (by omega))
    rw [coeff_polyMapAdd] at h
    change ((α • L_deriv K a - B_deriv K a).toLinearMap ^ (a + 1))
        ((monicStatePoly K a).coeff k) = _ at h
    rw [h]
    have h0 : (Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K) → _)^[a + 1]
        (monicStatePoly K a) = 0 :=
      Polynomial.iterate_derivative_eq_zero (by have := natDegree_monicStatePoly_le K a; omega)
    have hX0 : (Polynomial.derivative : Polynomial (MvPolynomial (Fin a) K) → _)^[a + 1]
        (Polynomial.X ^ a) = 0 :=
      Polynomial.iterate_derivative_eq_zero (by simp)
    rw [h0, hX0, mul_zero, add_zero, Polynomial.coeff_zero]
  have hAhalf_eq : Ahalf_deriv K a = ((2 : K)⁻¹) • L_deriv K a - B_deriv K a := by
    apply Derivation.ext; intro x
    change (2 : K)⁻¹ • (L_deriv K a x - (2 : K) • B_deriv K a x) =
      (2 : K)⁻¹ • L_deriv K a x - B_deriv K a x
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := K)), one_smul]
  have hD_eq : D_deriv K a = (1 : K) • L_deriv K a - B_deriv K a := by
    apply Derivation.ext; intro x; simp [D_deriv]
  have hXpow : (Polynomial.X + Polynomial.C
      (MvPolynomial.C Polynomial.X : MvPolynomial (Fin a) K[X])) ^ a =
      (Polynomial.X ^ a).comp (Polynomial.X + Polynomial.C (MvPolynomial.C Polynomial.X)) := by
    simp [Polynomial.pow_comp]
  refine ⟨?_, ?_, ?_⟩
  · -- B_deriv
    rw [hexp_map (B_deriv K a) (B_deriv_locallyNilpotent K a) hBvan]
    unfold shiftB
    rw [sub_eq_add_neg, ← map_neg, poly_taylor_shift K (monicStatePolyLift K a) _ hdeg]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [iter_B_monicStatePoly, Polynomial.map_mul, Polynomial.map_C, hderiv_map, ← mul_assoc,
      ← map_mul]
    congr 2
    rw [Algebra.smul_def, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hemb : emb (MvPolynomial.C ((-1 : K) ^ n)) =
        MvPolynomial.C (Polynomial.C ((-1 : K) ^ n)) :=
      MvPolynomial.map_C _ _
    rw [hemb, neg_eq_neg_one_mul (MvPolynomial.C Polynomial.X : MvPolynomial (Fin a) K[X]), mul_pow]
    have hm1 : (-1 : MvPolynomial (Fin a) K[X]) = MvPolynomial.C (Polynomial.C (-1 : K)) := by simp
    have halg : algebraMap K (MvPolynomial (Fin a) K[X]) (n.factorial : K)⁻¹ =
        MvPolynomial.C (Polynomial.C (n.factorial : K)⁻¹) := rfl
    rw [hm1, halg, map_pow Polynomial.C, map_pow MvPolynomial.C]
    ring
  · -- Ahalf_deriv
    have hvan : ∀ k, ((Ahalf_deriv K a).toLinearMap ^ (a + 1))
        ((monicStatePoly K a).coeff k) = 0 := by
      rw [hAhalf_eq]; exact hLinvan (2 : K)⁻¹
    rw [hexp_map (Ahalf_deriv K a) (Ahalf_deriv_locallyNilpotent K a) hvan]
    unfold shiftAhalf
    rw [hXpow, poly_taylor_shift K (monicStatePolyLift K a) _ hdeg,
      poly_taylor_shift K (Polynomial.X ^ a : Polynomial (MvPolynomial (Fin a) K[X])) _
        (N := a + 1) (by rw [Polynomial.natDegree_X_pow]; omega)]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero,
      id_eq, map_one, one_mul, add_sub_cancel_right, Finset.mul_sum]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    have h0_lhs : Polynomial.C (MvPolynomial.C (Polynomial.monomial 0 (1 : K))) *
        (polyMapAdd (1 : Module.End K (MvPolynomial (Fin a) K)).toAddMonoidHom
          (monicStatePoly K a)).map emb = monicStatePolyLift K a := by
      have hid : polyMapAdd (1 : Module.End K (MvPolynomial (Fin a) K)).toAddMonoidHom
          (monicStatePoly K a) = monicStatePoly K a :=
        poly_ext fun k => by simp [coeff_polyMapAdd]
      rw [hid]; simp [monicStatePolyLift, emb]
    rw [h0_lhs]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn1 : 1 ≤ n + 1 := by omega
    rw [hAhalf_eq, iter_lin_monicStatePoly K ha (2 : K)⁻¹ (n + 1) hn1, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_C, hderiv_map, hderiv_map]
    have hXmap : (Polynomial.X ^ a : Polynomial (MvPolynomial (Fin a) K)).map emb =
        Polynomial.X ^ a := by simp
    rw [hXmap]
    have hmon : MvPolynomial.C (Polynomial.monomial (n + 1) (((n + 1).factorial : K)⁻¹)) =
        (((n + 1).factorial : K)⁻¹) • (MvPolynomial.C Polynomial.X : MvPolynomial (Fin a) K[X]) ^
          (n + 1) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Algebra.smul_def]; rfl
    rw [hmon, mul_add]
    congr 1
    have h2e : emb (MvPolynomial.C (2 : K)⁻¹) =
        algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹ := by
      change MvPolynomial.map Polynomial.C (MvPolynomial.C (2 : K)⁻¹) =
        MvPolynomial.C (Polynomial.C (2 : K)⁻¹)
      exact MvPolynomial.map_C _ _
    rw [h2e]
    ring
  · -- D_deriv
    have hvan : ∀ k, ((D_deriv K a).toLinearMap ^ (a + 1)) ((monicStatePoly K a).coeff k) = 0 := by
      rw [hD_eq]; exact hLinvan 1
    rw [hexp_map (D_deriv K a) (D_deriv_locallyNilpotent K a) hvan]
    unfold shiftD
    rw [hXpow, poly_taylor_shift K (monicStatePolyLift K a) _ hdeg,
      poly_taylor_shift K (Polynomial.X ^ a : Polynomial (MvPolynomial (Fin a) K[X])) _
        (N := a + 1) (by rw [Polynomial.natDegree_X_pow]; omega)]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero,
      id_eq, map_one, one_mul, add_sub_cancel_right]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    have h0_lhs : Polynomial.C (MvPolynomial.C (Polynomial.monomial 0 (1 : K))) *
        (polyMapAdd (1 : Module.End K (MvPolynomial (Fin a) K)).toAddMonoidHom
          (monicStatePoly K a)).map emb = monicStatePolyLift K a := by
      have hid : polyMapAdd (1 : Module.End K (MvPolynomial (Fin a) K)).toAddMonoidHom
          (monicStatePoly K a) = monicStatePoly K a :=
        poly_ext fun k => by simp [coeff_polyMapAdd]
      rw [hid]; simp [monicStatePolyLift, emb]
    rw [h0_lhs]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn1 : 1 ≤ n + 1 := by omega
    rw [hD_eq, iter_lin_monicStatePoly K ha 1 (n + 1) hn1, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, hderiv_map, hderiv_map]
    have hXmap : (Polynomial.X ^ a : Polynomial (MvPolynomial (Fin a) K)).map emb =
        Polynomial.X ^ a := by simp
    rw [hXmap]
    have hmon : MvPolynomial.C (Polynomial.monomial (n + 1) (((n + 1).factorial : K)⁻¹)) =
        (((n + 1).factorial : K)⁻¹) • (MvPolynomial.C Polynomial.X : MvPolynomial (Fin a) K[X]) ^
          (n + 1) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Algebra.smul_def]; rfl
    rw [hmon, mul_add]
    have h1e : emb (MvPolynomial.C (1 : K)) = 1 := by simp [emb]
    rw [h1e, map_one, one_mul]
    rfl

/-- **Lemma 4.2** (`lem:strang-identity` of `arXiv:2609.18692`):
`exp(x A/2) ∘ exp(x B) ∘ exp(x A/2) = exp(x D)` as `K[X]`-algebra endomorphisms of
`MvPolynomial (Fin a) K[X]`. -/
theorem strang_identity {a : ℕ} (ha : 1 ≤ a) :
    (expDerivMvEnd K (Ahalf_deriv K a) (Ahalf_deriv_locallyNilpotent K a)).comp
      ((expDerivMvEnd K (B_deriv K a) (B_deriv_locallyNilpotent K a)).comp
        (expDerivMvEnd K (Ahalf_deriv K a) (Ahalf_deriv_locallyNilpotent K a))) =
    expDerivMvEnd K (D_deriv K a) (D_deriv_locallyNilpotent K a) := by
  obtain ⟨hB, hA, hD⟩ := expDerivMvPoly_state_formulas K ha
  let eA := expDerivMvEnd K (Ahalf_deriv K a) (Ahalf_deriv_locallyNilpotent K a)
  let eB := expDerivMvEnd K (B_deriv K a) (B_deriv_locallyNilpotent K a)
  let eD := expDerivMvEnd K (D_deriv K a) (D_deriv_locallyNilpotent K a)
  have hmap : ∀ (δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
      (hln : IsLocallyNilpotent δ),
      (monicStatePolyLift K a).map (expDerivMvEnd K δ hln).toRingHom =
        (monicStatePoly K a).map (expDerivMvPolyHom K δ hln) := by
    intro δ hln
    unfold monicStatePolyLift expDerivMvPolyHom
    rw [Polynomial.map_map]
  have hP1 : (monicStatePolyLift K a).map eA.toRingHom =
      shiftAhalf K a (MvPolynomial.C Polynomial.X) (monicStatePolyLift K a) := by
    rw [hmap, hA]
  have hB_CX : eB.toRingHom (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
    expDerivMvEnd_C_X K _ _
  have hA_CX : eA.toRingHom (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
    expDerivMvEnd_C_X K _ _
  have hB_C2 : eB.toRingHom (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) =
      algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹ := by
    change eB (MvPolynomial.C (Polynomial.C (2 : K)⁻¹)) = _
    simp [eB, expDerivMvEnd]
  have hA_C2 : eA.toRingHom (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) =
      algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹ := by
    change eA (MvPolynomial.C (Polynomial.C (2 : K)⁻¹)) = _
    simp [eA, expDerivMvEnd]
  have hP2 : ((monicStatePolyLift K a).map eA.toRingHom).map eB.toRingHom =
      monicStatePolyLift K a +
        Polynomial.C (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) *
          ((Polynomial.X + Polynomial.C (MvPolynomial.C Polynomial.X)) ^ a - Polynomial.X ^ a) := by
    rw [hP1]
    unfold shiftAhalf
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp, hB_CX, hB_C2]
    have hmapB : (monicStatePolyLift K a).map eB.toRingHom =
        (monicStatePolyLift K a).comp
          (Polynomial.X - Polynomial.C (MvPolynomial.C Polynomial.X)) := by
      rw [hmap, hB]; rfl
    rw [hmapB, Polynomial.comp_assoc]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [show Polynomial.X + Polynomial.C (MvPolynomial.C Polynomial.X) -
        Polynomial.C (MvPolynomial.C Polynomial.X) = Polynomial.X by ring, Polynomial.comp_X]
  have hP3 : (((monicStatePolyLift K a).map eA.toRingHom).map eB.toRingHom).map eA.toRingHom =
      shiftD a (MvPolynomial.C Polynomial.X) (monicStatePolyLift K a) := by
    rw [hP2]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, hA_CX, hA_C2, hP1]
    unfold shiftAhalf shiftD
    have h2 : algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹ +
        algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹ = 1 := by
      rw [← map_add]
      have h2K : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
        have hne : (2 : K) ≠ 0 := two_ne_zero
        field_simp [hne]; ring
      rw [h2K, map_one]
    have hC2 : Polynomial.C (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) +
        Polynomial.C (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) = 1 := by
      rw [← map_add, h2, map_one]
    linear_combination
      ((Polynomial.X + Polynomial.C (MvPolynomial.C Polynomial.X)) ^ a - Polynomial.X ^ a) * hC2
  have hPD : (monicStatePolyLift K a).map eD.toRingHom =
      shiftD a (MvPolynomial.C Polynomial.X) (monicStatePolyLift K a) := by
    rw [hmap, hD]
  have hEqPoly : (monicStatePolyLift K a).map (eA.comp (eB.comp eA)).toRingHom =
      (monicStatePolyLift K a).map eD.toRingHom := by
    rw [hPD, ← hP3, Polynomial.map_map, Polynomial.map_map]
    rfl
  apply MvPolynomial.algHom_ext; intro j
  have hc := congrArg (fun p : Polynomial (MvPolynomial (Fin a) K[X]) => p.coeff (a - 1 - j.1))
    hEqPoly
  simp only [Polynomial.coeff_map, monicStatePolyLift, coeff_monicStatePoly_sub,
    MvPolynomial.map_X] at hc
  exact hc

omit [CharZero K] in
theorem monicStatePoly_def (a : ℕ) :
    monicStatePoly K a = Polynomial.X ^ a +
      ∑ j : Fin a, Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1) := by rfl

omit [CharZero K] in
theorem A_deriv_apply (a : ℕ) (f : MvPolynomial (Fin a) K) :
    A_deriv K a f = L_deriv K a f - (2 : K) • B_deriv K a f := by rfl

omit [CharZero K] in
theorem Ahalf_deriv_apply (a : ℕ) (f : MvPolynomial (Fin a) K) :
    Ahalf_deriv K a f = ((2 : K)⁻¹) • A_deriv K a f := by rfl

omit [CharZero K] in
theorem monicStatePolyLift_def (a : ℕ) :
    monicStatePolyLift K a = (monicStatePoly K a).map (MvPolynomial.map Polynomial.C) := by rfl

omit [CharZero K] in
theorem shiftB_def {R : Type*} [CommRing R] (x : R) (P : Polynomial R) :
    shiftB x P = P.comp (Polynomial.X - Polynomial.C x) := by rfl

omit [CharZero K] in
theorem shiftAhalf_def {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R)
    (P : Polynomial R) :
    shiftAhalf K a x P = P.comp (Polynomial.X + Polynomial.C x) +
      Polynomial.C (algebraMap K R (2 : K)⁻¹) *
        ((Polynomial.X + Polynomial.C x) ^ a - Polynomial.X ^ a) := by rfl

omit [CharZero K] in
theorem shiftD_def {R : Type*} [CommRing R] (a : ℕ) (x : R) (P : Polynomial R) :
    shiftD a x P = P.comp (Polynomial.X + Polynomial.C x) +
      ((Polynomial.X + Polynomial.C x) ^ a - Polynomial.X ^ a) := by rfl

omit [CharZero K] in
theorem D_deriv_apply (a : ℕ) (f : MvPolynomial (Fin a) K) :
    D_deriv K a f = L_deriv K a f - B_deriv K a f := by rfl

omit [CharZero K] in
theorem negD_deriv_eq (a : ℕ) :
    negD_deriv K a = -D_deriv K a := by rfl

end FourDerivations

end Papers.arxiv_2609_18692
