module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swadhin Moharana, Pabitra Kumar Jena,
   "Matrix Solutions to the Diophantine equation $X^4+ Y^4=2Z^4$", arXiv:2609.32374,
   https://arxiv.org/abs/2609.32374v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.NumberTheory.Diophantine.QuarticDescent
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Algebraic Reduction and Explicit Matrix Constructors for $X^4 + Y^4 = 2Z^4$

This module formalizes the foundational matrix Diophantine equations and algebraic reduction of
Moharana and Jena (`arXiv:2609.32374v1`, Section 2, equations `\ref{e1}`, `\ref{a}`, `\ref{b}`,
and `\ref{c}`):

1. Triviality of integer solutions to the scalar equation $u^4 + v^4 = 2t^4$
   (`scalar_fermat_four_two_eq_iff`).
2. The matrix Fermat-type equation $X^4 + Y^4 = 2Z^4$ (`IsFermatFourTwoEq`) and its general
   exponent form $X^k + Y^k = 2Z^k$ (`IsFermatPowTwoEq`) over arbitrary rings.
3. The noncommutative binomial identity
   $$(U + V)^4 + (U - V)^4 - 2U^4
     = 2(U^2V^2 + UVUV + UV^2U + VU^2V + VUVU + V^2U^2 + V^4)$$
   and the exact equivalence between $X^4 + Y^4 = 2Z^4$ (under the substitution
   $X = U + V$, $Y = U - V$, $Z = U$) and the reduced equation `IsReducedUVEq U V` over any
   2-torsion-free ring, together with the nilpotent simplifications $V^2 = 0$ and $V^4 = 0$.
4. Diagonal scalar scaling invariance (`IsFermatPowTwoEq.smul_scalar`) and infinitude criteria
   (`infinite_isFermatPowTwoEq_of_ne_zero`, `infinite_isFermatFourTwoEq_of_ne_zero`) over infinite
   integral domains.
5. Explicit $2 \times 2$, $3 \times 3$, and $4 \times 4$ matrix constructors (`mat2`, `mat3`,
   `mat4`, `blockMat4`) with complete `@[simp]` entry evaluation APIs.

## Main declarations

- `Papers.arxiv_2609_32374.scalar_fermat_four_two_eq_iff`.
- `Papers.arxiv_2609_32374.IsFermatPowTwoEq`, `Papers.arxiv_2609_32374.IsFermatFourTwoEq`,
  `Papers.arxiv_2609_32374.IsReducedUVEq`.
- `Papers.arxiv_2609_32374.add_pow_four_add_sub_pow_four_sub_two_nsmul_pow_four`,
  `Papers.arxiv_2609_32374.isFermatFourTwoEq_add_sub_iff_isReducedUVEq`,
  `Papers.arxiv_2609_32374.isReducedUVEq_iff_anticomm_sq_eq_zero_of_sq_eq_zero`,
  `Papers.arxiv_2609_32374.isReducedUVEq_iff_of_pow_four_eq_zero`.
- `Papers.arxiv_2609_32374.IsFermatPowTwoEq.smul_scalar`,
  `Papers.arxiv_2609_32374.infinite_isFermatPowTwoEq_of_ne_zero`,
  `Papers.arxiv_2609_32374.infinite_isFermatFourTwoEq_of_ne_zero`.
- `Papers.arxiv_2609_32374.mat2`, `Papers.arxiv_2609_32374.mat3`,
  `Papers.arxiv_2609_32374.mat4`, `Papers.arxiv_2609_32374.blockMat4`.

## Source correspondence

- `main.tex` (`arXiv:2609.32374v1`):
  - Equation `\ref{e1}` (lines 112--114): `scalar_fermat_four_two_eq_iff`.
  - Equation `\ref{a}` (line 116): `IsFermatFourTwoEq`, `IsFermatPowTwoEq`.
  - Equation `\ref{b}` (line 118): `IsReducedUVEq`,
    `add_pow_four_add_sub_pow_four_sub_two_nsmul_pow_four`,
    `isFermatFourTwoEq_add_sub_iff_isReducedUVEq`.
  - Equation `\ref{c}` (lines 136--138):
    `isReducedUVEq_iff_anticomm_sq_eq_zero_of_sq_eq_zero`,
    `isReducedUVEq_iff_of_pow_four_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_32374

open Matrix

section ScalarEquation

private lemma pow_four_eq_two_mul_pow_four_int {v t : ℤ} (h : v ^ 4 = 2 * t ^ 4) :
    v = 0 ∧ t = 0 := by
  induction hvn : v.natAbs using Nat.strong_induction_on generalizing v t with
  | ind n ih =>
    by_cases hv : v = 0
    · subst hv
      have ht4 : t ^ 4 = 0 := by linarith
      exact ⟨rfl, eq_zero_of_pow_eq_zero ht4⟩
    · have hv_even : 2 ∣ v := by
        have hmod : (v % 2) ^ 4 % 2 = 0 := by
          have : v ^ 4 % 2 = 0 := by omega
          simpa [pow_succ, Int.mul_emod] using this
        have h01 : v % 2 = 0 ∨ v % 2 = 1 := by omega
        rcases h01 with h0 | h1
        · exact Int.dvd_of_emod_eq_zero h0
        · rw [h1] at hmod; norm_num at hmod
      rcases hv_even with ⟨v', rfl⟩
      have ht4 : t ^ 4 = 8 * v' ^ 4 := by linarith
      have ht_even : 2 ∣ t := by
        have hmod : (t % 2) ^ 4 % 2 = 0 := by
          have : t ^ 4 % 2 = 0 := by omega
          simpa [pow_succ, Int.mul_emod] using this
        have h01 : t % 2 = 0 ∨ t % 2 = 1 := by omega
        rcases h01 with h0 | h1
        · exact Int.dvd_of_emod_eq_zero h0
        · rw [h1] at hmod; norm_num at hmod
      rcases ht_even with ⟨t', rfl⟩
      have hsub : v' ^ 4 = 2 * t' ^ 4 := by linarith
      have hlt : v'.natAbs < n := by omega
      obtain ⟨hv0, ht0⟩ := ih v'.natAbs hlt hsub rfl
      subst hv0; subst ht0
      exact ⟨rfl, rfl⟩

private lemma pow_four_eq_pow_four_int {x y : ℤ} (h : x ^ 4 = y ^ 4) :
    x = y ∨ x = -y := by
  have hfac : (x - y) * (x + y) * (x ^ 2 + y ^ 2) = 0 := by
    calc (x - y) * (x + y) * (x ^ 2 + y ^ 2)
        = x ^ 4 - y ^ 4 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact Or.inl (hx0.trans hy0.symm)

/-- The scalar Diophantine equation $u^4 + v^4 = 2t^4$ over $\mathbb{Z}$ admits only the
trivial solutions $\pm u = \pm v = \pm t$. -/
theorem scalar_fermat_four_two_eq_iff {u v t : ℤ} :
    u ^ 4 + v ^ 4 = 2 * t ^ 4 ↔ (u = t ∨ u = -t) ∧ (v = t ∨ v = -t) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsum_even : (u ^ 4 + v ^ 4) % 2 = 0 := by rw [h]; omega
    have hsub_even : (u ^ 4 - v ^ 4) % 2 = 0 := by
      have hrel : u ^ 4 - v ^ 4 = (u ^ 4 + v ^ 4) - 2 * v ^ 4 := by ring
      rw [hrel]; omega
    have heven : 2 ∣ u ^ 4 - v ^ 4 := Int.dvd_of_emod_eq_zero hsub_even
    let a : ℤ := (u ^ 4 - v ^ 4) / 2
    have ha2 : 2 * a = u ^ 4 - v ^ 4 := Int.mul_ediv_cancel' heven
    have hquart : a ^ 2 + (u * v) ^ 4 = (t ^ 2) ^ 4 := by
      have h4 : 4 * (a ^ 2 + (u * v) ^ 4) = 4 * (t ^ 2) ^ 4 := by
        calc 4 * (a ^ 2 + (u * v) ^ 4)
            = (2 * a) ^ 2 + 4 * u ^ 4 * v ^ 4 := by ring
          _ = (u ^ 4 - v ^ 4) ^ 2 + 4 * u ^ 4 * v ^ 4 := by rw [ha2]
          _ = (u ^ 4 + v ^ 4) ^ 2 := by ring
          _ = (2 * t ^ 4) ^ 2 := by rw [h]
          _ = 4 * (t ^ 2) ^ 4 := by ring
      linarith
    by_cases ha0 : a = 0
    · have huv : u ^ 4 = v ^ 4 := by linarith
      have hut : u ^ 4 = t ^ 4 := by linarith
      have hvt : v ^ 4 = t ^ 4 := by linarith
      exact ⟨pow_four_eq_pow_four_int hut, pow_four_eq_pow_four_int hvt⟩
    · by_cases huv0 : u * v = 0
      · rcases mul_eq_zero.mp huv0 with rfl | rfl
        · have hv4 : v ^ 4 = 2 * t ^ 4 := by linarith
          obtain ⟨rfl, rfl⟩ := pow_four_eq_two_mul_pow_four_int hv4
          exact ⟨Or.inl rfl, Or.inl rfl⟩
        · have hu4 : u ^ 4 = 2 * t ^ 4 := by linarith
          obtain ⟨rfl, rfl⟩ := pow_four_eq_two_mul_pow_four_int hu4
          exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exfalso
        exact Int.sq_add_pow_four_ne_pow_four ha0 huv0 hquart
  · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> ring

end ScalarEquation

section Equations

variable {n : ℕ} {R : Type*} [Ring R]

/-- The matrix Fermat-type Diophantine equation $X^k + Y^k = 2 Z^k$ over a ring `R`. -/
def IsFermatPowTwoEq (k : ℕ) (X Y Z : Matrix (Fin n) (Fin n) R) : Prop :=
  X ^ k + Y ^ k = 2 • Z ^ k

/-- Propositional unfolding equation for `IsFermatPowTwoEq`. -/
lemma isFermatPowTwoEq_def (k : ℕ) (X Y Z : Matrix (Fin n) (Fin n) R) :
    IsFermatPowTwoEq k X Y Z = (X ^ k + Y ^ k = 2 • Z ^ k) := by rfl

@[simp, grind =]
lemma isFermatPowTwoEq_iff {k : ℕ} {X Y Z : Matrix (Fin n) (Fin n) R} :
    IsFermatPowTwoEq k X Y Z ↔ X ^ k + Y ^ k = 2 • Z ^ k := by rfl

/-- Equivalent ring-multiplication form $X^k + Y^k = 2 Z^k$ of `IsFermatPowTwoEq`. -/
lemma isFermatPowTwoEq_iff_two_mul {k : ℕ} {X Y Z : Matrix (Fin n) (Fin n) R} :
    IsFermatPowTwoEq k X Y Z ↔ X ^ k + Y ^ k = 2 * Z ^ k := by
  rw [isFermatPowTwoEq_iff, two_nsmul, two_mul]

/-- The quartic matrix Diophantine equation $X^4 + Y^4 = 2 Z^4$ over a ring `R`. -/
def IsFermatFourTwoEq (X Y Z : Matrix (Fin n) (Fin n) R) : Prop :=
  IsFermatPowTwoEq 4 X Y Z

/-- Convert `IsFermatFourTwoEq` to `IsFermatPowTwoEq 4`. -/
lemma IsFermatFourTwoEq.to_pow {X Y Z : Matrix (Fin n) (Fin n) R}
    (h : IsFermatFourTwoEq X Y Z) : IsFermatPowTwoEq 4 X Y Z := h

/-- Equivalence between `IsFermatFourTwoEq` and `IsFermatPowTwoEq 4`. -/
lemma isFermatFourTwoEq_iff_pow {X Y Z : Matrix (Fin n) (Fin n) R} :
    IsFermatFourTwoEq X Y Z ↔ IsFermatPowTwoEq 4 X Y Z := Iff.rfl

/-- Propositional unfolding equation for `IsFermatFourTwoEq`. -/
lemma isFermatFourTwoEq_def (X Y Z : Matrix (Fin n) (Fin n) R) :
    IsFermatFourTwoEq X Y Z = (X ^ 4 + Y ^ 4 = 2 • Z ^ 4) := by rfl

@[simp, grind =]
lemma isFermatFourTwoEq_iff {X Y Z : Matrix (Fin n) (Fin n) R} :
    IsFermatFourTwoEq X Y Z ↔ X ^ 4 + Y ^ 4 = 2 • Z ^ 4 := by rfl

/-- Equivalent ring-multiplication form $X^4 + Y^4 = 2 Z^4$ of `IsFermatFourTwoEq`. -/
lemma isFermatFourTwoEq_iff_two_mul {X Y Z : Matrix (Fin n) (Fin n) R} :
    IsFermatFourTwoEq X Y Z ↔ X ^ 4 + Y ^ 4 = 2 * Z ^ 4 :=
  isFermatPowTwoEq_iff_two_mul

/-- The seven-term reduced matrix equation
$$U^2V^2 + UVUV + UV^2U + VU^2V + VUVU + V^2U^2 + V^4 = 0$$
associated with $(U + V)^4 + (U - V)^4 = 2U^4$. -/
def IsReducedUVEq (U V : Matrix (Fin n) (Fin n) R) : Prop :=
  U ^ 2 * V ^ 2 + U * V * U * V + U * V ^ 2 * U +
    V * U ^ 2 * V + V * U * V * U + V ^ 2 * U ^ 2 + V ^ 4 = 0

/-- Propositional unfolding equation for `IsReducedUVEq`. -/
lemma isReducedUVEq_def (U V : Matrix (Fin n) (Fin n) R) :
    IsReducedUVEq U V =
      (U ^ 2 * V ^ 2 + U * V * U * V + U * V ^ 2 * U +
        V * U ^ 2 * V + V * U * V * U + V ^ 2 * U ^ 2 + V ^ 4 = 0) := by rfl

@[simp, grind =]
lemma isReducedUVEq_iff {U V : Matrix (Fin n) (Fin n) R} :
    IsReducedUVEq U V ↔
      U ^ 2 * V ^ 2 + U * V * U * V + U * V ^ 2 * U +
        V * U ^ 2 * V + V * U * V * U + V ^ 2 * U ^ 2 + V ^ 4 = 0 := by rfl

/-- Exact noncommutative expansion identity in any ring `A`:
`(u + v) ^ 4 + (u - v) ^ 4 - 2 • u ^ 4` equals `2` times the seven-term reduced quartic sum. -/
theorem add_pow_four_add_sub_pow_four_sub_two_nsmul_pow_four {A : Type*} [Ring A] (u v : A) :
    (u + v) ^ 4 + (u - v) ^ 4 - 2 • u ^ 4 =
      2 • (u ^ 2 * v ^ 2 + u * v * u * v + u * v ^ 2 * u +
        v * u ^ 2 * v + v * u * v * u + v ^ 2 * u ^ 2 + v ^ 4) := by
  simp only [two_nsmul]
  noncomm_ring

/-- Over any 2-torsion-free ring `R`, `(U + V, U - V, U)` solves $X^4 + Y^4 = 2Z^4$ if and only
if `(U, V)` satisfies `IsReducedUVEq U V`. -/
theorem isFermatFourTwoEq_add_sub_iff_isReducedUVEq [IsAddTorsionFree R]
    (U V : Matrix (Fin n) (Fin n) R) :
    IsFermatFourTwoEq (U + V) (U - V) U ↔ IsReducedUVEq U V := by
  rw [isFermatFourTwoEq_iff, isReducedUVEq_iff, ← sub_eq_zero,
    add_pow_four_add_sub_pow_four_sub_two_nsmul_pow_four]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  exact (nsmul_eq_zero_iff.mp (congr_fun (congr_fun h i) j)).resolve_right two_ne_zero

/-- When `V ^ 4 = 0`, the `V ^ 4` term drops from `IsReducedUVEq U V`. -/
theorem isReducedUVEq_iff_of_pow_four_eq_zero {U V : Matrix (Fin n) (Fin n) R} (hV4 : V ^ 4 = 0) :
    IsReducedUVEq U V ↔
      U ^ 2 * V ^ 2 + U * V * U * V + U * V ^ 2 * U +
        V * U ^ 2 * V + V * U * V * U + V ^ 2 * U ^ 2 = 0 := by
  rw [isReducedUVEq_iff, hV4, add_zero]

/-- When `V ^ 2 = 0`, `IsReducedUVEq U V` is equivalent to `(U * V + V * U) ^ 2 = 0`. -/
theorem isReducedUVEq_iff_anticomm_sq_eq_zero_of_sq_eq_zero {U V : Matrix (Fin n) (Fin n) R}
    (hV2 : V ^ 2 = 0) :
    IsReducedUVEq U V ↔ (U * V + V * U) ^ 2 = 0 := by
  have hV4 : V ^ 4 = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hV2, zero_pow two_ne_zero]
  have h1 : U ^ 2 * V ^ 2 = 0 := by rw [hV2, mul_zero]
  have h2 : U * (V * (V * U)) = 0 := by
    calc U * (V * (V * U)) = U * V ^ 2 * U := by noncomm_ring
    _ = 0 := by rw [hV2, mul_zero, zero_mul]
  have h3 : V ^ 2 * U ^ 2 = 0 := by rw [hV2, zero_mul]
  have hexpand :
      (U * V + V * U) ^ 2 =
        U ^ 2 * V ^ 2 + U * V * U * V + U * V ^ 2 * U +
          V * U ^ 2 * V + V * U * V * U + V ^ 2 * U ^ 2 + V ^ 4 := by
    rw [h1, h3, hV4]
    calc (U * V + V * U) ^ 2
        = U * (V * (U * V)) + (V * (U * (U * V)) + (U * (V * (V * U)) + V * (U * (V * U)))) := by
          noncomm_ring
    _ = U * (V * (U * V)) + (V * (U * (U * V)) + (0 + V * (U * (V * U)))) := by rw [h2]
    _ = 0 + U * V * U * V + U * V ^ 2 * U + V * U ^ 2 * V + V * U * V * U + 0 + 0 := by
          noncomm_ring
          rw [h2, add_zero]
  rw [isReducedUVEq_iff, ← hexpand]

end Equations

section Scaling

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Scaling a solution `(X, Y, Z)` of $X^k + Y^k = 2Z^k$ by a scalar `t : R` yields another
solution `(t • X, t • Y, t • Z)`. -/
theorem IsFermatPowTwoEq.smul_scalar {k : ℕ} {X Y Z : Matrix (Fin n) (Fin n) R}
    (h : IsFermatPowTwoEq k X Y Z) (t : R) :
    IsFermatPowTwoEq k (t • X) (t • Y) (t • Z) := by
  rw [isFermatPowTwoEq_iff] at h ⊢
  rw [smul_pow, smul_pow, smul_pow, ← smul_add, h, smul_comm]

/-- Scaling a solution `(X, Y, Z)` of $X^4 + Y^4 = 2Z^4$ by `t : R` yields another solution. -/
theorem IsFermatFourTwoEq.smul_scalar {X Y Z : Matrix (Fin n) (Fin n) R}
    (h : IsFermatFourTwoEq X Y Z) (t : R) :
    IsFermatFourTwoEq (t • X) (t • Y) (t • Z) :=
  IsFermatPowTwoEq.smul_scalar h t

private lemma smul_matrix_injective [IsDomain R] {M : Matrix (Fin n) (Fin n) R} (hM : M ≠ 0) :
    Function.Injective (fun t : R ↦ t • M) := by
  intro s t hst
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! h0
    exact hM (Matrix.ext fun i j ↦ h0 i j)
  have hentry : s * M i j = t * M i j := congr_fun (congr_fun hst i) j
  exact mul_right_cancel₀ hij hentry

/-- Over an infinite integral domain `R`, a single nonzero solution `(X, Y, Z)` to
$X^k + Y^k = 2Z^k$ generates an infinite set of solutions `{ (t • X, t • Y, t • Z) | t : R }`. -/
theorem infinite_isFermatPowTwoEq_of_ne_zero [IsDomain R] [Infinite R] {k : ℕ}
    {X Y Z : Matrix (Fin n) (Fin n) R} (h : IsFermatPowTwoEq k X Y Z)
    (hne : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) :
    {T : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R |
      IsFermatPowTwoEq k T.1 T.2.1 T.2.2}.Infinite := by
  let f : R → Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R :=
    fun t ↦ (t • X, t • Y, t • Z)
  have hinj : Function.Injective f := by
    intro s t hst
    rcases hne with hX0 | hY0 | hZ0
    · exact smul_matrix_injective hX0 (congrArg Prod.fst hst)
    · exact smul_matrix_injective hY0 (congrArg (fun p ↦ p.2.1) hst)
    · exact smul_matrix_injective hZ0 (congrArg (fun p ↦ p.2.2) hst)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨t, rfl⟩
  exact h.smul_scalar t

/-- Over an infinite integral domain `R`, a single nonzero solution `(X, Y, Z)` to
$X^4 + Y^4 = 2Z^4$ generates an infinite set of solutions `{ (t • X, t • Y, t • Z) | t : R }`. -/
theorem infinite_isFermatFourTwoEq_of_ne_zero [IsDomain R] [Infinite R]
    {X Y Z : Matrix (Fin n) (Fin n) R} (h : IsFermatFourTwoEq X Y Z)
    (hne : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) :
    {T : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R |
      IsFermatFourTwoEq T.1 T.2.1 T.2.2}.Infinite :=
  infinite_isFermatPowTwoEq_of_ne_zero h hne

end Scaling

section Constructors

/-- Explicit $2 \times 2$ matrix constructor from row-major entries. -/
@[expose] def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Unfolding equation for `mat2`. -/
lemma mat2_def {R : Type*} (a b c d : R) :
    mat2 a b c d =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => d := rfl

@[simp] lemma mat2_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl
@[simp] lemma mat2_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl
@[simp] lemma mat2_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl
@[simp] lemma mat2_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl

/-- Decomposition of any $2 \times 2$ matrix into `mat2` of its four entries. -/
lemma eq_mat2 {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) :
    M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases i with _ | ⟨_ | i⟩ <;> try omega
  all_goals rcases j with _ | ⟨_ | j⟩ <;> try omega
  all_goals rfl

/-- Explicit $3 \times 3$ matrix constructor from row-major entries. -/
@[expose] def mat3 {R : Type*} (a b c d e f g h i : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r s ↦
    match r, s with
    | 0, 0 => a
    | 0, 1 => b
    | 0, 2 => c
    | 1, 0 => d
    | 1, 1 => e
    | 1, 2 => f
    | 2, 0 => g
    | 2, 1 => h
    | 2, 2 => i

/-- Unfolding equation for `mat3`. -/
lemma mat3_def {R : Type*} (a b c d e f g h i : R) :
    mat3 a b c d e f g h i =
      Matrix.of fun r s ↦
        match r, s with
        | 0, 0 => a
        | 0, 1 => b
        | 0, 2 => c
        | 1, 0 => d
        | 1, 1 => e
        | 1, 2 => f
        | 2, 0 => g
        | 2, 1 => h
        | 2, 2 => i := rfl

@[simp] lemma mat3_00 {R : Type*} (a b c d e f g h i : R) : mat3 a b c d e f g h i 0 0 = a := rfl
@[simp] lemma mat3_01 {R : Type*} (a b c d e f g h i : R) : mat3 a b c d e f g h i 0 1 = b := rfl
@[simp] lemma mat3_02 {R : Type*} (a b c d e f g h i : R) : mat3 a b c d e f g h i 0 2 = c := rfl
@[simp] lemma mat3_10 {R : Type*} (a b c d e f g h i : R) : mat3 a b c d e f g h i 1 0 = d := rfl
@[simp] lemma mat3_11 {R : Type*} (a b c d e f g h i : R) : mat3 a b c d e f g h i 1 1 = e := rfl
@[simp] lemma mat3_12 {R : Type*} (a b c d e f g h i : R) : mat3 a b c d e f g h i 1 2 = f := rfl
@[simp] lemma mat3_20 {R : Type*} (a b c d e f g h i : R) : mat3 a b c d e f g h i 2 0 = g := rfl
@[simp] lemma mat3_21 {R : Type*} (a b c d e f g h i : R) : mat3 a b c d e f g h i 2 1 = h := rfl
@[simp] lemma mat3_22 {R : Type*} (a b c d e f g h i : R) : mat3 a b c d e f g h i 2 2 = i := rfl

/-- Decomposition of any $3 \times 3$ matrix into `mat3` of its nine entries. -/
lemma eq_mat3 {R : Type*} (M : Matrix (Fin 3) (Fin 3) R) :
    M = mat3 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) := by
  ext ⟨r, hr⟩ ⟨s, hs⟩
  rcases r with _ | ⟨_ | ⟨_ | r⟩⟩ <;> try omega
  all_goals rcases s with _ | ⟨_ | ⟨_ | s⟩⟩ <;> try omega
  all_goals rfl

/-- Explicit $4 \times 4$ matrix constructor from row-major entries. -/
@[expose] def mat4 {R : Type*}
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r s ↦
    match r, s with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, 3 => a03
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12 | 1, 3 => a13
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 | 2, 3 => a23
    | 3, 0 => a30 | 3, 1 => a31 | 3, 2 => a32 | 3, 3 => a33

/-- Unfolding equation for `mat4`. -/
lemma mat4_def {R : Type*}
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : R) :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 =
      Matrix.of fun r s ↦
        match r, s with
        | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, 3 => a03
        | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12 | 1, 3 => a13
        | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 | 2, 3 => a23
        | 3, 0 => a30 | 3, 1 => a31 | 3, 2 => a32 | 3, 3 => a33 := rfl

section Mat4Simp

variable {R : Type*} (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : R)

@[simp] lemma mat4_00 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 0 0 = a00 := rfl
@[simp] lemma mat4_01 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 0 1 = a01 := rfl
@[simp] lemma mat4_02 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 0 2 = a02 := rfl
@[simp] lemma mat4_03 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 0 3 = a03 := rfl
@[simp] lemma mat4_10 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 1 0 = a10 := rfl
@[simp] lemma mat4_11 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 1 1 = a11 := rfl
@[simp] lemma mat4_12 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 1 2 = a12 := rfl
@[simp] lemma mat4_13 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 1 3 = a13 := rfl
@[simp] lemma mat4_20 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 2 0 = a20 := rfl
@[simp] lemma mat4_21 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 2 1 = a21 := rfl
@[simp] lemma mat4_22 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 2 2 = a22 := rfl
@[simp] lemma mat4_23 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 2 3 = a23 := rfl
@[simp] lemma mat4_30 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 3 0 = a30 := rfl
@[simp] lemma mat4_31 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 3 1 = a31 := rfl
@[simp] lemma mat4_32 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 3 2 = a32 := rfl
@[simp] lemma mat4_33 :
    mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 3 3 = a33 := rfl

end Mat4Simp

/-- Decomposition of any $4 \times 4$ matrix into `mat4` of its sixteen entries. -/
lemma eq_mat4 {R : Type*} (M : Matrix (Fin 4) (Fin 4) R) :
    M = mat4
      (M 0 0) (M 0 1) (M 0 2) (M 0 3)
      (M 1 0) (M 1 1) (M 1 2) (M 1 3)
      (M 2 0) (M 2 1) (M 2 2) (M 2 3)
      (M 3 0) (M 3 1) (M 3 2) (M 3 3) := by
  ext ⟨r, hr⟩ ⟨s, hs⟩
  rcases r with _ | ⟨_ | ⟨_ | ⟨_ | r⟩⟩⟩ <;> try omega
  all_goals rcases s with _ | ⟨_ | ⟨_ | ⟨_ | s⟩⟩⟩ <;> try omega
  all_goals rfl

/-- Construct a $4 \times 4$ matrix from four $2 \times 2$ blocks. -/
@[expose] def blockMat4 {R : Type*} (B11 B12 B21 B22 : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  mat4
    (B11 0 0) (B11 0 1) (B12 0 0) (B12 0 1)
    (B11 1 0) (B11 1 1) (B12 1 0) (B12 1 1)
    (B21 0 0) (B21 0 1) (B22 0 0) (B22 0 1)
    (B21 1 0) (B21 1 1) (B22 1 0) (B22 1 1)

/-- Unfolding equation for `blockMat4` in terms of `mat4`. -/
lemma blockMat4_def {R : Type*} (B11 B12 B21 B22 : Matrix (Fin 2) (Fin 2) R) :
    blockMat4 B11 B12 B21 B22 =
      mat4
        (B11 0 0) (B11 0 1) (B12 0 0) (B12 0 1)
        (B11 1 0) (B11 1 1) (B12 1 0) (B12 1 1)
        (B21 0 0) (B21 0 1) (B22 0 0) (B22 0 1)
        (B21 1 0) (B21 1 1) (B22 1 0) (B22 1 1) := rfl

section BlockMat4Simp

variable {R : Type*} (B11 B12 B21 B22 : Matrix (Fin 2) (Fin 2) R)

@[simp] lemma blockMat4_00 : blockMat4 B11 B12 B21 B22 0 0 = B11 0 0 := rfl
@[simp] lemma blockMat4_01 : blockMat4 B11 B12 B21 B22 0 1 = B11 0 1 := rfl
@[simp] lemma blockMat4_02 : blockMat4 B11 B12 B21 B22 0 2 = B12 0 0 := rfl
@[simp] lemma blockMat4_03 : blockMat4 B11 B12 B21 B22 0 3 = B12 0 1 := rfl
@[simp] lemma blockMat4_10 : blockMat4 B11 B12 B21 B22 1 0 = B11 1 0 := rfl
@[simp] lemma blockMat4_11 : blockMat4 B11 B12 B21 B22 1 1 = B11 1 1 := rfl
@[simp] lemma blockMat4_12 : blockMat4 B11 B12 B21 B22 1 2 = B12 1 0 := rfl
@[simp] lemma blockMat4_13 : blockMat4 B11 B12 B21 B22 1 3 = B12 1 1 := rfl
@[simp] lemma blockMat4_20 : blockMat4 B11 B12 B21 B22 2 0 = B21 0 0 := rfl
@[simp] lemma blockMat4_21 : blockMat4 B11 B12 B21 B22 2 1 = B21 0 1 := rfl
@[simp] lemma blockMat4_22 : blockMat4 B11 B12 B21 B22 2 2 = B22 0 0 := rfl
@[simp] lemma blockMat4_23 : blockMat4 B11 B12 B21 B22 2 3 = B22 0 1 := rfl
@[simp] lemma blockMat4_30 : blockMat4 B11 B12 B21 B22 3 0 = B21 1 0 := rfl
@[simp] lemma blockMat4_31 : blockMat4 B11 B12 B21 B22 3 1 = B21 1 1 := rfl
@[simp] lemma blockMat4_32 : blockMat4 B11 B12 B21 B22 3 2 = B22 1 0 := rfl
@[simp] lemma blockMat4_33 : blockMat4 B11 B12 B21 B22 3 3 = B22 1 1 := rfl

end BlockMat4Simp

end Constructors

end Papers.arxiv_2609_32374
