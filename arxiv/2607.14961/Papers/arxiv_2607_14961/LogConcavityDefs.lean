module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johann Stumpenhusen, "On the Log-Concavity
   of the D'Arcais Polynomials for Normalised Functions", arXiv:2607.14961,
   https://arxiv.org/abs/2607.14961v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Papers.arxiv_2607_14961.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizontal, Vertical, and Skew Log-Concavity for Polynomial Sequences

This module formalizes horizontal, vertical, and skew log-concavity for sequences of polynomials
$(F_n(X))_{n \in \mathbb{N}}$, bridging directly to `IsLogConcaveAt` from
`PaperLib.Combinatorics.Enumerative.LogConcaveSeq`, and proves the renormalisation transfer
properties relating $A_n^g(X) = n! P_n^g(X)$ and $P_n^g(X)$.

## Main declarations

- `IsHorizLogConcaveAt`, `isHorizLogConcaveAt_def`, `isHorizLogConcaveAt_iff`: horizontal
  log-concavity $f_n(k)^2 \ge f_n(k + 1) f_n(k - 1)$ at $k \ge 1$ for $n \in \mathbb{N}$.
- `IsVertLogConcaveAt`, `isVertLogConcaveAt_def`, `isVertLogConcaveAt_iff`: vertical
  log-concavity $f_n(k)^2 \ge f_{n + 1}(k) f_{n - 1}(k)$ at $n \ge 1$ for $k \in \mathbb{N}$.
- `IsSkewLogConcaveAt`, `isSkewLogConcaveAt_def`, `isSkewLogConcaveAt_iff`,
  `isSkewLogConcaveAt_iff_isLogConcaveAt`: skew log-concavity
  $f_n(n - k)^2 \ge f_{n + 1}(n + 1 - k) f_{n - 1}(n - 1 - k)$ at $k \in \mathbb{N}$ for
  $n \ge k + 1$.
- `dArcaisRenormCoeff_nonneg`, `dArcaisCoeff_nonneg`: non-negativity of D'Arcais coefficients
  for non-negative arithmetic functions.
- `isHorizLogConcaveAt_dArcaisRenormPoly_iff`, `isVertLogConcaveAt_dArcaisPoly_of_renorm`,
  `isSkewLogConcaveAt_dArcaisPoly_of_renorm`: transfer of log-concavity from $A_n^g(X)$ to
  $P_n^g(X)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.14961`):

- Section 1.3 (Definition 1.4): `IsHorizLogConcaveAt`, `IsVertLogConcaveAt`.
- Section 1.3: `IsSkewLogConcaveAt`.
- Section 2: `isHorizLogConcaveAt_dArcaisRenormPoly_iff`,
  `isVertLogConcaveAt_dArcaisPoly_of_renorm`, `isSkewLogConcaveAt_dArcaisPoly_of_renorm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_14961

open ArithmeticFunction Finset Nat Polynomial

/-! ### Horizontal, vertical, and skew log-concavity predicates -/

section Predicates

variable {R : Type*} [CommSemiring R] [PartialOrder R]

/-- A polynomial sequence $(F_n(X))_{n \in \mathbb{N}}$ is *horizontally log-concave* at
$k \in \mathbb{N} \setminus \{0\}$ for $n \in \mathbb{N}$ if $1 \le k$ and
$f_n(k - 1) f_n(k + 1) \le f_n(k)^2$. -/
def IsHorizLogConcaveAt (F : ℕ → Polynomial R) (n k : ℕ) : Prop :=
  IsLogConcaveAt (fun j ↦ (F n).coeff j) k

/-- Definitional unfolding of `IsHorizLogConcaveAt`. -/
lemma isHorizLogConcaveAt_def (F : ℕ → Polynomial R) (n k : ℕ) :
    IsHorizLogConcaveAt F n k =
      (1 ≤ k ∧ (F n).coeff (k - 1) * (F n).coeff (k + 1) ≤ (F n).coeff k ^ 2) := rfl

/-- Simplification characterization of `IsHorizLogConcaveAt`. -/
@[simp, grind =]
lemma isHorizLogConcaveAt_iff {F : ℕ → Polynomial R} {n k : ℕ} :
    IsHorizLogConcaveAt F n k ↔
      1 ≤ k ∧ (F n).coeff (k - 1) * (F n).coeff (k + 1) ≤ (F n).coeff k ^ 2 := Iff.rfl

/-- A polynomial sequence $(F_n(X))_{n \in \mathbb{N}}$ is *vertically log-concave* at
$n \in \mathbb{N} \setminus \{0\}$ for $k \in \mathbb{N}$ if $1 \le n$ and
$f_{n - 1}(k) f_{n + 1}(k) \le f_n(k)^2$. -/
def IsVertLogConcaveAt (F : ℕ → Polynomial R) (k n : ℕ) : Prop :=
  IsLogConcaveAt (fun m ↦ (F m).coeff k) n

/-- Definitional unfolding of `IsVertLogConcaveAt`. -/
lemma isVertLogConcaveAt_def (F : ℕ → Polynomial R) (k n : ℕ) :
    IsVertLogConcaveAt F k n =
      (1 ≤ n ∧ (F (n - 1)).coeff k * (F (n + 1)).coeff k ≤ (F n).coeff k ^ 2) := rfl

/-- Simplification characterization of `IsVertLogConcaveAt`. -/
@[simp, grind =]
lemma isVertLogConcaveAt_iff {F : ℕ → Polynomial R} {k n : ℕ} :
    IsVertLogConcaveAt F k n ↔
      1 ≤ n ∧ (F (n - 1)).coeff k * (F (n + 1)).coeff k ≤ (F n).coeff k ^ 2 := Iff.rfl

/-- A polynomial sequence $(F_n(X))_{n \in \mathbb{N}}$ is *skewly log-concave* at
$k \in \mathbb{N}$ for $n \in \mathbb{N}_{\ge k + 1}$ if $k + 1 \le n$ and
$f_{n - 1}(n - 1 - k) f_{n + 1}(n + 1 - k) \le f_n(n - k)^2$. -/
def IsSkewLogConcaveAt (F : ℕ → Polynomial R) (k n : ℕ) : Prop :=
  k + 1 ≤ n ∧
    (F (n - 1)).coeff (n - 1 - k) * (F (n + 1)).coeff (n + 1 - k) ≤ (F n).coeff (n - k) ^ 2

/-- Definitional unfolding of `IsSkewLogConcaveAt`. -/
lemma isSkewLogConcaveAt_def (F : ℕ → Polynomial R) (k n : ℕ) :
    IsSkewLogConcaveAt F k n =
      (k + 1 ≤ n ∧
        (F (n - 1)).coeff (n - 1 - k) * (F (n + 1)).coeff (n + 1 - k) ≤
          (F n).coeff (n - k) ^ 2) := rfl

/-- Simplification characterization of `IsSkewLogConcaveAt`. -/
@[simp, grind =]
lemma isSkewLogConcaveAt_iff {F : ℕ → Polynomial R} {k n : ℕ} :
    IsSkewLogConcaveAt F k n ↔
      k + 1 ≤ n ∧
        (F (n - 1)).coeff (n - 1 - k) * (F (n + 1)).coeff (n + 1 - k) ≤
          (F n).coeff (n - k) ^ 2 := Iff.rfl

/-- Equivalence between `IsSkewLogConcaveAt` at $k$ for $n \ge k + 1$ and `IsLogConcaveAt` along
the diagonal $m \mapsto f_{k + m}(m)$ at index $n - k$. -/
theorem isSkewLogConcaveAt_iff_isLogConcaveAt {F : ℕ → Polynomial R} {k n : ℕ} (hn : k + 1 ≤ n) :
    IsSkewLogConcaveAt F k n ↔
      IsLogConcaveAt (fun m ↦ (F (k + m)).coeff m) (n - k) := by
  rw [isSkewLogConcaveAt_iff, isLogConcaveAt_iff]
  have h1 : 1 ≤ n - k := by omega
  have h2 : n - k - 1 = n - 1 - k := by omega
  have h3 : n - k + 1 = n + 1 - k := by omega
  have h4 : k + (n - 1 - k) = n - 1 := by omega
  have h5 : k + (n + 1 - k) = n + 1 := by omega
  have h6 : k + (n - k) = n := by omega
  simp only [hn, h1, true_and, h2, h3, h4, h5, h6]

end Predicates

/-! ### Non-negativity and renormalisation transfer between $A_n^g(X)$ and $P_n^g(X)$ -/

section Nonnegativity

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]

/-- If $g(m) \ge 0$ for all $m \in \mathbb{N}$, then $a_n^g(k) \ge 0$ for all
$n, k \in \mathbb{N}$. -/
theorem dArcaisRenormCoeff_nonneg {g : ArithmeticFunction R} (hg : ∀ m, 0 ≤ g m)
    (n k : ℕ) : 0 ≤ dArcaisRenormCoeff g n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      cases k with
      | zero => simp
      | succ k => simp
    | succ n =>
      cases k with
      | zero => simp
      | succ k =>
        rw [dArcaisRenormCoeff_succ]
        refine Finset.sum_nonneg fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hdesc : (0 : R) ≤ ((n.descFactorial (m - 1) : ℕ) : R) := Nat.cast_nonneg _
        exact mul_nonneg (mul_nonneg hdesc (hg m)) (ih (n + 1 - m) (by omega) k)

end Nonnegativity

section Transfer

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma inv_factorial_mul_le_sq {n : ℕ} (hn1 : 1 ≤ n) :
    (algebraMap ℚ R (((n - 1).factorial : ℚ)⁻¹)) *
      (algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹)) ≤
      (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) ^ 2 := by
  have hfac_eq : ((n - 1).factorial : R) * ((n + 1).factorial : R) =
      ((n + 1 : R) / (n : R)) * (n.factorial : R) ^ 2 := by
    have hn_ne : (n : R) ≠ 0 := (Nat.cast_ne_zero (R := R)).mpr (by omega)
    have hsucc : ((n + 1).factorial : R) = (n + 1 : R) * (n.factorial : R) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hpred : (n.factorial : R) = (n : R) * ((n - 1).factorial : R) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    rw [hsucc, hpred]
    field_simp
  have hfac_le : (n.factorial : R) ^ 2 ≤ ((n - 1).factorial : R) * ((n + 1).factorial : R) := by
    rw [hfac_eq]
    have hn_pos : (0 : R) < (n : R) := Nat.cast_pos.mpr (by omega)
    have hratio : (1 : R) ≤ (n + 1 : R) / (n : R) := by
      rw [one_le_div hn_pos]
      linarith
    nlinarith [sq_nonneg (n.factorial : R)]
  simp only [map_inv₀, map_natCast, sq, ← mul_inv]
  have hpos_lhs : (0 : R) < (n.factorial : R) * (n.factorial : R) := by positivity
  rw [inv_le_inv₀ (by positivity) hpos_lhs]
  simpa [sq] using hfac_le

/-- If $g(m) \ge 0$ for all $m \in \mathbb{N}$, then $p_n^g(k) \ge 0$ for all
$n, k \in \mathbb{N}$. -/
theorem dArcaisCoeff_nonneg {g : ArithmeticFunction R} (hg : ∀ m, 0 ≤ g m)
    (n k : ℕ) : 0 ≤ dArcaisCoeff g n k := by
  rw [dArcaisCoeff_eq_inv_factorial_mul]
  have hinv : (0 : R) ≤ algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := by
    rw [map_inv₀, map_natCast]
    positivity
  exact mul_nonneg hinv (dArcaisRenormCoeff_nonneg hg n k)

/-- Horizontal log-concavity of $A_n^g(X)$ and $P_n^g(X)$ are equivalent at every point. -/
theorem isHorizLogConcaveAt_dArcaisRenormPoly_iff (g : ArithmeticFunction R) (n k : ℕ) :
    IsHorizLogConcaveAt (dArcaisRenormPoly g) n k ↔
      IsHorizLogConcaveAt (dArcaisPoly g) n k := by
  simp only [isHorizLogConcaveAt_iff, ← dArcaisRenormCoeff_def, ← dArcaisCoeff_def,
    dArcaisRenormCoeff_eq_factorial_mul]
  refine and_congr_right fun _ ↦ ?_
  have hpos : (0 : R) < (n.factorial : R) ^ 2 := by positivity
  have hmul : ((n.factorial : R) * dArcaisCoeff g n (k - 1)) *
      ((n.factorial : R) * dArcaisCoeff g n (k + 1)) =
      (n.factorial : R) ^ 2 * (dArcaisCoeff g n (k - 1) * dArcaisCoeff g n (k + 1)) := by ring
  have hsq : ((n.factorial : R) * dArcaisCoeff g n k) ^ 2 =
      (n.factorial : R) ^ 2 * dArcaisCoeff g n k ^ 2 := by ring
  rw [hmul, hsq, mul_le_mul_iff_right₀ hpos]

/-- Vertical log-concavity of $A_n^g(X)$ at $n$ for $k$ implies vertical log-concavity of $P_n^g(X)$
at $n$ for $k$ whenever $a_{n-1}^g(k) a_{n+1}^g(k) \ge 0$. -/
theorem isVertLogConcaveAt_dArcaisPoly_of_renorm {g : ArithmeticFunction R} {k n : ℕ}
    (hnonneg : 0 ≤ dArcaisRenormCoeff g (n - 1) k * dArcaisRenormCoeff g (n + 1) k)
    (hvert : IsVertLogConcaveAt (dArcaisRenormPoly g) k n) :
    IsVertLogConcaveAt (dArcaisPoly g) k n := by
  rw [isVertLogConcaveAt_iff] at hvert ⊢
  refine ⟨hvert.1, ?_⟩
  simp only [← dArcaisCoeff_def, dArcaisCoeff_eq_inv_factorial_mul]
  have hinv_le := inv_factorial_mul_le_sq (R := R) hvert.1
  have h1 : (algebraMap ℚ R (((n - 1).factorial : ℚ)⁻¹) * dArcaisRenormCoeff g (n - 1) k) *
      (algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * dArcaisRenormCoeff g (n + 1) k) =
      (algebraMap ℚ R (((n - 1).factorial : ℚ)⁻¹) *
        algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹)) *
        (dArcaisRenormCoeff g (n - 1) k * dArcaisRenormCoeff g (n + 1) k) := by ring
  have h2 : (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * dArcaisRenormCoeff g n k) ^ 2 =
      (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) ^ 2 * dArcaisRenormCoeff g n k ^ 2 := by ring
  rw [h1, h2]
  exact le_trans (mul_le_mul_of_nonneg_right hinv_le hnonneg)
    (mul_le_mul_of_nonneg_left hvert.2 (sq_nonneg _))

/-- Skew log-concavity of $A_n^g(X)$ at $k$ for $n$ implies skew log-concavity of $P_n^g(X)$ at $k$
for $n$ whenever $a_{n-1}^g(n - 1 - k) a_{n+1}^g(n + 1 - k) \ge 0$. -/
theorem isSkewLogConcaveAt_dArcaisPoly_of_renorm {g : ArithmeticFunction R} {k n : ℕ}
    (hnonneg : 0 ≤ dArcaisRenormCoeff g (n - 1) (n - 1 - k) *
      dArcaisRenormCoeff g (n + 1) (n + 1 - k))
    (hskew : IsSkewLogConcaveAt (dArcaisRenormPoly g) k n) :
    IsSkewLogConcaveAt (dArcaisPoly g) k n := by
  rw [isSkewLogConcaveAt_iff] at hskew ⊢
  refine ⟨hskew.1, ?_⟩
  simp only [← dArcaisCoeff_def, dArcaisCoeff_eq_inv_factorial_mul]
  have hinv_le := inv_factorial_mul_le_sq (R := R) (by omega : 1 ≤ n)
  have h1 : (algebraMap ℚ R (((n - 1).factorial : ℚ)⁻¹) *
        dArcaisRenormCoeff g (n - 1) (n - 1 - k)) *
      (algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
        dArcaisRenormCoeff g (n + 1) (n + 1 - k)) =
      (algebraMap ℚ R (((n - 1).factorial : ℚ)⁻¹) *
        algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹)) *
        (dArcaisRenormCoeff g (n - 1) (n - 1 - k) *
          dArcaisRenormCoeff g (n + 1) (n + 1 - k)) := by ring
  have h2 : (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * dArcaisRenormCoeff g n (n - k)) ^ 2 =
      (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) ^ 2 * dArcaisRenormCoeff g n (n - k) ^ 2 := by ring
  rw [h1, h2]
  exact le_trans (mul_le_mul_of_nonneg_right hinv_le hnonneg)
    (mul_le_mul_of_nonneg_left hskew.2 (sq_nonneg _))

end Transfer

end Papers.arxiv_2607_14961
