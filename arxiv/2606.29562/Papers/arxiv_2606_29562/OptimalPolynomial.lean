module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "The QAOA on the ring of
   disagrees", arXiv:2606.29562, https://arxiv.org/abs/2606.29562. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2606_29562.Defs

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Existence of Optimal QSP Laurent Polynomials

This module formalizes Appendix C and the Chebyshev polynomial properties used in Sections 4 and 5
of Kunal Marwaha, *"The QAOA on the ring of disagrees"* (`arXiv:2606.29562`):

- Bounds and Laurent-polynomial expansions of Chebyshev polynomials of the second kind $U_p$
  (`chebyshevU_ge_of_one_le`, `abs_chebyshevU_le_of_abs_le_one`, `aeval_chebyshevU_halfSum`).
- Root structure of $f(y) = -1 + (y/4 + 1) V(y/2 + 1)^2 / V(1)^2$
  (`auxPoly_simple_zero_and_nonreal_roots`, `main.tex` Appendix C, L1001
  `\label{lem:roots_generic}`).
- Existence of a QSP pair $(A, B) \in \mathcal{S}_{2p-1}$ with $B^\# = -B$ realizing any target
  amplitude $(z + z^{-1}) \frac{V((z^2 + z^{-2})/2)}{2 V(1)}$
  (`exists_laurentPair_of_chebyshev_hyp`, `main.tex` Appendix C, L1030
  `\label{claim:find_poly_pair_from_cheby}`).
-/

public section

namespace Papers.arxiv_2606_29562

open Complex Finset Polynomial
open scoped BigOperators ComplexConjugate LaurentPolynomial Polynomial

/-! ### 1. Bounds and Laurent expansions of Chebyshev polynomials $U_p$ -/

/-- For $y \ge 1$ and $p \in \mathbb{N}$, $U_p(y) \ge p + 1$ (`main.tex` L494). -/
theorem chebyshevU_ge_of_one_le (p : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    (p + 1 : ℝ) ≤ (Polynomial.Chebyshev.U ℝ (p : ℤ)).eval y := by
  suffices h :
      (p + 1 : ℝ) ≤ (Polynomial.Chebyshev.U ℝ (p : ℤ)).eval y ∧
      (Polynomial.Chebyshev.U ℝ ((p : ℤ) - 1)).eval y + 1 ≤
        (Polynomial.Chebyshev.U ℝ (p : ℤ)).eval y from h.1
  induction p with
  | zero =>
    simp [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_neg_one]
  | succ p ih =>
    have hrec := Polynomial.Chebyshev.U_add_one (R := ℝ) (p : ℤ)
    have hev : (Polynomial.Chebyshev.U ℝ ((p + 1 : ℕ) : ℤ)).eval y =
        2 * y * (Polynomial.Chebyshev.U ℝ (p : ℤ)).eval y -
          (Polynomial.Chebyshev.U ℝ ((p : ℤ) - 1)).eval y := by
      push_cast
      rw [hrec]
      simp [Polynomial.eval_sub, Polynomial.eval_mul]
    have hpos : 0 ≤ (Polynomial.Chebyshev.U ℝ (p : ℤ)).eval y := by linarith [ih.1]
    have hstep :
        (Polynomial.Chebyshev.U ℝ (p : ℤ)).eval y + 1 ≤
          (Polynomial.Chebyshev.U ℝ ((p + 1 : ℕ) : ℤ)).eval y := by
      rw [hev]
      nlinarith [ih.2, hy, hpos]
    refine ⟨?_, ?_⟩
    · have hcast : ((p + 1 : ℕ) : ℝ) + 1 = (p : ℝ) + 1 + 1 := by push_cast; ring
      linarith [ih.1, hstep, hcast]
    · have hsub : ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ) := by omega
      rw [hsub]
      exact hstep

private lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) :
    |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hadd : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
    rw [hadd, Real.sin_add]
    calc
      |Real.sin ((n : ℝ) * θ) * Real.cos θ + Real.cos ((n : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((n : ℝ) * θ) * Real.cos θ| + |Real.cos ((n : ℝ) * θ) * Real.sin θ| :=
          abs_add_le _ _
      _ = |Real.sin ((n : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((n : ℝ) * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((n : ℝ) * θ)| * 1 + 1 * |Real.sin θ| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ (n : ℝ) * |Real.sin θ| + |Real.sin θ| := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * |Real.sin θ| := by push_cast; ring

/-- For $-1 \le y \le 1$ and $p \in \mathbb{N}$, $|U_p(y)| \le p + 1$ (`main.tex` L494). -/
theorem abs_chebyshevU_le_of_abs_le_one (p : ℕ) {y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    |(Polynomial.Chebyshev.U ℝ (p : ℤ)).eval y| ≤ (p + 1 : ℝ) := by
  let θ := Real.arccos y
  have hcos : Real.cos θ = y := Real.cos_arccos hy1 hy2
  by_cases hsin : Real.sin θ = 0
  · have hsq : Real.cos θ ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq θ
      rw [hsin] at this; linarith
    have hy_cases : y = 1 ∨ y = -1 := by
      rw [hcos] at hsq
      have : (y - 1) * (y + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hy_cases with rfl | rfl
    · rw [Polynomial.Chebyshev.U_eval_one]
      have hnn : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
      push_cast
      rw [abs_of_nonneg hnn]
    · rw [Polynomial.Chebyshev.U_eval_neg_one, abs_mul]
      have hneg1 : |(((p : ℤ).negOnePow : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (p : ℤ).negOnePow with h | h <;> simp [h]
      have hnn : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
      push_cast
      rw [hneg1, one_mul, abs_of_nonneg hnn]
  · have hpos : 0 < |Real.sin θ| := abs_pos.mpr hsin
    have hmul : |(Polynomial.Chebyshev.U ℝ (p : ℤ)).eval y| * |Real.sin θ| ≤
        (p + 1 : ℝ) * |Real.sin θ| := by
      rw [← abs_mul, ← hcos, Polynomial.Chebyshev.U_real_cos]
      have hcast : ((p : ℤ) + 1 : ℝ) * θ = ((p + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [hcast]
      simpa [Nat.cast_add, Nat.cast_one] using abs_sin_nat_mul_le (p + 1) θ
    exact le_of_mul_le_mul_right hmul hpos

/-- The cosine-substitution Laurent polynomial
$\frac{1}{2}(z^2 + z^{-2}) \in \mathbb{R}[z, z^{-1}]$. -/
noncomputable def laurentCosTwo : ℝ[T;T⁻¹] :=
  LaurentPolynomial.C ((2 : ℝ)⁻¹) * (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2))

/-- Laurent polynomial expansion of $U_p((z^2 + z^{-2})/2)$:
$U_p((z^2 + z^{-2})/2) = \sum_{j=0}^{p} z^{2p - 4j}$. -/
theorem aeval_chebyshevU_laurentCosTwo (p : ℕ) :
    Polynomial.aeval laurentCosTwo (Polynomial.Chebyshev.U ℝ (p : ℤ)) =
      ∑ j ∈ Finset.range (p + 1), LaurentPolynomial.T (2 * (p : ℤ) - 4 * (j : ℤ)) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    match p with
    | 0 =>
      simp [Polynomial.Chebyshev.U_zero]
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, map_mul, map_ofNat,
        Polynomial.aeval_X, laurentCosTwo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h2 : (2 : ℝ[T;T⁻¹]) * LaurentPolynomial.C ((2 : ℝ)⁻¹) = 1 := by
        change LaurentPolynomial.C (2 : ℝ) * LaurentPolynomial.C ((2 : ℝ)⁻¹) = 1
        rw [← map_mul]; norm_num
      rw [← mul_assoc, h2, one_mul]
      norm_num
    | p + 2 =>
      have hrec := Polynomial.Chebyshev.U_add_two (R := ℝ) (p : ℤ)
      have hcast : ((p + 2 : ℕ) : ℤ) = (p : ℤ) + 2 := by omega
      rw [hcast, hrec, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X]
      have h1 := ih (p + 1) (by omega)
      have h0 := ih p (by omega)
      have hcast1 : ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 := by omega
      rw [← hcast1, h1, h0]
      have h2 : (2 : ℝ[T;T⁻¹]) * laurentCosTwo =
          LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) := by
        rw [laurentCosTwo, ← mul_assoc]
        have hc : (2 : ℝ[T;T⁻¹]) * LaurentPolynomial.C ((2 : ℝ)⁻¹) = 1 := by
          change LaurentPolynomial.C (2 : ℝ) * LaurentPolynomial.C ((2 : ℝ)⁻¹) = 1
          rw [← map_mul]; norm_num
        rw [hc, one_mul]
      rw [h2, add_mul, Finset.mul_sum, Finset.mul_sum]
      have hA :
          ∑ j ∈ Finset.range (p + 2),
              (LaurentPolynomial.T (2 : ℤ) : ℝ[T;T⁻¹]) *
                LaurentPolynomial.T (2 * ((p + 1 : ℕ) : ℤ) - 4 * (j : ℤ)) =
          ∑ j ∈ Finset.range (p + 2),
              LaurentPolynomial.T (2 * ((p + 2 : ℕ) : ℤ) - 4 * (j : ℤ)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← LaurentPolynomial.T_add]
        congr 1; omega
      have hB :
          ∑ j ∈ Finset.range (p + 2),
              (LaurentPolynomial.T (-2 : ℤ) : ℝ[T;T⁻¹]) *
                LaurentPolynomial.T (2 * ((p + 1 : ℕ) : ℤ) - 4 * (j : ℤ)) =
          (∑ j ∈ Finset.range (p + 1),
              LaurentPolynomial.T (2 * (p : ℤ) - 4 * (j : ℤ))) +
            LaurentPolynomial.T (2 * ((p + 2 : ℕ) : ℤ) - 4 * ((p + 2 : ℕ) : ℤ)) := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          rw [← LaurentPolynomial.T_add]
          congr 1; omega
        · rw [← LaurentPolynomial.T_add]
          congr 1; omega
      rw [hA, hB]
      conv_rhs => rw [Finset.sum_range_succ]
      abel

/-- Even-case Chebyshev Laurent identity (`main.tex` L490):
$(z + z^{-1}) U_p((z^2 + z^{-2})/2) = \sum_{m=0}^{p} (z^{2m+1} + z^{-(2m+1)})$. -/
theorem mul_add_inv_chebyshevU (p : ℕ) :
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) *
        Polynomial.aeval laurentCosTwo (Polynomial.Chebyshev.U ℝ (p : ℤ)) =
      ∑ m ∈ Finset.range (p + 1),
        (LaurentPolynomial.T (2 * (m : ℤ) + 1) + LaurentPolynomial.T (-(2 * (m : ℤ) + 1))) := by
  induction p with
  | zero =>
    simp [Polynomial.Chebyshev.U_zero]
  | succ p ih =>
    rw [Finset.sum_range_succ, ← ih]
    rw [aeval_chebyshevU_laurentCosTwo (p + 1), aeval_chebyshevU_laurentCosTwo p]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ]
    have hsplit : ∀ n : ℕ,
        ∑ j ∈ Finset.range n,
            ((LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) + LaurentPolynomial.T (-1)) *
              LaurentPolynomial.T (2 * ((p + 1 : ℕ) : ℤ) - 4 * (j : ℤ)) =
          (∑ j ∈ Finset.range n,
            LaurentPolynomial.T (2 * ((p + 1 : ℕ) : ℤ) + 1 - 4 * (j : ℤ))) +
          (∑ j ∈ Finset.range n,
            LaurentPolynomial.T (2 * ((p + 1 : ℕ) : ℤ) - 1 - 4 * (j : ℤ))) := by
      intro n
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [add_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      congr 2 <;> omega
    have hsplit_p :
        ∑ j ∈ Finset.range (p + 1),
            ((LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) + LaurentPolynomial.T (-1)) *
              LaurentPolynomial.T (2 * (p : ℤ) - 4 * (j : ℤ)) =
          (∑ j ∈ Finset.range (p + 1),
            LaurentPolynomial.T (2 * (p : ℤ) + 1 - 4 * (j : ℤ))) +
          (∑ j ∈ Finset.range (p + 1),
            LaurentPolynomial.T (2 * (p : ℤ) - 1 - 4 * (j : ℤ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [add_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      congr 2 <;> omega
    rw [hsplit (p + 1), hsplit_p, add_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    have hshift :
        ∑ j ∈ Finset.range (p + 1),
            (LaurentPolynomial.T (2 * ((p + 1 : ℕ) : ℤ) + 1 - 4 * (j : ℤ)) : ℝ[T;T⁻¹]) =
          LaurentPolynomial.T (2 * ((p + 1 : ℕ) : ℤ) + 1) +
            ∑ j ∈ Finset.range p,
              LaurentPolynomial.T (2 * (p : ℤ) - 1 - 4 * (j : ℤ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, sub_zero, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 1; omega
    have hshift2 :
        ∑ j ∈ Finset.range (p + 1),
            (LaurentPolynomial.T (2 * ((p + 1 : ℕ) : ℤ) - 1 - 4 * (j : ℤ)) : ℝ[T;T⁻¹]) =
          ∑ j ∈ Finset.range (p + 1),
            LaurentPolynomial.T (2 * (p : ℤ) + 1 - 4 * (j : ℤ)) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1; omega
    have hlast :
        ∑ j ∈ Finset.range (p + 1),
            (LaurentPolynomial.T (2 * (p : ℤ) - 1 - 4 * (j : ℤ)) : ℝ[T;T⁻¹]) =
          (∑ j ∈ Finset.range p,
            LaurentPolynomial.T (2 * (p : ℤ) - 1 - 4 * (j : ℤ))) +
          LaurentPolynomial.T (1 + (2 * ((p + 1 : ℕ) : ℤ) - 4 * ((p + 1 : ℕ) : ℤ))) := by
      rw [Finset.sum_range_succ]
      congr 2; omega
    have hneg :
        (-1 : ℤ) + (2 * ((p + 1 : ℕ) : ℤ) - 4 * ((p + 1 : ℕ) : ℤ)) =
          -(2 * ((p + 1 : ℕ) : ℤ) + 1) := by omega
    rw [hshift, hshift2, hlast, hneg]
    ring

/-- Odd-case Chebyshev Laurent identity (`main.tex` L709):
$U_p((z^2 + z^{-2})/2) + U_{p-1}((z^2 + z^{-2})/2) = \sum_{m=-p}^{p} z^{2m}$. -/
theorem chebyshevU_add_prev_laurentCosTwo {p : ℕ} (hp : 1 ≤ p) :
    Polynomial.aeval laurentCosTwo
        (Polynomial.Chebyshev.U ℝ (p : ℤ) + Polynomial.Chebyshev.U ℝ ((p - 1 : ℕ) : ℤ)) =
      ∑ m ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), LaurentPolynomial.T (2 * m) := by
  rw [map_add, aeval_chebyshevU_laurentCosTwo p, aeval_chebyshevU_laurentCosTwo (p - 1)]
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1]
  -- Reindex the two ranges onto even and odd indices in `Finset.range (2 * p + 1)`
  have hIcc :
      ∑ m ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (LaurentPolynomial.T (2 * m) : ℝ[T;T⁻¹]) =
        ∑ k ∈ Finset.range (2 * p + 1), LaurentPolynomial.T (2 * (p : ℤ) - 2 * (k : ℤ)) := by
    refine Finset.sum_bij (fun m _ ↦ ((p : ℤ) - m).toNat) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(p : ℤ) - (k : ℤ), ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      congr 1; omega
  rw [hIcc]
  have hsplit : ∀ q : ℕ,
      ∑ k ∈ Finset.range (2 * q + 1),
          (LaurentPolynomial.T (2 * (p : ℤ) - 2 * (k : ℤ)) : ℝ[T;T⁻¹]) =
        (∑ j ∈ Finset.range (q + 1), LaurentPolynomial.T (2 * (p : ℤ) - 4 * (j : ℤ))) +
        (∑ j ∈ Finset.range q, LaurentPolynomial.T (2 * (p : ℤ) - 2 - 4 * (j : ℤ))) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h2 : 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have ha : 2 * (p : ℤ) - 2 * ((2 * q + 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 2 - 4 * (q : ℤ) := by
        push_cast; ring
      have hb : 2 * (p : ℤ) - 2 * ((2 * q + 1 + 1 : ℕ) : ℤ) =
          2 * (p : ℤ) - 4 * ((q + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [ha, hb]
      conv_rhs => arg 1; rw [Finset.sum_range_succ]
      conv_rhs => arg 2; rw [Finset.sum_range_succ]
      abel
  rw [hsplit p]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1; omega

/-! ### 2. Auxiliary polynomial root lemma (`main.tex` Appendix C, L1001) -/

/-- The auxiliary polynomial $f(y) = -1 + (y/4 + 1) \frac{V(y/2 + 1)^2}{V(1)^2}$
(`main.tex` L1009). -/
noncomputable def auxPoly (V : ℝ[X]) : ℝ[X] :=
  -1 + (Polynomial.C (1 / 4 : ℝ) * Polynomial.X + 1) *
    (Polynomial.C ((V.eval 1)⁻¹) * V.comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + 1)) ^ 2

theorem eval_auxPoly (V : ℝ[X]) (y : ℝ) :
    (auxPoly V).eval y =
      -1 + (y / 4 + 1) * (V.eval (y / 2 + 1) / V.eval 1) ^ 2 := by
  simp only [auxPoly, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_comp]
  have harg : (1 / 2 : ℝ) * y + 1 = y / 2 + 1 := by ring
  rw [harg]
  ring

theorem eval_auxPoly_zero {V : ℝ[X]} (hV1 : V.eval 1 ≠ 0) :
    (auxPoly V).eval 0 = 0 := by
  rw [eval_auxPoly]
  simp [div_self hV1]

/-- Factorization `auxPoly V = X * g` where `g` is strictly positive on `ℝ` (hence has no real
roots). -/
theorem exists_pos_quotient_auxPoly {V : ℝ[X]} (hV1 : 0 < V.eval 1)
    (hVgt : ∀ y : ℝ, 1 < y → V.eval 1 ≤ V.eval y)
    (hVle : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → |V.eval y| ≤ V.eval 1) :
    ∃ g : ℝ[X], auxPoly V = Polynomial.X * g ∧ ∀ y : ℝ, 0 < g.eval y := by
  have h0 : (auxPoly V).eval 0 = 0 := eval_auxPoly_zero hV1.ne'
  have hdvd : Polynomial.X ∣ auxPoly V := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h0
  obtain ⟨g, hg⟩ := hdvd
  refine ⟨g, hg, ?_⟩
  have hge_quarter : ∀ y : ℝ, -4 ≤ y → y ≠ 0 → (1 / 4 : ℝ) ≤ g.eval y := by
    intro y hy4 hy0
    have heval : y * g.eval y = -1 + (y / 4 + 1) * (V.eval (y / 2 + 1) / V.eval 1) ^ 2 := by
      have h := congr_arg (fun P : ℝ[X] ↦ P.eval y) hg
      simp only [eval_auxPoly, Polynomial.eval_mul, Polynomial.eval_X] at h
      exact h.symm
    have hg_eq : g.eval y = -1 / y + (1 / y + 1 / 4) * (V.eval (y / 2 + 1) / V.eval 1) ^ 2 := by
      field_simp [hy0] at heval ⊢
      linarith
    rw [hg_eq]
    by_cases hypos : 0 < y
    · have h1 : 1 < y / 2 + 1 := by linarith
      have hV : 1 ≤ V.eval (y / 2 + 1) / V.eval 1 :=
        (one_le_div hV1).mpr (hVgt _ h1)
      have hsq : 1 ≤ (V.eval (y / 2 + 1) / V.eval 1) ^ 2 := by nlinarith
      have hfac : 0 < 1 / y + 1 / 4 := by positivity
      nlinarith
    · have hyneg : y < 0 := lt_of_le_of_ne (not_lt.mp hypos) hy0
      have hlo : -1 ≤ y / 2 + 1 := by linarith
      have hhi : y / 2 + 1 ≤ 1 := by linarith
      have habs : |V.eval (y / 2 + 1) / V.eval 1| ≤ 1 := by
        rw [abs_div, abs_of_pos hV1]
        exact (div_le_one hV1).mpr (hVle _ hlo hhi)
      have hsq : (V.eval (y / 2 + 1) / V.eval 1) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (V.eval (y / 2 + 1) / V.eval 1)]
      have hfac : 1 / y + 1 / 4 ≤ 0 := by
        have h1 : 1 / y + 1 / 4 = (4 + y) / (4 * y) := by field_simp [hy0]
        rw [h1]
        exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      nlinarith
  intro y
  by_cases hlt : y < -4
  · have hy0 : y ≠ 0 := by linarith
    have heval : y * g.eval y = -1 + (y / 4 + 1) * (V.eval (y / 2 + 1) / V.eval 1) ^ 2 := by
      have h := congr_arg (fun P : ℝ[X] ↦ P.eval y) hg
      simp only [eval_auxPoly, Polynomial.eval_mul, Polynomial.eval_X] at h
      exact h.symm
    have hfac : y / 4 + 1 < 0 := by linarith
    have hsq : 0 ≤ (V.eval (y / 2 + 1) / V.eval 1) ^ 2 := sq_nonneg _
    have hneg : y * g.eval y < 0 := by nlinarith
    nlinarith
  · push Not at hlt
    by_cases hy0 : y = 0
    · subst hy0
      have hlim : Filter.Tendsto (fun t : ℝ ↦ g.eval t) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (g.eval 0)) := g.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (1 / 4 : ℝ) ≤ g.eval t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hge_quarter t (by linarith [Set.mem_Ioi.mp ht]) (Set.mem_Ioi.mp ht).ne'
      have hle0 : (1 / 4 : ℝ) ≤ g.eval 0 := ge_of_tendsto hlim hev
      linarith
    · linarith [hge_quarter y hlt hy0]

private lemma rootMultiplicity_map_conj (p : ℂ[X]) (z : ℂ) :
    (p.map (starRingEnd ℂ)).rootMultiplicity (conj z) = p.rootMultiplicity z := by
  by_cases hp : p = 0
  · subst hp; simp
  have hp' : p.map (starRingEnd ℂ) ≠ 0 := Polynomial.map_ne_zero hp
  have hdvd_iff : ∀ k : ℕ,
      (Polynomial.X - Polynomial.C (conj z)) ^ k ∣ p.map (starRingEnd ℂ) ↔
        (Polynomial.X - Polynomial.C z) ^ k ∣ p := by
    intro k
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q.map (starRingEnd ℂ), ?_⟩
      have h := congr_arg (Polynomial.map (starRingEnd ℂ)) hq
      have hcomp : (p.map (starRingEnd ℂ)).map (starRingEnd ℂ) = p := by
        rw [Polynomial.map_map]
        have hid : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
          ext c; simp
        rw [hid, Polynomial.map_id]
      rw [hcomp, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Complex.conj_conj] at h
      exact h
    · rintro ⟨q, hq⟩
      refine ⟨q.map (starRingEnd ℂ), ?_⟩
      have h := congr_arg (Polynomial.map (starRingEnd ℂ)) hq
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C] at h
      exact h
  apply le_antisymm
  · rw [Polynomial.le_rootMultiplicity_iff hp, ← hdvd_iff]
    exact Polynomial.pow_rootMultiplicity_dvd _ _
  · rw [Polynomial.le_rootMultiplicity_iff hp', hdvd_iff]
    exact Polynomial.pow_rootMultiplicity_dvd _ _

/-- **Lemma (`main.tex` Appendix C, L1001 `\label{lem:roots_generic}`)**:
For any real polynomial $V$ satisfying $V(1) > 0$, $V(y) \ge V(1)$ for $y > 1$, and
$|V(y)| \le V(1)$ for $-1 \le y \le 1$, the polynomial
$f(y) = -1 + (y/4 + 1) V(y/2 + 1)^2 / V(1)^2$ has a simple root at $0$, and all other complex
roots are non-real and occur in conjugate pairs with equal multiplicity. -/
theorem auxPoly_simple_zero_and_nonreal_roots {V : ℝ[X]} (hV1 : 0 < V.eval 1)
    (hVgt : ∀ y : ℝ, 1 < y → V.eval 1 ≤ V.eval y)
    (hVle : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → |V.eval y| ≤ V.eval 1) :
    (auxPoly V).rootMultiplicity 0 = 1 ∧
      ∀ z : ℂ, ((auxPoly V).map (algebraMap ℝ ℂ)).IsRoot z → z ≠ 0 →
        z.im ≠ 0 ∧
        ((auxPoly V).map (algebraMap ℝ ℂ)).rootMultiplicity (conj z) =
          ((auxPoly V).map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  obtain ⟨g, hg, hgpos⟩ := exists_pos_quotient_auxPoly hV1 hVgt hVle
  have hg0 : g.eval 0 ≠ 0 := (hgpos 0).ne'
  have hgne : g ≠ 0 := fun h ↦ by simp [h] at hg0
  refine ⟨?_, ?_⟩
  · rw [hg, Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hgne)]
    have hX : Polynomial.rootMultiplicity 0 (Polynomial.X : ℝ[X]) = 1 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C (R := ℝ) (x := 0) (y := 0)
    have hgm : g.rootMultiplicity 0 = 0 := Polynomial.rootMultiplicity_eq_zero hg0
    rw [hX, hgm]
  · intro z hz hzne
    have hmap : (auxPoly V).map (algebraMap ℝ ℂ) =
        Polynomial.X * g.map (algebraMap ℝ ℂ) := by
      rw [hg, Polynomial.map_mul, Polynomial.map_X]
    have hgz : (g.map (algebraMap ℝ ℂ)).IsRoot z := by
      rw [Polynomial.IsRoot, hmap, Polynomial.eval_mul, Polynomial.eval_X] at hz
      exact (mul_eq_zero.mp hz).resolve_left hzne
    refine ⟨?_, ?_⟩
    · intro him
      have hzreal : z = algebraMap ℝ ℂ z.re := Complex.ext rfl (by simp [him])
      rw [hzreal, Polynomial.IsRoot, Polynomial.eval_map_algebraMap,
        Polynomial.aeval_algebraMap_apply] at hgz
      have h0 : g.eval z.re = 0 := (algebraMap ℝ ℂ).injective (by simpa using hgz)
      exact (hgpos z.re).ne' h0
    · have hconj_map :
          ((auxPoly V).map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) =
            (auxPoly V).map (algebraMap ℝ ℂ) := by
        rw [Polynomial.map_map]
        congr 1
        ext r
        simp
      have hrm := rootMultiplicity_map_conj ((auxPoly V).map (algebraMap ℝ ℂ)) z
      rw [hconj_map] at hrm
      exact hrm

/-! ### 3. Existence of optimal Laurent polynomial pair (`main.tex` L1030) -/

/-- Extract the real-part polynomial of `q : ℂ[X]`. -/
private noncomputable def polyRe (q : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ q.support, Polynomial.monomial k (q.coeff k).re

/-- Extract the imaginary-part polynomial of `q : ℂ[X]`. -/
private noncomputable def polyIm (q : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ q.support, Polynomial.monomial k (q.coeff k).im

private theorem coeff_polyRe (q : ℂ[X]) (k : ℕ) : (polyRe q).coeff k = (q.coeff k).re := by
  change Polynomial.lcoeff ℝ k (polyRe q) = (q.coeff k).re
  rw [polyRe, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at hk
    rw [hk, Complex.zero_re]

private theorem coeff_polyIm (q : ℂ[X]) (k : ℕ) : (polyIm q).coeff k = (q.coeff k).im := by
  change Polynomial.lcoeff ℝ k (polyIm q) = (q.coeff k).im
  rw [polyIm, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at hk
    rw [hk, Complex.zero_im]

private theorem poly_eq_re_add_I_im (q : ℂ[X]) :
    q = (polyRe q).map (algebraMap ℝ ℂ) +
      Polynomial.C Complex.I * (polyIm q).map (algebraMap ℝ ℂ) := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    coeff_polyRe, coeff_polyIm]
  change q.coeff k = (q.coeff k).re + Complex.I * (q.coeff k).im
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im (q.coeff k)).symm

private theorem poly_map_conj_eq_re_sub_I_im (q : ℂ[X]) :
    q.map (starRingEnd ℂ) = (polyRe q).map (algebraMap ℝ ℂ) -
      Polynomial.C Complex.I * (polyIm q).map (algebraMap ℝ ℂ) := by
  ext k
  simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    coeff_polyRe, coeff_polyIm]
  apply Complex.ext <;> simp

private lemma natDegree_comp_linear {V : ℝ[X]} (a b : ℝ) (ha : a ≠ 0) :
    (V.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree = V.natDegree ∧
    (V.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).leadingCoeff =
      V.leadingCoeff * a ^ V.natDegree := by
  have hlin_deg : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X, Polynomial.natDegree_C]
      omega
  have hlin_lc : (Polynomial.C a * Polynomial.X + Polynomial.C b).leadingCoeff = a := by
    rw [Polynomial.leadingCoeff, hlin_deg, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, Polynomial.coeff_C,
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero, mul_one]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_comp, hlin_deg, mul_one]
  · rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; omega), hlin_lc]

private lemma hasLaurentParity_zero_add {f g : ℝ[T;T⁻¹]}
    (hf : HasLaurentParity 0 f) (hg : HasLaurentParity 0 g) :
    HasLaurentParity 0 (f + g) := by
  rw [hasLaurentParity_iff] at hf hg ⊢
  intro j hj
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hj
  by_cases hf0 : f.coeff j = 0
  · exact hg j (by intro hg0; simp [hf0, hg0] at hj)
  · exact hf j hf0

private lemma hasLaurentParity_zero_mul {f g : ℝ[T;T⁻¹]}
    (hf : HasLaurentParity 0 f) (hg : HasLaurentParity 0 g) :
    HasLaurentParity 0 (f * g) := by
  rw [hasLaurentParity_iff] at hf hg ⊢
  intro j hj
  rw [AddMonoidAlgebra.coeff_mul] at hj
  by_contra hnot
  apply hj
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  by_cases hsum : a + b = j
  · exfalso
    have hae := hf a (Finsupp.mem_support_iff.mp ha)
    have hbe := hg b (Finsupp.mem_support_iff.mp hb)
    simp only [Nat.cast_zero, sub_zero] at hae hbe hnot
    rw [← hsum] at hnot
    exact hnot (hae.add hbe)
  · simp [hsum]

private lemma laurentDegree_pow_le (u : ℝ[T;T⁻¹]) (k : ℕ) :
    laurentDegree (u ^ k) ≤ k * laurentDegree u := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact laurentDegree_C 1
  | succ k ih =>
    rw [pow_succ]
    calc
      laurentDegree (u ^ k * u) ≤ laurentDegree (u ^ k) + laurentDegree u :=
        laurentDegree_mul_le _ _
      _ ≤ k * laurentDegree u + laurentDegree u := Nat.add_le_add_right ih _
      _ = (k + 1) * laurentDegree u := by ring

private lemma hasLaurentParity_zero_pow {u : ℝ[T;T⁻¹]} (hu : HasLaurentParity 0 u) (k : ℕ) :
    HasLaurentParity 0 (u ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, hasLaurentParity_iff]
    intro j hj
    change (LaurentPolynomial.C (1 : ℝ)).coeff j ≠ 0 at hj
    rw [LaurentPolynomial.C_apply] at hj
    have hj0 : j = 0 := by by_contra h; simp [h] at hj
    subst hj0; simp
  | succ k ih =>
    rw [pow_succ]
    exact hasLaurentParity_zero_mul ih hu

private lemma aeval_laurent_degree_and_parity (P : ℝ[X]) (u : ℝ[T;T⁻¹])
    (hdu : laurentDegree u ≤ 2) (hpu : HasLaurentParity 0 u) :
    laurentDegree (Polynomial.aeval u P) ≤ 2 * P.natDegree ∧
      HasLaurentParity 0 (Polynomial.aeval u P) := by
  have hsum : Polynomial.aeval u P =
      ∑ k ∈ Finset.range (P.natDegree + 1), LaurentPolynomial.C (P.coeff k) * u ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range P]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.aeval_monomial, LaurentPolynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [hsum]
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      laurentDegree (LaurentPolynomial.C (P.coeff k) * u ^ k) ≤ 2 * P.natDegree ∧
      HasLaurentParity 0 (LaurentPolynomial.C (P.coeff k) * u ^ k) := by
    intro k hk
    have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨?_, ?_⟩
    · calc
        laurentDegree (LaurentPolynomial.C (P.coeff k) * u ^ k)
          ≤ laurentDegree (u ^ k) := laurentDegree_smul_le _ _
        _ ≤ k * laurentDegree u := laurentDegree_pow_le u k
        _ ≤ P.natDegree * 2 := Nat.mul_le_mul hk_le hdu
        _ = 2 * P.natDegree := mul_comm _ _
    · rw [hasLaurentParity_iff]
      intro j hj
      rw [coeff_C_mul] at hj
      have hj' : (u ^ k).coeff j ≠ 0 := right_ne_zero_of_mul hj
      exact (hasLaurentParity_iff.mp (hasLaurentParity_zero_pow hpu k)) j hj'
  refine ⟨?_, ?_⟩
  · rw [laurentDegree_le_iff]
    intro j hj
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    apply Finset.sum_eq_zero
    intro k hk
    exact laurentDegree_le_iff.mp (hterm k hk).1 j hj
  · rw [hasLaurentParity_iff]
    intro j hj
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hj
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact (hasLaurentParity_iff.mp (hterm k hk).2) j hkne

/-- Top coefficient of `Polynomial.aeval u P` when `u` has degree `≤ 2` and `u.coeff 2 = c2`. -/
private lemma coeff_two_mul_natDegree_aeval (P : ℝ[X]) (u : ℝ[T;T⁻¹])
    (hdu : laurentDegree u ≤ 2) :
    (Polynomial.aeval u P).coeff (2 * (P.natDegree : ℤ)) =
      P.leadingCoeff * (u.coeff 2) ^ P.natDegree := by
  have hpow_top : ∀ k : ℕ, (u ^ k).coeff (2 * (k : ℤ)) = (u.coeff 2) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, mul_zero]
      change (LaurentPolynomial.C (1 : ℝ)).coeff 0 = 1
      simp
    | succ k ih =>
      rw [pow_succ, pow_succ, AddMonoidAlgebra.coeff_mul]
      have hdeg_uk : laurentDegree (u ^ k) ≤ 2 * k :=
        (laurentDegree_pow_le u k).trans ((Nat.mul_le_mul_left k hdu).trans (by omega))
      have hsum :
          ∑ a ∈ (u ^ k).coeff.support, ∑ b ∈ u.coeff.support,
              (if a + b = 2 * ((k + 1 : ℕ) : ℤ) then (u ^ k).coeff a * u.coeff b else 0) =
          (u ^ k).coeff (2 * (k : ℤ)) * u.coeff 2 := by
        have hzero : ∀ a ∈ (u ^ k).coeff.support, ∀ b ∈ u.coeff.support,
            (if a + b = 2 * ((k + 1 : ℕ) : ℤ) then (u ^ k).coeff a * u.coeff b else 0) =
            (if a = 2 * (k : ℤ) ∧ b = 2 then (u ^ k).coeff (2 * (k : ℤ)) * u.coeff 2 else 0) := by
          intro a ha b hb
          have ha_le : a.natAbs ≤ 2 * k :=
            (natAbs_le_laurentDegree_of_mem_support ha).trans hdeg_uk
          have hb_le : b.natAbs ≤ 2 := (natAbs_le_laurentDegree_of_mem_support hb).trans hdu
          split_ifs with h1 h2 h2
          · rcases h2 with ⟨rfl, rfl⟩; rfl
          · exfalso; omega
          · exfalso; omega
          · rfl
        calc
          ∑ a ∈ (u ^ k).coeff.support, ∑ b ∈ u.coeff.support,
              (if a + b = 2 * ((k + 1 : ℕ) : ℤ) then (u ^ k).coeff a * u.coeff b else 0)
            = ∑ a ∈ (u ^ k).coeff.support, ∑ b ∈ u.coeff.support,
                (if a = 2 * (k : ℤ) ∧ b = 2 then
                  (u ^ k).coeff (2 * (k : ℤ)) * u.coeff 2 else 0) := by
              apply Finset.sum_congr rfl; intro a ha
              apply Finset.sum_congr rfl; intro b hb
              exact hzero a ha b hb
          _ = (u ^ k).coeff (2 * (k : ℤ)) * u.coeff 2 := by
              by_cases ha : (2 * (k : ℤ)) ∈ (u ^ k).coeff.support
              · rw [Finset.sum_eq_single (2 * (k : ℤ))]
                · by_cases hb : (2 : ℤ) ∈ u.coeff.support
                  · rw [Finset.sum_eq_single (2 : ℤ)]
                    · simp
                    · intro b _ hbne; simp [hbne]
                    · intro h; exact (h hb).elim
                  · have hb0 : u.coeff 2 = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hb
                    rw [hb0, mul_zero]
                    apply Finset.sum_eq_zero; intro b hb'
                    simp [show b ≠ 2 from fun h ↦ hb (h ▸ hb')]
                · intro a _ hane
                  apply Finset.sum_eq_zero; intro b _; simp [hane]
                · intro h; exact (h ha).elim
              · have ha0 : (u ^ k).coeff (2 * (k : ℤ)) = 0 := by
                  rwa [Finsupp.mem_support_iff, not_not] at ha
                rw [ha0, zero_mul]
                apply Finset.sum_eq_zero; intro a ha'
                apply Finset.sum_eq_zero; intro b _
                simp [show a ≠ 2 * (k : ℤ) from fun h ↦ ha (h ▸ ha')]
      simp only [Finsupp.sum]
      rw [hsum, ih]
  have hsum : Polynomial.aeval u P =
      ∑ k ∈ Finset.range (P.natDegree + 1), LaurentPolynomial.C (P.coeff k) * u ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range P]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.aeval_monomial, LaurentPolynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [hsum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_range_succ]
  have hlt_zero :
      ∑ k ∈ Finset.range P.natDegree,
          (LaurentPolynomial.C (P.coeff k) * u ^ k).coeff (2 * (P.natDegree : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hklt : k < P.natDegree := Finset.mem_range.mp hk
    rw [coeff_C_mul]
    have hdeg_uk : laurentDegree (u ^ k) ≤ 2 * k :=
      (laurentDegree_pow_le u k).trans ((Nat.mul_le_mul_left k hdu).trans (by omega))
    rw [laurentDegree_le_iff.mp hdeg_uk (2 * (P.natDegree : ℤ)) (by omega), mul_zero]
  rw [hlt_zero, zero_add, coeff_C_mul, hpow_top, Polynomial.leadingCoeff]

/-- Coefficient of $z^{4p}$ in $U^2$ for an odd-parity Laurent polynomial $U$ of degree
$\le 2p + 1$: equals $2 \cdot U.\text{coeff}(2p + 1) \cdot U.\text{coeff}(2p - 1)$. -/
private lemma coeff_four_mul_sq_of_odd_le {p : ℕ} (_hp : 1 ≤ p) {U : ℝ[T;T⁻¹]}
    (hdeg : laurentDegree U ≤ 2 * p + 1) (hpar : HasLaurentParity 1 U) :
    (U * U).coeff (4 * (p : ℤ)) =
      2 * U.coeff (2 * (p : ℤ) + 1) * U.coeff (2 * (p : ℤ) - 1) := by
  rw [AddMonoidAlgebra.coeff_mul]
  let a1 : ℤ := 2 * (p : ℤ) + 1
  let a2 : ℤ := 2 * (p : ℤ) - 1
  have hne : a1 ≠ a2 := by omega
  have hsum :
      ∑ a ∈ U.coeff.support, ∑ b ∈ U.coeff.support,
          (if a + b = 4 * (p : ℤ) then U.coeff a * U.coeff b else 0) =
        ∑ a ∈ ({a1, a2} : Finset ℤ), ∑ b ∈ ({a1, a2} : Finset ℤ),
          (if a + b = 4 * (p : ℤ) then U.coeff a * U.coeff b else 0) := by
    let S : Finset ℤ := U.coeff.support ∪ {a1, a2}
    have hsub1 : U.coeff.support ⊆ S := Finset.subset_union_left
    have hsub2 : ({a1, a2} : Finset ℤ) ⊆ S := Finset.subset_union_right
    have h1 :
        ∑ a ∈ U.coeff.support, ∑ b ∈ U.coeff.support,
            (if a + b = 4 * (p : ℤ) then U.coeff a * U.coeff b else 0) =
        ∑ a ∈ S, ∑ b ∈ S,
            (if a + b = 4 * (p : ℤ) then U.coeff a * U.coeff b else 0) := by
      rw [← Finset.sum_subset hsub1]
      · apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_subset hsub1]
        intro b _ hb
        have hb0 : U.coeff b = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hb
        simp [hb0]
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        have ha0 : U.coeff a = 0 := by rwa [Finsupp.mem_support_iff, not_not] at ha
        simp [ha0]
    have h2 :
        ∑ a ∈ ({a1, a2} : Finset ℤ), ∑ b ∈ ({a1, a2} : Finset ℤ),
            (if a + b = 4 * (p : ℤ) then U.coeff a * U.coeff b else 0) =
        ∑ a ∈ S, ∑ b ∈ S,
            (if a + b = 4 * (p : ℤ) then U.coeff a * U.coeff b else 0) := by
      have hout : ∀ a ∈ S, ∀ b ∈ S, (a ∉ ({a1, a2} : Finset ℤ) ∨ b ∉ ({a1, a2} : Finset ℤ)) →
          (if a + b = 4 * (p : ℤ) then U.coeff a * U.coeff b else 0) = 0 := by
        intro a _ b _ hor
        split_ifs with hab
        · by_cases ha0 : U.coeff a = 0
          · simp [ha0]
          · by_cases hb0 : U.coeff b = 0
            · simp [hb0]
            · exfalso
              have ha_le : a.natAbs ≤ 2 * p + 1 := by
                by_contra hgt; exact ha0 (laurentDegree_le_iff.mp hdeg a (not_le.mp hgt))
              have hb_le : b.natAbs ≤ 2 * p + 1 := by
                by_contra hgt; exact hb0 (laurentDegree_le_iff.mp hdeg b (not_le.mp hgt))
              have ha_par := (hasLaurentParity_iff.mp hpar) a ha0
              have hb_par := (hasLaurentParity_iff.mp hpar) b hb0
              obtain ⟨ka, hka⟩ := ha_par
              obtain ⟨kb, hkb⟩ := hb_par
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hor
              rcases hor with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩ <;> omega
        · rfl
      rw [← Finset.sum_subset hsub2]
      · apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.sum_subset hsub2]
        intro b hb hbnot
        exact hout a (hsub2 ha) b hb (Or.inr hbnot)
      · intro a ha hanot
        apply Finset.sum_eq_zero
        intro b hb
        exact hout a ha b hb (Or.inl hanot)
    exact h1.trans h2.symm
  simp only [Finsupp.sum]
  rw [hsum, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  have h11 : a1 + a1 ≠ 4 * (p : ℤ) := by omega
  have h12 : a1 + a2 = 4 * (p : ℤ) := by omega
  have h21 : a2 + a1 = 4 * (p : ℤ) := by omega
  have h22 : a2 + a2 ≠ 4 * (p : ℤ) := by omega
  simp only [h11, h12, h21, h22, ↓reduceIte, zero_add, add_zero]
  ring

/-- **Claim (`main.tex` Appendix C, L1030 `\label{claim:find_poly_pair_from_cheby}`)**:
Fix $p \ge 1$ and a degree-$p$ real polynomial $V(y)$ satisfying $V(1) > 0$,
$V(y) \ge V(1)$ for $y > 1$, and $|V(y)| \le V(1)$ for $-1 \le y \le 1$.
Then there exists a pair $(A, B) \in \mathcal{S}_{2p-1}$ with $B^\# = -B$ such that
$$F(z) = \frac{1}{2}(z^{-2} A(z) + z^2 A^\#(z) - i B(z) - i B^\#(z))
  = (z + z^{-1}) \frac{V((z^2 + z^{-2})/2)}{2 V(1)}.$$ -/
theorem exists_laurentPair_of_chebyshev_hyp {p : ℕ} (hp : 1 ≤ p) {V : ℝ[X]}
    (hVdeg : V.natDegree = p) (hV1 : 0 < V.eval 1)
    (hVgt : ∀ y : ℝ, 1 < y → V.eval 1 ≤ V.eval y)
    (hVle : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → |V.eval y| ≤ V.eval 1) :
    ∃ A B : ℝ[T;T⁻¹],
      (A, B) ∈ laurentPairClass (2 * p - 1) ∧
      LaurentPolynomial.invert B = -B ∧
      amplitudeLaurent A B =
        AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ)
          ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) *
            LaurentPolynomial.C ((2 * V.eval 1)⁻¹) *
            Polynomial.aeval laurentCosTwo V) := by
  -- Step 1: Factor auxPoly V = X * g over ℝ and then g = w^2 + b^2 via complex roots.
  obtain ⟨g, hg, hgpos⟩ := exists_pos_quotient_auxPoly hV1 hVgt hVle
  have hVne : V ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hV1; exact lt_irrefl 0 hV1
  have hVlc : V.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hVne
  -- Compute degree and leading coefficient of auxPoly V and g.
  have hcomp := natDegree_comp_linear (V := V) (1 / 2 : ℝ) 1 (by norm_num)
  let Vshift : ℝ[X] :=
    Polynomial.C ((V.eval 1)⁻¹) * V.comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + 1)
  have hVshift_deg : Vshift.natDegree = p := by
    dsimp only [Vshift]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hV1.ne'), show (1 : ℝ[X]) = Polynomial.C 1 from rfl,
      hcomp.1, hVdeg]
  have hVshift_lc : Vshift.leadingCoeff = V.leadingCoeff / ((2 : ℝ) ^ p * V.eval 1) := by
    dsimp only [Vshift]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      show (1 : ℝ[X]) = Polynomial.C 1 from rfl, hcomp.2, hVdeg]
    field_simp [hV1.ne']
    rw [← mul_pow]
    norm_num
  have hVshift_ne : Vshift ≠ 0 := by
    intro h0
    have hlc : Vshift.leadingCoeff = 0 := by rw [h0, Polynomial.leadingCoeff_zero]
    rw [hVshift_lc] at hlc
    exact (div_ne_zero hVlc (mul_ne_zero (by positivity) hV1.ne')) hlc
  have hlin_deg : (Polynomial.C (1 / 4 : ℝ) * Polynomial.X + 1).natDegree = 1 := by
    rw [show (1 : ℝ[X]) = Polynomial.C 1 from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X, Polynomial.natDegree_C]
      omega
  have hlin_lc : (Polynomial.C (1 / 4 : ℝ) * Polynomial.X + 1).leadingCoeff = 1 / 4 := by
    rw [Polynomial.leadingCoeff, hlin_deg, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, Polynomial.coeff_one,
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero, mul_one]
  have hlin_ne : (Polynomial.C (1 / 4 : ℝ) * Polynomial.X + 1) ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlin_lc; norm_num at hlin_lc
  have hprod_deg :
      ((Polynomial.C (1 / 4 : ℝ) * Polynomial.X + 1) * Vshift ^ 2).natDegree = 2 * p + 1 := by
    rw [Polynomial.natDegree_mul hlin_ne (pow_ne_zero 2 hVshift_ne),
      Polynomial.natDegree_pow, hlin_deg, hVshift_deg]
    omega
  have hprod_lc :
      ((Polynomial.C (1 / 4 : ℝ) * Polynomial.X + 1) * Vshift ^ 2).leadingCoeff =
        (V.leadingCoeff / ((2 : ℝ) ^ (p + 1) * V.eval 1)) ^ 2 := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hlin_lc, hVshift_lc]
    rw [pow_succ]
    field_simp [hV1.ne']
    ring
  let c : ℝ := V.leadingCoeff / ((2 : ℝ) ^ (p + 1) * V.eval 1)
  have hc_ne : c ≠ 0 := div_ne_zero hVlc (mul_ne_zero (by positivity) hV1.ne')
  have hf_deg : (auxPoly V).natDegree = 2 * p + 1 := by
    rw [auxPoly, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hprod_deg
    · rw [hprod_deg, Polynomial.natDegree_neg, Polynomial.natDegree_one]; omega
  have hf_lc : (auxPoly V).leadingCoeff = c ^ 2 := by
    rw [auxPoly, Polynomial.leadingCoeff_add_of_degree_lt]
    · exact hprod_lc
    · have hne : (Polynomial.C (1 / 4 : ℝ) * Polynomial.X + 1) * Vshift ^ 2 ≠ 0 :=
        mul_ne_zero hlin_ne (pow_ne_zero 2 hVshift_ne)
      rw [Polynomial.degree_eq_natDegree hne, hprod_deg, Polynomial.degree_neg,
        Polynomial.degree_one]
      exact_mod_cast (by omega : 0 < 2 * p + 1)
  have hgne : g ≠ 0 := fun h0 ↦ by have := hgpos 0; rw [h0, Polynomial.eval_zero] at this; linarith
  have hg_deg : g.natDegree = 2 * p := by
    have h := congr_arg Polynomial.natDegree hg
    rw [hf_deg, Polynomial.natDegree_mul Polynomial.X_ne_zero hgne, Polynomial.natDegree_X] at h
    omega
  have hg_lc : g.leadingCoeff = c ^ 2 := by
    have h := congr_arg Polynomial.leadingCoeff hg
    rw [hf_lc, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at h
    exact h.symm
  -- Factor g over ℂ into conjugate pairs.
  let gC : ℂ[X] := g.map (algebraMap ℝ ℂ)
  have hgC_ne : gC ≠ 0 := Polynomial.map_ne_zero hgne
  have hgC_deg : gC.natDegree = 2 * p := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hg_deg]
  have hgC_lc : gC.leadingCoeff = (c ^ 2 : ℂ) := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective, hg_lc]
    simp
  have hgC_splits : gC.Splits := IsAlgClosed.splits gC
  have hgC_prod :
      gC = Polynomial.C (c ^ 2 : ℂ) *
        (gC.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simpa [hgC_lc] using hgC_splits.eq_prod_roots
  have hroots_card : gC.roots.card = 2 * p := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hgC_splits, hgC_deg]
  have hroots_im_ne : ∀ z ∈ gC.roots, z.im ≠ 0 := by
    intro z hz him
    have hroot : gC.IsRoot z := (Polynomial.mem_roots hgC_ne).mp hz
    have hzreal : z = algebraMap ℝ ℂ z.re := Complex.ext rfl (by simp [him])
    rw [hzreal, Polynomial.IsRoot, Polynomial.eval_map_algebraMap,
      Polynomial.aeval_algebraMap_apply] at hroot
    have h0 : g.eval z.re = 0 := (algebraMap ℝ ℂ).injective (by simpa using hroot)
    exact (hgpos z.re).ne' h0
  have hroots_conj_count : ∀ z : ℂ, gC.roots.count (conj z) = gC.roots.count z := by
    intro z
    rw [Polynomial.count_roots, Polynomial.count_roots]
    have hconj_map : gC.map (starRingEnd ℂ) = gC := by
      dsimp only [gC]
      rw [Polynomial.map_map]
      congr 1; ext r; simp
    have hrm := rootMultiplicity_map_conj gC z
    rw [hconj_map] at hrm
    exact hrm
  let Rpos : Multiset ℂ := gC.roots.filter (fun z : ℂ ↦ 0 < z.im)
  let Rneg : Multiset ℂ := gC.roots.filter (fun z : ℂ ↦ z.im < 0)
  have hRneg_eq : Rneg = Rpos.map (starRingEnd ℂ) := by
    ext z
    rw [Multiset.count_filter, Multiset.count_map]
    by_cases hneg : z.im < 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hneg)]
      have hpos : 0 < (conj z).im := by simp [hneg]
      have hcnt :
          (Multiset.filter (fun a : ℂ ↦ z = conj a) Rpos).card = Rpos.count (conj z) := by
        rw [Multiset.count_eq_card_filter_eq]
        congr 1
        refine Multiset.filter_congr fun a _ ↦ ?_
        constructor
        · intro h; rw [h]; exact Complex.conj_conj a
        · intro h; rw [← h]; exact (Complex.conj_conj z).symm
      rw [hcnt, Multiset.count_filter, ite_eq_left_of_eq_true _ _ (eq_true hpos),
        hroots_conj_count]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hneg)]
      symm
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro a ha heq
      have haim : 0 < a.im := (Multiset.mem_filter.mp ha).2
      have hzim : z.im < 0 := by rw [heq]; simp [haim]
      exact hneg hzim
  have hRsplit : gC.roots = Rpos + Rneg := by
    ext z
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
    by_cases hmem : z ∈ gC.roots
    · have him : z.im ≠ 0 := hroots_im_ne z hmem
      rcases lt_or_gt_of_ne him with hlt | hgt
      · have hnot : ¬ (0 < z.im) := not_lt.mpr hlt.le
        simp [hnot, hlt]
      · have hnot : ¬ (z.im < 0) := not_lt.mpr hgt.le
        simp [hnot, hgt]
    · have h0 : gC.roots.count z = 0 := Multiset.count_eq_zero.mpr hmem
      simp [h0]
  have hRpos_card : Rpos.card = p := by
    have hcard := congr_arg Multiset.card hRsplit
    rw [hroots_card, Multiset.card_add, hRneg_eq, Multiset.card_map] at hcard
    omega
  -- Define q(y) = -c * ∏_{a ∈ Rpos} (y - a) = w(y) + i b(y).
  let q : ℂ[X] := Polynomial.C (-c : ℂ) * (Rpos.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  let w : ℝ[X] := polyRe q
  let b : ℝ[X] := polyIm q
  have hq_conj :
      q.map (starRingEnd ℂ) =
        Polynomial.C (-c : ℂ) * (Rneg.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    dsimp only [q]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map,
      hRneg_eq, Multiset.map_map]
    have hc_conj : (starRingEnd ℂ) (-c : ℂ) = (-c : ℂ) := by simp
    rw [hc_conj]
    congr 2
    ext a
    simp
  have hq_mul_conj : q * q.map (starRingEnd ℂ) = gC := by
    rw [hq_conj, hgC_prod]
    dsimp only [q]
    have hprod_split :
        (gC.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
          (Rpos.map fun a ↦ Polynomial.X - Polynomial.C a).prod *
            (Rneg.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [hRsplit, Multiset.map_add, Multiset.prod_add]
    rw [hprod_split]
    have hcc : Polynomial.C (-c : ℂ) * Polynomial.C (-c : ℂ) = Polynomial.C (c ^ 2 : ℂ) := by
      rw [← map_mul]; congr 1; ring
    calc
      (Polynomial.C (-c : ℂ) * (Rpos.map fun a ↦ Polynomial.X - Polynomial.C a).prod) *
          (Polynomial.C (-c : ℂ) * (Rneg.map fun a ↦ Polynomial.X - Polynomial.C a).prod)
        = (Polynomial.C (-c : ℂ) * Polynomial.C (-c : ℂ)) *
            ((Rpos.map fun a ↦ Polynomial.X - Polynomial.C a).prod *
              (Rneg.map fun a ↦ Polynomial.X - Polynomial.C a).prod) := by ring
      _ = Polynomial.C (c ^ 2 : ℂ) *
            ((Rpos.map fun a ↦ Polynomial.X - Polynomial.C a).prod *
              (Rneg.map fun a ↦ Polynomial.X - Polynomial.C a).prod) := by rw [hcc]
  have hwb_sq : w ^ 2 + b ^ 2 = g := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    have h1 : (w ^ 2 + b ^ 2).map (algebraMap ℝ ℂ) = q * q.map (starRingEnd ℂ) := by
      have hq1 : q = w.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * b.map (algebraMap ℝ ℂ) :=
        poly_eq_re_add_I_im q
      have hq2 : q.map (starRingEnd ℂ) =
          w.map (algebraMap ℝ ℂ) - Polynomial.C Complex.I * b.map (algebraMap ℝ ℂ) :=
        poly_map_conj_eq_re_sub_I_im q
      simp only [Polynomial.map_add, Polynomial.map_pow]
      have hI2 : (Polynomial.C Complex.I : ℂ[X]) * Polynomial.C Complex.I = -1 := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      calc
        w.map (algebraMap ℝ ℂ) ^ 2 + b.map (algebraMap ℝ ℂ) ^ 2
          = w.map (algebraMap ℝ ℂ) ^ 2 -
              (Polynomial.C Complex.I * Polynomial.C Complex.I) * b.map (algebraMap ℝ ℂ) ^ 2 := by
            rw [hI2]; ring
        _ = (w.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * b.map (algebraMap ℝ ℂ)) *
              (w.map (algebraMap ℝ ℂ) - Polynomial.C Complex.I * b.map (algebraMap ℝ ℂ)) := by ring
        _ = q * q.map (starRingEnd ℂ) := by rw [← hq1, ← hq2]
    exact h1.trans hq_mul_conj
  have hq_monic_prod : ((Rpos.map fun a ↦ Polynomial.X - Polynomial.C a).prod).Monic :=
    Polynomial.monic_multiset_prod_of_monic Rpos (fun a ↦ Polynomial.X - Polynomial.C a)
      fun a _ ↦ Polynomial.monic_X_sub_C a
  have hq_prod_deg : ((Rpos.map fun a ↦ Polynomial.X - Polynomial.C a).prod).natDegree = p := by
    rw [Polynomial.natDegree_multiset_prod_of_monic _ (fun P hP ↦ by
      rcases Multiset.mem_map.mp hP with ⟨a, _, rfl⟩
      exact Polynomial.monic_X_sub_C a)]
    have hmap : (Rpos.map fun a ↦ Polynomial.X - Polynomial.C a).map Polynomial.natDegree =
        Rpos.map fun _ ↦ (1 : ℕ) := by
      rw [Multiset.map_map]
      congr 1; ext a; simp
    rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, hRpos_card]
  have hq_deg : q.natDegree = p := by
    dsimp only [q]
    have hne : (-c : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr hc_ne
    rw [Polynomial.natDegree_C_mul hne, hq_prod_deg]
  have hq_lc : q.coeff p = (-c : ℂ) := by
    rw [← hq_deg, ← Polynomial.leadingCoeff]
    dsimp only [q]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hq_monic_prod.leadingCoeff,
      mul_one]
  have hw_coeff_p : w.coeff p = -c := by
    rw [coeff_polyRe, hq_lc]; simp
  have hw_coeff_gt : ∀ k : ℕ, p < k → w.coeff k = 0 := by
    intro k hk
    rw [coeff_polyRe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k),
      Complex.zero_re]
  have hw_deg : w.natDegree = p := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hw_coeff_gt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hw_coeff_p]; exact neg_ne_zero.mpr hc_ne)
  have hw_lc : w.leadingCoeff = -c := by
    rw [Polynomial.leadingCoeff, hw_deg, hw_coeff_p]
  have hb_coeff_ge : ∀ k : ℕ, p ≤ k → b.coeff k = 0 := by
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [coeff_polyIm, hq_lc]; simp
    · rw [coeff_polyIm, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k),
        Complex.zero_im]
  have hb_deg : b.natDegree ≤ p - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    exact hb_coeff_ge k (by omega)
  -- Step 2: Construct A(z) and B(z) in ℝ[T;T⁻¹].
  let yL : ℝ[T;T⁻¹] := (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ 2
  let U1 : ℝ[T;T⁻¹] := (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * Polynomial.aeval yL w
  let U2 : ℝ[T;T⁻¹] :=
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) *
      LaurentPolynomial.C ((2 * V.eval 1)⁻¹) * Polynomial.aeval laurentCosTwo V
  let A : ℝ[T;T⁻¹] := LaurentPolynomial.T 2 * (U1 + U2)
  let B : ℝ[T;T⁻¹] := (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * Polynomial.aeval yL b
  -- Basic identities on yL and laurentCosTwo.
  have hTmul : (LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have hyL_expand : yL = LaurentPolynomial.T 2 - LaurentPolynomial.C (2 : ℝ) +
      LaurentPolynomial.T (-2) := by
    dsimp only [yL]
    have h2p : (LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) ^ 2 = LaurentPolynomial.T 2 := by
      rw [LaurentPolynomial.T_pow]; norm_num
    have h2m : (LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]) ^ 2 = LaurentPolynomial.T (-2) := by
      rw [LaurentPolynomial.T_pow]; norm_num
    have hC2 : (2 : ℝ[T;T⁻¹]) = LaurentPolynomial.C (2 : ℝ) :=
      (map_ofNat LaurentPolynomial.C 2).symm
    calc
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ 2
        = LaurentPolynomial.T 1 ^ 2 - 2 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) +
            LaurentPolynomial.T (-1) ^ 2 := by ring
      _ = LaurentPolynomial.T 2 - LaurentPolynomial.C (2 : ℝ) + LaurentPolynomial.T (-2) := by
            rw [h2p, h2m, hTmul, mul_one, hC2]
  have hyL_deg : laurentDegree yL ≤ 2 := by
    rw [hyL_expand]
    rw [laurentDegree_le_iff]
    intro j hj
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, LaurentPolynomial.T_apply, LaurentPolynomial.C_apply,
      LaurentPolynomial.T_apply]
    have h1 : (2 : ℤ) ≠ j := by omega
    have h2 : j ≠ 0 := by omega
    have h3 : (-2 : ℤ) ≠ j := by omega
    simp [h1, h2, h3]
  have hyL_par : HasLaurentParity 0 yL := by
    rw [hyL_expand, hasLaurentParity_iff]
    intro j hj
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, LaurentPolynomial.T_apply, LaurentPolynomial.C_apply,
      LaurentPolynomial.T_apply] at hj
    by_cases h1 : (2 : ℤ) = j
    · subst h1; exact ⟨1, by omega⟩
    · by_cases h2 : j = 0
      · subst h2; exact ⟨0, by omega⟩
      · by_cases h3 : (-2 : ℤ) = j
        · subst h3; exact ⟨-1, by omega⟩
        · simp [h1, h2, h3] at hj
  have hyL_coeff2 : yL.coeff 2 = 1 := by
    rw [hyL_expand, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, LaurentPolynomial.T_apply, LaurentPolynomial.C_apply,
      LaurentPolynomial.T_apply]
    norm_num
  have hcos_deg : laurentDegree laurentCosTwo ≤ 2 := by
    rw [laurentCosTwo, laurentDegree_le_iff]
    intro j hj
    rw [coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply]
    have h1 : (2 : ℤ) ≠ j := by omega
    have h2 : (-2 : ℤ) ≠ j := by omega
    simp [h1, h2]
  have hcos_par : HasLaurentParity 0 laurentCosTwo := by
    rw [laurentCosTwo, hasLaurentParity_iff]
    intro j hj
    rw [coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply] at hj
    by_cases h1 : (2 : ℤ) = j
    · subst h1; exact ⟨1, by omega⟩
    · by_cases h2 : (-2 : ℤ) = j
      · subst h2; exact ⟨-1, by omega⟩
      · simp [h1, h2] at hj
  have hcos_coeff2 : laurentCosTwo.coeff 2 = 1 / 2 := by
    rw [laurentCosTwo, coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
    norm_num
  have hyL_invert : LaurentPolynomial.invert yL = yL := by
    dsimp only [yL]
    rw [map_pow, map_sub, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T, neg_neg]
    ring
  have hcos_invert : LaurentPolynomial.invert laurentCosTwo = laurentCosTwo := by
    dsimp only [laurentCosTwo]
    rw [map_mul, map_add, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      LaurentPolynomial.invert_T, neg_neg, add_comm]
  have haeval_invert : ∀ (P : ℝ[X]) (u : ℝ[T;T⁻¹]), LaurentPolynomial.invert u = u →
      LaurentPolynomial.invert (Polynomial.aeval u P) = Polynomial.aeval u P := by
    intro P u hu
    have hcomp_alg :
        (LaurentPolynomial.invert (R := ℝ)).toAlgHom.comp (Polynomial.aeval u) =
          Polynomial.aeval u := by
      apply Polynomial.algHom_ext
      simpa using hu
    exact congr_arg (fun f : ℝ[X] →ₐ[ℝ] ℝ[T;T⁻¹] ↦ f P) hcomp_alg
  have hU1_invert : LaurentPolynomial.invert U1 = -U1 := by
    dsimp only [U1]
    rw [map_mul, map_sub, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T, neg_neg,
      haeval_invert w yL hyL_invert]
    ring
  have hU2_invert : LaurentPolynomial.invert U2 = U2 := by
    dsimp only [U2]
    rw [map_mul, map_mul, map_add, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T, neg_neg,
      LaurentPolynomial.invert_C, haeval_invert V laurentCosTwo hcos_invert]
    ring
  have hB_invert : LaurentPolynomial.invert B = -B := by
    dsimp only [B]
    rw [map_mul, map_sub, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T, neg_neg,
      haeval_invert b yL hyL_invert]
    ring
  -- Check normalization A * A^# + B * B^# = 1.
  have hnorm_eq : A * LaurentPolynomial.invert A + B * LaurentPolynomial.invert B = 1 := by
    have hcos_rel : laurentCosTwo = LaurentPolynomial.C (1 / 2 : ℝ) * yL + 1 := by
      rw [hyL_expand, laurentCosTwo]
      have h1 : (1 : ℝ[T;T⁻¹]) = LaurentPolynomial.C 1 := by simp
      rw [h1]
      simp only [mul_add, mul_sub, ← map_mul]
      have hc1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      have hc2 : (2 : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
      rw [hc1, hc2]; ring
    have hplus_sq : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ 2 =
        yL + LaurentPolynomial.C 4 := by
      dsimp only [yL]
      have hC4 : (4 : ℝ[T;T⁻¹]) = LaurentPolynomial.C 4 := (map_ofNat LaurentPolynomial.C 4).symm
      calc
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ 2
          = (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ 2 +
              4 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
        _ = yL + LaurentPolynomial.C 4 := by rw [hTmul, mul_one, hC4]
    have haux_eval : Polynomial.aeval yL (auxPoly V) = U2 ^ 2 - 1 := by
      rw [auxPoly, map_add, map_neg, map_one, map_mul, map_add, map_mul, map_one,
        Polynomial.aeval_C, Polynomial.aeval_X, map_pow, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_comp]
      have hcomp_y : Polynomial.aeval yL (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + 1) =
          laurentCosTwo := by
        rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
          LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ← hcos_rel]
      rw [hcomp_y]
      dsimp only [U2]
      have hsq :
          ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) *
            LaurentPolynomial.C ((2 * V.eval 1)⁻¹) * Polynomial.aeval laurentCosTwo V) ^ 2 =
          (LaurentPolynomial.C (1 / 4 : ℝ) * yL + 1) *
            (LaurentPolynomial.C (V.eval 1)⁻¹ * Polynomial.aeval laurentCosTwo V) ^ 2 := by
        rw [mul_pow, mul_pow, hplus_sq]
        have hC : LaurentPolynomial.C ((2 * V.eval 1)⁻¹) ^ 2 =
            LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.C (V.eval 1)⁻¹ ^ 2 := by
          rw [← map_pow, ← map_pow, ← map_mul]
          congr 1; field_simp [hV1.ne']; ring
        have h1 : LaurentPolynomial.C (1 / 4 : ℝ) * (yL + LaurentPolynomial.C 4) =
            LaurentPolynomial.C (1 / 4 : ℝ) * yL + 1 := by
          rw [mul_add, ← map_mul]
          norm_num
        rw [hC]
        calc
          (yL + LaurentPolynomial.C 4) *
              (LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.C (V.eval 1)⁻¹ ^ 2) *
              Polynomial.aeval laurentCosTwo V ^ 2
            = (LaurentPolynomial.C (1 / 4 : ℝ) * (yL + LaurentPolynomial.C 4)) *
                (LaurentPolynomial.C (V.eval 1)⁻¹ ^ 2 * Polynomial.aeval laurentCosTwo V ^ 2) := by
              ring
          _ = (LaurentPolynomial.C (1 / 4 : ℝ) * yL + 1) *
                (LaurentPolynomial.C (V.eval 1)⁻¹ * Polynomial.aeval laurentCosTwo V) ^ 2 := by
              rw [h1, mul_pow]
      rw [hsq, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
      ring
    have hkey : U1 ^ 2 + B ^ 2 = U2 ^ 2 - 1 := by
      have h1 : U1 ^ 2 + B ^ 2 = Polynomial.aeval yL (Polynomial.X * (w ^ 2 + b ^ 2)) := by
        dsimp only [U1, B]
        rw [map_mul, Polynomial.aeval_X, map_add, map_pow, map_pow]
        dsimp only [yL]
        ring
      rw [h1, hwb_sq, ← hg, haux_eval]
    have hT2 : (LaurentPolynomial.T 2 : ℝ[T;T⁻¹]) * LaurentPolynomial.T (-2) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    have hA_inv : LaurentPolynomial.invert A = LaurentPolynomial.T (-2) * (-U1 + U2) := by
      dsimp only [A]
      rw [map_mul, map_add, LaurentPolynomial.invert_T, hU1_invert, hU2_invert]
    rw [hA_inv, hB_invert]
    dsimp only [A]
    calc
      LaurentPolynomial.T 2 * (U1 + U2) * (LaurentPolynomial.T (-2) * (-U1 + U2)) + B * -B
        = (LaurentPolynomial.T 2 * LaurentPolynomial.T (-2)) * (U2 ^ 2 - U1 ^ 2) - B ^ 2 := by ring
      _ = U2 ^ 2 - (U1 ^ 2 + B ^ 2) := by rw [hT2, one_mul]; ring
      _ = 1 := by rw [hkey]; ring
  -- Helper lemmas for parity & degree of (T 1 ± T (-1)) * (even-parity poly).
  have hodd_mul_even : ∀ (s : ℝ) (f : ℝ[T;T⁻¹]), HasLaurentParity 0 f →
      HasLaurentParity 1
        ((LaurentPolynomial.T 1 + LaurentPolynomial.C s * LaurentPolynomial.T (-1)) * f) := by
    intro s f hf
    rw [hasLaurentParity_iff] at hf ⊢
    intro j hj
    rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul,
      mul_assoc, coeff_C_mul, coeff_T_mul] at hj
    by_cases h1 : f.coeff (j - 1) = 0
    · have h2 : f.coeff (j + 1) ≠ 0 := by intro h2; simp [h1, h2] at hj
      obtain ⟨k, hk⟩ := hf (j + 1) h2
      exact ⟨k - 1, by omega⟩
    · obtain ⟨k, hk⟩ := hf (j - 1) h1
      exact ⟨k, by omega⟩
  have hdeg_pm : ∀ (s : ℝ) (f : ℝ[T;T⁻¹]),
      laurentDegree
          ((LaurentPolynomial.T 1 + LaurentPolynomial.C s * LaurentPolynomial.T (-1)) * f) ≤
        laurentDegree f + 1 := by
    intro s f
    rw [laurentDegree_le_iff]
    intro j hj
    rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul,
      mul_assoc, coeff_C_mul, coeff_T_mul]
    rw [laurentDegree_le_iff.mp le_rfl (j - 1) (by omega),
      laurentDegree_le_iff.mp le_rfl (j - -1) (by omega), mul_zero, add_zero]
  have hTminus : (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]) =
      LaurentPolynomial.T 1 + LaurentPolynomial.C (-1) * LaurentPolynomial.T (-1) := by
    simp [sub_eq_add_neg]
  have hTplus : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]) =
      LaurentPolynomial.T 1 + LaurentPolynomial.C 1 * LaurentPolynomial.T (-1) := by
    simp
  -- Check B degree and parity.
  have hb_aeval := aeval_laurent_degree_and_parity b yL hyL_deg hyL_par
  have hB_deg : laurentDegree B ≤ 2 * p - 1 := by
    dsimp only [B]
    rw [hTminus]
    calc
      laurentDegree ((LaurentPolynomial.T 1 + LaurentPolynomial.C (-1) * LaurentPolynomial.T (-1)) *
          Polynomial.aeval yL b)
        ≤ laurentDegree (Polynomial.aeval yL b) + 1 := hdeg_pm _ _
      _ ≤ 2 * b.natDegree + 1 := Nat.add_le_add_right hb_aeval.1 1
      _ ≤ 2 * (p - 1) + 1 := by omega
      _ = 2 * p - 1 := by omega
  have hB_par : HasLaurentParity (2 * p - 1) B := by
    have h1 : HasLaurentParity 1 B := by
      dsimp only [B]; rw [hTminus]; exact hodd_mul_even (-1) _ hb_aeval.2
    rw [hasLaurentParity_iff] at h1 ⊢
    intro j hj
    obtain ⟨k, hk⟩ := h1 j hj
    exact ⟨k - (p - 1 : ℕ), by omega⟩
  -- Check U1, U2 degrees and parities.
  have hw_aeval := aeval_laurent_degree_and_parity w yL hyL_deg hyL_par
  have hV_aeval := aeval_laurent_degree_and_parity V laurentCosTwo hcos_deg hcos_par
  have hU1_deg : laurentDegree U1 ≤ 2 * p + 1 := by
    dsimp only [U1]; rw [hTminus]
    exact (hdeg_pm _ _).trans (by omega)
  have hU2_deg : laurentDegree U2 ≤ 2 * p + 1 := by
    dsimp only [U2]
    rw [mul_assoc, hTplus]
    have hdeg_s : laurentDegree (LaurentPolynomial.C ((2 * V.eval 1)⁻¹) *
        Polynomial.aeval laurentCosTwo V) ≤ 2 * p :=
      (laurentDegree_smul_le _ _).trans (by omega)
    exact (hdeg_pm _ _).trans (by omega)
  have hU1_par : HasLaurentParity 1 U1 := by
    dsimp only [U1]; rw [hTminus]; exact hodd_mul_even (-1) _ hw_aeval.2
  have hU2_par : HasLaurentParity 1 U2 := by
    dsimp only [U2]
    rw [mul_assoc, hTplus]
    apply hodd_mul_even 1
    rw [hasLaurentParity_iff]
    intro j hj
    rw [coeff_C_mul] at hj
    exact (hasLaurentParity_iff.mp hV_aeval.2) j (right_ne_zero_of_mul hj)
  -- Check cancellation of coefficients 2p + 1 and 2p - 1 in U1 + U2.
  have hU1_top : U1.coeff (2 * (p : ℤ) + 1) = -c := by
    dsimp only [U1]
    rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T_mul, coeff_T_mul]
    have h1 : 2 * (p : ℤ) + 1 - 1 = 2 * (w.natDegree : ℤ) := by omega
    have h2 : (Polynomial.aeval yL w).coeff (2 * (p : ℤ) + 1 - -1) = 0 :=
      laurentDegree_le_iff.mp hw_aeval.1 _ (by omega)
    rw [h1, h2, sub_zero, coeff_two_mul_natDegree_aeval w yL hyL_deg, hw_lc, hyL_coeff2, one_pow,
      mul_one]
  have hU2_top : U2.coeff (2 * (p : ℤ) + 1) = c := by
    dsimp only [U2]
    rw [mul_assoc, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul,
      coeff_T_mul, coeff_C_mul, coeff_C_mul]
    have h1 : 2 * (p : ℤ) + 1 - 1 = 2 * (V.natDegree : ℤ) := by omega
    have h2 : (Polynomial.aeval laurentCosTwo V).coeff (2 * (p : ℤ) + 1 - -1) = 0 :=
      laurentDegree_le_iff.mp hV_aeval.1 _ (by omega)
    rw [h1, h2, mul_zero, add_zero, coeff_two_mul_natDegree_aeval V laurentCosTwo hcos_deg,
      hcos_coeff2, hVdeg]
    dsimp only [c]
    rw [pow_succ]
    field_simp [hV1.ne']
    rw [← mul_pow]
    norm_num
  have hU12_top : (U1 + U2).coeff (2 * (p : ℤ) + 1) = 0 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hU1_top, hU2_top, neg_add_cancel]
  have hU12_next : (U1 + U2).coeff (2 * (p : ℤ) - 1) = 0 := by
    have hsq_rel : U2 * U2 - U1 * U1 = 1 + B * B := by
      have hT2 : (LaurentPolynomial.T 2 : ℝ[T;T⁻¹]) * LaurentPolynomial.T (-2) = 1 := by
        rw [← LaurentPolynomial.T_add]; simp
      have hA_inv : LaurentPolynomial.invert A = LaurentPolynomial.T (-2) * (-U1 + U2) := by
        dsimp only [A]; rw [map_mul, map_add, LaurentPolynomial.invert_T, hU1_invert, hU2_invert]
      rw [hA_inv, hB_invert] at hnorm_eq
      dsimp only [A] at hnorm_eq
      have h1 : U2 * U2 - U1 * U1 - B * B = 1 := by
        calc
          U2 * U2 - U1 * U1 - B * B
            = (LaurentPolynomial.T 2 * LaurentPolynomial.T (-2)) * (U2 * U2 - U1 * U1) - B * B := by
              rw [hT2, one_mul]
          _ = LaurentPolynomial.T 2 * (U1 + U2) * (LaurentPolynomial.T (-2) * (-U1 + U2)) +
                B * -B := by ring
          _ = 1 := hnorm_eq
      linear_combination h1
    have h4p := congr_arg (fun f : ℝ[T;T⁻¹] ↦ f.coeff (4 * (p : ℤ))) hsq_rel
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_four_mul_sq_of_odd_le hp hU2_deg hU2_par,
      coeff_four_mul_sq_of_odd_le hp hU1_deg hU1_par, hU2_top, hU1_top] at h4p
    have hrhs0 : (1 + B * B).coeff (4 * (p : ℤ)) = 0 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h10 : (1 : ℝ[T;T⁻¹]).coeff (4 * (p : ℤ)) = 0 := by
        change (LaurentPolynomial.C (1 : ℝ)).coeff (4 * (p : ℤ)) = 0
        rw [LaurentPolynomial.C_apply, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      have hB2_deg : laurentDegree (B * B) ≤ 4 * p - 2 :=
        (laurentDegree_mul_le B B).trans (by omega)
      rw [h10, laurentDegree_le_iff.mp hB2_deg (4 * (p : ℤ)) (by omega), add_zero]
    rw [hrhs0] at h4p
    have hfac : 2 * c * (U1.coeff (2 * (p : ℤ) - 1) + U2.coeff (2 * (p : ℤ) - 1)) = 0 := by
      linarith
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) hc_ne)
  -- Check A degree ≤ 2p - 1 and parity.
  have hA_deg : laurentDegree A ≤ 2 * p - 1 := by
    rw [laurentDegree_le_iff]
    intro j hj
    dsimp only [A]
    rw [coeff_T_mul]
    by_cases hgt : 2 * p + 1 < (j - 2).natAbs
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        laurentDegree_le_iff.mp hU1_deg (j - 2) hgt,
        laurentDegree_le_iff.mp hU2_deg (j - 2) hgt, add_zero]
    · have hcases : j - 2 = 2 * (p : ℤ) + 1 ∨ j - 2 = 2 * (p : ℤ) ∨
          j - 2 = 2 * (p : ℤ) - 1 ∨ j - 2 = 2 * (p : ℤ) - 2 := by omega
      rcases hcases with h | h | h | h
      · rw [h]; exact hU12_top
      · rw [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        have hu1 : U1.coeff (2 * (p : ℤ)) = 0 := by
          by_contra hne
          obtain ⟨k, hk⟩ := (hasLaurentParity_iff.mp hU1_par) (2 * (p : ℤ)) hne
          omega
        have hu2 : U2.coeff (2 * (p : ℤ)) = 0 := by
          by_contra hne
          obtain ⟨k, hk⟩ := (hasLaurentParity_iff.mp hU2_par) (2 * (p : ℤ)) hne
          omega
        rw [hu1, hu2, add_zero]
      · rw [h]; exact hU12_next
      · rw [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        have hu1 : U1.coeff (2 * (p : ℤ) - 2) = 0 := by
          by_contra hne
          obtain ⟨k, hk⟩ := (hasLaurentParity_iff.mp hU1_par) (2 * (p : ℤ) - 2) hne
          omega
        have hu2 : U2.coeff (2 * (p : ℤ) - 2) = 0 := by
          by_contra hne
          obtain ⟨k, hk⟩ := (hasLaurentParity_iff.mp hU2_par) (2 * (p : ℤ) - 2) hne
          omega
        rw [hu1, hu2, add_zero]
  have hA_par : HasLaurentParity (2 * p - 1) A := by
    rw [hasLaurentParity_iff]
    intro j hj
    dsimp only [A] at hj
    rw [coeff_T_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hj
    have hev1 : Even ((j - 2) - 1) := by
      by_cases hu1 : U1.coeff (j - 2) = 0
      · have hu2 : U2.coeff (j - 2) ≠ 0 := by intro h; simp [hu1, h] at hj
        exact (hasLaurentParity_iff.mp hU2_par) (j - 2) hu2
      · exact (hasLaurentParity_iff.mp hU1_par) (j - 2) hu1
    obtain ⟨k, hk⟩ := hev1
    exact ⟨k + 1 - (p - 1 : ℕ), by omega⟩
  -- Step 3: Verify amplitudeLaurent A B = lift U2.
  refine ⟨A, B, mem_laurentPairClass_iff.mpr ⟨hA_deg, hB_deg, hA_par, hB_par, hnorm_eq⟩,
    hB_invert, ?_⟩
  rw [amplitudeLaurent_eq]
  set lift : ℝ[T;T⁻¹] →+* ℂ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ)
  have hlift_T : ∀ n : ℤ, lift (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
    intro n
    ext j
    change (algebraMap ℝ ℂ) ((LaurentPolynomial.T n : ℝ[T;T⁻¹]).coeff j) =
      (LaurentPolynomial.T n : ℂ[T;T⁻¹]).coeff j
    rw [LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
    split_ifs <;> simp
  have hA_inv : LaurentPolynomial.invert A = LaurentPolynomial.T (-2) * (-U1 + U2) := by
    dsimp only [A]; rw [map_mul, map_add, LaurentPolynomial.invert_T, hU1_invert, hU2_invert]
  rw [hB_invert, map_neg, hA_inv]
  dsimp only [A]
  rw [map_mul, map_mul, map_add, map_add, map_neg, hlift_T 2, hlift_T (-2)]
  have hT1 : (LaurentPolynomial.T (-2) : ℂ[T;T⁻¹]) * LaurentPolynomial.T 2 = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have hT2 : (LaurentPolynomial.T 2 : ℂ[T;T⁻¹]) * LaurentPolynomial.T (-2) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have h2 : (LaurentPolynomial.C ((2 : ℂ)⁻¹) : ℂ[T;T⁻¹]) * (2 : ℂ[T;T⁻¹]) = 1 := by
    change LaurentPolynomial.C ((2 : ℂ)⁻¹) * LaurentPolynomial.C (2 : ℂ) = 1
    rw [← map_mul]; norm_num
  calc
    LaurentPolynomial.C ((2 : ℂ)⁻¹) *
        (LaurentPolynomial.T (-2) * (LaurentPolynomial.T 2 * (lift U1 + lift U2)) +
          LaurentPolynomial.T 2 * (LaurentPolynomial.T (-2) * (-lift U1 + lift U2)) -
          LaurentPolynomial.C Complex.I * lift B -
          LaurentPolynomial.C Complex.I * -lift B)
      = LaurentPolynomial.C ((2 : ℂ)⁻¹) *
          ((LaurentPolynomial.T (-2) * LaurentPolynomial.T 2) * (lift U1 + lift U2) +
            (LaurentPolynomial.T 2 * LaurentPolynomial.T (-2)) * (-lift U1 + lift U2)) := by ring
    _ = LaurentPolynomial.C ((2 : ℂ)⁻¹) * 2 * lift U2 := by
          rw [hT1, hT2, one_mul, one_mul]; ring
    _ = lift U2 := by rw [h2, one_mul]

end Papers.arxiv_2606_29562

