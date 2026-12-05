module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial", arXiv:2603.10728 (2026-03-11), https://arxiv.org/abs/2603.10728. Original paper
copyright (c) 2026 Mario DeFranco, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2603_10728.ChebyshevShift
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Shift Identities and Trilinear Operators $W_0, W_1$ in $\tilde{\mathrm{CH}}_2$

Formalizes Section 2 algebraic identities and trilinear operators $W_0, W_1$ of Mario DeFranco,
*On the leading and penultimate leading coefficients for NRS(2) applied to a cubic polynomial*
(`arXiv:2603.10728`), inside `Papers.«arxiv-2603.10728».ChebyshevShift`.

## Main declarations & source correspondence (`NRS_2_d3_pen.tex`, Section 2)

- Lemma 1 (`\label{l hab}`, Eqs. `\eqref{11}`, `\eqref{1m1}`):
  `ti_mul_ti_sub_ti_pred_mul_ti_pred`, `ti_mul_ti_sub_ti_pred_mul_ti_succ`.
- Lemma 2 (`\label{l haba}`, Eqs. `\eqref{hbaa}`, `\eqref{haba}`):
  `ti_mul_ti_mul_ti_sub`, `ti_mul_ti_mul_ti_pred_add`.
- Trilinear operators and Theorem 1 (`\label{t W}`): `W₀`, `W₁`, `W₁Literal`, `_def`/trilinearity
  lemmas, `W₀_ti`, `W₁_ti`, `W₀_comm_left_right`, `W₀_shift_left`, `W₁_eq_shift_neg_one_W₀`.
- Source discrepancies: `NRS_2_d3_pen.tex` line 149 omits $\tilde{h}_1$ in the third term of $W_1$
  (`W₁Literal`), for which `\label{t W}` fails (`W₁Literal_ne_shift_neg_one_W₀`,
  `W₁Literal_ne_shift_neg_one_W₀_two`); line 174 and Section 4 (lines 440, 546, 548) include
  $\tilde{h}_1$ (`W₁`). Also lines 174, 176 mislabel $W_1$ as $W_0$ and cite `\eqref{1m1}` instead
  of `\eqref{haba}`.
-/

namespace Papers.arxiv_2603_10728

open Polynomial
open scoped Polynomial LaurentPolynomial

namespace ChebyshevShift

public section

noncomputable section

/-! ### 1. Section 2 difference and triple-product identities -/

section ShiftIdentities

variable {R : Type*} [CommRing R]

private theorem T_one_sub_T_neg_one_mul_toLaurent_ti_mul_ti (a b : ℤ) :
    (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : R[T;T⁻¹]) *
        toLaurent R (ti R a * ti R b) =
      LaurentPolynomial.T (a + b + 1) - LaurentPolynomial.T (b - a - 1) := by
  rw [mul_eq_proj_smul, proj_ti, toLaurent_smul_poly, toLaurent_ti, ← mul_assoc,
    Polynomial.Chebyshev.T_sub_T_neg_mul_eval₂_S_add_T_neg, sub_mul, ← LaurentPolynomial.T_add,
    ← LaurentPolynomial.T_add]
  congr 2 <;> omega

/-- Difference identity $\tilde{h}_a \tilde{h}_b - \tilde{h}_{a-1} \tilde{h}_{b-1} =
\tilde{h}_{b+a}$ in `ChebyshevShift R`. -/
theorem ti_mul_ti_sub_ti_pred_mul_ti_pred (a b : ℤ) :
    ti R a * ti R b - ti R (a - 1) * ti R (b - 1) = ti R (b + a) := by
  apply (toLaurent R).injective
  apply T_one_sub_T_neg_one_mul_left_cancel
  rw [map_sub, mul_sub, T_one_sub_T_neg_one_mul_toLaurent_ti_mul_ti,
    T_one_sub_T_neg_one_mul_toLaurent_ti_mul_ti, toLaurent_ti, sub_mul,
    ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
    show (a - 1) + (b - 1) + 1 = -1 + (b + a) by omega,
    show (b - 1) - (a - 1) - 1 = b - a - 1 by omega, show 1 + (b + a) = a + b + 1 by omega]
  ring

/-- Difference identity $\tilde{h}_a \tilde{h}_b - \tilde{h}_{a-1} \tilde{h}_{b+1} =
\tilde{h}_{b-a}$ in `ChebyshevShift R`. -/
theorem ti_mul_ti_sub_ti_pred_mul_ti_succ (a b : ℤ) :
    ti R a * ti R b - ti R (a - 1) * ti R (b + 1) = ti R (b - a) := by
  apply (toLaurent R).injective
  apply T_one_sub_T_neg_one_mul_left_cancel
  rw [map_sub, mul_sub, T_one_sub_T_neg_one_mul_toLaurent_ti_mul_ti,
    T_one_sub_T_neg_one_mul_toLaurent_ti_mul_ti, toLaurent_ti, sub_mul,
    ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
    show (a - 1) + (b + 1) + 1 = a + b + 1 by omega,
    show (b + 1) - (a - 1) - 1 = 1 + (b - a) by omega, show b - a - 1 = -1 + (b - a) by omega]
  ring

/-- Left-multiplied difference identity
$\tilde{h}_b \tilde{h}_{a_1} \tilde{h}_{a_2} - \tilde{h}_b \tilde{h}_{a_1-1} \tilde{h}_{a_2-1} =
\tilde{h}_b \tilde{h}_{a_1+a_2}$. -/
theorem ti_mul_ti_mul_ti_sub (b a₁ a₂ : ℤ) :
    ti R b * ti R a₁ * ti R a₂ - ti R b * ti R (a₁ - 1) * ti R (a₂ - 1) =
      ti R b * ti R (a₁ + a₂) := by
  rw [mul_assoc (ti R b), mul_assoc (ti R b), ← mul_sub, add_comm a₁ a₂,
    ti_mul_ti_sub_ti_pred_mul_ti_pred]

/-- Triple-shift cancellation identity
$\tilde{h}_{a_1} \tilde{h}_b \tilde{h}_{a_2-1} + \tilde{h}_{a_1-1} \tilde{h}_b \tilde{h}_{a_2} -
\tilde{h}_{a_1-1} \tilde{h}_1 \tilde{h}_b \tilde{h}_{a_2-1} = \tilde{h}_b \tilde{h}_{a_1+a_2-1}$. -/
theorem ti_mul_ti_mul_ti_pred_add (a₁ b a₂ : ℤ) :
    ti R a₁ * ti R b * ti R (a₂ - 1) + ti R (a₁ - 1) * ti R b * ti R a₂ -
        ti R (a₁ - 1) * ti R 1 * ti R b * ti R (a₂ - 1) =
      ti R b * ti R (a₁ + a₂ - 1) := by
  have h1 : ti R 1 * ti R b = ti R (b - 1) + ti R (b + 1) := by
    rw [← chebyshevS_smul_eq_ti_mul, Polynomial.Chebyshev.S_one, X_smul_ti]
  have hstep :
      ti R a₁ * ti R b * ti R (a₂ - 1) + ti R (a₁ - 1) * ti R b * ti R a₂ -
          ti R (a₁ - 1) * ti R 1 * ti R b * ti R (a₂ - 1) =
        ti R (b - a₁) * ti R (a₂ - 1) + ti R (a₁ - 1) * ti R (b + a₂) := by
    have hsplit : ti R (a₁ - 1) * ti R 1 * ti R b * ti R (a₂ - 1) =
        ti R (a₁ - 1) * ti R (b - 1) * ti R (a₂ - 1) +
          ti R (a₁ - 1) * ti R (b + 1) * ti R (a₂ - 1) := by
      rw [mul_assoc (ti R (a₁ - 1)) (ti R 1) (ti R b), h1, mul_add, add_mul]
    rw [hsplit, ← ti_mul_ti_sub_ti_pred_mul_ti_succ a₁ b, add_comm b a₂,
      ← ti_mul_ti_sub_ti_pred_mul_ti_pred b a₂]
    simp only [sub_mul, mul_sub, mul_assoc]; abel
  rw [hstep]
  apply (toLaurent R).injective
  apply T_one_sub_T_neg_one_mul_left_cancel
  rw [map_add, mul_add, T_one_sub_T_neg_one_mul_toLaurent_ti_mul_ti,
    T_one_sub_T_neg_one_mul_toLaurent_ti_mul_ti,
    T_one_sub_T_neg_one_mul_toLaurent_ti_mul_ti,
    show (b - a₁) + (a₂ - 1) + 1 = b + a₂ - a₁ by omega,
    show (a₂ - 1) - (b - a₁) - 1 = a₁ + a₂ - b - 2 by omega,
    show (a₁ - 1) + (b + a₂) + 1 = b + (a₁ + a₂ - 1) + 1 by omega,
    show (b + a₂) - (a₁ - 1) - 1 = b + a₂ - a₁ by omega,
    show (a₁ + a₂ - 1) - b - 1 = a₁ + a₂ - b - 2 by omega]
  ring

end ShiftIdentities

/-! ### 2. Trilinear operators `W₀`, `W₁`, and shift-conjugation -/

section OperatorsW

variable (R : Type*) [CommRing R]

/-- The trilinear operator $W_0(g_1, g_2, g_3) = g_2 (g_1 g_3 - S_{-1}(g_1) S_{-1}(g_3))$. -/
@[expose] def W₀ (g₁ g₂ g₃ : ChebyshevShift R) : ChebyshevShift R :=
  g₂ * (g₁ * g₃ - shift R (-1) g₁ * shift R (-1) g₃)

/-- The repaired trilinear operator $W_1(g_1, g_2, g_3) = S_{-1}(g_1) g_2 g_3 + g_1 g_2 S_{-1}(g_3)
- S_{-1}(g_1) \tilde{h}_1 g_2 S_{-1}(g_3)$, including the factor $\tilde{h}_1$ in the third
term. -/
@[expose] def W₁ (g₁ g₂ g₃ : ChebyshevShift R) : ChebyshevShift R :=
  shift R (-1) g₁ * g₂ * g₃ + g₁ * g₂ * shift R (-1) g₃ -
    shift R (-1) g₁ * ti R 1 * g₂ * shift R (-1) g₃

/-- The literal expression printed for $W_1$ without $\tilde{h}_1$ in the third term. -/
@[expose] def W₁Literal (g₁ g₂ g₃ : ChebyshevShift R) : ChebyshevShift R :=
  shift R (-1) g₁ * g₂ * g₃ + g₁ * g₂ * shift R (-1) g₃ -
    shift R (-1) g₁ * g₂ * shift R (-1) g₃

variable {R}

/-- Definitional unfolding of `W₀`. -/
theorem W₀_def (g₁ g₂ g₃ : ChebyshevShift R) :
    W₀ R g₁ g₂ g₃ = g₂ * (g₁ * g₃ - shift R (-1) g₁ * shift R (-1) g₃) := rfl

/-- Definitional unfolding of `W₁`. -/
theorem W₁_def (g₁ g₂ g₃ : ChebyshevShift R) :
    W₁ R g₁ g₂ g₃ = shift R (-1) g₁ * g₂ * g₃ + g₁ * g₂ * shift R (-1) g₃ -
      shift R (-1) g₁ * ti R 1 * g₂ * shift R (-1) g₃ := rfl

/-- Definitional unfolding of `W₁Literal`. -/
theorem W₁Literal_def (g₁ g₂ g₃ : ChebyshevShift R) :
    W₁Literal R g₁ g₂ g₃ = shift R (-1) g₁ * g₂ * g₃ + g₁ * g₂ * shift R (-1) g₃ -
      shift R (-1) g₁ * g₂ * shift R (-1) g₃ := rfl

@[simp] theorem W₀_zero_left (g₂ g₃ : ChebyshevShift R) : W₀ R 0 g₂ g₃ = 0 := by simp [W₀_def]
@[simp] theorem W₀_zero_middle (g₁ g₃ : ChebyshevShift R) : W₀ R g₁ 0 g₃ = 0 := by simp [W₀_def]
@[simp] theorem W₀_zero_right (g₁ g₂ : ChebyshevShift R) : W₀ R g₁ g₂ 0 = 0 := by simp [W₀_def]

/-- `W₀` is additive in its first argument. -/
theorem W₀_add_left (g₁ g₁' g₂ g₃ : ChebyshevShift R) :
    W₀ R (g₁ + g₁') g₂ g₃ = W₀ R g₁ g₂ g₃ + W₀ R g₁' g₂ g₃ := by
  simp only [W₀_def, map_add, add_mul, mul_add, sub_eq_add_neg, neg_add]; abel

/-- `W₀` is additive in its second argument. -/
theorem W₀_add_middle (g₁ g₂ g₂' g₃ : ChebyshevShift R) :
    W₀ R g₁ (g₂ + g₂') g₃ = W₀ R g₁ g₂ g₃ + W₀ R g₁ g₂' g₃ := by simp only [W₀_def, add_mul]

/-- `W₀` is additive in its third argument. -/
theorem W₀_add_right (g₁ g₂ g₃ g₃' : ChebyshevShift R) :
    W₀ R g₁ g₂ (g₃ + g₃') = W₀ R g₁ g₂ g₃ + W₀ R g₁ g₂ g₃' := by
  simp only [W₀_def, map_add, mul_add, sub_eq_add_neg, neg_add]; abel

/-- `W₀` is `R`-homogeneous in its first argument. -/
theorem W₀_smul_left (r : R) (g₁ g₂ g₃ : ChebyshevShift R) :
    W₀ R (r • g₁) g₂ g₃ = r • W₀ R g₁ g₂ g₃ := by
  simp only [W₀_def, map_smul, smul_mul_assoc, ← smul_sub, mul_smul_comm]

/-- `W₀` is `R`-homogeneous in its second argument. -/
theorem W₀_smul_middle (r : R) (g₁ g₂ g₃ : ChebyshevShift R) :
    W₀ R g₁ (r • g₂) g₃ = r • W₀ R g₁ g₂ g₃ := by simp only [W₀_def, smul_mul_assoc]

/-- `W₀` is `R`-homogeneous in its third argument. -/
theorem W₀_smul_right (r : R) (g₁ g₂ g₃ : ChebyshevShift R) :
    W₀ R g₁ g₂ (r • g₃) = r • W₀ R g₁ g₂ g₃ := by
  simp only [W₀_def, map_smul, mul_smul_comm, ← smul_sub]

/-- `W₀` distributes over finite sums in its first argument. -/
theorem W₀_sum_left {ι : Type*} (s : Finset ι) (f : ι → ChebyshevShift R)
    (g₂ g₃ : ChebyshevShift R) :
    W₀ R (∑ i ∈ s, f i) g₂ g₃ = ∑ i ∈ s, W₀ R (f i) g₂ g₃ :=
  map_sum ({
    toFun := (W₀ R · g₂ g₃)
    map_zero' := W₀_zero_left g₂ g₃
    map_add' := (W₀_add_left · · g₂ g₃) } : ChebyshevShift R →+ ChebyshevShift R) f s

/-- `W₀` distributes over finite sums in its second argument. -/
theorem W₀_sum_middle {ι : Type*} (g₁ : ChebyshevShift R) (s : Finset ι)
    (f : ι → ChebyshevShift R) (g₃ : ChebyshevShift R) :
    W₀ R g₁ (∑ i ∈ s, f i) g₃ = ∑ i ∈ s, W₀ R g₁ (f i) g₃ :=
  map_sum ({
    toFun := (W₀ R g₁ · g₃)
    map_zero' := W₀_zero_middle g₁ g₃
    map_add' := (W₀_add_middle g₁ · · g₃) } : ChebyshevShift R →+ ChebyshevShift R) f s

/-- `W₀` distributes over finite sums in its third argument. -/
theorem W₀_sum_right {ι : Type*} (g₁ g₂ : ChebyshevShift R) (s : Finset ι)
    (f : ι → ChebyshevShift R) :
    W₀ R g₁ g₂ (∑ i ∈ s, f i) = ∑ i ∈ s, W₀ R g₁ g₂ (f i) :=
  map_sum ({
    toFun := (W₀ R g₁ g₂ ·)
    map_zero' := W₀_zero_right g₁ g₂
    map_add' := (W₀_add_right g₁ g₂ · ·) } : ChebyshevShift R →+ ChebyshevShift R) f s

@[simp] theorem W₁_zero_left (g₂ g₃ : ChebyshevShift R) : W₁ R 0 g₂ g₃ = 0 := by simp [W₁_def]
@[simp] theorem W₁_zero_middle (g₁ g₃ : ChebyshevShift R) : W₁ R g₁ 0 g₃ = 0 := by simp [W₁_def]
@[simp] theorem W₁_zero_right (g₁ g₂ : ChebyshevShift R) : W₁ R g₁ g₂ 0 = 0 := by simp [W₁_def]

/-- `W₁` is additive in its first argument. -/
theorem W₁_add_left (g₁ g₁' g₂ g₃ : ChebyshevShift R) :
    W₁ R (g₁ + g₁') g₂ g₃ = W₁ R g₁ g₂ g₃ + W₁ R g₁' g₂ g₃ := by
  simp only [W₁_def, map_add, add_mul]; abel

/-- `W₁` is additive in its second argument. -/
theorem W₁_add_middle (g₁ g₂ g₂' g₃ : ChebyshevShift R) :
    W₁ R g₁ (g₂ + g₂') g₃ = W₁ R g₁ g₂ g₃ + W₁ R g₁ g₂' g₃ := by
  simp only [W₁_def, mul_add, add_mul]; abel

/-- `W₁` is additive in its third argument. -/
theorem W₁_add_right (g₁ g₂ g₃ g₃' : ChebyshevShift R) :
    W₁ R g₁ g₂ (g₃ + g₃') = W₁ R g₁ g₂ g₃ + W₁ R g₁ g₂ g₃' := by
  simp only [W₁_def, map_add, mul_add]; abel

/-- `W₁` is `R`-homogeneous in its first argument. -/
theorem W₁_smul_left (r : R) (g₁ g₂ g₃ : ChebyshevShift R) :
    W₁ R (r • g₁) g₂ g₃ = r • W₁ R g₁ g₂ g₃ := by
  simp only [W₁_def, map_smul, smul_mul_assoc, smul_add, smul_sub]

/-- `W₁` is `R`-homogeneous in its second argument. -/
theorem W₁_smul_middle (r : R) (g₁ g₂ g₃ : ChebyshevShift R) :
    W₁ R g₁ (r • g₂) g₃ = r • W₁ R g₁ g₂ g₃ := by
  simp only [W₁_def, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]

/-- `W₁` is `R`-homogeneous in its third argument. -/
theorem W₁_smul_right (r : R) (g₁ g₂ g₃ : ChebyshevShift R) :
    W₁ R g₁ g₂ (r • g₃) = r • W₁ R g₁ g₂ g₃ := by
  simp only [W₁_def, map_smul, mul_smul_comm, smul_add, smul_sub]

/-- `W₁` distributes over finite sums in its first argument. -/
theorem W₁_sum_left {ι : Type*} (s : Finset ι) (f : ι → ChebyshevShift R)
    (g₂ g₃ : ChebyshevShift R) :
    W₁ R (∑ i ∈ s, f i) g₂ g₃ = ∑ i ∈ s, W₁ R (f i) g₂ g₃ :=
  map_sum ({
    toFun := (W₁ R · g₂ g₃)
    map_zero' := W₁_zero_left g₂ g₃
    map_add' := (W₁_add_left · · g₂ g₃) } : ChebyshevShift R →+ ChebyshevShift R) f s

/-- `W₁` distributes over finite sums in its second argument. -/
theorem W₁_sum_middle {ι : Type*} (g₁ : ChebyshevShift R) (s : Finset ι)
    (f : ι → ChebyshevShift R) (g₃ : ChebyshevShift R) :
    W₁ R g₁ (∑ i ∈ s, f i) g₃ = ∑ i ∈ s, W₁ R g₁ (f i) g₃ :=
  map_sum ({
    toFun := (W₁ R g₁ · g₃)
    map_zero' := W₁_zero_middle g₁ g₃
    map_add' := (W₁_add_middle g₁ · · g₃) } : ChebyshevShift R →+ ChebyshevShift R) f s

/-- `W₁` distributes over finite sums in its third argument. -/
theorem W₁_sum_right {ι : Type*} (g₁ g₂ : ChebyshevShift R) (s : Finset ι)
    (f : ι → ChebyshevShift R) :
    W₁ R g₁ g₂ (∑ i ∈ s, f i) = ∑ i ∈ s, W₁ R g₁ g₂ (f i) :=
  map_sum ({
    toFun := (W₁ R g₁ g₂ ·)
    map_zero' := W₁_zero_right g₁ g₂
    map_add' := (W₁_add_right g₁ g₂ · ·) } : ChebyshevShift R →+ ChebyshevShift R) f s

/-- Evaluation of `W₀` on basis elements: `W₀ R (ti R a) (ti R b) (ti R c) = ti R b * ti R (a + c)`.
-/
theorem W₀_ti (a b c : ℤ) :
    W₀ R (ti R a) (ti R b) (ti R c) = ti R b * ti R (a + c) := by
  rw [W₀_def, shift_ti, shift_ti, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ti_mul_ti_sub_ti_pred_mul_ti_pred, add_comm c a]

/-- Evaluation of `W₁` on basis elements:
`W₁ R (ti R a) (ti R b) (ti R c) = ti R b * ti R (a + c - 1)`. -/
theorem W₁_ti (a b c : ℤ) :
    W₁ R (ti R a) (ti R b) (ti R c) = ti R b * ti R (a + c - 1) := by
  rw [W₁_def, shift_ti, shift_ti, ← sub_eq_add_neg, ← sub_eq_add_neg,
    add_comm (ti R (a - 1) * ti R b * ti R c)]
  exact ti_mul_ti_mul_ti_pred_add a b c

private theorem trilinear_eq_of_ti
    {F G : ChebyshevShift R → ChebyshevShift R → ChebyshevShift R → ChebyshevShift R}
    (hF₁ : ∀ s : Finset ℤ, ∀ f : ℤ → ChebyshevShift R, ∀ y z,
      F (∑ i ∈ s, f i) y z = ∑ i ∈ s, F (f i) y z)
    (hFs₁ : ∀ r : R, ∀ x y z, F (r • x) y z = r • F x y z)
    (hF₂ : ∀ x, ∀ s : Finset ℤ, ∀ f : ℤ → ChebyshevShift R, ∀ z,
      F x (∑ i ∈ s, f i) z = ∑ i ∈ s, F x (f i) z)
    (hFs₂ : ∀ r : R, ∀ x y z, F x (r • y) z = r • F x y z)
    (hF₃ : ∀ x y, ∀ s : Finset ℤ, ∀ f : ℤ → ChebyshevShift R,
      F x y (∑ i ∈ s, f i) = ∑ i ∈ s, F x y (f i))
    (hFs₃ : ∀ r : R, ∀ x y z, F x y (r • z) = r • F x y z)
    (hG₁ : ∀ s : Finset ℤ, ∀ f : ℤ → ChebyshevShift R, ∀ y z,
      G (∑ i ∈ s, f i) y z = ∑ i ∈ s, G (f i) y z)
    (hGs₁ : ∀ r : R, ∀ x y z, G (r • x) y z = r • G x y z)
    (hG₂ : ∀ x, ∀ s : Finset ℤ, ∀ f : ℤ → ChebyshevShift R, ∀ z,
      G x (∑ i ∈ s, f i) z = ∑ i ∈ s, G x (f i) z)
    (hGs₂ : ∀ r : R, ∀ x y z, G x (r • y) z = r • G x y z)
    (hG₃ : ∀ x y, ∀ s : Finset ℤ, ∀ f : ℤ → ChebyshevShift R,
      G x y (∑ i ∈ s, f i) = ∑ i ∈ s, G x y (f i))
    (hGs₃ : ∀ r : R, ∀ x y z, G x y (r • z) = r • G x y z)
    (hti : ∀ a b c : ℤ, F (ti R a) (ti R b) (ti R c) = G (ti R a) (ti R b) (ti R c))
    (g₁ g₂ g₃ : ChebyshevShift R) : F g₁ g₂ g₃ = G g₁ g₂ g₃ := by
  have hm : ∀ a : ℤ, ∀ y : ChebyshevShift R, ∀ c : ℤ,
      F (ti R a) y (ti R c) = G (ti R a) y (ti R c) := fun a y c ↦ by
    rw [eq_sum_ti R y, hF₂, hG₂]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hFs₂, hGs₂, hti]
  have hr : ∀ a : ℤ, ∀ y z : ChebyshevShift R, F (ti R a) y z = G (ti R a) y z := fun a y z ↦ by
    rw [eq_sum_ti R z, hF₃, hG₃]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hFs₃, hGs₃, hm]
  rw [eq_sum_ti R g₁, hF₁, hG₁]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hFs₁, hGs₁, hr]

/-- Symmetry of `W₀` in its first and third arguments. -/
theorem W₀_comm_left_right (g₁ g₂ g₃ : ChebyshevShift R) :
    W₀ R g₁ g₂ g₃ = W₀ R g₃ g₂ g₁ :=
  trilinear_eq_of_ti (F := W₀ R) (G := fun x y z ↦ W₀ R z y x)
    (fun s f y z ↦ W₀_sum_left s f y z) W₀_smul_left (fun x s f z ↦ W₀_sum_middle x s f z)
    W₀_smul_middle (fun x y s f ↦ W₀_sum_right x y s f) W₀_smul_right
    (fun s f y z ↦ W₀_sum_right z y s f) (fun r x y z ↦ W₀_smul_right r z y x)
    (fun x s f z ↦ W₀_sum_middle z s f x) (fun r x y z ↦ W₀_smul_middle r z y x)
    (fun x y s f ↦ W₀_sum_left s f y x) (fun r x y z ↦ W₀_smul_left r z y x)
    (fun a b c ↦ by rw [W₀_ti, W₀_ti, add_comm]) g₁ g₂ g₃

/-- Shifts in the first argument pass outside `W₀`. -/
theorem W₀_shift_left (k : ℤ) (g₁ g₂ g₃ : ChebyshevShift R) :
    W₀ R (shift R k g₁) g₂ g₃ = shift R k (W₀ R g₁ g₂ g₃) :=
  trilinear_eq_of_ti
    (F := fun x y z ↦ W₀ R (shift R k x) y z) (G := fun x y z ↦ shift R k (W₀ R x y z))
    (fun s f y z ↦ by simp [W₀_sum_left]) (fun r x y z ↦ by simp [W₀_smul_left])
    (fun x s f z ↦ W₀_sum_middle _ s f z) (fun r x y z ↦ W₀_smul_middle r _ y z)
    (fun x y s f ↦ W₀_sum_right _ y s f) (fun r x y z ↦ W₀_smul_right r _ y z)
    (fun s f y z ↦ by simp [W₀_sum_left]) (fun r x y z ↦ by simp [W₀_smul_left])
    (fun x s f z ↦ by simp [W₀_sum_middle]) (fun r x y z ↦ by simp [W₀_smul_middle])
    (fun x y s f ↦ by simp [W₀_sum_right]) (fun r x y z ↦ by simp [W₀_smul_right])
    (fun a b c ↦ by rw [shift_ti, W₀_ti, W₀_ti, shift_mul, shift_ti, add_right_comm a k c])
    g₁ g₂ g₃

/-- Shift-conjugation identity: $W_1(g_1, g_2, g_3) = S_{-1}(W_0(g_1, g_2, g_3))$. -/
theorem W₁_eq_shift_neg_one_W₀ (g₁ g₂ g₃ : ChebyshevShift R) :
    W₁ R g₁ g₂ g₃ = shift R (-1) (W₀ R g₁ g₂ g₃) :=
  trilinear_eq_of_ti
    (F := W₁ R) (G := fun x y z ↦ shift R (-1) (W₀ R x y z))
    (fun s f y z ↦ W₁_sum_left s f y z) W₁_smul_left (fun x s f z ↦ W₁_sum_middle x s f z)
    W₁_smul_middle (fun x y s f ↦ W₁_sum_right x y s f) W₁_smul_right
    (fun s f y z ↦ by simp [W₀_sum_left]) (fun r x y z ↦ by simp [W₀_smul_left])
    (fun x s f z ↦ by simp [W₀_sum_middle]) (fun r x y z ↦ by simp [W₀_smul_middle])
    (fun x y s f ↦ by simp [W₀_sum_right]) (fun r x y z ↦ by simp [W₀_smul_right])
    (fun a b c ↦ by rw [W₁_ti, W₀_ti, shift_mul, shift_ti, ← sub_eq_add_neg]) g₁ g₂ g₃

/-- Counterexample showing that `W₁Literal` (omitting `ti R 1`) fails the shift identity
`W₁ = shift (-1) ∘ W₀` at `(ti ℤ 1, ti ℤ 0, ti ℤ 1)`. -/
theorem W₁Literal_ne_shift_neg_one_W₀ :
    W₁Literal ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1) ≠
      shift ℤ (-1) (W₀ ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1)) := by
  intro h
  have hc := congrArg (fun g : ChebyshevShift ℤ ↦ g.toFinsupp 0) h
  have h10 : ti ℤ 1 * ti ℤ 0 = ti ℤ (-1) + ti ℤ 1 := by
    rw [← chebyshevS_smul_eq_ti_mul, Polynomial.Chebyshev.S_one, X_smul_ti]
    simp [sub_eq_add_neg]
  have hlhs : W₁Literal ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1) =
      ti ℤ 1 + (ti ℤ (-1) + ti ℤ 1) - ti ℤ 0 := by
    rw [W₁Literal_def, shift_ti, show (1 : ℤ) + -1 = 0 by omega, ti_zero_mul, ti_zero_mul,
      h10, add_mul, ti_neg_one_mul, ti_zero_mul, zero_add, h10]
  have hrhs : shift ℤ (-1) (W₀ ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1)) = ti ℤ 1 := by
    rw [W₀_ti, ti_zero_mul, shift_ti, show (1 : ℤ) + 1 + -1 = 1 by omega]
  rw [hlhs, hrhs] at hc
  simp [toFinsupp_ti] at hc

/-- Counterexample showing that `W₁Literal` also fails the shift identity at
`(ti ℤ 2, ti ℤ 2, ti ℤ 2)`. -/
theorem W₁Literal_ne_shift_neg_one_W₀_two :
    W₁Literal ℤ (ti ℤ 2) (ti ℤ 2) (ti ℤ 2) ≠
      shift ℤ (-1) (W₀ ℤ (ti ℤ 2) (ti ℤ 2) (ti ℤ 2)) := by
  intro h
  have hdiff : W₁ ℤ (ti ℤ 2) (ti ℤ 2) (ti ℤ 2) = W₁Literal ℤ (ti ℤ 2) (ti ℤ 2) (ti ℤ 2) := by
    rw [h, ← W₁_eq_shift_neg_one_W₀]
  have hproj := congrArg (fun g ↦ (proj ℤ g).eval 2) hdiff
  simp only [W₁_def, W₁Literal_def, shift_ti, show (2 : ℤ) + -1 = 1 by omega, map_sub,
    map_add, proj_mul, proj_ti, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.Chebyshev.S_eval_two] at hproj
  norm_num at hproj

end OperatorsW

end

end

end ChebyshevShift

end Papers.arxiv_2603_10728
