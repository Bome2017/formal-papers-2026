module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-!
# Algebraic Ghost Generating Function Recursion and Polynomial Denominators

This module formalizes in Lean with standard axioms the algebraic rational-function theory of the
ghost generating function recursion for minimum-cost bipartite $k$-matching on $K_{m,n}$ from
Johan Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*
(`arXiv:2602.07563v1`).

## Main declarations

* `Papers.arxiv_2602_07563.evalRatFunc`: pointwise complex evaluation
  `F.num.eval z / F.denom.eval z` of a rational function `F : RatFunc ℂ`.
* `Papers.arxiv_2602_07563.ghostTriangularRat`, `Papers.arxiv_2602_07563.ghostRat`,
  `Papers.arxiv_2602_07563.mgfRat`: the triangular rational array $L_{i,j}(t)$, the ghost
  generating functions $F_{k,m,n}^{(d)}(t)$, and the moment generating function
  $F_{k,m,n}(t) = F_{k,m,n}^{(0)}(t)$ in `RatFunc ℂ`, together with their recursive equations
  (`ghostRat_zero_right`, `ghostRat_pos_right`).
* `Papers.arxiv_2602_07563.triangularDenPoly`, `Papers.arxiv_2602_07563.defaultDenPoly`,
  `Papers.arxiv_2602_07563.triangularNumPoly`, `Papers.arxiv_2602_07563.unreducedNumPoly`:
  explicit unreduced polynomial numerators and denominators for $L_{i,j}$ and $F_{k,m,n}$,
  denominator degree $\binom{k+1}{2}$, and real-pole lower bound $mn / k$.

## Source correspondence

* Section `\ref{S:recursion}`, equations `\eqref{matchingRecursion}`, `\eqref{recursion0}`,
  `\eqref{recursionThm}` (`\ref{T:matchingRecursion}`), and `\eqref{recursionL(t)}`:
  `ghostTriangularRat`, `ghostRat`, `mgfRat`, `ghostTriangularRat_eq_ghostRat`,
  `ghostRat_zero_right`, `ghostRat_pos_right`.
* Section `\ref{S:observations}`, Proposition `\ref{P:polynomialDegrees}` and equation
  `\eqref{defaultDenominator}`: `triangularDenPoly`, `defaultDenPoly`,
  `triangularDenPoly_self_eq_defaultDenPoly`, `natDegree_defaultDenPoly`,
  `mgfRat_eq_div_defaultDenPoly`, `im_eq_zero_and_le_re_of_mgfRat_denom_eval_eq_zero`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2602_07563

/-! ### 1. Complex Rational Function Evaluation -/

/-- Pointwise evaluation of a complex rational function `F : RatFunc ℂ` at `z : ℂ` via its
reduced numerator and monic denominator. -/
noncomputable def evalRatFunc (F : RatFunc ℂ) (z : ℂ) : ℂ :=
  F.num.eval z / F.denom.eval z

/-- Unfolding lemma for `evalRatFunc`. -/
theorem evalRatFunc_def (F : RatFunc ℂ) (z : ℂ) :
    evalRatFunc F z = F.num.eval z / F.denom.eval z := by
  rfl

private theorem evalRatFunc_eq_ratFunc_eval (F : RatFunc ℂ) (z : ℂ) :
    evalRatFunc F z = RatFunc.eval (RingHom.id ℂ) z F := by
  rw [evalRatFunc_def, RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]

/-- Evaluating the zero rational function gives `0`. -/
@[simp, grind =]
theorem evalRatFunc_zero (z : ℂ) : evalRatFunc 0 z = 0 := by simp [evalRatFunc]

/-- Evaluating the unit rational function gives `1`. -/
@[simp, grind =]
theorem evalRatFunc_one (z : ℂ) : evalRatFunc 1 z = 1 := by simp [evalRatFunc]

/-- Evaluating a constant rational function `RatFunc.C c` gives `c`. -/
@[simp, grind =]
theorem evalRatFunc_C (c z : ℂ) : evalRatFunc (RatFunc.C c) z = c := by simp [evalRatFunc]

/-- Evaluating the indeterminate `RatFunc.X` at `z` gives `z`. -/
@[simp, grind =]
theorem evalRatFunc_X (z : ℂ) : evalRatFunc RatFunc.X z = z := by simp [evalRatFunc]

/-- Evaluating an embedded polynomial `algebraMap ℂ[X] (RatFunc ℂ) P` agrees with `P.eval z`. -/
@[simp, grind =]
theorem evalRatFunc_algebraMap (P : ℂ[X]) (z : ℂ) :
    evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) P) z = P.eval z := by simp [evalRatFunc]

/-- If `F` equals `P / Q` in `RatFunc ℂ` and `Q` does not vanish at `z`, then the reduced
denominator `F.denom` does not vanish at `z`. -/
theorem denom_eval_ne_zero_of_eq_div {F : RatFunc ℂ} {P Q : ℂ[X]} {z : ℂ}
    (hF : F = algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q)
    (hQ : Q.eval z ≠ 0) : F.denom.eval z ≠ 0 := by
  have hdvd : F.denom ∣ Q := hF ▸ RatFunc.denom_div_dvd P Q
  exact fun hz ↦ hQ (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz)

/-- Evaluating a quotient of polynomials `P / Q` in `RatFunc ℂ` at any point `z` where
`Q.eval z ≠ 0` agrees with `P.eval z / Q.eval z`, even when `P` and `Q` share common factors. -/
theorem evalRatFunc_algebraMap_div {P Q : ℂ[X]} {z : ℂ} (hQ : Q.eval z ≠ 0) :
    evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q) z =
      P.eval z / Q.eval z := by
  set F := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hQ Polynomial.eval_zero
  have hden : F.denom.eval z ≠ 0 := denom_eval_ne_zero_of_eq_div rfl hQ
  have hmul : F.num * Q = P * F.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ0).mpr rfl
  have heval := congrArg (Polynomial.eval z) hmul
  simp only [Polynomial.eval_mul] at heval
  rwa [evalRatFunc_def, div_eq_div_iff hden hQ]

/-- Negation commutes unconditionally with `evalRatFunc`. -/
@[simp, grind =]
theorem evalRatFunc_neg (F : RatFunc ℂ) (z : ℂ) : evalRatFunc (-F) z = -evalRatFunc F z := by
  have hneg : -F = algebraMap ℂ[X] (RatFunc ℂ) (-F.num) / algebraMap ℂ[X] (RatFunc ℂ) F.denom := by
    nth_rw 1 [← RatFunc.num_div_denom F]; rw [map_neg, neg_div']
  by_cases hden : F.denom.eval z = 0
  · have hden' : (-F).denom.eval z = 0 := by
      by_contra hne
      exact denom_eval_ne_zero_of_eq_div (F := F) (P := -(-F).num) (Q := (-F).denom)
        (by nth_rw 1 [← neg_neg F, ← RatFunc.num_div_denom (-F)]; rw [map_neg, neg_div']) hne hden
    simp [evalRatFunc, hden, hden']
  · rw [hneg, evalRatFunc_algebraMap_div hden, Polynomial.eval_neg, neg_div, ← evalRatFunc_def]

/-- Addition commutes with `evalRatFunc` away from poles of the summands. -/
theorem evalRatFunc_add {F G : RatFunc ℂ} {z : ℂ} (hF : F.denom.eval z ≠ 0)
    (hG : G.denom.eval z ≠ 0) :
    evalRatFunc (F + G) z = evalRatFunc F z + evalRatFunc G z := by
  rw [evalRatFunc_eq_ratFunc_eval, evalRatFunc_eq_ratFunc_eval, evalRatFunc_eq_ratFunc_eval]
  exact RatFunc.eval_add (RingHom.id ℂ) z (by rwa [Polynomial.eval₂_id])
    (by rwa [Polynomial.eval₂_id])

/-- Subtraction commutes with `evalRatFunc` away from poles of the operands. -/
theorem evalRatFunc_sub {F G : RatFunc ℂ} {z : ℂ} (hF : F.denom.eval z ≠ 0)
    (hG : G.denom.eval z ≠ 0) :
    evalRatFunc (F - G) z = evalRatFunc F z - evalRatFunc G z := by
  have hG' : (-G).denom.eval z ≠ 0 :=
    denom_eval_ne_zero_of_eq_div (P := -G.num) (Q := G.denom)
      (by nth_rw 1 [← RatFunc.num_div_denom G]; rw [map_neg, neg_div']) hG
  rw [sub_eq_add_neg, evalRatFunc_add hF hG', evalRatFunc_neg, sub_eq_add_neg]

/-- Multiplication commutes with `evalRatFunc` away from poles of the factors. -/
theorem evalRatFunc_mul {F G : RatFunc ℂ} {z : ℂ} (hF : F.denom.eval z ≠ 0)
    (hG : G.denom.eval z ≠ 0) :
    evalRatFunc (F * G) z = evalRatFunc F z * evalRatFunc G z := by
  rw [evalRatFunc_eq_ratFunc_eval, evalRatFunc_eq_ratFunc_eval, evalRatFunc_eq_ratFunc_eval]
  exact RatFunc.eval_mul (RingHom.id ℂ) z (by rwa [Polynomial.eval₂_id])
    (by rwa [Polynomial.eval₂_id])

/-- Inversion commutes with `evalRatFunc` whenever `F.num.eval z ≠ 0`. -/
theorem evalRatFunc_inv {F : RatFunc ℂ} {z : ℂ} (hF : F.num.eval z ≠ 0) :
    evalRatFunc F⁻¹ z = (evalRatFunc F z)⁻¹ := by
  have hinv : F⁻¹ = algebraMap ℂ[X] (RatFunc ℂ) F.denom / algebraMap ℂ[X] (RatFunc ℂ) F.num := by
    nth_rw 1 [← RatFunc.num_div_denom F]; rw [inv_div]
  rw [hinv, evalRatFunc_algebraMap_div hF, evalRatFunc_def, inv_div]

/-- Division commutes with `evalRatFunc` when `F` has no pole at `z` and `G` has a nonzero
numerator at `z`. -/
theorem evalRatFunc_div {F G : RatFunc ℂ} {z : ℂ} (hF : F.denom.eval z ≠ 0)
    (hGnum : G.num.eval z ≠ 0) :
    evalRatFunc (F / G) z = evalRatFunc F z / evalRatFunc G z := by
  have hGinv_den : (G⁻¹).denom.eval z ≠ 0 :=
    denom_eval_ne_zero_of_eq_div (P := G.denom) (Q := G.num)
      (by nth_rw 1 [← RatFunc.num_div_denom G]; rw [inv_div]) hGnum
  rw [div_eq_mul_inv, evalRatFunc_mul hF hGinv_den, evalRatFunc_inv hGnum, ← div_eq_mul_inv]

/-! ### 2. Triangular Recursion and Algebraic Ghost Generating Functions -/

private noncomputable def ghostTriangularStep (m N : ℂ) (i : ℕ)
    (prev : ℕ → RatFunc ℂ) : ℕ → RatFunc ℂ
  | 0 =>
      (1 - RatFunc.C (((i + 1 : ℕ) : ℂ) / (m * N)) * RatFunc.X)⁻¹ *
        (RatFunc.C (1 / m) * prev 0)
  | j' + 1 =>
      if j' < i then
        let j := j' + 1
        (1 - RatFunc.C (((i + 1 - j : ℕ) : ℂ) / ((m - (j : ℂ)) * N)) * RatFunc.X)⁻¹ *
          (RatFunc.C (1 / (m - (j : ℂ))) * prev j +
            RatFunc.C (((i + 2 - j : ℕ) : ℂ) / N) * RatFunc.X *
              ghostTriangularStep m N i prev j' +
            prev j')
      else if j' = i then
        RatFunc.C (1 / N) * RatFunc.X * ghostTriangularStep m N i prev j' + prev i
      else 0

/-- Triangular rational generating function array $L_{i,j}(t)$ for $0 \le j \le i$, defined by
structural recursion on `i` and `j` with shift parameter `N_{i+1} = n - k + (i + 1)`. -/
noncomputable def ghostTriangularRat (k : ℕ) (m n : ℂ) : ℕ → ℕ → RatFunc ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, j =>
      ghostTriangularStep m (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ)) i (ghostTriangularRat k m n i) j

/-- Base case $L_{0,0}(t) = 1$ of the triangular ghost generating function array. -/
@[simp, grind =]
theorem ghostTriangularRat_zero_zero (k : ℕ) (m n : ℂ) :
    ghostTriangularRat k m n 0 0 = 1 := by rfl

/-- Entries above the diagonal (`i < j`) in `ghostTriangularRat` vanish identically. -/
@[simp, grind =]
theorem ghostTriangularRat_of_gt (k : ℕ) (m n : ℂ) {i j : ℕ} (h : i < j) :
    ghostTriangularRat k m n i j = 0 := by
  cases i with
  | zero => cases j with | zero => omega | succ _ => rfl
  | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
          simp [ghostTriangularRat, ghostTriangularStep, show ¬ j' < i' by omega,
            show j' ≠ i' by omega]

/-- All-ghost column (`j = 0`) step equation for `ghostTriangularRat`. -/
theorem ghostTriangularRat_succ_zero (k : ℕ) (m n : ℂ) (i : ℕ) :
    ghostTriangularRat k m n (i + 1) 0 =
      (1 - RatFunc.C (((i + 1 : ℕ) : ℂ) / (m * (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ)))) *
          RatFunc.X)⁻¹ *
        (RatFunc.C (1 / m) * ghostTriangularRat k m n i 0) := by rfl

/-- Interior step equation (`1 ≤ j ≤ i`) for `ghostTriangularRat`. -/
theorem ghostTriangularRat_succ_of_le (k : ℕ) (m n : ℂ) {i j : ℕ} (hj1 : 1 ≤ j) (hji : j ≤ i) :
    ghostTriangularRat k m n (i + 1) j =
      (1 - RatFunc.C (((i + 1 - j : ℕ) : ℂ) /
          ((m - (j : ℂ)) * (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ)))) * RatFunc.X)⁻¹ *
        (RatFunc.C (1 / (m - (j : ℂ))) * ghostTriangularRat k m n i j +
          RatFunc.C (((i + 2 - j : ℕ) : ℂ) / (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ))) * RatFunc.X *
            ghostTriangularRat k m n (i + 1) (j - 1) +
          ghostTriangularRat k m n i (j - 1)) := by
  cases j with
  | zero => omega
  | succ j' => simp [ghostTriangularRat, ghostTriangularStep, show j' < i by omega]

/-- Diagonal (`j = i + 1`, zero ghost edges) step equation for `ghostTriangularRat`. -/
theorem ghostTriangularRat_succ_self (k : ℕ) (m n : ℂ) (i : ℕ) :
    ghostTriangularRat k m n (i + 1) (i + 1) =
      RatFunc.C (1 / (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ))) * RatFunc.X *
          ghostTriangularRat k m n (i + 1) i +
        ghostTriangularRat k m n i i := by
  simp [ghostTriangularRat, ghostTriangularStep]

/-- Shift invariance of `ghostTriangularRat`: the array depends on `(k, n)` solely through
`n - k`. -/
theorem ghostTriangularRat_congr_sub {k₁ k₂ : ℕ} {m n₁ n₂ : ℂ}
    (h : n₁ - (k₁ : ℂ) = n₂ - (k₂ : ℂ)) (i j : ℕ) :
    ghostTriangularRat k₁ m n₁ i j = ghostTriangularRat k₂ m n₂ i j := by
  induction i generalizing j with
  | zero => cases j <;> rfl
  | succ i ih =>
      have hN : n₁ - (k₁ : ℂ) + ((i + 1 : ℕ) : ℂ) = n₂ - (k₂ : ℂ) + ((i + 1 : ℕ) : ℂ) := by rw [h]
      simp only [ghostTriangularRat, hN, funext ih]

/-- Algebraic ghost generating function $F_{k,m,n}^{(d)}(t)$ in `RatFunc ℂ`. -/
noncomputable def ghostRat (k : ℕ) (m n : ℂ) (d : ℕ) : RatFunc ℂ :=
  if d ≤ k then ghostTriangularRat k m n k (k - d) else 0

/-- Unfolding lemma for `ghostRat`. -/
theorem ghostRat_def (k : ℕ) (m n : ℂ) (d : ℕ) :
    ghostRat k m n d = if d ≤ k then ghostTriangularRat k m n k (k - d) else 0 := by rfl

/-- Identification $L_{i, i-d}(t) = F_{i, m, n - k + i}^{(d)}(t)$ between the triangular array and
`ghostRat`. -/
theorem ghostTriangularRat_eq_ghostRat (k : ℕ) (m n : ℂ) {i d : ℕ} (hd : d ≤ i) :
    ghostTriangularRat k m n i (i - d) = ghostRat i m (n - (k : ℂ) + (i : ℂ)) d := by
  simp only [ghostRat_def, hd, ↓reduceIte]
  exact ghostTriangularRat_congr_sub (by ring) i (i - d)

/-- Base case $F_{0,m,n}^{(0)}(t) = 1$ for `ghostRat`. -/
@[simp, grind =]
theorem ghostRat_zero (m n : ℂ) : ghostRat 0 m n 0 = 1 := by rfl

/-- Vanishing of `ghostRat` when the ghost-edge count `d` exceeds `k`. -/
@[simp, grind =]
theorem ghostRat_of_gt (k : ℕ) (m n : ℂ) {d : ℕ} (h : k < d) : ghostRat k m n d = 0 := by
  simp [ghostRat, show ¬ d ≤ k by omega]

/-- Zero-ghost-edge (`d = 0`) rational recursion $F_{k,m,n}^{(0)} = \frac{t}{n} F_{k,m,n}^{(1)} +
F_{k-1,m,n-1}^{(0)}$ for $1 \le k$. -/
theorem ghostRat_zero_right {k : ℕ} (hk : 1 ≤ k) (m n : ℂ) :
    ghostRat k m n 0 =
      RatFunc.C (1 / n) * RatFunc.X * ghostRat k m n 1 + ghostRat (k - 1) m (n - 1) 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hN : n - ((i + 1 : ℕ) : ℂ) + ((i + 1 : ℕ) : ℂ) = n := by ring
  have hn1 : n - ((i + 1 : ℕ) : ℂ) + (i : ℂ) = n - 1 := by push_cast; ring
  have hshift : ghostTriangularRat (i + 1) m n i i = ghostRat i m (n - 1) 0 := by
    have h0 := ghostTriangularRat_eq_ghostRat (i + 1) m n (i := i) (d := 0) (Nat.zero_le i)
    rwa [Nat.sub_zero, hn1] at h0
  simp only [ghostRat, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  rw [ghostTriangularRat_succ_self, hN, hshift]
  simp [ghostRat]

/-- Positive-ghost-edge (`1 ≤ d ≤ k`) rational recursion for $F_{k,m,n}^{(d)}$. -/
theorem ghostRat_pos_right {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hdk : d ≤ k) (m n : ℂ) :
    ghostRat k m n d =
      (1 - RatFunc.C ((d : ℂ) / ((m - (k : ℂ) + (d : ℂ)) * n)) * RatFunc.X)⁻¹ *
        (RatFunc.C (1 / (m - (k : ℂ) + (d : ℂ))) * ghostRat (k - 1) m (n - 1) (d - 1) +
          RatFunc.C (((d + 1 : ℕ) : ℂ) / n) * RatFunc.X * ghostRat k m n (d + 1) +
          ghostRat (k - 1) m (n - 1) d) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hN : n - ((i + 1 : ℕ) : ℂ) + ((i + 1 : ℕ) : ℂ) = n := by ring
  have hn1 : n - ((i + 1 : ℕ) : ℂ) + (i : ℂ) = n - 1 := by push_cast; ring
  rcases eq_or_lt_of_le hdk with rfl | hlt
  · have hshift : ghostTriangularRat (i + 1) m n i 0 = ghostRat i m (n - 1) i := by
      have h0 := ghostTriangularRat_eq_ghostRat (i + 1) m n (i := i) (d := i) le_rfl
      rwa [Nat.sub_self, hn1] at h0
    have hm : m - ((i + 1 : ℕ) : ℂ) + ((i + 1 : ℕ) : ℂ) = m := by ring
    rw [Nat.add_sub_cancel, ghostRat_of_gt (i + 1) m n (by omega : i + 1 < i + 1 + 1),
      ghostRat_of_gt i m (n - 1) (by omega : i < i + 1), hm, ghostRat_def]
    simp only [le_rfl, ↓reduceIte, Nat.sub_self]
    rw [ghostTriangularRat_succ_zero, hN, hshift]; ring
  · set j := i + 1 - d with hj_def
    have hj1 : 1 ≤ j := by omega
    have hji : j ≤ i := by omega
    have hmj : m - (j : ℂ) = m - ((i + 1 : ℕ) : ℂ) + (d : ℂ) := by
      rw [show (j : ℂ) = ((i + 1 : ℕ) : ℂ) - (d : ℂ) by exact_mod_cast (by omega : j = i + 1 - d)]
      ring
    have hterm1 : ghostTriangularRat (i + 1) m n i j = ghostRat i m (n - 1) (d - 1) := by
      rw [show j = i - (d - 1) by omega,
        ghostTriangularRat_eq_ghostRat (i + 1) m n (by omega : d - 1 ≤ i), hn1]
    have hterm2 : ghostTriangularRat (i + 1) m n (i + 1) (j - 1) =
        ghostRat (i + 1) m n (d + 1) := by
      simp only [ghostRat_def, show d + 1 ≤ i + 1 by omega, ↓reduceIte,
        show j - 1 = i + 1 - (d + 1) by omega]
    have hterm3 : ghostTriangularRat (i + 1) m n i (j - 1) = ghostRat i m (n - 1) d := by
      rw [show j - 1 = i - d by omega,
        ghostTriangularRat_eq_ghostRat (i + 1) m n (by omega : d ≤ i), hn1]
    rw [Nat.add_sub_cancel, ghostRat_def]
    simp only [hdk, ↓reduceIte, ← hj_def]
    rw [ghostTriangularRat_succ_of_le (i + 1) m n hj1 hji, hN,
      show i + 1 - j = d by omega, show i + 2 - j = d + 1 by omega, hmj, hterm1, hterm2, hterm3]

/-- Algebraic moment generating function $F_{k,m,n}(t) = F_{k,m,n}^{(0)}(t)$ in `RatFunc ℂ`. -/
noncomputable def mgfRat (k m n : ℕ) : RatFunc ℂ :=
  ghostRat k (m : ℂ) (n : ℂ) 0

/-- Unfolding lemma for `mgfRat`. -/
theorem mgfRat_def (k m n : ℕ) : mgfRat k m n = ghostRat k (m : ℂ) (n : ℂ) 0 := by rfl

/-! ### 3. Explicit Polynomial Denominator and Unreduced Numerator -/

private noncomputable def linFactor (k : ℕ) (m n : ℂ) (i' j' : ℕ) : ℂ[X] :=
  1 - Polynomial.C (((i' - j' : ℕ) : ℂ) / ((n - (k : ℂ) + (i' : ℂ)) * (m - (j' : ℂ)))) *
    Polynomial.X

private theorem eval_zero_linFactor (k : ℕ) (m n : ℂ) (i' j' : ℕ) :
    (linFactor k m n i' j').eval 0 = 1 := by simp [linFactor]

private theorem linFactor_ne_zero (k : ℕ) (m n : ℂ) (i' j' : ℕ) :
    linFactor k m n i' j' ≠ 0 := by
  intro h; have := congrArg (Polynomial.eval 0) h; simp [eval_zero_linFactor] at this

/-- Unreduced triangular denominator polynomial $Q_{i,j}(t)$ for $L_{i,j}(t)$. -/
noncomputable def triangularDenPoly (k : ℕ) (m n : ℂ) (i j : ℕ) : ℂ[X] :=
  ∏ j' ∈ Finset.range (j + 1), ∏ i' ∈ Finset.Icc (j' + 1) i,
    (1 - Polynomial.C (((i' - j' : ℕ) : ℂ) / ((n - (k : ℂ) + (i' : ℂ)) * (m - (j' : ℂ)))) *
      Polynomial.X)

/-- Unfolding lemma for `triangularDenPoly`. -/
theorem triangularDenPoly_def (k : ℕ) (m n : ℂ) (i j : ℕ) :
    triangularDenPoly k m n i j =
      ∏ j' ∈ Finset.range (j + 1), ∏ i' ∈ Finset.Icc (j' + 1) i,
        (1 - Polynomial.C (((i' - j' : ℕ) : ℂ) / ((n - (k : ℂ) + (i' : ℂ)) * (m - (j' : ℂ)))) *
          Polynomial.X) := by rfl

/-- `triangularDenPoly` evaluates to `1` at `0`. -/
@[simp, grind =]
theorem eval_zero_triangularDenPoly (k : ℕ) (m n : ℂ) (i j : ℕ) :
    (triangularDenPoly k m n i j).eval 0 = 1 := by simp [triangularDenPoly, Polynomial.eval_prod]

/-- `triangularDenPoly` is nonzero as a polynomial. -/
theorem triangularDenPoly_ne_zero (k : ℕ) (m n : ℂ) (i j : ℕ) :
    triangularDenPoly k m n i j ≠ 0 := by
  intro h; have := congrArg (Polynomial.eval 0) h; simp at this

/-- Default denominator polynomial $Q(t) = \prod_{i+j < k} (1 - \frac{(k-i-j)t}{(m-i)(n-j)})$
for $F_{k,m,n}(t)$. -/
noncomputable def defaultDenPoly (k m n : ℕ) : ℂ[X] :=
  ∏ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k),
    (1 - Polynomial.C (((k - p.1 - p.2 : ℕ) : ℂ) /
      (((m - p.1 : ℕ) : ℂ) * ((n - p.2 : ℕ) : ℂ))) * Polynomial.X)

/-- Unfolding lemma for `defaultDenPoly`. -/
theorem defaultDenPoly_def (k m n : ℕ) :
    defaultDenPoly k m n =
      ∏ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k),
        (1 - Polynomial.C (((k - p.1 - p.2 : ℕ) : ℂ) /
          (((m - p.1 : ℕ) : ℂ) * ((n - p.2 : ℕ) : ℂ))) * Polynomial.X) := by rfl

/-- `defaultDenPoly` evaluates to `1` at `0`. -/
@[simp, grind =]
theorem eval_zero_defaultDenPoly (k m n : ℕ) : (defaultDenPoly k m n).eval 0 = 1 := by
  simp [defaultDenPoly, Polynomial.eval_prod]

/-- `defaultDenPoly` is nonzero as a polynomial. -/
theorem defaultDenPoly_ne_zero (k m n : ℕ) : defaultDenPoly k m n ≠ 0 := by
  intro h; have := congrArg (Polynomial.eval 0) h; simp at this

/-- At $i = j = k$, `triangularDenPoly` coincides with `defaultDenPoly` via the index bijection
$(j', i') \mapsto (j', k - i')$. -/
theorem triangularDenPoly_self_eq_defaultDenPoly {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    triangularDenPoly k (m : ℂ) (n : ℂ) k k = defaultDenPoly k m n := by
  rw [triangularDenPoly_def, Finset.prod_range_succ, Finset.Icc_eq_empty (by omega : ¬ k + 1 ≤ k),
    Finset.prod_empty, mul_one, defaultDenPoly_def]
  have hsig := (Finset.prod_sigma (s := Finset.range k)
    (t := fun j' ↦ Finset.Icc (j' + 1) k)
    (f := fun x : Σ _ : ℕ, ℕ ↦
      1 - Polynomial.C (((x.2 - x.1 : ℕ) : ℂ) /
        (((n : ℂ) - (k : ℂ) + (x.2 : ℂ)) * ((m : ℂ) - (x.1 : ℂ)))) * Polynomial.X)).symm
  rw [hsig]
  refine Finset.prod_bij (fun x _ ↦ (x.1, k - x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨j', i'⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · rintro ⟨j₁, i₁⟩ hx₁ ⟨j₂, i₂⟩ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx₁ hx₂
    obtain ⟨hj, hi⟩ := Prod.mk.inj heq
    change j₁ = j₂ at hj
    change k - i₁ = k - i₂ at hi
    have hi_eq : i₁ = i₂ := by omega
    exact Sigma.ext hj (heq_of_eq hi_eq)
  · rintro ⟨p₁, p₂⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨⟨p₁, k - p₂⟩, by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega,
      Prod.ext rfl (by dsimp; omega)⟩
  · rintro ⟨j', i'⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx
    have hnum : i' - j' = k - j' - (k - i') := by omega
    have hm_sub : (m : ℂ) - (j' : ℂ) = ((m - j' : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : j' ≤ m)]
    have hn_sub : (n : ℂ) - (k : ℂ) + (i' : ℂ) = ((n - (k - i') : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : k - i' ≤ n), Nat.cast_sub (by omega : i' ≤ k)]; ring
    dsimp only
    rw [hnum, hm_sub, hn_sub, mul_comm (((n - (k - i') : ℕ) : ℂ))]

private theorem card_filter_lt_eq_choose (k : ℕ) :
    ((Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k)).card =
      (k + 1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hpart :
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p ↦ p.1 + p.2 < k + 1)) =
            ((Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k)) ∪
              ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p ↦ p.1 + p.2 = k)) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      have hdisj : Disjoint
          ((Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k))
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p ↦ p.1 + p.2 = k)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2; omega
      have h2 :
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
              (fun p ↦ p.1 + p.2 = k)).card = k + 1 := by
        trans (Finset.range (k + 1)).card
        · refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            exact hp.1.1
          · intro a ha b hb hab
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha hb
            ext <;> omega
          · intro i hi
            simp only [Finset.mem_range] at hi
            refine ⟨(i, k - i), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · exact Finset.card_range (k + 1)
      rw [hpart, Finset.card_union_of_disjoint hdisj, ih, h2,
        Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, add_comm]

private theorem natDegree_one_sub_C_mul_X {c : ℂ} (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X).natDegree = 1 := by
  have heq : (1 : ℂ[X]) - Polynomial.C c * Polynomial.X =
      -(Polynomial.C c * Polynomial.X - Polynomial.C 1) := by rw [map_one]; ring
  rw [heq, Polynomial.natDegree_neg, Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X c hc]

/-- The polynomial degree of `defaultDenPoly k m n` is $\binom{k+1}{2}$ for $k \le \min(m, n)$. -/
theorem natDegree_defaultDenPoly {k m n : ℕ} (hk : k ≤ min m n) :
    (defaultDenPoly k m n).natDegree = (k + 1).choose 2 := by
  have hkm : k ≤ m := le_trans hk (min_le_left m n)
  have hkn : k ≤ n := le_trans hk (min_le_right m n)
  rw [defaultDenPoly_def, Polynomial.natDegree_prod]
  · trans ∑ _p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k), 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine natDegree_one_sub_C_mul_X (div_ne_zero ?_ (mul_ne_zero ?_ ?_))
      · exact_mod_cast (by omega : k - p.1 - p.2 ≠ 0)
      · exact_mod_cast (by omega : m - p.1 ≠ 0)
      · exact_mod_cast (by omega : n - p.2 ≠ 0)
    · simp [card_filter_lt_eq_choose]
  · intro p _ hzero; have := congrArg (Polynomial.eval 0) hzero; simp at this

/-- For $1 \le k \le \min(m, n)$, the point $mn/k$ is a root of `defaultDenPoly k m n`. -/
theorem eval_defaultDenPoly_main_pole {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) :
    (defaultDenPoly k m n).eval (((m : ℂ) * (n : ℂ)) / (k : ℂ)) = 0 := by
  rw [defaultDenPoly_def, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := (0, 0)) ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Nat.sub_zero, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    field_simp; ring

/-- Every complex root `z` of `defaultDenPoly k m n` (for $1 \le k \le \min(m, n)$) is real and
satisfies $mn / k \le \mathrm{Re}(z)$. -/
theorem im_eq_zero_and_le_re_of_eval_defaultDenPoly_eq_zero {k m n : ℕ} {z : ℂ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) (hz : (defaultDenPoly k m n).eval z = 0) :
    z.im = 0 ∧ ((m : ℝ) * (n : ℝ)) / (k : ℝ) ≤ z.re := by
  rw [defaultDenPoly_def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨⟨i, j⟩, hij, hfac⟩ := hz
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, sub_eq_zero] at hfac
  set r : ℝ := ((k - i - j : ℕ) : ℝ) / (((m - i : ℕ) : ℝ) * ((n - j : ℕ) : ℝ))
  have hr_pos : 0 < r := div_pos (by exact_mod_cast (by omega : 0 < k - i - j))
    (mul_pos (by exact_mod_cast (by omega : 0 < m - i))
      (by exact_mod_cast (by omega : 0 < n - j)))
  have hrc : ((k - i - j : ℕ) : ℂ) / (((m - i : ℕ) : ℂ) * ((n - j : ℕ) : ℂ)) = (r : ℂ) := by
    simp [r]
  rw [hrc] at hfac
  have hz_eq : z = ((1 / r : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    rw [← hfac, ← Complex.ofReal_mul, mul_one_div_cancel hr_pos.ne', Complex.ofReal_one]
  rw [hz_eq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  rw [show 1 / r = (((m - i : ℕ) : ℝ) * ((n - j : ℕ) : ℝ)) / ((k - i - j : ℕ) : ℝ) by simp [r],
    div_le_div_iff₀ (by exact_mod_cast hk1 : (0 : ℝ) < k)
      (by exact_mod_cast (by omega : 0 < k - i - j)),
    Nat.cast_sub (by omega : j ≤ k - i), Nat.cast_sub (by omega : i ≤ k),
    Nat.cast_sub (by omega : i ≤ m), Nat.cast_sub (by omega : j ≤ n)]
  have hkmR : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hident :
      ((m : ℝ) - i) * ((n : ℝ) - j) * k - (m : ℝ) * n * ((k : ℝ) - i - j) =
        (i : ℝ) * n * (m - k) + (j : ℝ) * m * (n - k) + (k : ℝ) * i * j := by ring
  have hnonneg : 0 ≤ (i : ℝ) * n * (m - k) + (j : ℝ) * m * (n - k) + (k : ℝ) * i * j :=
    add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n)) (sub_nonneg.mpr hkmR))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg m)) (sub_nonneg.mpr hknR)))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg i)) (Nat.cast_nonneg j))
  linarith

/-- Every root `z` of `defaultDenPoly k m n` has modulus at least $mn / k$. -/
theorem le_norm_of_eval_defaultDenPoly_eq_zero {k m n : ℕ} {z : ℂ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) (hz : (defaultDenPoly k m n).eval z = 0) :
    ((m : ℝ) * (n : ℝ)) / (k : ℝ) ≤ ‖z‖ :=
  (im_eq_zero_and_le_re_of_eval_defaultDenPoly_eq_zero hk1 hkm hkn hz).2.trans
    (Complex.re_le_norm z)

private noncomputable def rowCofactor (k : ℕ) (m n : ℂ) (i j : ℕ) : ℂ[X] :=
  ∏ j' ∈ Finset.range j, linFactor k m n (i + 1) j'

private noncomputable def colCofactor (k : ℕ) (m n : ℂ) (i j : ℕ) : ℂ[X] :=
  ∏ i' ∈ Finset.Icc (j + 1) i, linFactor k m n i' j

private theorem triangularDenPoly_succ_zero (k : ℕ) (m n : ℂ) (i : ℕ) :
    triangularDenPoly k m n (i + 1) 0 =
      linFactor k m n (i + 1) 0 * triangularDenPoly k m n i 0 := by
  rw [triangularDenPoly_def, triangularDenPoly_def, Finset.prod_range_one, Finset.prod_range_one,
    Finset.prod_Icc_succ_top (by omega : 0 + 1 ≤ i + 1), mul_comm]; rfl

private theorem triangularDenPoly_succ_right (k : ℕ) (m n : ℂ) (i j' : ℕ) :
    triangularDenPoly k m n i (j' + 1) =
      colCofactor k m n i (j' + 1) * triangularDenPoly k m n i j' := by
  rw [triangularDenPoly_def, Finset.prod_range_succ, ← triangularDenPoly_def, mul_comm,
    colCofactor]; rfl

private theorem triangularDenPoly_succ_left (k : ℕ) (m n : ℂ) {i j : ℕ} (hji : j ≤ i) :
    triangularDenPoly k m n (i + 1) j =
      rowCofactor k m n i (j + 1) * triangularDenPoly k m n i j := by
  rw [triangularDenPoly_def, triangularDenPoly_def, rowCofactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j' hj' ↦ ?_
  rw [Finset.mem_range] at hj'
  rw [Finset.prod_Icc_succ_top (by omega : j' + 1 ≤ i + 1), mul_comm]; rfl

private theorem triangularDenPoly_succ_self (k : ℕ) (m n : ℂ) (i : ℕ) :
    triangularDenPoly k m n (i + 1) (i + 1) = triangularDenPoly k m n (i + 1) i := by
  rw [triangularDenPoly_succ_right, colCofactor,
    Finset.Icc_eq_empty (by omega : ¬ i + 2 ≤ i + 1), Finset.prod_empty, one_mul]

private noncomputable def triangularNumStep (k : ℕ) (m n : ℂ) (i : ℕ)
    (prev : ℕ → ℂ[X]) : ℕ → ℂ[X]
  | 0 => Polynomial.C (1 / m) * prev 0
  | j' + 1 =>
      let N := n - (k : ℂ) + ((i + 1 : ℕ) : ℂ)
      if j' < i then
        let j := j' + 1
        Polynomial.C (1 / (m - (j : ℂ))) * rowCofactor k m n i j * prev j +
          Polynomial.C (((i + 2 - j : ℕ) : ℂ) / N) * Polynomial.X *
            colCofactor k m n i j * triangularNumStep k m n i prev j' +
          rowCofactor k m n i j * colCofactor k m n i j * prev j'
      else if j' = i then
        Polynomial.C (1 / N) * Polynomial.X * triangularNumStep k m n i prev j' +
          rowCofactor k m n i (i + 1) * prev i
      else 0

/-- Unreduced polynomial numerator $L_{i,j}(0) P_{i,j}(t)$ clearing `triangularDenPoly k m n i j`
in the triangular ghost recursion. -/
noncomputable def triangularNumPoly (k : ℕ) (m n : ℂ) : ℕ → ℕ → ℂ[X]
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, j => triangularNumStep k m n i (triangularNumPoly k m n i) j

/-- Unreduced polynomial numerator $P(t)$ of `mgfRat k m n` over `defaultDenPoly k m n`. -/
noncomputable def unreducedNumPoly (k m n : ℕ) : ℂ[X] :=
  triangularNumPoly k (m : ℂ) (n : ℂ) k k

/-- Unfolding lemma for `unreducedNumPoly`. -/
theorem unreducedNumPoly_def (k m n : ℕ) :
    unreducedNumPoly k m n = triangularNumPoly k (m : ℂ) (n : ℂ) k k := by rfl

private theorem algebraMap_linFactor (k : ℕ) (m n : ℂ) (i' j' : ℕ) :
    algebraMap ℂ[X] (RatFunc ℂ) (linFactor k m n i' j') =
      1 - RatFunc.C (((i' - j' : ℕ) : ℂ) /
        ((m - (j' : ℂ)) * (n - (k : ℂ) + (i' : ℂ)))) * RatFunc.X := by
  rw [linFactor, map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  congr 3; ring

/-- Every entry $L_{i,j}$ ($j \le i$) of `ghostTriangularRat` equals the quotient of
`triangularNumPoly` by `triangularDenPoly` in `RatFunc ℂ`. -/
theorem ghostTriangularRat_eq_div_triangularPoly (k : ℕ) (m n : ℂ) {i j : ℕ} (hji : j ≤ i) :
    ghostTriangularRat k m n i j =
      algebraMap ℂ[X] (RatFunc ℂ) (triangularNumPoly k m n i j) /
        algebraMap ℂ[X] (RatFunc ℂ) (triangularDenPoly k m n i j) := by
  induction i generalizing j with
  | zero =>
      obtain rfl : j = 0 := by omega
      simp [ghostTriangularRat, triangularNumPoly, triangularDenPoly]
  | succ i ih =>
      induction j with
      | zero =>
          rw [ghostTriangularRat_succ_zero, ih (Nat.zero_le i), triangularDenPoly_succ_zero]
          have hlin : algebraMap ℂ[X] (RatFunc ℂ) (linFactor k m n (i + 1) 0) =
              1 - RatFunc.C (((i + 1 : ℕ) : ℂ) /
                (m * (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ)))) * RatFunc.X := by
            simpa using algebraMap_linFactor k m n (i + 1) 0
          have hlin0 : algebraMap ℂ[X] (RatFunc ℂ) (linFactor k m n (i + 1) 0) ≠ 0 :=
            RatFunc.algebraMap_ne_zero (linFactor_ne_zero k m n (i + 1) 0)
          have hden0 : algebraMap ℂ[X] (RatFunc ℂ) (triangularDenPoly k m n i 0) ≠ 0 :=
            RatFunc.algebraMap_ne_zero (triangularDenPoly_ne_zero k m n i 0)
          simp only [triangularNumPoly, triangularNumStep, ← hlin, map_mul, RatFunc.algebraMap_C]
          field_simp
      | succ j' ihj =>
          rcases lt_or_eq_of_le (by omega : j' ≤ i) with hlt | rfl
          · have hj_le : j' + 1 ≤ i := by omega
            rw [ghostTriangularRat_succ_of_le k m n (by omega : 1 ≤ j' + 1) hj_le,
              Nat.add_sub_cancel, ih hj_le, ih (by omega : j' ≤ i), ihj (by omega : j' ≤ i + 1)]
            have hd1 : triangularDenPoly k m n (i + 1) (j' + 1) =
                linFactor k m n (i + 1) (j' + 1) * rowCofactor k m n i (j' + 1) *
                  triangularDenPoly k m n i (j' + 1) := by
              rw [triangularDenPoly_succ_left k m n hj_le, rowCofactor, Finset.prod_range_succ,
                ← rowCofactor, mul_comm (rowCofactor k m n i (j' + 1)), mul_assoc]
            have hlin := algebraMap_linFactor k m n (i + 1) (j' + 1)
            have hlin0 : algebraMap ℂ[X] (RatFunc ℂ) (linFactor k m n (i + 1) (j' + 1)) ≠ 0 :=
              RatFunc.algebraMap_ne_zero (linFactor_ne_zero k m n (i + 1) (j' + 1))
            have hrow0 : algebraMap ℂ[X] (RatFunc ℂ) (rowCofactor k m n i (j' + 1)) ≠ 0 :=
              RatFunc.algebraMap_ne_zero fun h ↦ by
                have := congrArg (Polynomial.eval 0) h
                simp [rowCofactor, Polynomial.eval_prod, eval_zero_linFactor] at this
            have hcol0 : algebraMap ℂ[X] (RatFunc ℂ) (colCofactor k m n i (j' + 1)) ≠ 0 :=
              RatFunc.algebraMap_ne_zero fun h ↦ by
                have := congrArg (Polynomial.eval 0) h
                simp [colCofactor, Polynomial.eval_prod, eval_zero_linFactor] at this
            have hden0 : algebraMap ℂ[X] (RatFunc ℂ) (triangularDenPoly k m n i j') ≠ 0 :=
              RatFunc.algebraMap_ne_zero (triangularDenPoly_ne_zero k m n i j')
            have hnum : triangularNumPoly k m n (i + 1) (j' + 1) =
                Polynomial.C (1 / (m - ((j' + 1 : ℕ) : ℂ))) * rowCofactor k m n i (j' + 1) *
                    triangularNumPoly k m n i (j' + 1) +
                  Polynomial.C (((i + 2 - (j' + 1) : ℕ) : ℂ) /
                      (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ))) * Polynomial.X *
                    colCofactor k m n i (j' + 1) * triangularNumPoly k m n (i + 1) j' +
                  rowCofactor k m n i (j' + 1) * colCofactor k m n i (j' + 1) *
                    triangularNumPoly k m n i j' := by
              simp [triangularNumPoly, triangularNumStep, hlt]
            rw [hnum, hd1, triangularDenPoly_succ_right k m n i j',
              triangularDenPoly_succ_left k m n (by omega : j' ≤ i), ← hlin]
            simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
            field_simp
          · rw [ghostTriangularRat_succ_self, ih le_rfl, ihj (Nat.le_succ j'),
              triangularDenPoly_succ_self, triangularDenPoly_succ_left k m n le_rfl]
            have hrow0 : algebraMap ℂ[X] (RatFunc ℂ) (rowCofactor k m n j' (j' + 1)) ≠ 0 :=
              RatFunc.algebraMap_ne_zero fun h ↦ by
                have := congrArg (Polynomial.eval 0) h
                simp [rowCofactor, Polynomial.eval_prod, eval_zero_linFactor] at this
            have hden0 : algebraMap ℂ[X] (RatFunc ℂ) (triangularDenPoly k m n j' j') ≠ 0 :=
              RatFunc.algebraMap_ne_zero (triangularDenPoly_ne_zero k m n j' j')
            have hnum : triangularNumPoly k m n (j' + 1) (j' + 1) =
                Polynomial.C (1 / (n - (k : ℂ) + ((j' + 1 : ℕ) : ℂ))) * Polynomial.X *
                    triangularNumPoly k m n (j' + 1) j' +
                  rowCofactor k m n j' (j' + 1) * triangularNumPoly k m n j' j' := by
              simp [triangularNumPoly, triangularNumStep]
            rw [hnum]
            simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
            field_simp

/-- Representation of `mgfRat k m n` as the polynomial fraction
`unreducedNumPoly k m n / defaultDenPoly k m n`. -/
theorem mgfRat_eq_div_defaultDenPoly {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    mgfRat k m n =
      algebraMap ℂ[X] (RatFunc ℂ) (unreducedNumPoly k m n) /
        algebraMap ℂ[X] (RatFunc ℂ) (defaultDenPoly k m n) := by
  simp only [mgfRat_def, ghostRat_def, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  rw [ghostTriangularRat_eq_div_triangularPoly k (m : ℂ) (n : ℂ) le_rfl,
    unreducedNumPoly_def, triangularDenPoly_self_eq_defaultDenPoly hkm hkn]

/-- Diagonal entries `triangularNumPoly k m n i i` evaluate to `1` at `0`. -/
@[simp, grind =]
theorem eval_zero_triangularNumPoly_self (k : ℕ) (m n : ℂ) (i : ℕ) :
    (triangularNumPoly k m n i i).eval 0 = 1 := by
  induction i with
  | zero => simp [triangularNumPoly]
  | succ i ih =>
      have hnum : triangularNumPoly k m n (i + 1) (i + 1) =
          Polynomial.C (1 / (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ))) * Polynomial.X *
              triangularNumPoly k m n (i + 1) i +
            rowCofactor k m n i (i + 1) * triangularNumPoly k m n i i := by
        simp [triangularNumPoly, triangularNumStep]
      rw [hnum]; simp [rowCofactor, Polynomial.eval_prod, eval_zero_linFactor, ih]

/-- The unreduced numerator polynomial `unreducedNumPoly k m n` evaluates to `1` at `0`. -/
@[simp, grind =]
theorem eval_zero_unreducedNumPoly (k m n : ℕ) :
    (unreducedNumPoly k m n).eval 0 = 1 :=
  eval_zero_triangularNumPoly_self k (m : ℂ) (n : ℂ) k

/-- Every root of the reduced numerator `(mgfRat k m n).num` is a root of
`unreducedNumPoly k m n`. -/
theorem eval_unreducedNumPoly_eq_zero_of_num_eval_eq_zero {k m n : ℕ} {z : ℂ}
    (hkm : k ≤ m) (hkn : k ≤ n) (hz : (mgfRat k m n).num.eval z = 0) :
    (unreducedNumPoly k m n).eval z = 0 := by
  have hdvd : (mgfRat k m n).num ∣ unreducedNumPoly k m n := by
    rw [mgfRat_eq_div_defaultDenPoly hkm hkn]
    exact RatFunc.num_div_dvd (unreducedNumPoly k m n) (defaultDenPoly_ne_zero k m n)
  exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz

/-- Every root of the reduced denominator `(mgfRat k m n).denom` is a root of
`defaultDenPoly k m n`. -/
theorem eval_defaultDenPoly_eq_zero_of_denom_eval_eq_zero {k m n : ℕ} {z : ℂ}
    (hkm : k ≤ m) (hkn : k ≤ n) (hz : (mgfRat k m n).denom.eval z = 0) :
    (defaultDenPoly k m n).eval z = 0 := by
  have hdvd : (mgfRat k m n).denom ∣ defaultDenPoly k m n := by
    rw [mgfRat_eq_div_defaultDenPoly hkm hkn]
    exact RatFunc.denom_div_dvd (unreducedNumPoly k m n) (defaultDenPoly k m n)
  exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz

/-- Every pole of `mgfRat k m n` (root of `(mgfRat k m n).denom`) is real and at least $mn / k$. -/
theorem im_eq_zero_and_le_re_of_mgfRat_denom_eval_eq_zero {k m n : ℕ} {z : ℂ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) (hz : (mgfRat k m n).denom.eval z = 0) :
    z.im = 0 ∧ ((m : ℝ) * (n : ℝ)) / (k : ℝ) ≤ z.re :=
  im_eq_zero_and_le_re_of_eval_defaultDenPoly_eq_zero hk1 hkm hkn
    (eval_defaultDenPoly_eq_zero_of_denom_eval_eq_zero hkm hkn hz)


/-- The reduced denominator of `ghostRat k m n d` never vanishes at `0`. -/
theorem denom_eval_zero_ghostRat (k : ℕ) (m n : ℂ) (d : ℕ) :
    (ghostRat k m n d).denom.eval 0 ≠ 0 := by
  by_cases hdk : d ≤ k
  · simp only [ghostRat_def, hdk, ↓reduceIte]
    exact denom_eval_ne_zero_of_eq_div
      (ghostTriangularRat_eq_div_triangularPoly k m n (by omega : k - d ≤ k)) (by simp)
  · simp [ghostRat_def, hdk]

private theorem eval_zero_triangularNumPoly_indep_n (k : ℕ) (m n₁ n₂ : ℂ) {i j : ℕ} (hj : j ≤ i) :
    (triangularNumPoly k m n₁ i j).eval 0 = (triangularNumPoly k m n₂ i j).eval 0 := by
  induction i generalizing j with
  | zero =>
      have hj0 : j = 0 := by omega
      subst hj0; rfl
  | succ i ihi =>
      induction j with
      | zero => simp [triangularNumPoly, triangularNumStep, ihi (Nat.zero_le i)]
      | succ j' _ =>
          rcases lt_or_eq_of_le (by omega : j' ≤ i) with hlt | rfl
          · simp [triangularNumPoly, triangularNumStep, hlt, rowCofactor, colCofactor,
              Polynomial.eval_prod, eval_zero_linFactor,
              ihi (by omega : j' + 1 ≤ i), ihi (by omega : j' ≤ i)]
          · simp [triangularNumPoly, triangularNumStep, rowCofactor,
              Polynomial.eval_prod, eval_zero_linFactor, ihi le_rfl]

/-- Evaluating `ghostRat k m n d` at `0` is independent of the parameter `n`. -/
theorem evalRatFunc_ghostRat_zero_indep_n (k : ℕ) (m n₁ n₂ : ℂ) (d : ℕ) :
    evalRatFunc (ghostRat k m n₁ d) 0 = evalRatFunc (ghostRat k m n₂ d) 0 := by
  by_cases hdk : d ≤ k
  · simp only [ghostRat_def, hdk, ↓reduceIte]
    rw [ghostTriangularRat_eq_div_triangularPoly k m n₁ (by omega),
      ghostTriangularRat_eq_div_triangularPoly k m n₂ (by omega),
      evalRatFunc_algebraMap_div (by simp), evalRatFunc_algebraMap_div (by simp),
      eval_zero_triangularDenPoly, eval_zero_triangularDenPoly, div_one, div_one]
    exact eval_zero_triangularNumPoly_indep_n k m n₁ n₂ (by omega)
  · simp [ghostRat_def, hdk]

/-- Evaluating `ghostRat k m n 0` at `0` yields `1`. -/
@[simp, grind =]
theorem evalRatFunc_ghostRat_zero_at_zero (k : ℕ) (m n : ℂ) :
    evalRatFunc (ghostRat k m n 0) 0 = 1 := by
  simp only [ghostRat_def, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  rw [ghostTriangularRat_eq_div_triangularPoly k m n le_rfl, evalRatFunc_algebraMap_div (by simp)]
  simp

/-- Evaluating `mgfRat k m n` at `0` yields `1`. -/
@[simp, grind =]
theorem evalRatFunc_mgfRat_zero (k m n : ℕ) : evalRatFunc (mgfRat k m n) 0 = 1 :=
  evalRatFunc_ghostRat_zero_at_zero k (m : ℂ) (n : ℂ)


end Papers.arxiv_2602_07563
