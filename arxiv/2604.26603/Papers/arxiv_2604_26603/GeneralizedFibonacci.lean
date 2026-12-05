module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Jain, Y. M. Borse, R. Barabde, "On
   main eigenvalues of zero-divisor graphs of reduced rings", arXiv:2604.26603,
   https://arxiv.org/abs/2604.26603v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Fibonacci Numbers and D'Ocagne's Identity

This module formalizes the modified generalized Fibonacci sequence $F_{\alpha, k}$ and its
consecutive ratios $\gamma_{\alpha, k} = F_{\alpha, k+1} / F_{\alpha, k}$ along with their
D'Ocagne-type determinant identity.

## Main declarations

* `Papers.arxiv_2604_26603.fib_docagne`: classical D'Ocagne's identity for `Nat.fib`.
* `Papers.arxiv_2604_26603.genFib`: the modified generalized Fibonacci sequence $F_{\alpha, k}$
  defined by $F_{\alpha, 0} = F_{\alpha, 1} = 1$ and
  $F_{\alpha, k+2} = F_{\alpha, k+1} + (\alpha - 1) F_{\alpha, k}$.
* `Papers.arxiv_2604_26603.genFib_pos`, `Papers.arxiv_2604_26603.genFib_ne_zero`: positivity and
  non-vanishing of $F_{\alpha, k}$ over $\mathbb{R}$ for $\alpha > 1$ (and for $\alpha = m \ge 2$).
* `Papers.arxiv_2604_26603.genFibMatrix`, `Papers.arxiv_2604_26603.genFibMatrix_pow_mul_pair`:
  the $2 \times 2$ companion matrix and its power iteration formula.
* `Papers.arxiv_2604_26603.genFib_docagne`: the D'Ocagne-type identity
  $F_{\alpha, l} F_{\alpha, r+1} - F_{\alpha, l+1} F_{\alpha, r}
  = (1 - \alpha)^{r+1} F_{\alpha, l-r-1}$ for $r < l$.
* `Papers.arxiv_2604_26603.genFibRatio`, `Papers.arxiv_2604_26603.genFibRatio_injective`:
  consecutive ratios $\gamma_{\alpha, k}$, their recurrence relation, and pairwise distinctness
  for $\alpha > 1$.

## Source correspondence

Corresponds to Section 3 of
`V2_Arxiv_Main_eigenvalues_of_ZDG_RR.tex` (`arXiv:2604.26603v2`):
- Definition at L221–226 (D'Ocagne's identity): `fib_docagne`.
- Modified sequence $F_{\alpha, k}$ at L211–217: `genFib`.
- `\label{docagnes identity}`: `genFib_docagne`.

## Formalization Notes

None.

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2604_26603

section ClassicalFibonacci

/-- **D'Ocagne's identity** for classical Fibonacci numbers (`Nat.fib` with $F_0 = 0, F_1 = 1$):
for $0 \le r \le l$, $F_l F_{r+1} - F_{l+1} F_r = (-1)^r F_{l-r}$. -/
theorem fib_docagne {r l : ℕ} (hrl : r ≤ l) :
    (Nat.fib l : ℤ) * Nat.fib (r + 1) - (Nat.fib (l + 1) : ℤ) * Nat.fib r =
      (-1 : ℤ) ^ r * Nat.fib (l - r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrl
  rw [Nat.add_sub_cancel_left]
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : r + 1 + k = r + k + 1 := by omega
    have h2 : r + k + 1 + 1 = (r + k) + 2 := by omega
    have hih := ih (by omega)
    rw [h1, h2, Nat.fib_add_two, Nat.fib_add_two, pow_succ]
    push_cast
    linarith

end ClassicalFibonacci

section Sequence

variable {R : Type*} [Ring R]

/-- The modified generalized Fibonacci sequence $F_{\alpha, k}$ with initial values
$F_{\alpha, 0} = 1$, $F_{\alpha, 1} = 1$, and recurrence
$F_{\alpha, k+2} = F_{\alpha, k+1} + (\alpha - 1) F_{\alpha, k}$. -/
def genFib (α : R) : ℕ → R
  | 0 => 1
  | 1 => 1
  | k + 2 => genFib α (k + 1) + (α - 1) * genFib α k

@[simp]
theorem genFib_zero (α : R) : genFib α 0 = 1 := rfl

@[simp]
theorem genFib_one (α : R) : genFib α 1 = 1 := rfl

@[simp]
theorem genFib_succ_succ (α : R) (k : ℕ) :
    genFib α (k + 2) = genFib α (k + 1) + (α - 1) * genFib α k := rfl

/-- Second generalized Fibonacci value $F_{\alpha, 2} = \alpha$. -/
theorem genFib_two (α : R) : genFib α 2 = α := by
  simp

/-- Difference of consecutive terms $F_{\alpha, k+2} - F_{\alpha, k+1} =
(\alpha - 1) F_{\alpha, k}$. -/
theorem genFib_succ_succ_sub_succ (α : R) (k : ℕ) :
    genFib α (k + 2) - genFib α (k + 1) = (α - 1) * genFib α k := by
  rw [genFib_succ_succ, add_sub_cancel_left]

/-- Difference of consecutive terms for any positive index $n \ge 1$. -/
theorem genFib_sub_succ_eq (α : R) {n : ℕ} (hn : 1 ≤ n) :
    genFib α (n + 1) - genFib α n = (α - 1) * genFib α (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp

end Sequence

section Positivity

/-- For any real $\alpha > 1$, every term $F_{\alpha, k}$ is strictly positive. -/
theorem genFib_pos {α : ℝ} (hα : 1 < α) : ∀ k : ℕ, 0 < genFib α k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [genFib_succ_succ]
      have hα' : 0 < α - 1 := sub_pos.mpr hα
      exact add_pos (ih (k + 1) (by omega)) (mul_pos hα' (ih k (by omega)))

/-- For any real $\alpha > 1$, every term $F_{\alpha, k}$ is nonzero. -/
theorem genFib_ne_zero {α : ℝ} (hα : 1 < α) (k : ℕ) : genFib α k ≠ 0 :=
  (genFib_pos hα k).ne'

/-- For any integer $m \ge 2$, every term $F_{m, k}$ over $\mathbb{R}$ is strictly positive. -/
theorem genFib_natCast_pos {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : 0 < genFib (m : ℝ) k := by
  have hα : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  exact genFib_pos hα k

/-- For any integer $m \ge 2$, every term $F_{m, k}$ over $\mathbb{R}$ is nonzero. -/
theorem genFib_natCast_ne_zero {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : genFib (m : ℝ) k ≠ 0 :=
  (genFib_natCast_pos hm k).ne'

end Positivity

section MatrixIdentity

/-- The $2 \times 2$ companion matrix $\begin{bmatrix} 1 & \alpha - 1 \\ 1 & 0 \end{bmatrix}$
associated with the generalized Fibonacci recurrence. -/
def genFibMatrix {R : Type*} [Ring R] (α : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else α - 1) else (if j = 0 then 1 else 0)

@[simp]
theorem genFibMatrix_zero_zero {R : Type*} [Ring R] (α : R) : genFibMatrix α 0 0 = 1 := rfl

@[simp]
theorem genFibMatrix_zero_one {R : Type*} [Ring R] (α : R) : genFibMatrix α 0 1 = α - 1 := rfl

@[simp]
theorem genFibMatrix_one_zero {R : Type*} [Ring R] (α : R) : genFibMatrix α 1 0 = 1 := rfl

@[simp]
theorem genFibMatrix_one_one {R : Type*} [Ring R] (α : R) : genFibMatrix α 1 1 = 0 := rfl

/-- The determinant of the companion matrix is $1 - \alpha$. -/
theorem det_genFibMatrix {R : Type*} [CommRing R] (α : R) :
    (genFibMatrix α).det = 1 - α := by
  rw [Matrix.det_fin_two]
  simp only [genFibMatrix_zero_zero, genFibMatrix_one_one, genFibMatrix_zero_one,
    genFibMatrix_one_zero]
  ring

private theorem genFibMatrix_mul_step {R : Type*} [Ring R] (α : R) (a b : ℕ) :
    genFibMatrix α *
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then genFib α (a + 1) else genFib α (b + 1))
        else (if j = 0 then genFib α a else genFib α b)) =
    Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then genFib α (a + 2) else genFib α (b + 2))
      else (if j = 0 then genFib α (a + 1) else genFib α (b + 1))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, genFib_succ_succ]

/-- Matrix power iteration identity for two sequences of generalized Fibonacci terms:
multiplying the initial pair matrix by the $r$-th power of the companion matrix shifts both columns
by $r$ steps. -/
theorem genFibMatrix_pow_mul_pair {R : Type*} [CommRing R] (α : R) (r s : ℕ) :
    (genFibMatrix α ^ r) *
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then genFib α (s + 1) else 1)
        else (if j = 0 then genFib α s else 1)) =
    Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then genFib α (r + s + 1) else genFib α (r + 1))
      else (if j = 0 then genFib α (r + s) else genFib α r)) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]
    have hstep := genFibMatrix_mul_step α (r + s) r
    have h1 : r + s + 2 = r + 1 + s + 1 := by omega
    have h2 : r + s + 1 = r + 1 + s := by omega
    simpa only [h1, h2] using hstep

/-- **D'Ocagne-type identity**: for any commutative ring $R$, $\alpha \in R$, and integers
$0 \le r < l$,
$$F_{\alpha, l} F_{\alpha, r+1} - F_{\alpha, l+1} F_{\alpha, r}
  = (1 - \alpha)^{r+1} F_{\alpha, l-r-1}.$$ -/
theorem genFib_docagne {R : Type*} [CommRing R] (α : R) {r l : ℕ} (hrl : r < l) :
    genFib α l * genFib α (r + 1) - genFib α (l + 1) * genFib α r =
      (1 - α) ^ (r + 1) * genFib α (l - r - 1) := by
  have hmat := congr_arg Matrix.det (genFibMatrix_pow_mul_pair α r (l - r))
  have hrs : r + (l - r) = l := by omega
  rw [hrs, Matrix.det_mul, Matrix.det_pow, det_genFibMatrix, Matrix.det_fin_two,
    Matrix.det_fin_two] at hmat
  have hmat' :
      (1 - α) ^ r * (genFib α (l - r + 1) - genFib α (l - r)) =
        genFib α (l + 1) * genFib α r - genFib α (r + 1) * genFib α l := by
    simpa using hmat
  have hdiff : genFib α (l - r + 1) - genFib α (l - r) = (α - 1) * genFib α (l - r - 1) :=
    genFib_sub_succ_eq α (by omega : 1 ≤ l - r)
  calc
    genFib α l * genFib α (r + 1) - genFib α (l + 1) * genFib α r
      = -(genFib α (l + 1) * genFib α r - genFib α (r + 1) * genFib α l) := by ring
    _ = -((1 - α) ^ r * (genFib α (l - r + 1) - genFib α (l - r))) := by rw [hmat']
    _ = -((1 - α) ^ r * ((α - 1) * genFib α (l - r - 1))) := by rw [hdiff]
    _ = (1 - α) ^ (r + 1) * genFib α (l - r - 1) := by ring

end MatrixIdentity

section Ratio

/-- The consecutive ratio $\gamma_{\alpha, k} = F_{\alpha, k+1} / F_{\alpha, k}$ of modified
generalized Fibonacci numbers. -/
def genFibRatio {K : Type*} [DivisionRing K] (α : K) (k : ℕ) : K :=
  genFib α (k + 1) / genFib α k

theorem genFibRatio_def {K : Type*} [DivisionRing K] (α : K) (k : ℕ) :
    genFibRatio α k = genFib α (k + 1) / genFib α k := rfl

@[simp]
theorem genFibRatio_zero {K : Type*} [DivisionRing K] (α : K) :
    genFibRatio α 0 = 1 := by
  simp [genFibRatio]

@[simp]
theorem genFibRatio_one {K : Type*} [DivisionRing K] (α : K) :
    genFibRatio α 1 = α := by
  simp [genFibRatio]

/-- Multiplying $F_{\alpha, k}$ by $\gamma_{\alpha, k}$ recovers $F_{\alpha, k+1}$ whenever
$F_{\alpha, k} \neq 0$. -/
theorem genFib_mul_genFibRatio {K : Type*} [Field K] {α : K} {k : ℕ}
    (hk : genFib α k ≠ 0) :
    genFib α k * genFibRatio α k = genFib α (k + 1) := by
  rw [genFibRatio_def, mul_div_cancel₀ _ hk]

/-- For any real $\alpha > 1$, every consecutive ratio $\gamma_{\alpha, k}$ is strictly positive. -/
theorem genFibRatio_pos {α : ℝ} (hα : 1 < α) (k : ℕ) : 0 < genFibRatio α k :=
  div_pos (genFib_pos hα (k + 1)) (genFib_pos hα k)

/-- For any real $\alpha > 1$, every consecutive ratio $\gamma_{\alpha, k}$ is nonzero. -/
theorem genFibRatio_ne_zero {α : ℝ} (hα : 1 < α) (k : ℕ) : genFibRatio α k ≠ 0 :=
  (genFibRatio_pos hα k).ne'

/-- For any integer $m \ge 2$, every consecutive ratio $\gamma_{m, k}$ over $\mathbb{R}$ is
strictly positive. -/
theorem genFibRatio_natCast_pos {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : 0 < genFibRatio (m : ℝ) k :=
  div_pos (genFib_natCast_pos hm (k + 1)) (genFib_natCast_pos hm k)

/-- For any integer $m \ge 2$, every consecutive ratio $\gamma_{m, k}$ over $\mathbb{R}$ is
nonzero. -/
theorem genFibRatio_natCast_ne_zero {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : genFibRatio (m : ℝ) k ≠ 0 :=
  (genFibRatio_natCast_pos hm k).ne'

/-- Recurrence identity $1 + \frac{\alpha - 1}{\gamma_{\alpha, k}} = \gamma_{\alpha, k+1}$
satisfied by the consecutive ratios. -/
theorem one_add_sub_one_div_genFibRatio {K : Type*} [Field K] {α : K} {k : ℕ}
    (hk1 : genFib α (k + 1) ≠ 0) :
    1 + (α - 1) / genFibRatio α k = genFibRatio α (k + 1) := by
  rw [genFibRatio_def, genFibRatio_def, genFib_succ_succ]
  field_simp [hk1]

/-- For any real $\alpha > 1$ and $r < l$, the consecutive ratios $\gamma_{\alpha, r}$ and
$\gamma_{\alpha, l}$ are distinct. -/
theorem genFibRatio_ne_of_lt {α : ℝ} (hα : 1 < α) {r l : ℕ} (hrl : r < l) :
    genFibRatio α r ≠ genFibRatio α l := by
  intro heq
  have hr0 : genFib α r ≠ 0 := genFib_ne_zero hα r
  have hl0 : genFib α l ≠ 0 := genFib_ne_zero hα l
  have hcross : genFib α l * genFib α (r + 1) - genFib α (l + 1) * genFib α r = 0 := by
    have hmul : genFib α (r + 1) * genFib α l = genFib α (l + 1) * genFib α r :=
      (div_eq_div_iff hr0 hl0).mp heq
    linarith
  rw [genFib_docagne α hrl] at hcross
  have h1α : 1 - α ≠ 0 := by linarith
  have hpow : (1 - α) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) h1α
  have hfib : genFib α (l - r - 1) ≠ 0 := genFib_ne_zero hα (l - r - 1)
  exact mul_ne_zero hpow hfib hcross

/-- For any real $\alpha > 1$, the map $k \mapsto \gamma_{\alpha, k}$ is injective on
$\mathbb{N}$. -/
theorem genFibRatio_injective {α : ℝ} (hα : 1 < α) : Function.Injective (genFibRatio α) := by
  intro r l heq
  rcases lt_trichotomy r l with hlt | rfl | hgt
  · exact absurd heq (genFibRatio_ne_of_lt hα hlt)
  · rfl
  · exact absurd heq.symm (genFibRatio_ne_of_lt hα hgt)

end Ratio

end Papers.arxiv_2604_26603
