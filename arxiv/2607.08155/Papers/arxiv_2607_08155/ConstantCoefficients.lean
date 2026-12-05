module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tshifhiwa Murovhi, Mensah Folly-Gbetoula,
   Anani Kwassi, "Group reduction, formulas solutions and asymptotic behavior of a class of
   fourth order difference equations", arXiv:2607.08155v1, https://arxiv.org/abs/2607.08155v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08155.ExactSolutions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Coefficient Specializations ($a_n = a$, $b_n = b$)

This module formalizes Section 3 of Murovhi, Folly-Gbetoula, and Kwassi (`arXiv:2607.08155`),
specializing the general closed-form solution to 1-periodic coefficient sequences $a_n = a$ and
$b_n = b$ in the regimes $a = 1$, $a \neq 1$, and $a = -1$.

## Main declarations

- `Papers.«arxiv-2607.08155».sol_constCoeff_closedForm`: closed-form solution for arbitrary
  constant parameters $(a, b)$.
- `Papers.«arxiv-2607.08155».sol_aEqOne_closedForm` and
  `Papers.«arxiv-2607.08155».sol_aEqOne_mod0`..`sol_aEqOne_mod5`: explicit formulas for $a = 1$
  across all six congruence classes modulo $6$.
- `Papers.«arxiv-2607.08155».sol_aNeOne_closedForm`: geometric-series closed form for $a \neq 1$.
- `Papers.«arxiv-2607.08155».sol_aEqNegOne_sixStep` and
  `Papers.«arxiv-2607.08155».sol_aEqNegOne_twelveStep`: parity-dependent $6$-step and $12$-step
  identities $x_{12n+i} = x_i$ for $a = -1$.

## Source correspondence

- Equation (30) (`Folly_N_21.tex:194-197`): `sol_constCoeff_closedForm`, `sol_constCoeff_normForm`.
- Subsection 3.1, Equations (31)–(32) (`Folly_N_21.tex:200-218`): `sol_aEqOne_closedForm`,
  `sol_aEqOne_mod0`, `sol_aEqOne_mod1`, `sol_aEqOne_mod2`, `sol_aEqOne_mod3`,
  `sol_aEqOne_mod4`, `sol_aEqOne_mod5`.
- Subsection 3.2, Equations (33)–(35) (`Folly_N_21.tex:219-235`): `sol_aNeOne_closedForm`,
  `sol_aEqNegOne_sixStep`, `sol_aEqNegOne_twelveStep`.
-/

public section

namespace Papers.arxiv_2607_08155

open Finset

private lemma const_invariant_eval (a b V0 : ℝ) (m : ℕ) :
    V0 * (∏ _k₁ ∈ range m, a) + ∑ l ∈ range m, (b * ∏ _k₂ ∈ Ico (l + 1) m, a) =
      V0 * a ^ m + b * ∑ l ∈ range m, a ^ l := by
  have hp0 : ∏ _k₁ ∈ range m, a = a ^ m := by simp
  rw [hp0, ← mul_sum]
  congr 1
  have hsum : ∑ l ∈ range m, (∏ _k₂ ∈ Ico (l + 1) m, a) = ∑ l ∈ range m, a ^ (m - 1 - l) := by
    refine sum_congr rfl fun l hl ↦ ?_
    rw [mem_range] at hl
    rw [prod_const, Nat.card_Ico]
    congr 1
    omega
  rw [hsum]
  congr 1
  exact Finset.sum_range_reflect (fun l ↦ a ^ l) m

/-- Closed-form solution for 1-periodic coefficient sequences $a_n = a$ and $b_n = b$
(Equation (30) of `Folly_N_21.tex`, first form). -/
theorem sol_constCoeff_closedForm (a b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ a) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0)
    (n i : ℕ) :
    x (6 * n + i) = x i * ∏ k₁ ∈ range n,
      ((groupInvariant x (parityRem i) * a ^ (3 * k₁ + i / 2) +
          b * ∑ l ∈ range (3 * k₁ + i / 2), a ^ l) /
       (groupInvariant x (parityRem (i + 1)) * a ^ (3 * k₁ + (i + 1) / 2 + 1) +
          b * ∑ l ∈ range (3 * k₁ + (i + 1) / 2 + 1), a ^ l)) *
      ((groupInvariant x (parityRem (i + 1)) * a ^ (3 * k₁ + (i + 1) / 2) +
          b * ∑ l ∈ range (3 * k₁ + (i + 1) / 2), a ^ l) /
       (groupInvariant x (parityRem i) * a ^ (3 * k₁ + i / 2 + 2) +
          b * ∑ l ∈ range (3 * k₁ + i / 2 + 2), a ^ l)) := by
  have hgen := sol_general_closedForm (fun _ ↦ a) (fun _ ↦ b) x hsol hx0 hx1 hx2 hx3 n i
  rw [hgen]
  congr 1
  refine prod_congr rfl fun k₁ _ ↦ ?_
  simp only [const_invariant_eval]

/-- Normalized closed-form solution for 1-periodic coefficient sequences $a_n = a$ and $b_n = b$
with $V_0, V_1 \neq 0$ (Equation (30) of `Folly_N_21.tex`, second form). -/
theorem sol_constCoeff_normForm (a b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ a) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0)
    (n i : ℕ) :
    x (6 * n + i) = x i * ∏ k₁ ∈ range n,
      ((a ^ (3 * k₁ + i / 2) +
          (b / groupInvariant x (parityRem i)) * ∑ l ∈ range (3 * k₁ + i / 2), a ^ l) /
       (a ^ (3 * k₁ + (i + 1) / 2 + 1) +
          (b / groupInvariant x (parityRem (i + 1))) *
            ∑ l ∈ range (3 * k₁ + (i + 1) / 2 + 1), a ^ l)) *
      ((a ^ (3 * k₁ + (i + 1) / 2) +
          (b / groupInvariant x (parityRem (i + 1))) *
            ∑ l ∈ range (3 * k₁ + (i + 1) / 2), a ^ l) /
       (a ^ (3 * k₁ + i / 2 + 2) +
          (b / groupInvariant x (parityRem i)) * ∑ l ∈ range (3 * k₁ + i / 2 + 2), a ^ l)) := by
  rw [sol_constCoeff_closedForm a b x hsol hx0 hx1 hx2 hx3 n i]
  congr 1
  refine prod_congr rfl fun k₁ _ ↦ ?_
  have hV_ne : ∀ r, r < 2 → groupInvariant x r ≠ 0 := by
    intro r hr
    interval_cases r
    · simp [groupInvariant_apply, hx0, hx1, hx2]
    · simp [groupInvariant_apply, hx1, hx2, hx3]
  have hr0 : groupInvariant x (parityRem i) ≠ 0 :=
    hV_ne _ (by simp only [parityRem_apply]; exact Nat.mod_lt i (by decide))
  have hr1 : groupInvariant x (parityRem (i + 1)) ≠ 0 :=
    hV_ne _ (by simp only [parityRem_apply]; exact Nat.mod_lt (i + 1) (by decide))
  field_simp [hr0, hr1]

/-! ### Subsection 3.1: The Case $a = 1$ -/

/-- Closed-form solution when $a_n = 1$ and $b_n = b$ (Equation (31) of `Folly_N_21.tex`). -/
theorem sol_aEqOne_closedForm (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ 1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0)
    (n i : ℕ) :
    let p := i / 2
    let q := (i + 1) / 2
    let r0 := parityRem i
    let r1 := parityRem (i + 1)
    let c0 := b * x r0 * x (r0 + 2) / x (r0 + 1)
    let c1 := b * x r1 * x (r1 + 2) / x (r1 + 1)
    x (6 * n + i) = x i * ∏ k₁ ∈ range n,
      ((1 + c0 * ((3 * k₁ + p : ℕ) : ℝ)) /
       (1 + c1 * ((3 * k₁ + q + 1 : ℕ) : ℝ))) *
      ((1 + c1 * ((3 * k₁ + q : ℕ) : ℝ)) /
       (1 + c0 * ((3 * k₁ + p + 2 : ℕ) : ℝ))) := by
  intro p q r0 r1 c0 c1
  rw [sol_constCoeff_normForm 1 b x hsol hx0 hx1 hx2 hx3 n i]
  congr 1
  refine prod_congr rfl fun k₁ _ ↦ ?_
  have hinv : ∀ r, r < 2 → b / groupInvariant x r = b * x r * x (r + 2) / x (r + 1) := by
    intro r hr
    interval_cases r
    · simp only [groupInvariant_apply]; field_simp [hx0, hx1, hx2]
    · simp only [groupInvariant_apply]; field_simp [hx1, hx2, hx3]
  have hc0 : b / groupInvariant x r0 = c0 :=
    hinv r0 (by simp only [r0, parityRem_apply]; exact Nat.mod_lt i (by decide))
  have hc1 : b / groupInvariant x r1 = c1 :=
    hinv r1 (by simp only [r1, parityRem_apply]; exact Nat.mod_lt (i + 1) (by decide))
  dsimp only [p, q, r0, r1]
  rw [hc0, hc1]
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]

/-- Explicit formula for $x_{6n}$ when $a = 1$ (Equation (32), first line). -/
theorem sol_aEqOne_mod0 (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ 1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n : ℕ) :
    let u0 := b * x 0 * x 2 / x 1
    let u1 := b * x 1 * x 3 / x 2
    x (6 * n) = x 0 * ∏ k₁ ∈ range n,
      ((1 + u0 * (3 * (k₁ : ℝ))) / (1 + u1 * (3 * (k₁ : ℝ) + 1))) *
      ((1 + u1 * (3 * (k₁ : ℝ))) / (1 + u0 * (3 * (k₁ : ℝ) + 2))) := by
  intro u0 u1
  have h := sol_aEqOne_closedForm b x hsol hx0 hx1 hx2 hx3 n 0
  simpa [parityRem_apply, u0, u1, Nat.cast_add, Nat.cast_mul, add_assoc] using h

/-- Explicit formula for $x_{6n+1}$ when $a = 1$ (Equation (32), second line). -/
theorem sol_aEqOne_mod1 (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ 1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n : ℕ) :
    let u0 := b * x 0 * x 2 / x 1
    let u1 := b * x 1 * x 3 / x 2
    x (6 * n + 1) = x 1 * ∏ k₁ ∈ range n,
      ((1 + u1 * (3 * (k₁ : ℝ))) / (1 + u0 * (3 * (k₁ : ℝ) + 2))) *
      ((1 + u0 * (3 * (k₁ : ℝ) + 1)) / (1 + u1 * (3 * (k₁ : ℝ) + 2))) := by
  intro u0 u1
  have h := sol_aEqOne_closedForm b x hsol hx0 hx1 hx2 hx3 n 1
  simpa [parityRem_apply, u0, u1, Nat.cast_add, Nat.cast_mul, add_assoc] using h

/-- Explicit formula for $x_{6n+2}$ when $a = 1$ (Equation (32), third line). -/
theorem sol_aEqOne_mod2 (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ 1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n : ℕ) :
    let u0 := b * x 0 * x 2 / x 1
    let u1 := b * x 1 * x 3 / x 2
    x (6 * n + 2) = x 2 * ∏ k₁ ∈ range n,
      ((1 + u0 * (3 * (k₁ : ℝ) + 1)) / (1 + u1 * (3 * (k₁ : ℝ) + 2))) *
      ((1 + u1 * (3 * (k₁ : ℝ) + 1)) / (1 + u0 * (3 * (k₁ : ℝ) + 3))) := by
  intro u0 u1
  have h := sol_aEqOne_closedForm b x hsol hx0 hx1 hx2 hx3 n 2
  simpa [parityRem_apply, u0, u1, Nat.cast_add, Nat.cast_mul, add_assoc] using h

/-- Explicit formula for $x_{6n+3}$ when $a = 1$ (Equation (32), fourth line). -/
theorem sol_aEqOne_mod3 (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ 1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n : ℕ) :
    let u0 := b * x 0 * x 2 / x 1
    let u1 := b * x 1 * x 3 / x 2
    x (6 * n + 3) = x 3 * ∏ k₁ ∈ range n,
      ((1 + u1 * (3 * (k₁ : ℝ) + 1)) / (1 + u0 * (3 * (k₁ : ℝ) + 3))) *
      ((1 + u0 * (3 * (k₁ : ℝ) + 2)) / (1 + u1 * (3 * (k₁ : ℝ) + 3))) := by
  intro u0 u1
  have h := sol_aEqOne_closedForm b x hsol hx0 hx1 hx2 hx3 n 3
  simpa [parityRem_apply, u0, u1, Nat.cast_add, Nat.cast_mul, add_assoc] using h

/-- Explicit formula for $x_{6n+4}$ when $a = 1$ (Equation (32), fifth line). -/
theorem sol_aEqOne_mod4 (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ 1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n : ℕ) :
    let u0 := b * x 0 * x 2 / x 1
    let u1 := b * x 1 * x 3 / x 2
    x (6 * n + 4) = ((x 0 * x 3) / (x 1 + b * x 0 * x 2)) * ∏ k₁ ∈ range n,
      ((1 + u0 * (3 * (k₁ : ℝ) + 2)) / (1 + u1 * (3 * (k₁ : ℝ) + 3))) *
      ((1 + u1 * (3 * (k₁ : ℝ) + 2)) / (1 + u0 * (3 * (k₁ : ℝ) + 4))) := by
  intro u0 u1
  have hall := (isEqSolution_iff _ _ _).mp hsol
  have hx4 : x 4 = (x 0 * x 3) / (x 1 + b * x 0 * x 2) := by
    simpa [one_mul] using (hall 0).2
  have h := sol_aEqOne_closedForm b x hsol hx0 hx1 hx2 hx3 n 4
  rw [hx4] at h
  simpa [parityRem_apply, u0, u1, Nat.cast_add, Nat.cast_mul, add_assoc] using h

/-- Explicit formula for $x_{6n+5}$ when $a = 1$ (Equation (32), sixth line). -/
theorem sol_aEqOne_mod5 (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ 1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) (n : ℕ) :
    let u0 := b * x 0 * x 2 / x 1
    let u1 := b * x 1 * x 3 / x 2
    x (6 * n + 5) =
      ((x 0 * x 1 * x 3) / ((x 1 + b * x 0 * x 2) * (x 2 + b * x 1 * x 3))) *
        ∏ k₁ ∈ range n,
          ((1 + u1 * (3 * (k₁ : ℝ) + 2)) / (1 + u0 * (3 * (k₁ : ℝ) + 4))) *
          ((1 + u0 * (3 * (k₁ : ℝ) + 3)) / (1 + u1 * (3 * (k₁ : ℝ) + 4))) := by
  intro u0 u1
  have hall := (isEqSolution_iff _ _ _).mp hsol
  have hden0 : x 1 + b * x 0 * x 2 ≠ 0 := by simpa [one_mul] using (hall 0).1
  have hden1 : x 2 + b * x 1 * x 3 ≠ 0 := by simpa [one_mul] using (hall 1).1
  have hx4 : x 4 = (x 0 * x 3) / (x 1 + b * x 0 * x 2) := by
    simpa [one_mul] using (hall 0).2
  have hx5 : x 5 = (x 0 * x 1 * x 3) / ((x 1 + b * x 0 * x 2) * (x 2 + b * x 1 * x 3)) := by
    have h5 := (hall 1).2
    simp only [one_mul] at h5
    rw [h5, hx4]
    field_simp [hden0, hden1]
  have h := sol_aEqOne_closedForm b x hsol hx0 hx1 hx2 hx3 n 5
  rw [hx5] at h
  simpa [parityRem_apply, u0, u1, Nat.cast_add, Nat.cast_mul, add_assoc] using h

/-! ### Subsection 3.2: The Cases $a \neq 1$ and $a = -1$ -/

private lemma geom_sum_one_sub {a : ℝ} (ha : a ≠ 1) (m : ℕ) :
    ∑ l ∈ range m, a ^ l = (1 - a ^ m) / (1 - a) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have h := geom_sum_mul_neg a m
  exact eq_div_of_mul_eq h1a h

/-- Closed-form solution when $a_n = a \neq 1$ and $b_n = b$ (Equation (33) of `Folly_N_21.tex`). -/
theorem sol_aNeOne_closedForm (a b : ℝ) (ha : a ≠ 1) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ a) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0)
    (n i : ℕ) :
    x (6 * n + i) = x i * ∏ k₁ ∈ range n,
      ((a ^ (3 * k₁ + i / 2) +
          (b / groupInvariant x (parityRem i)) * ((1 - a ^ (3 * k₁ + i / 2)) / (1 - a))) /
       (a ^ (3 * k₁ + (i + 1) / 2 + 1) +
          (b / groupInvariant x (parityRem (i + 1))) *
            ((1 - a ^ (3 * k₁ + (i + 1) / 2 + 1)) / (1 - a)))) *
      ((a ^ (3 * k₁ + (i + 1) / 2) +
          (b / groupInvariant x (parityRem (i + 1))) *
            ((1 - a ^ (3 * k₁ + (i + 1) / 2)) / (1 - a))) /
       (a ^ (3 * k₁ + i / 2 + 2) +
          (b / groupInvariant x (parityRem i)) *
            ((1 - a ^ (3 * k₁ + i / 2 + 2)) / (1 - a)))) := by
  rw [sol_constCoeff_normForm a b x hsol hx0 hx1 hx2 hx3 n i]
  congr 1
  refine prod_congr rfl fun k₁ _ ↦ ?_
  simp only [geom_sum_one_sub ha]

private lemma negOne_step_factor (c : ℝ) (m : ℕ) :
    (((-1 : ℝ) ^ m + c * ((1 - (-1 : ℝ) ^ m) / (1 - (-1)))) /
     ((-1 : ℝ) ^ (m + 1) + c * ((1 - (-1 : ℝ) ^ (m + 1)) / (1 - (-1))))) =
      (-1 + c) ^ ((-1 : ℤ) ^ (m + 1)) := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk]
    have h2k : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul]; simp [pow_mul]
    have h2k1 : (-1 : ℝ) ^ (k + k + 1) = -1 := by
      rw [← two_mul]; simp [pow_add, pow_mul]
    have hz : ((-1 : ℤ) ^ (k + k + 1)) = -1 := by
      rw [← two_mul]; simp [pow_add, pow_mul]
    rw [h2k, h2k1, hz, zpow_neg_one]
    field_simp; ring
  · rw [hk]
    have h2k1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    have h2k2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [this]; simp [pow_mul]
    have hz : ((-1 : ℤ) ^ (2 * k + 1 + 1)) = 1 := by
      have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [this]; simp [pow_mul]
    rw [h2k1, h2k2, hz, zpow_one]
    field_simp; ring

/-- Parity-dependent six-step solution formula for $a = -1$ (Equation (34) of `Folly_N_21.tex`). -/
theorem sol_aEqNegOne_sixStep (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ -1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0)
    (n i : ℕ) :
    let V := groupInvariant x
    x (6 * n + i) = if Even n then x i else
      x i * (-1 + b / V (parityRem (i + 1))) ^ ((-1 : ℤ) ^ ((i + 1) / 2 + 1)) := by
  intro V
  have ha : (-1 : ℝ) ≠ 1 := by norm_num
  let p := i / 2
  let q := (i + 1) / 2
  let c0 := b / V (parityRem i)
  let c1 := b / V (parityRem (i + 1))
  have hterm : ∀ k₁ : ℕ,
      (((-1 : ℝ) ^ (3 * k₁ + p) + c0 * ((1 - (-1 : ℝ) ^ (3 * k₁ + p)) / (1 - (-1)))) /
       ((-1 : ℝ) ^ (3 * k₁ + q + 1) + c1 * ((1 - (-1 : ℝ) ^ (3 * k₁ + q + 1)) / (1 - (-1))))) *
      (((-1 : ℝ) ^ (3 * k₁ + q) + c1 * ((1 - (-1 : ℝ) ^ (3 * k₁ + q)) / (1 - (-1)))) /
       ((-1 : ℝ) ^ (3 * k₁ + p + 2) + c0 * ((1 - (-1 : ℝ) ^ (3 * k₁ + p + 2)) / (1 - (-1))))) =
      (-1 + c1) ^ ((-1 : ℤ) ^ (3 * k₁ + q + 1)) := by
    intro k₁
    have hp2 : (-1 : ℝ) ^ (3 * k₁ + p + 2) = (-1 : ℝ) ^ (3 * k₁ + p) := by
      rw [pow_add]; norm_num
    have hrearr :
        (((-1 : ℝ) ^ (3 * k₁ + p) + c0 * ((1 - (-1 : ℝ) ^ (3 * k₁ + p)) / (1 - (-1)))) /
         ((-1 : ℝ) ^ (3 * k₁ + q + 1) + c1 * ((1 - (-1 : ℝ) ^ (3 * k₁ + q + 1)) / (1 - (-1))))) *
        (((-1 : ℝ) ^ (3 * k₁ + q) + c1 * ((1 - (-1 : ℝ) ^ (3 * k₁ + q)) / (1 - (-1)))) /
         ((-1 : ℝ) ^ (3 * k₁ + p + 2) + c0 * ((1 - (-1 : ℝ) ^ (3 * k₁ + p + 2)) / (1 - (-1))))) =
        (((-1 : ℝ) ^ (3 * k₁ + q) + c1 * ((1 - (-1 : ℝ) ^ (3 * k₁ + q)) / (1 - (-1)))) /
         ((-1 : ℝ) ^ (3 * k₁ + q + 1) +
           c1 * ((1 - (-1 : ℝ) ^ (3 * k₁ + q + 1)) / (1 - (-1))))) := by
      rw [hp2]
      by_cases hnum0 :
          (-1 : ℝ) ^ (3 * k₁ + p) + c0 * ((1 - (-1 : ℝ) ^ (3 * k₁ + p)) / (1 - (-1))) = 0
      · rcases Nat.even_or_odd (3 * k₁ + p) with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm] at hnum0
          have : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul]; simp [pow_mul]
          rw [this] at hnum0; norm_num at hnum0
        · rw [hm] at hnum0
          have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
          rw [hpow] at hnum0
          have hc0_eq : c0 = 1 := by linarith
          have hr_lt : parityRem i < 2 := by
            simp only [parityRem_apply]; exact Nat.mod_lt i (by decide)
          interval_cases hr : parityRem i
          · have hden0 := ((isEqSolution_iff _ _ _).mp hsol 0).1
            simp only [c0, hr, V, groupInvariant_apply] at hc0_eq
            have h0 : -1 * x 1 + b * x 0 * x 2 = 0 := by
              have hdiv : b / (x 1 / (x 0 * x 2)) = 1 := hc0_eq
              field_simp [hx0, hx1, hx2] at hdiv; linarith
            exact False.elim (hden0 h0)
          · have hden1 := ((isEqSolution_iff _ _ _).mp hsol 1).1
            simp only [c0, hr, V, groupInvariant_apply] at hc0_eq
            have h1 : -1 * x 2 + b * x 1 * x 3 = 0 := by
              have hdiv : b / (x 2 / (x 1 * x 3)) = 1 := hc0_eq
              field_simp [hx1, hx2, hx3] at hdiv; linarith
            exact False.elim (hden1 h1)
      · rw [mul_comm]
        exact div_mul_div_cancel₀ hnum0
    rw [hrearr]
    exact negOne_step_factor c1 (3 * k₁ + q)
  have hprod : ∏ k₁ ∈ range n, (-1 + c1) ^ ((-1 : ℤ) ^ (3 * k₁ + q + 1)) =
      if Even n then 1 else (-1 + c1) ^ ((-1 : ℤ) ^ (q + 1)) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, ih]
      by_cases hm : Even m
      · have hsm : ¬Even (m + 1) := by rwa [Nat.even_add_one, not_not]
        simp only [hm, ↓reduceIte, hsm, one_mul]
        rcases hm with ⟨r, rfl⟩
        have hpar : ((-1 : ℤ) ^ (3 * (r + r) + q + 1)) = (-1 : ℤ) ^ (q + 1) := by
          have : 3 * (r + r) + q + 1 = 2 * (3 * r) + (q + 1) := by omega
          rw [this, pow_add, pow_mul]; norm_num
        rw [hpar]
      · have hsm : Even (m + 1) := by rwa [Nat.even_add_one]
        simp only [hm, ↓reduceIte, hsm]
        obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hm
        have hpar : ((-1 : ℤ) ^ (3 * (2 * r + 1) + q + 1)) = -((-1 : ℤ) ^ (q + 1)) := by
          have : 3 * (2 * r + 1) + q + 1 = 2 * (3 * r + 1) + 1 + (q + 1) := by omega
          rw [this, pow_add, pow_add, pow_mul]; norm_num
        rw [hpar]
        have hc1_ne : -1 + c1 ≠ 0 := by
          intro hzero
          have hc1_eq : c1 = 1 := by linarith
          have hr_lt : parityRem (i + 1) < 2 := by
            simp only [parityRem_apply]; exact Nat.mod_lt (i + 1) (by decide)
          interval_cases hr : parityRem (i + 1)
          · have hden0 := ((isEqSolution_iff _ _ _).mp hsol 0).1
            simp only [c1, hr, V, groupInvariant_apply] at hc1_eq
            have h0 : -1 * x 1 + b * x 0 * x 2 = 0 := by
              have hdiv : b / (x 1 / (x 0 * x 2)) = 1 := hc1_eq
              field_simp [hx0, hx1, hx2] at hdiv; linarith
            exact False.elim (hden0 h0)
          · have hden1 := ((isEqSolution_iff _ _ _).mp hsol 1).1
            simp only [c1, hr, V, groupInvariant_apply] at hc1_eq
            have h1 : -1 * x 2 + b * x 1 * x 3 = 0 := by
              have hdiv : b / (x 2 / (x 1 * x 3)) = 1 := hc1_eq
              field_simp [hx1, hx2, hx3] at hdiv; linarith
            exact False.elim (hden1 h1)
        rw [← zpow_add₀ hc1_ne]
        simp
  rw [sol_aNeOne_closedForm (-1) b ha x hsol hx0 hx1 hx2 hx3 n i]
  have hprod_eq : ∏ k₁ ∈ range n,
      (((-1 : ℝ) ^ (3 * k₁ + p) + c0 * ((1 - (-1 : ℝ) ^ (3 * k₁ + p)) / (1 - (-1)))) /
       ((-1 : ℝ) ^ (3 * k₁ + q + 1) + c1 * ((1 - (-1 : ℝ) ^ (3 * k₁ + q + 1)) / (1 - (-1))))) *
      (((-1 : ℝ) ^ (3 * k₁ + q) + c1 * ((1 - (-1 : ℝ) ^ (3 * k₁ + q)) / (1 - (-1)))) /
       ((-1 : ℝ) ^ (3 * k₁ + p + 2) + c0 * ((1 - (-1 : ℝ) ^ (3 * k₁ + p + 2)) / (1 - (-1))))) =
      ∏ k₁ ∈ range n, (-1 + c1) ^ ((-1 : ℤ) ^ (3 * k₁ + q + 1)) :=
    prod_congr rfl fun k₁ _ ↦ hterm k₁
  dsimp only [V]
  rw [hprod_eq, hprod]
  split_ifs with hn
  · ring
  · rfl

/-- Twelve-step identity $x_{12n+i} = x_i$ for $a = -1$ (Equation (35) of `Folly_N_21.tex`). -/
theorem sol_aEqNegOne_twelveStep (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ -1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0)
    (n i : ℕ) :
    x (12 * n + i) = x i := by
  have h6 := sol_aEqNegOne_sixStep b x hsol hx0 hx1 hx2 hx3 (2 * n) i
  have hev : Even (2 * n) := even_two_mul n
  simp only [hev, ↓reduceIte] at h6
  have hidx : 12 * n + i = 6 * (2 * n) + i := by omega
  rw [hidx, h6]

end Papers.arxiv_2607_08155
