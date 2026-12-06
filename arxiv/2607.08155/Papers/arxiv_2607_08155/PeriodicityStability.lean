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

public import Papers.arxiv_2607_08155.ConstantCoefficients
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Periodicity and Non-Hyperbolic Stability Analysis

This module formalizes Section 4 of Murovhi, Folly-Gbetoula, and Kwassi (`arXiv:2607.08155v1`):
the existence and minimality of $6$-periodic solutions for $\lvert a \rvert \neq 1$, the
$12$-periodic regime for $a = -1$ (including the explicit $12$-cycle formulas), the uniqueness and
non-hyperbolicity of the equilibrium point $\bar{x} = (1 - a)/b$ for $a \neq 1$, and concrete
verification on the parameter sets of Figures 1 and 2.

## Main declarations

- `Papers.arxiv_2607_08155.theorem_1_period_six`: every well-defined solution with
  $\lvert a \rvert \neq 1$, $b \neq 0$, $x_0 x_2 / x_1 = x_1 x_3 / x_2 = (1 - a)/b$, and
  $x_0 \neq x_2, x_0 \neq x_3$ is periodic with minimal positive period $6$.
- `Papers.arxiv_2607_08155.theorem_2_period_twelve` and
  `Papers.arxiv_2607_08155.theorem_2_explicit_cycle`: every well-defined solution for $a = -1$
  and $b \neq 0$ has period $12$ and follows the explicit $12$-term cycle.
- `Papers.arxiv_2607_08155.IsEquilibriumPoint`,
  `Papers.arxiv_2607_08155.unique_equilibrium`,
  `Papers.arxiv_2607_08155.linearizedCharPoly`,
  `Papers.arxiv_2607_08155.linearizedCharPoly_factorization`, and
  `Papers.arxiv_2607_08155.theorem_3_nonhyperbolic_equilibrium`: uniqueness of $\bar{x} = (1-a)/b$
  for $a \neq 1$, factorization $(\lambda^2 - \lambda + 1)(\lambda^2 - a)$ of the characteristic
  polynomial, and non-hyperbolicity of $\bar{x}$.
- `Papers.arxiv_2607_08155.fig1_example_periodicSix` and
  `Papers.arxiv_2607_08155.fig2_example_periodicTwelve`: concrete non-vacuity checks on the
  examples of Figures 1 and 2.

## Source correspondence

- Theorem 4.1 (`Folly_N_21.tex:238-257`): `theorem_1_period_six`.
- Figure 1 (`Folly_N_21.tex:259-270`): `fig1Seq`, `fig1_example_periodicSix`.
- Theorem 4.2 (`Folly_N_21.tex:271-288`): `theorem_2_period_twelve`,
  `theorem_2_explicit_cycle`, `theorem_2_minimal_period_twelve`.
- Figure 2 (`Folly_N_21.tex:290-301`): `fig2Seq`, `fig2_example_periodicTwelve`.
- Theorem 4.3 (`Folly_N_21.tex:302-315`, Equations (40)–(41)): `IsEquilibriumPoint`,
  `unique_equilibrium`, `linearizedCharPoly`, `linearizedCharPoly_from_jacobian`,
  `linearizedCharPoly_factorization`, `IsNonhyperbolicPoly`, `theorem_3_nonhyperbolic_equilibrium`.
-/

public section

namespace Papers.arxiv_2607_08155

open Finset Polynomial

private lemma periodic_gcd {x : ℕ → ℝ} : ∀ {p q : ℕ},
    Function.Periodic x p → Function.Periodic x q → Function.Periodic x (Nat.gcd p q)
  | 0, q, _, hq => by simpa using hq
  | p + 1, q, hp, hq => by
    rw [Nat.gcd_rec]
    have hrem : Function.Periodic x (q % (p + 1)) := by
      intro n
      have hdiv : q = (p + 1) * (q / (p + 1)) + q % (p + 1) := (Nat.div_add_mod q (p + 1)).symm
      have h1 : x (n + q) = x n := hq n
      have h2 : x ((n + q % (p + 1)) + (p + 1) * (q / (p + 1))) = x (n + q % (p + 1)) := by
        simpa [Nat.mul_comm] using hp.nsmul (q / (p + 1)) (n + q % (p + 1))
      have hidx : (n + q % (p + 1)) + (p + 1) * (q / (p + 1)) = n + q := by omega
      rw [hidx, h1] at h2
      exact h2.symm
    exact periodic_gcd hrem hp
termination_by p _ _ _ => p
decreasing_by
  have := Nat.mod_lt q (Nat.succ_pos p)
  omega

/-! ### Theorem 4.1: Six-Periodic Solutions for $\lvert a \rvert \neq 1$ -/

/-- **Theorem 4.1** (`Folly_N_21.tex:238-257`): if $\lvert a \rvert \neq 1$, $b \neq 0$, and
the initial conditions of $x_{n+4} = \frac{x_n x_{n+3}}{a x_{n+1} + b x_n x_{n+2}}$ satisfy
$\frac{x_0 x_2}{x_1} = \frac{x_1 x_3}{x_2} = \frac{1 - a}{b}$ with $x_0 \neq x_2$ and
$x_0 \neq x_3$, then $(x_n)_{n \ge 0}$ is periodic with minimal positive period $6$. -/
theorem theorem_1_period_six (a b : ℝ) (ha : |a| ≠ 1) (hb : b ≠ 0) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ a) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0)
    (hcd0 : (x 0 * x 2) / x 1 = (1 - a) / b)
    (hcd1 : (x 1 * x 3) / x 2 = (1 - a) / b)
    (hne2 : x 0 ≠ x 2) (hne3 : x 0 ≠ x 3) :
    Function.Periodic x 6 ∧ ∀ p : ℕ, 0 < p → Function.Periodic x p → 6 ≤ p := by
  have ha1 : a ≠ 1 := by
    intro h
    subst h
    simp at ha
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hbV0 : b / groupInvariant x 0 = 1 - a := by
    simp only [groupInvariant_apply]
    have h0 : x 0 * x 2 * b = (1 - a) * x 1 := by
      have := (div_eq_div_iff hx1 hb).mp hcd0
      linarith
    field_simp [hx0, hx1, hx2]
    linarith
  have hbV1 : b / groupInvariant x 1 = 1 - a := by
    simp only [groupInvariant_apply]
    have h1 : x 1 * x 3 * b = (1 - a) * x 2 := by
      have := (div_eq_div_iff hx2 hb).mp hcd1
      linarith
    field_simp [hx1, hx2, hx3]
    linarith
  have hbVr : ∀ r : ℕ, b / groupInvariant x (parityRem r) = 1 - a := by
    intro r
    have hr : parityRem r < 2 := by
      simp only [parityRem_apply]; exact Nat.mod_lt r (by decide)
    interval_cases hval : parityRem r
    · exact hbV0
    · exact hbV1
  have h6n : ∀ (n i : ℕ), x (6 * n + i) = x i := by
    intro n i
    rw [sol_aNeOne_closedForm a b ha1 x hsol hx0 hx1 hx2 hx3 n i]
    have hprod1 : ∏ k₁ ∈ range n,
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
              ((1 - a ^ (3 * k₁ + i / 2 + 2)) / (1 - a)))) = 1 := by
      refine prod_eq_one fun k₁ _ ↦ ?_
      rw [hbVr i, hbVr (i + 1)]
      have hsimp : ∀ m : ℕ, a ^ m + (1 - a) * ((1 - a ^ m) / (1 - a)) = 1 := by
        intro m
        field_simp [h1a]
        ring
      rw [hsimp, hsimp, hsimp, hsimp]
      norm_num
    rw [hprod1, mul_one]
  have hper6 : Function.Periodic x 6 := by
    intro m
    have hm : m = 6 * (m / 6) + m % 6 := (Nat.div_add_mod m 6).symm
    have hm6 : m + 6 = 6 * (m / 6 + 1) + m % 6 := by omega
    rw [hm6, h6n (m / 6 + 1) (m % 6), ← h6n (m / 6) (m % 6), ← hm]
  refine ⟨hper6, fun p hp hperp ↦ ?_⟩
  have hgcd : Function.Periodic x (Nat.gcd p 6) := periodic_gcd hperp hper6
  have hdvd : Nat.gcd p 6 ∣ 6 := Nat.gcd_dvd_right p 6
  have hpos : 0 < Nat.gcd p 6 := Nat.gcd_pos_of_pos_left 6 hp
  have hle6 : Nat.gcd p 6 ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hd : Nat.gcd p 6
  · have hx1_eq : x 1 = x 0 := by simpa using hgcd 0
    have hx2_eq : x 2 = x 1 := by simpa using hgcd 1
    exact False.elim (hne2 (hx2_eq.trans hx1_eq).symm)
  · have hx2_eq : x 2 = x 0 := by simpa using hgcd 0
    exact False.elim (hne2 hx2_eq.symm)
  · have hx3_eq : x 3 = x 0 := by simpa using hgcd 0
    exact False.elim (hne3 hx3_eq.symm)
  · norm_num at hdvd
  · norm_num at hdvd
  · have hle_p : Nat.gcd p 6 ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p 6)
    omega

/-! ### Theorem 4.1 Example: Figure 1 -/

/-- Explicit $6$-periodic sequence corresponding to Figure 1 (`Folly_N_21.tex:259-270`) with
parameters $a = 3, b = 1$ and initial conditions $(x_0, x_1, x_2, x_3) = (1, 2, -4, 4)$. -/
@[nolint defsWithUnderscore]
def fig1Seq (n : ℕ) : ℝ :=
  match n % 6 with
  | 0 => 1
  | 1 => 2
  | 2 => -4
  | 3 => 4
  | 4 => 2
  | _ => -1

theorem fig1Seq_apply (n : ℕ) :
    fig1Seq n =
      match n % 6 with
      | 0 => 1
      | 1 => 2
      | 2 => -4
      | 3 => 4
      | 4 => 2
      | _ => -1 := by
  rfl

/-- Non-vacuity and benchmark verification of Theorem 4.1 on Figure 1 (`Folly_N_21.tex:259-270`). -/
theorem fig1_example_periodicSix :
    IsEqSolution (fun _ ↦ 3) (fun _ ↦ 1) fig1Seq ∧
      Function.Periodic fig1Seq 6 ∧
      ∀ p : ℕ, 0 < p → Function.Periodic fig1Seq p → 6 ≤ p := by
  have hsol : IsEqSolution (fun _ ↦ 3) (fun _ ↦ 1) fig1Seq := by
    rw [isEqSolution_iff]
    intro n
    have hr : n % 6 < 6 := Nat.mod_lt n (by decide)
    have hr1 : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
    have hr2 : (n + 2) % 6 = (n % 6 + 2) % 6 := by omega
    have hr3 : (n + 3) % 6 = (n % 6 + 3) % 6 := by omega
    have hr4 : (n + 4) % 6 = (n % 6 + 4) % 6 := by omega
    simp only [fig1Seq, hr1, hr2, hr3, hr4]
    interval_cases h : n % 6 <;> norm_num
  have hthm := theorem_1_period_six 3 1 (by norm_num) (by norm_num) fig1Seq hsol
    (by simp [fig1Seq]) (by simp [fig1Seq]) (by simp [fig1Seq]) (by simp [fig1Seq])
    (by simp [fig1Seq]; norm_num) (by simp [fig1Seq]; norm_num)
    (by simp [fig1Seq]; norm_num) (by simp [fig1Seq])
  exact ⟨hsol, hthm.1, hthm.2⟩

/-! ### Theorem 4.2: Twelve-Periodic Solutions for $a = -1$ -/

/-- **Theorem 4.2** (`Folly_N_21.tex:271-288`): for $a = -1$ and any $b \in \mathbb{R}$
(in particular $b \neq 0$), every well-defined solution $(x_n)_{n \ge 0}$ of
$x_{n+4} = \frac{x_n x_{n+3}}{-x_{n+1} + b x_n x_{n+2}}$ with nonzero initial values is periodic
with period $12$. -/
theorem theorem_2_period_twelve (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ -1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) :
    Function.Periodic x 12 := by
  intro m
  have hm : m = 12 * (m / 12) + m % 12 := (Nat.div_add_mod m 12).symm
  have hm12 : m + 12 = 12 * (m / 12 + 1) + m % 12 := by omega
  rw [hm12, sol_aEqNegOne_twelveStep b x hsol hx0 hx1 hx2 hx3 (m / 12 + 1) (m % 12),
    ← sol_aEqNegOne_twelveStep b x hsol hx0 hx1 hx2 hx3 (m / 12) (m % 12), ← hm]

/-- Explicit formulas for the twelve terms $x_4, x_5, \dots, x_{11}$ in the $12$-periodic cycle of
Theorem 4.2 (Equation (39) in Proof of Theorem 4.2, `Folly_N_21.tex:281-287`). -/
theorem theorem_2_explicit_cycle (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ -1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0) :
    x 4 = (x 0 * x 3) / (-x 1 + b * x 0 * x 2) ∧
    x 5 = (x 0 * x 1 * x 3) / ((-x 1 + b * x 0 * x 2) * (-x 2 + b * x 1 * x 3)) ∧
    x 6 = x 0 * (-1 + b * x 1 * x 3 / x 2)⁻¹ ∧
    x 7 = x 1 * (-1 + b * x 0 * x 2 / x 1) ∧
    x 8 = x 2 * (-1 + b * x 1 * x 3 / x 2) ∧
    x 9 = x 3 * (-1 + b * x 0 * x 2 / x 1)⁻¹ ∧
    x 10 = ((x 0 * x 3) / (-x 1 + b * x 0 * x 2)) * (-1 + b * x 1 * x 3 / x 2)⁻¹ ∧
    x 11 = ((x 0 * x 1 * x 3) / ((-x 1 + b * x 0 * x 2) * (-x 2 + b * x 1 * x 3))) *
      (-1 + b * x 0 * x 2 / x 1) := by
  have hall := (isEqSolution_iff _ _ _).mp hsol
  have hden0 : -x 1 + b * x 0 * x 2 ≠ 0 := by simpa using (hall 0).1
  have hden1 : -x 2 + b * x 1 * x 3 ≠ 0 := by simpa using (hall 1).1
  have hx4 : x 4 = (x 0 * x 3) / (-x 1 + b * x 0 * x 2) := by simpa using (hall 0).2
  have hx5 : x 5 = (x 0 * x 1 * x 3) / ((-x 1 + b * x 0 * x 2) * (-x 2 + b * x 1 * x 3)) := by
    have h5 : x 5 = (x 1 * x 4) / (-x 2 + b * x 1 * x 3) := by simpa using (hall 1).2
    rw [h5, hx4]
    field_simp [hden0, hden1]
  have h6 := fun i ↦ sol_aEqNegOne_sixStep b x hsol hx0 hx1 hx2 hx3 1 i
  have hodd : ¬Even (1 : ℕ) := by decide
  simp only [hodd, ↓reduceIte] at h6
  have hx6 : x 6 = x 0 * (-1 + b * x 1 * x 3 / x 2)⁻¹ := by
    have := h6 0
    simp only [Nat.mul_one, Nat.add_zero, parityRem_apply, groupInvariant_apply] at this
    norm_num at this
    rw [this]
    congr 1
    field_simp [hx1, hx2, hx3]
  have hx7 : x 7 = x 1 * (-1 + b * x 0 * x 2 / x 1) := by
    have := h6 1
    simp only [Nat.mul_one, parityRem_apply, groupInvariant_apply] at this
    norm_num at this
    rw [this]
    congr 1
    field_simp [hx0, hx1, hx2]
  have hx8 : x 8 = x 2 * (-1 + b * x 1 * x 3 / x 2) := by
    have := h6 2
    simp only [Nat.mul_one, parityRem_apply, groupInvariant_apply] at this
    norm_num at this
    rw [this]
    congr 1
    field_simp [hx1, hx2, hx3]
  have hx9 : x 9 = x 3 * (-1 + b * x 0 * x 2 / x 1)⁻¹ := by
    have := h6 3
    simp only [Nat.mul_one, parityRem_apply, groupInvariant_apply] at this
    norm_num at this
    rw [this]
    congr 1
    field_simp [hx0, hx1, hx2]
  have hx10 : x 10 = ((x 0 * x 3) / (-x 1 + b * x 0 * x 2)) * (-1 + b * x 1 * x 3 / x 2)⁻¹ := by
    have := h6 4
    simp only [Nat.mul_one, parityRem_apply, groupInvariant_apply] at this
    norm_num at this
    rw [this, hx4]
    congr 2
    field_simp [hx1, hx2, hx3]
  have hx11 : x 11 = ((x 0 * x 1 * x 3) / ((-x 1 + b * x 0 * x 2) * (-x 2 + b * x 1 * x 3))) *
      (-1 + b * x 0 * x 2 / x 1) := by
    have := h6 5
    simp only [Nat.mul_one, parityRem_apply, groupInvariant_apply] at this
    norm_num at this
    rw [this, hx5]
    congr 2
    field_simp [hx0, hx1, hx2]
  exact ⟨hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11⟩

/-- Sharp characterization of when $12$ is the minimal positive period in Theorem 4.2: whenever
$x_4 \neq x_0$ and $x_6 \neq x_0$, no proper divisor of $12$ can be a period. -/
theorem theorem_2_minimal_period_twelve (b : ℝ) (x : ℕ → ℝ)
    (hsol : IsEqSolution (fun _ ↦ -1) (fun _ ↦ b) x)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) (hx3 : x 3 ≠ 0)
    (hne4 : x 4 ≠ x 0) (hne6 : x 6 ≠ x 0) :
    ∀ p : ℕ, 0 < p → Function.Periodic x p → 12 ≤ p := by
  have hper12 := theorem_2_period_twelve b x hsol hx0 hx1 hx2 hx3
  intro p hp hperp
  have hgcd : Function.Periodic x (Nat.gcd p 12) := periodic_gcd hperp hper12
  have hdvd : Nat.gcd p 12 ∣ 12 := Nat.gcd_dvd_right p 12
  have hpos : 0 < Nat.gcd p 12 := Nat.gcd_pos_of_pos_left 12 hp
  have hle12 : Nat.gcd p 12 ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hd : Nat.gcd p 12
  · have h4 : x 4 = x 0 := by simpa using hgcd.nsmul 4 0
    exact False.elim (hne4 h4)
  · have h4 : x 4 = x 0 := by simpa using hgcd.nsmul 2 0
    exact False.elim (hne4 h4)
  · have h6 : x 6 = x 0 := by simpa using hgcd.nsmul 2 0
    exact False.elim (hne6 h6)
  · have h4 : x 4 = x 0 := by simpa using hgcd 0
    exact False.elim (hne4 h4)
  · norm_num at hdvd
  · have h6 : x 6 = x 0 := by simpa using hgcd 0
    exact False.elim (hne6 h6)
  · norm_num at hdvd
  · norm_num at hdvd
  · norm_num at hdvd
  · norm_num at hdvd
  · norm_num at hdvd
  · have hle_p : Nat.gcd p 12 ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p 12)
    omega

/-- Explicit $12$-periodic sequence corresponding to Figure 2 (`Folly_N_21.tex:290-301`) with
parameters $a = -1, b = 1$ and initial conditions $(x_0, x_1, x_2, x_3) = (1, 2, -4, 4)$. -/
@[nolint defsWithUnderscore]
noncomputable def fig2Seq (n : ℕ) : ℝ :=
  match n % 12 with
  | 0 => 1
  | 1 => 2
  | 2 => -4
  | 3 => 4
  | 4 => -2 / 3
  | 5 => -1 / 9
  | 6 => -1 / 3
  | 7 => -6
  | 8 => 12
  | 9 => -4 / 3
  | 10 => 2 / 9
  | _ => 1 / 3

theorem fig2Seq_apply (n : ℕ) :
    fig2Seq n =
      match n % 12 with
      | 0 => 1
      | 1 => 2
      | 2 => -4
      | 3 => 4
      | 4 => -2 / 3
      | 5 => -1 / 9
      | 6 => -1 / 3
      | 7 => -6
      | 8 => 12
      | 9 => -4 / 3
      | 10 => 2 / 9
      | _ => 1 / 3 := by
  rfl

/-- Non-vacuity and benchmark verification of Theorem 4.2 on Figure 2 (`Folly_N_21.tex:290-301`). -/
theorem fig2_example_periodicTwelve :
    IsEqSolution (fun _ ↦ -1) (fun _ ↦ 1) fig2Seq ∧
      Function.Periodic fig2Seq 12 ∧
      ∀ p : ℕ, 0 < p → Function.Periodic fig2Seq p → 12 ≤ p := by
  have hsol : IsEqSolution (fun _ ↦ -1) (fun _ ↦ 1) fig2Seq := by
    rw [isEqSolution_iff]
    intro n
    have hr : n % 12 < 12 := Nat.mod_lt n (by decide)
    have hr1 : (n + 1) % 12 = (n % 12 + 1) % 12 := by omega
    have hr2 : (n + 2) % 12 = (n % 12 + 2) % 12 := by omega
    have hr3 : (n + 3) % 12 = (n % 12 + 3) % 12 := by omega
    have hr4 : (n + 4) % 12 = (n % 12 + 4) % 12 := by omega
    simp only [fig2Seq, hr1, hr2, hr3, hr4]
    interval_cases h : n % 12 <;> norm_num
  have hper12 := theorem_2_period_twelve 1 fig2Seq hsol
    (by simp [fig2Seq]) (by simp [fig2Seq]) (by simp [fig2Seq]) (by simp [fig2Seq])
  have hmin := theorem_2_minimal_period_twelve 1 fig2Seq hsol
    (by simp [fig2Seq]) (by simp [fig2Seq]) (by simp [fig2Seq]) (by simp [fig2Seq])
    (by simp [fig2Seq]; norm_num) (by simp [fig2Seq]; norm_num)
  exact ⟨hsol, hper12, hmin⟩

/-! ### Theorem 4.3: Uniqueness and Non-Hyperbolicity of the Equilibrium Point -/

/-- Equilibrium point predicate for $x_{n+4} = \frac{x_n x_{n+3}}{a x_{n+1} + b x_n x_{n+2}}$:
$a \bar{x} + b \bar{x}^2 \neq 0$ and $\bar{x} = \frac{\bar{x}^2}{a \bar{x} + b \bar{x}^2}$. -/
@[nolint defsWithUnderscore]
def IsEquilibriumPoint (a b xbar : ℝ) : Prop :=
  a * xbar + b * xbar ^ 2 ≠ 0 ∧ xbar = (xbar * xbar) / (a * xbar + b * xbar ^ 2)

theorem isEquilibriumPoint_iff (a b xbar : ℝ) :
    IsEquilibriumPoint a b xbar ↔
      a * xbar + b * xbar ^ 2 ≠ 0 ∧ xbar = (xbar * xbar) / (a * xbar + b * xbar ^ 2) := by
  rfl

/-- Uniqueness of the equilibrium point $\bar{x} = (1 - a)/b$ for $a \neq 1$ and $b \neq 0$
(Theorem 4.3 of `Folly_N_21.tex`). -/
theorem unique_equilibrium {a b xbar : ℝ} (ha : a ≠ 1) (hb : b ≠ 0) :
    IsEquilibriumPoint a b xbar ↔ xbar = (1 - a) / b := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  constructor
  · rintro ⟨hden, heq⟩
    have hx0 : xbar ≠ 0 := by
      intro h0
      subst h0
      simp at hden
    have hmul : xbar * (a * xbar + b * xbar ^ 2) = xbar * xbar :=
      (eq_div_iff hden).mp heq
    have hfac : xbar * (a * xbar + b * xbar ^ 2) - xbar * xbar =
        xbar ^ 2 * (a + b * xbar - 1) := by ring
    have hlin : xbar ^ 2 * (a + b * xbar - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hlin with hx2 | hzero
    · exact False.elim (hx0 (sq_eq_zero_iff.mp hx2))
    · exact eq_div_of_mul_eq hb (by linarith)
  · rintro rfl
    have hx0 : (1 - a) / b ≠ 0 := div_ne_zero h1a hb
    have hden : a * ((1 - a) / b) + b * ((1 - a) / b) ^ 2 ≠ 0 := by
      have hid : a * ((1 - a) / b) + b * ((1 - a) / b) ^ 2 = (1 - a) / b := by
        field_simp [hb]; ring
      rw [hid]
      exact hx0
    refine ⟨hden, ?_⟩
    field_simp [hb, h1a]; ring

/-- Characteristic polynomial $\lambda^4 - \lambda^3 - (a - 1)\lambda^2 + a\lambda - a$ of the
linearized difference equation at $\bar{x} = (1 - a)/b$ (Equation (40) of `Folly_N_21.tex`). -/
@[nolint defsWithUnderscore]
noncomputable def linearizedCharPoly (a : ℝ) : Polynomial ℝ :=
  X ^ 4 - X ^ 3 - C (a - 1) * X ^ 2 + C a * X - C a

theorem linearizedCharPoly_def (a : ℝ) :
    linearizedCharPoly a = X ^ 4 - X ^ 3 - C (a - 1) * X ^ 2 + C a * X - C a := by
  rfl

/-- Verification that the Jacobian partial derivatives of
$\Omega(u_0, u_1, u_2, u_3) = \frac{u_0 u_3}{a u_1 + b u_0 u_2}$ at the equilibrium
$(\bar{x}, \bar{x}, \bar{x}, \bar{x})$ with $\bar{x} = (1 - a)/b$ are $(a, -a, a - 1, 1)$,
producing `linearizedCharPoly a`. -/
theorem linearizedCharPoly_from_jacobian {a b : ℝ} (ha : a ≠ 1) (hb : b ≠ 0) :
    let xbar := (1 - a) / b
    let y : Fin 4 → ℝ := ![xbar, xbar, xbar, xbar]
    let d0 := deriv (fun t ↦ eqRhs (fun _ ↦ a) (fun _ ↦ b) 0 (Function.update y 0 t)) xbar
    let d1 := deriv (fun t ↦ eqRhs (fun _ ↦ a) (fun _ ↦ b) 0 (Function.update y 1 t)) xbar
    let d2 := deriv (fun t ↦ eqRhs (fun _ ↦ a) (fun _ ↦ b) 0 (Function.update y 2 t)) xbar
    let d3 := deriv (fun t ↦ eqRhs (fun _ ↦ a) (fun _ ↦ b) 0 (Function.update y 3 t)) xbar
    d0 = a ∧ d1 = -a ∧ d2 = a - 1 ∧ d3 = 1 ∧
      X ^ 4 - C d3 * X ^ 3 - C d2 * X ^ 2 - C d1 * X - C d0 = linearizedCharPoly a := by
  intro xbar y d0 d1 d2 d3
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hx0 : xbar ≠ 0 := div_ne_zero h1a hb
  have hden : a * xbar + b * xbar * xbar ≠ 0 := by
    have hid : a * xbar + b * xbar * xbar = xbar := by simp only [xbar]; field_simp [hb]; ring
    rw [hid]; exact hx0
  have hd0 : d0 = a := by
    have hfn : (fun t ↦ eqRhs (fun _ ↦ a) (fun _ ↦ b) 0 (Function.update y 0 t)) =
        (fun t ↦ (t * xbar) / (a * xbar + b * t * xbar)) := by
      ext t; simp [eqRhs_apply, y]
    have hder : HasDerivAt (fun t ↦ (t * xbar) / (a * xbar + b * t * xbar))
        ((a * xbar * xbar) / (a * xbar + b * xbar * xbar) ^ 2) xbar := by
      have hn : HasDerivAt (fun t ↦ t * xbar) xbar xbar := by
        simpa using (hasDerivAt_id xbar).mul_const xbar
      have hd : HasDerivAt (fun t ↦ a * xbar + b * t * xbar) (b * xbar) xbar := by
        have h1 : HasDerivAt (fun t ↦ b * t * xbar) (b * xbar) xbar := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            ((hasDerivAt_id xbar).const_mul b).mul_const xbar
        simpa using h1.const_add (a * xbar)
      convert hn.div hd hden using 1; ring
    simp only [d0]; rw [hfn, hder.deriv]; simp only [xbar]; field_simp [hb, h1a]; ring
  have hd1 : d1 = -a := by
    have hfn : (fun t ↦ eqRhs (fun _ ↦ a) (fun _ ↦ b) 0 (Function.update y 1 t)) =
        (fun t ↦ (xbar * xbar) / (a * t + b * xbar * xbar)) := by
      ext t; simp [eqRhs_apply, y]
    have hder : HasDerivAt (fun t ↦ (xbar * xbar) / (a * t + b * xbar * xbar))
        ((-a * xbar * xbar) / (a * xbar + b * xbar * xbar) ^ 2) xbar := by
      have hd : HasDerivAt (fun t ↦ a * t + b * xbar * xbar) a xbar := by
        simpa using ((hasDerivAt_id xbar).const_mul a).add_const (b * xbar * xbar)
      convert (hasDerivAt_const xbar (xbar * xbar)).div hd hden using 1; ring
    simp only [d1]; rw [hfn, hder.deriv]; simp only [xbar]; field_simp [hb, h1a]; ring
  have hd2 : d2 = a - 1 := by
    have hfn : (fun t ↦ eqRhs (fun _ ↦ a) (fun _ ↦ b) 0 (Function.update y 2 t)) =
        (fun t ↦ (xbar * xbar) / (a * xbar + b * xbar * t)) := by
      ext t; simp [eqRhs_apply, y]
    have hder : HasDerivAt (fun t ↦ (xbar * xbar) / (a * xbar + b * xbar * t))
        ((-b * xbar ^ 2 * xbar) / (a * xbar + b * xbar * xbar) ^ 2) xbar := by
      have hd : HasDerivAt (fun t ↦ a * xbar + b * xbar * t) (b * xbar) xbar := by
        simpa using ((hasDerivAt_id xbar).const_mul (b * xbar)).const_add (a * xbar)
      convert (hasDerivAt_const xbar (xbar * xbar)).div hd hden using 1; ring
    simp only [d2]; rw [hfn, hder.deriv]; simp only [xbar]; field_simp [hb, h1a]; ring
  have hd3 : d3 = 1 := by
    have hfn : (fun t ↦ eqRhs (fun _ ↦ a) (fun _ ↦ b) 0 (Function.update y 3 t)) =
        (fun t ↦ (xbar * t) / (a * xbar + b * xbar * xbar)) := by
      ext t; simp [eqRhs_apply, y]
    have hder : HasDerivAt (fun t ↦ (xbar * t) / (a * xbar + b * xbar * xbar))
        (xbar / (a * xbar + b * xbar * xbar)) xbar := by
      have hn : HasDerivAt (fun t ↦ xbar * t) xbar xbar := by
        simpa using (hasDerivAt_id xbar).const_mul xbar
      convert hn.div_const (a * xbar + b * xbar * xbar) using 1
    simp only [d3]; rw [hfn, hder.deriv]; simp only [xbar]; field_simp [hb, h1a]; ring
  refine ⟨hd0, hd1, hd2, hd3, ?_⟩
  rw [hd0, hd1, hd2, hd3]
  simp only [linearizedCharPoly, map_one, map_neg, one_mul]
  ring

/-- Factorization $\lambda^4 - \lambda^3 - (a - 1)\lambda^2 + a\lambda - a =
(\lambda^2 - \lambda + 1)(\lambda^2 - a)$ (Equation (41) of `Folly_N_21.tex`). -/
theorem linearizedCharPoly_factorization (a : ℝ) :
    linearizedCharPoly a = (X ^ 2 - X + 1) * (X ^ 2 - C a) := by
  simp only [linearizedCharPoly, map_sub, map_one]
  ring

/-- Predicate stating that a real characteristic polynomial has at least one complex root on the
unit circle $\lvert \lambda \rvert = 1$ (non-hyperbolic equilibrium criterion). -/
@[nolint defsWithUnderscore]
def IsNonhyperbolicPoly (P : Polynomial ℝ) : Prop :=
  ∃ lam : ℂ, Polynomial.aeval lam P = 0 ∧ ‖lam‖ = 1

theorem isNonhyperbolicPoly_iff (P : Polynomial ℝ) :
    IsNonhyperbolicPoly P ↔ ∃ lam : ℂ, Polynomial.aeval lam P = 0 ∧ ‖lam‖ = 1 := by
  rfl

/-- **Theorem 4.3** (`Folly_N_21.tex:302-315`): for any $a \neq 1$ and $b \neq 0$, the unique
equilibrium point $\bar{x} = (1 - a)/b$ of
$x_{n+4} = \frac{x_n x_{n+3}}{a x_{n+1} + b x_n x_{n+2}}$ is non-hyperbolic, since the
characteristic polynomial has the unit-modulus roots $\lambda = \frac{1 \pm i\sqrt{3}}{2}$
satisfying $\lambda^2 - \lambda + 1 = 0$. -/
theorem theorem_3_nonhyperbolic_equilibrium {a b : ℝ} (ha : a ≠ 1) (hb : b ≠ 0) :
    (∀ xbar : ℝ, IsEquilibriumPoint a b xbar ↔ xbar = (1 - a) / b) ∧
      IsNonhyperbolicPoly (linearizedCharPoly a) := by
  refine ⟨fun _ ↦ unique_equilibrium ha hb, ?_⟩
  let lam : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨lam, ?_, ?_⟩
  · rw [linearizedCharPoly_factorization, map_mul]
    have hroot : Polynomial.aeval lam (X ^ 2 - X + 1 : Polynomial ℝ) = 0 := by
      simp only [map_add, map_sub, map_pow, aeval_X, map_one]
      apply Complex.ext <;> simp [lam, pow_two] <;> linarith
    rw [hroot, zero_mul]
  · have hnsq : Complex.normSq lam = 1 := by
      simp only [Complex.normSq_apply, lam]
      linarith
    rw [Complex.norm_def, hnsq, Real.sqrt_one]

end Papers.arxiv_2607_08155
