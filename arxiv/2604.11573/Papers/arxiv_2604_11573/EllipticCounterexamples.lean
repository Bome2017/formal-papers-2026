module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, Saurav
   Samantaray, "Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the
   Anelastic Limit of the Isentropic Euler Equations with Gravity", arXiv:2604.11573,
   https://arxiv.org/abs/2604.11573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11573.FullyDiscrete
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Unconditional Uniqueness in the Discrete Elliptic Lemma

Explicit positive counterexamples demonstrating that the discrete linear elliptic problem
`\label{eq:elliptic_fd}` in `\label{lemma:wb_elliptic}` (`ex_article.tex:792–794`) admits
multiple distinct strictly positive solutions across all three standard boundary conditions
(periodic, Dirichlet, and zero-order Neumann extrapolation) whenever the smallness /
diagonal-dominance hypothesis fails
(`Papers.arxiv_2604_11573.wb_elliptic_unique_of_strictRowDiagDominant` and
`Papers.arxiv_2604_11573.wb_elliptic_unique_periodic_of_strictColDiagDominant`).

## Main declarations

- `Papers.arxiv_2604_11573.wb_elliptic_periodic_nonunique_counterexample`.
- `Papers.arxiv_2604_11573.wb_elliptic_dirichlet_nonunique_counterexample`.
- `Papers.arxiv_2604_11573.wb_elliptic_neumann_nonunique_counterexample`.

## Source correspondence

- `ex_article.tex`:
  - Section 4.4 (`\label{lemma:wb_elliptic}`, `ex_article.tex:792–809`): sharpness counterexamples
    for unconditional uniqueness.

## Formalization Notes

- `\label{lemma:wb_elliptic}` (`ex_article.tex:792–794`): uniqueness of the equilibrium solution
  $\rho_{\mathrm{eq}}$ to the discrete elliptic operator fails without a
  smallness / diagonal-dominance condition on $\alpha = \nu_{x_1}^2 a_{k,k}^2 / \varepsilon^2$ for
  periodic, Dirichlet, and Neumann extrapolation boundary conditions.
-/

open NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2604_11573

public section

section EllipticCounterexamples

/-- Explicit counterexample refuting unconditional uniqueness in `\label{lemma:wb_elliptic}` for
**periodic** boundary conditions (`N = 3`):
with $\gamma = 2$, $C_0 = 1$, $\Delta x_1 = 1$, $\Delta t = 2$, $a_{k,k} = 1$, $\varepsilon = 1$
($\alpha = 4$), and smooth periodic potential $\phi(x) = -8\left(\frac{1 + 2\cos(2\pi x / 3)}{3}
\right)^2$, the equilibrium profile $\rho_{\mathrm{eq}}(x_j)$ is strictly positive and $3$-periodic
with cell values `[5, 1, 1]`, yet `[5, 3/2, 1/2]` is a distinct strictly positive periodic solution
to the same discrete elliptic system. -/
theorem wb_elliptic_periodic_nonunique_counterexample :
    let γ : ℝ := 2
    let C₀ : ℝ := 1
    let dx : ℝ := 1
    let dt : ℝ := 2
    let akk : ℝ := 1
    let ε : ℝ := 1
    let φ : ℝ → ℝ := fun x ↦ -8 * ((1 + 2 * Real.cos (2 * Real.pi * x / 3)) / 3) ^ 2
    let ρeq : ℤ → ℝ := fun j ↦
      (C₀ - (γ - 1) / γ * φ (cellCenter dx j)) ^ (1 / (γ - 1))
    let ρeqFin : Fin 3 → ℝ := fun i ↦ ρeq i
    let ρalt : Fin 3 → ℝ := ![5, 3 / 2, 1 / 2]
    (∀ i : Fin 3, 0 < ρeqFin i ∧ 0 < ρalt i) ∧
    (∀ j : ℤ, ρeq (j + 3) = ρeq j) ∧
    ρalt ≠ ρeqFin ∧
    (∀ i : Fin 3,
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeq
        (applyEllipticBC .periodic (by norm_num) ρeq ρeqFin) i = ρeqFin i) ∧
    (∀ i : Fin 3,
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeq
        (applyEllipticBC .periodic (by norm_num) ρeq ρalt) i = ρeqFin i) := by
  dsimp only
  have hρeq_formula : ∀ j : ℤ,
      ((1 : ℝ) - ((2 : ℝ) - 1) / 2 *
        (-8 * ((1 + 2 * Real.cos (2 * Real.pi * cellCenter 1 j / 3)) / 3) ^ 2)) ^
          (1 / ((2 : ℝ) - 1)) =
      1 + 4 * ((1 + 2 * Real.cos (2 * Real.pi * (j : ℝ) / 3)) / 3) ^ 2 := by
    intro j
    rw [cellCenter_def, mul_one]
    norm_num
    ring
  have hcos_per : ∀ j : ℤ,
      Real.cos (2 * Real.pi * ((j + 3 : ℤ) : ℝ) / 3) =
        Real.cos (2 * Real.pi * (j : ℝ) / 3) := by
    intro j
    have heq : 2 * Real.pi * ((j + 3 : ℤ) : ℝ) / 3 =
        2 * Real.pi * (j : ℝ) / 3 + 2 * Real.pi := by
      push_cast; ring
    rw [heq, Real.cos_add_two_pi]
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have heq : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos_0 : Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) / 3) = 1 := by simp
  have hcos_1 : Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / 3) = -(1 / 2) := by
    have : 2 * Real.pi * ((1 : ℤ) : ℝ) / 3 = 2 * Real.pi / 3 := by push_cast; ring
    rw [this, hcos_2pi3]
  have hcos_2 : Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) / 3) = -(1 / 2) := by
    have : 2 * Real.pi * ((2 : ℤ) : ℝ) / 3 = 2 * Real.pi / 3 + 2 * Real.pi / 3 := by
      push_cast; ring
    have heq : 2 * Real.pi / 3 + 2 * Real.pi / 3 = -(2 * Real.pi / 3) + 2 * Real.pi := by ring
    rw [this, heq, Real.cos_add_two_pi, Real.cos_neg, hcos_2pi3]
  have hρ_mod : ∀ j : ℤ,
      ((1 : ℝ) - ((2 : ℝ) - 1) / 2 *
        (-8 * ((1 + 2 * Real.cos (2 * Real.pi * cellCenter 1 j / 3)) / 3) ^ 2)) ^
          (1 / ((2 : ℝ) - 1)) =
      if j % 3 = 0 then (5 : ℝ) else 1 := by
    intro j
    rw [hρeq_formula]
    have hmod_step : ∀ m : ℤ,
        Real.cos (2 * Real.pi * (m : ℝ) / 3) =
          Real.cos (2 * Real.pi * ((m % 3 : ℤ) : ℝ) / 3) := by
      intro m
      have hd := Int.emod_add_mul_ediv m 3
      have heq : 2 * Real.pi * (m : ℝ) / 3 =
          2 * Real.pi * ((m % 3 : ℤ) : ℝ) / 3 + ↑(m / 3) * (2 * Real.pi) := by
        conv_lhs => rw [← hd]
        push_cast
        ring
      rw [heq, Real.cos_add_int_mul_two_pi]
    rw [hmod_step]
    have hm_range : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hm_range with h0 | h1 | h2
    · rw [h0]; simp only [↓reduceIte]; rw [hcos_0]; norm_num
    · rw [h1]; simp only [show (1 : ℤ) ≠ 0 by omega, ↓reduceIte]; rw [hcos_1]; norm_num
    · rw [h2]; simp only [show (2 : ℤ) ≠ 0 by omega, ↓reduceIte]; rw [hcos_2]; norm_num
  have h_pos : ∀ i : Fin 3, 0 <
      ((1 : ℝ) - ((2 : ℝ) - 1) / 2 *
        (-8 * ((1 + 2 * Real.cos (2 * Real.pi * cellCenter 1 i / 3)) / 3) ^ 2)) ^
          (1 / ((2 : ℝ) - 1)) ∧
      0 < (![(5 : ℝ), 3 / 2, 1 / 2] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> rw [hρ_mod] <;> norm_num
  have h_per : ∀ j : ℤ,
      ((1 : ℝ) - ((2 : ℝ) - 1) / 2 *
        (-8 * ((1 + 2 * Real.cos (2 * Real.pi * cellCenter 1 (j + 3) / 3)) / 3) ^ 2)) ^
          (1 / ((2 : ℝ) - 1)) =
      ((1 : ℝ) - ((2 : ℝ) - 1) / 2 *
        (-8 * ((1 + 2 * Real.cos (2 * Real.pi * cellCenter 1 j / 3)) / 3) ^ 2)) ^
          (1 / ((2 : ℝ) - 1)) := by
    intro j
    rw [hρeq_formula, hρeq_formula, hcos_per]
  have h_ne : (![(5 : ℝ), 3 / 2, 1 / 2] : Fin 3 → ℝ) ≠
      fun i : Fin 3 ↦ ((1 : ℝ) - ((2 : ℝ) - 1) / 2 *
        (-8 * ((1 + 2 * Real.cos (2 * Real.pi * cellCenter 1 i / 3)) / 3) ^ 2)) ^
          (1 / ((2 : ℝ) - 1)) := by
    intro h
    have h1 := congrFun h 1
    rw [hρ_mod] at h1
    norm_num at h1
  refine ⟨h_pos, h_per, h_ne, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hext : ∀ j : ℤ,
        applyEllipticBC .periodic (by norm_num : 0 < 3)
          (fun m ↦ ((1 : ℝ) - ((2 : ℝ) - 1) / 2 *
            (-8 * ((1 + 2 * Real.cos (2 * Real.pi * cellCenter 1 m / 3)) / 3) ^ 2)) ^
              (1 / ((2 : ℝ) - 1)))
          (fun k : Fin 3 ↦ ((1 : ℝ) - ((2 : ℝ) - 1) / 2 *
            (-8 * ((1 + 2 * Real.cos (2 * Real.pi * cellCenter 1 k / 3)) / 3) ^ 2)) ^
              (1 / ((2 : ℝ) - 1))) j =
        (if j % 3 = 0 then (5 : ℝ) else 1) := by
      intro j
      rw [applyEllipticBC_periodic]
      rw [hρ_mod]
      have hm1 : 0 ≤ j % 3 := Int.emod_nonneg j (by norm_num)
      have hm2 : j % 3 < 3 := Int.emod_lt_of_pos j (by norm_num)
      have hcast : ((j % 3).toNat : ℤ) % 3 = j % 3 := by omega
      simp only [Nat.cast_ofNat, hcast]
    rw [discreteEllipticLHS_eq_alpha_form (by norm_num : (1 : ℝ) ≠ 0)]
    dsimp only
    simp_rw [hext, hρ_mod]
    fin_cases i <;> norm_num
  · have hext : ∀ j : ℤ,
        applyEllipticBC .periodic (by norm_num : 0 < 3)
          (fun m ↦ ((1 : ℝ) - ((2 : ℝ) - 1) / 2 *
            (-8 * ((1 + 2 * Real.cos (2 * Real.pi * cellCenter 1 m / 3)) / 3) ^ 2)) ^
              (1 / ((2 : ℝ) - 1)))
          (![(5 : ℝ), 3 / 2, 1 / 2] : Fin 3 → ℝ) j =
        if j % 3 = 0 then (5 : ℝ) else if j % 3 = 1 then 3 / 2 else 1 / 2 := by
      intro j
      rw [applyEllipticBC_periodic]
      have hm_range : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hm_range with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2]
    rw [discreteEllipticLHS_eq_alpha_form (by norm_num : (1 : ℝ) ≠ 0)]
    dsimp only
    simp_rw [hext, hρ_mod]
    fin_cases i <;> norm_num

/-- Explicit counterexample refuting unconditional uniqueness in `\label{lemma:wb_elliptic}` for
**Dirichlet** boundary conditions (`N = 2` interior cells, `ρeq` imposed at ghost cells):
with $\gamma = 2$, $C_0 = 5/8$, $\Delta x_1 = 1$, $\Delta t = 2$, $a_{k,k} = 1$, $\varepsilon = 1$
($\alpha = 4$), and $\phi(x) = -3(x - 1/2)^2$, the equilibrium profile is
$\rho_{\mathrm{eq}}(x) = \frac{5}{8} + \frac{3}{2}(x - \frac{1}{2})^2 > 0$ on $\mathbb{R}$, taking
grid values `[10, 4, 1, 1, 4, 10]` for $j = -2, \dots, 3$, while `[3/2, 1/2]` is a distinct
strictly positive Dirichlet solution on cells `{0, 1}`. -/
theorem wb_elliptic_dirichlet_nonunique_counterexample :
    let γ : ℝ := 2
    let C₀ : ℝ := 5 / 8
    let dx : ℝ := 1
    let dt : ℝ := 2
    let akk : ℝ := 1
    let ε : ℝ := 1
    let φ : ℝ → ℝ := fun x ↦ -3 * (x - 1 / 2) ^ 2
    let ρeq : ℤ → ℝ := fun j ↦
      (C₀ - (γ - 1) / γ * φ (cellCenter dx j)) ^ (1 / (γ - 1))
    let ρeqFin : Fin 2 → ℝ := fun i ↦ ρeq i
    let ρalt : Fin 2 → ℝ := ![3 / 2, 1 / 2]
    (∀ j : ℤ, 0 < ρeq j) ∧
    (∀ i : Fin 2, 0 < ρalt i) ∧
    ρalt ≠ ρeqFin ∧
    (∀ i : Fin 2,
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeq
        (applyEllipticBC .dirichlet (by norm_num) ρeq ρeqFin) i = ρeqFin i) ∧
    (∀ i : Fin 2,
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeq
        (applyEllipticBC .dirichlet (by norm_num) ρeq ρalt) i = ρeqFin i) := by
  dsimp only
  have hρ_formula : ∀ j : ℤ,
      ((5 / 8 : ℝ) - ((2 : ℝ) - 1) / 2 * (-3 * (cellCenter 1 j - 1 / 2) ^ 2)) ^
          (1 / ((2 : ℝ) - 1)) =
      5 / 8 + 3 / 2 * ((j : ℝ) - 1 / 2) ^ 2 := by
    intro j
    rw [cellCenter_def, mul_one]
    norm_num
    ring
  have hρ_pos : ∀ j : ℤ,
      0 < ((5 / 8 : ℝ) - ((2 : ℝ) - 1) / 2 * (-3 * (cellCenter 1 j - 1 / 2) ^ 2)) ^
        (1 / ((2 : ℝ) - 1)) := by
    intro j
    rw [hρ_formula]
    positivity
  have halt_pos : ∀ i : Fin 2, 0 < (![(3 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have h_ne : (![(3 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ≠
      fun i : Fin 2 ↦ ((5 / 8 : ℝ) - ((2 : ℝ) - 1) / 2 *
        (-3 * (cellCenter 1 i - 1 / 2) ^ 2)) ^ (1 / ((2 : ℝ) - 1)) := by
    intro h
    have h0 := congrFun h 0
    rw [hρ_formula] at h0
    norm_num at h0
  have hext_eq : ∀ j : ℤ,
      applyEllipticBC .dirichlet (by norm_num : 0 < 2)
        (fun m ↦ ((5 / 8 : ℝ) - ((2 : ℝ) - 1) / 2 *
          (-3 * (cellCenter 1 m - 1 / 2) ^ 2)) ^ (1 / ((2 : ℝ) - 1)))
        (fun k : Fin 2 ↦ ((5 / 8 : ℝ) - ((2 : ℝ) - 1) / 2 *
          (-3 * (cellCenter 1 k - 1 / 2) ^ 2)) ^ (1 / ((2 : ℝ) - 1))) j =
      5 / 8 + 3 / 2 * ((j : ℝ) - 1 / 2) ^ 2 := by
    intro j
    rw [applyEllipticBC_dirichlet]
    split_ifs with h
    · rw [hρ_formula]
      have hcast : ((j.toNat : ℤ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h.1
      rw [hcast]
    · exact hρ_formula j
  have hext_alt : ∀ j : ℤ,
      applyEllipticBC .dirichlet (by norm_num : 0 < 2)
        (fun m ↦ ((5 / 8 : ℝ) - ((2 : ℝ) - 1) / 2 *
          (-3 * (cellCenter 1 m - 1 / 2) ^ 2)) ^ (1 / ((2 : ℝ) - 1)))
        (![(3 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) j =
      if j = 0 then 3 / 2 else if j = 1 then 1 / 2 else
        5 / 8 + 3 / 2 * ((j : ℝ) - 1 / 2) ^ 2 := by
    intro j
    rw [applyEllipticBC_dirichlet]
    split_ifs with h1 h2 h3
    · subst h2; norm_num
    · subst h3; norm_num
    · omega
    · omega
    · omega
    · exact hρ_formula j
  refine ⟨hρ_pos, halt_pos, h_ne, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [discreteEllipticLHS_eq_alpha_form (by norm_num : (1 : ℝ) ≠ 0)]
    dsimp only
    simp_rw [hext_eq, hρ_formula]
    fin_cases i <;> norm_num
  · rw [discreteEllipticLHS_eq_alpha_form (by norm_num : (1 : ℝ) ≠ 0)]
    dsimp only
    simp_rw [hext_alt, hρ_formula]
    fin_cases i <;> norm_num

private noncomputable def neumannCounterexamplePhi (x : ℝ) : ℝ :=
  -2 * (2 * x ^ 4 - 9 * x ^ 3 + 27 / 2 * x ^ 2 - 15 / 2 * x + 2)

private lemma neumannCounterexample_sos (x : ℝ) :
    ((0 : ℝ) - ((2 : ℝ) - 1) / 2 * neumannCounterexamplePhi x) ^ (1 / ((2 : ℝ) - 1)) =
      2 * (x ^ 2 - 9 / 4 * x + 2 / 3) ^ 2 + 17 / 24 * (x - 18 / 17) ^ 2 + 97 / 306 := by
  simp only [neumannCounterexamplePhi]
  norm_num
  ring

private lemma neumannCounterexample_grid (i : Fin 4) :
    ((0 : ℝ) - ((2 : ℝ) - 1) / 2 * neumannCounterexamplePhi (cellCenter 1 i)) ^
      (1 / ((2 : ℝ) - 1)) = ![(2 : ℝ), 1, 1, 20] i := by
  rw [neumannCounterexample_sos, cellCenter_def, mul_one]
  fin_cases i <;> norm_num

/-- Explicit counterexample refuting unconditional uniqueness in `\label{lemma:wb_elliptic}` for
**zero-order Neumann extrapolation** boundary conditions (`N = 4` cells):
with $\gamma = 2$, $C_0 = 0$, $\Delta x_1 = 1$, $\Delta t = 2$, $a_{k,k} = 1$,
$\varepsilon = \sqrt{1/2}$ ($\alpha = 8$), and smooth polynomial potential
$\phi(x) = -2(2x^4 - 9x^3 + \frac{27}{2}x^2 - \frac{15}{2}x + 2)$, the continuous equilibrium
density $\rho_{\mathrm{eq}}(x) = 2(x^2 - \frac{9}{4}x + \frac{2}{3})^2 +
\frac{17}{24}(x - \frac{18}{17})^2 + \frac{97}{306} > 0$ on all of $\mathbb{R}$ takes interior
values `[2, 1, 1, 20]` on cells `0, 1, 2, 3`, while `[7/4, 1/2, 9/8, 85/4]` is a distinct strictly
positive Neumann-extrapolated solution to the same discrete elliptic operator. -/
theorem wb_elliptic_neumann_nonunique_counterexample :
    let γ : ℝ := 2
    let C₀ : ℝ := 0
    let dx : ℝ := 1
    let dt : ℝ := 2
    let akk : ℝ := 1
    let ε : ℝ := Real.sqrt (1 / 2)
    let φ : ℝ → ℝ := fun x ↦ -2 * (2 * x ^ 4 - 9 * x ^ 3 + 27 / 2 * x ^ 2 - 15 / 2 * x + 2)
    let ρeqAt : ℝ → ℝ := fun x ↦ (C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1))
    let ρeqFin : Fin 4 → ℝ := fun i ↦ ρeqAt (cellCenter dx i)
    let ρeqExt : ℤ → ℝ := applyEllipticBC .neumann (by norm_num) (fun j ↦ ρeqAt (cellCenter dx j))
      ρeqFin
    let ρalt : Fin 4 → ℝ := ![7 / 4, 1 / 2, 9 / 8, 85 / 4]
    (∀ x : ℝ, 0 < ρeqAt x) ∧
    (∀ i : Fin 4, 0 < ρalt i) ∧
    ρalt ≠ ρeqFin ∧
    (∀ i : Fin 4,
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeqExt
        (applyEllipticBC .neumann (by norm_num) ρeqExt ρeqFin) i = ρeqFin i) ∧
    (∀ i : Fin 4,
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeqExt
        (applyEllipticBC .neumann (by norm_num) ρeqExt ρalt) i = ρeqFin i) := by
  dsimp only
  change (∀ x : ℝ,
      0 < ((0 : ℝ) - ((2 : ℝ) - 1) / 2 * neumannCounterexamplePhi x) ^ (1 / ((2 : ℝ) - 1))) ∧
    (∀ i : Fin 4, 0 < (![(7 / 4 : ℝ), 1 / 2, 9 / 8, 85 / 4] : Fin 4 → ℝ) i) ∧
    (![(7 / 4 : ℝ), 1 / 2, 9 / 8, 85 / 4] : Fin 4 → ℝ) ≠
      (fun i : Fin 4 ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
        neumannCounterexamplePhi (cellCenter 1 i)) ^ (1 / ((2 : ℝ) - 1))) ∧
    (∀ i : Fin 4,
      discreteEllipticLHS (Real.sqrt (1 / 2)) 2 1 (2 / 1) 1
        (applyEllipticBC .neumann (by norm_num)
          (fun j ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
            neumannCounterexamplePhi (cellCenter 1 j)) ^ (1 / ((2 : ℝ) - 1)))
          (fun i : Fin 4 ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
            neumannCounterexamplePhi (cellCenter 1 i)) ^ (1 / ((2 : ℝ) - 1))))
        (applyEllipticBC .neumann (by norm_num)
          (applyEllipticBC .neumann (by norm_num)
            (fun j ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
              neumannCounterexamplePhi (cellCenter 1 j)) ^ (1 / ((2 : ℝ) - 1)))
            (fun i : Fin 4 ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
              neumannCounterexamplePhi (cellCenter 1 i)) ^ (1 / ((2 : ℝ) - 1))))
          (fun i : Fin 4 ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
            neumannCounterexamplePhi (cellCenter 1 i)) ^ (1 / ((2 : ℝ) - 1)))) i =
      ((0 : ℝ) - ((2 : ℝ) - 1) / 2 * neumannCounterexamplePhi (cellCenter 1 i)) ^
        (1 / ((2 : ℝ) - 1))) ∧
    (∀ i : Fin 4,
      discreteEllipticLHS (Real.sqrt (1 / 2)) 2 1 (2 / 1) 1
        (applyEllipticBC .neumann (by norm_num)
          (fun j ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
            neumannCounterexamplePhi (cellCenter 1 j)) ^ (1 / ((2 : ℝ) - 1)))
          (fun i : Fin 4 ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
            neumannCounterexamplePhi (cellCenter 1 i)) ^ (1 / ((2 : ℝ) - 1))))
        (applyEllipticBC .neumann (by norm_num)
          (applyEllipticBC .neumann (by norm_num)
            (fun j ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
              neumannCounterexamplePhi (cellCenter 1 j)) ^ (1 / ((2 : ℝ) - 1)))
            (fun i : Fin 4 ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
              neumannCounterexamplePhi (cellCenter 1 i)) ^ (1 / ((2 : ℝ) - 1))))
          ![(7 / 4 : ℝ), 1 / 2, 9 / 8, 85 / 4]) i =
      ((0 : ℝ) - ((2 : ℝ) - 1) / 2 * neumannCounterexamplePhi (cellCenter 1 i)) ^
        (1 / ((2 : ℝ) - 1)))
  have h_pos_all : ∀ x : ℝ,
      0 < ((0 : ℝ) - ((2 : ℝ) - 1) / 2 * neumannCounterexamplePhi x) ^ (1 / ((2 : ℝ) - 1)) := by
    intro x
    rw [neumannCounterexample_sos]
    positivity
  have hε2 : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have halt_pos : ∀ i : Fin 4, 0 < (![(7 / 4 : ℝ), 1 / 2, 9 / 8, 85 / 4] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have h_ne : (![(7 / 4 : ℝ), 1 / 2, 9 / 8, 85 / 4] : Fin 4 → ℝ) ≠
      fun i : Fin 4 ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
        neumannCounterexamplePhi (cellCenter 1 i)) ^ (1 / ((2 : ℝ) - 1)) := by
    intro h
    have h0 := congrFun h 0
    rw [neumannCounterexample_grid] at h0
    norm_num at h0
  have hext_eq : ∀ (g : ℤ → ℝ) (j : ℤ),
      applyEllipticBC .neumann (by norm_num : 0 < 4) g
        (fun i : Fin 4 ↦ ((0 : ℝ) - ((2 : ℝ) - 1) / 2 *
          neumannCounterexamplePhi (cellCenter 1 i)) ^ (1 / ((2 : ℝ) - 1))) j =
      ![(2 : ℝ), 1, 1, 20] ⟨(max 0 (min j 3)).toNat, by omega⟩ := by
    intro g j
    rw [applyEllipticBC_neumann]
    have hidx : (max (0 : ℤ) (min j (↑4 - 1))).toNat = (max (0 : ℤ) (min j 3)).toNat := by
      congr 2
    let k : Fin 4 := ⟨(max (0 : ℤ) (min j (↑4 - 1))).toNat, by omega⟩
    change ((0 : ℝ) - ((2 : ℝ) - 1) / 2 * neumannCounterexamplePhi (cellCenter 1 k)) ^
        (1 / ((2 : ℝ) - 1)) =
      ![(2 : ℝ), 1, 1, 20] ⟨(max 0 (min j 3)).toNat, by omega⟩
    rw [neumannCounterexample_grid k]
    exact congrArg (![(2 : ℝ), 1, 1, 20]) (Fin.ext hidx)
  have hext_alt : ∀ (g : ℤ → ℝ) (j : ℤ),
      applyEllipticBC .neumann (by norm_num : 0 < 4) g
        (![(7 / 4 : ℝ), 1 / 2, 9 / 8, 85 / 4] : Fin 4 → ℝ) j =
      ![(7 / 4 : ℝ), 1 / 2, 9 / 8, 85 / 4] ⟨(max 0 (min j 3)).toNat, by omega⟩ := by
    intro g j
    rw [applyEllipticBC_neumann]
    have hidx : (max (0 : ℤ) (min j (↑4 - 1))).toNat = (max (0 : ℤ) (min j 3)).toNat := by
      congr 2
    exact congrArg (![(7 / 4 : ℝ), 1 / 2, 9 / 8, 85 / 4]) (Fin.ext hidx)
  refine ⟨h_pos_all, halt_pos, h_ne, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [discreteEllipticLHS_eq_alpha_form (by norm_num : (1 : ℝ) ≠ 0)]
    dsimp only
    simp_rw [hext_eq, neumannCounterexample_grid, hε2]
    fin_cases i <;> norm_num
  · rw [discreteEllipticLHS_eq_alpha_form (by norm_num : (1 : ℝ) ≠ 0)]
    dsimp only
    simp_rw [hext_alt, hext_eq, neumannCounterexample_grid, hε2]
    fin_cases i <;> norm_num

end EllipticCounterexamples

end

end Papers.arxiv_2604_11573
