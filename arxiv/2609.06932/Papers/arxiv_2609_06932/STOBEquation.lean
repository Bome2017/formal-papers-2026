module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Gonzalez, "Commutative
   Factorization of Nonlinear Second-Order Differential Equations: Theory and Applications",
   arXiv:2609.06932 (v1), https://arxiv.org/abs/2609.06932. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06932.Defs
public import Papers.arxiv_2609_06932.CommutativeFactorization
public import Papers.arxiv_2609_06932.RiccatiBernoulliBacklund
public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import PaperLib.Analysis.ODE.Riccati

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Sharma–Tasso–Olver–Burgers (STOB) Equation (`arXiv:2609.06932v1`, Section 4.1)

Formalizes the PDE specializations, traveling-wave reduction, commutative factorizations,
Bernoulli–Riccati bridge, and coefficient-comparison errata of Example 1 (`\label{sec4}`,
Section 4.1: Sharma–Tasso–Olver–Burgers equation, `eq22`–`eq24c`) in Gabriel Gonzalez,
*"Commutative Factorization of Nonlinear Second-Order Differential Equations: Theory and
Applications"* (`arXiv:2609.06932v1`, 2026) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Exact traveling-wave solutions and the Bäcklund step
(`eq25`–`eq29`) live in `Papers.arxiv_2609_06932.STOBSolutions`.

## Main declarations

* `Papers.arxiv_2609_06932.isSTOBSolOn_zero_alpha_iff_burgers`,
  `Papers.arxiv_2609_06932.isSTOBSolOn_zero_beta_eq_sto`:
  Specializations of the STOB PDE (`eq22`) to the Burgers equation (`α = 0`) and STO equation
  (`β = 0`).
* `Papers.arxiv_2609_06932.isSTOBSolOn_travelingWave_of_isLienardSolOn`,
  `Papers.arxiv_2609_06932.stob_travelingWave_firstIntegral`:
  Traveling-wave reduction between the STOB PDE (`eq22`) and the Liénard ODE (`eq23`).
* `Papers.arxiv_2609_06932.stob_eq24a_iff_eq23`,
  `Papers.arxiv_2609_06932.stob_eq24b_iff_eq23`,
  `Papers.arxiv_2609_06932.stob_of_bernoulli_eq24c`,
  `Papers.arxiv_2609_06932.stob_of_quotient_eq24c`:
  Dual commutative factorizations (`eq24a`, `eq24b`), Bernoulli–Riccati reduction (`eq24c`),
  and reusable quotient-to-Bernoulli bridge.
* `Papers.arxiv_2609_06932.stob_line275_counterexample`,
  `Papers.arxiv_2609_06932.stob_line276_counterexample`,
  `Papers.arxiv_2609_06932.stob_coeff_comparison_repaired`:
  Counterexamples and sharp repairs for the coefficient-comparison errata at lines 275–276.

## Source correspondence

* `CommutativeFactorizationTheory1.tex` Section 4.1 (lines 262–288):
  - `\label{eq22}`, line 267: `IsSTOBSolOn`, `isSTOBSolOn_zero_alpha_iff_burgers`,
    `isSTOBSolOn_zero_beta_eq_sto`.
  - `\label{eq23}`: traveling-wave PDE/ODE reduction.
  - `\label{eq24a}`, `\label{eq24c}`: factorizations and Bernoulli bridge.
  - Lines 275–276: intermediate coefficient-comparison errata and repairs.

## Formalization Notes

1. Coefficient-comparison system (lines 275–276): line 275 prints `-(a_1 - b_1)` instead of
   `+(a_1 - b_1)`, and line 276 omits the `U^2 + (\beta/\alpha) U` terms from `eq23`
   (`stob_line275_counterexample`, `stob_line276_counterexample`,
   `stob_coeff_comparison_repaired`).
-/

public section

namespace Papers.arxiv_2609_06932

open Filter Topology

/-! ### 1. PDE Specializations, Traveling-Wave Reduction, and Factorizations -/

section TravelingWaveAndFactorizations

/-- Specialization of the STOB PDE (`eq22`, `CommutativeFactorizationTheory1.tex:267`) at
`α = 0` to the Burgers equation $u_t + \beta(2u u_x + u_{xx}) = 0$ (within the `IsSTOBSolOn`
regularity class). -/
theorem isSTOBSolOn_zero_alpha_iff_burgers (β : ℝ) (D_set : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    IsSTOBSolOn 0 β D_set u ↔
      (let u_t : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u (p.1, s)) p.2
       let u_x : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u (y, p.2)) p.1
       let u_xx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u_x (y, p.2)) p.1
       ∀ p ∈ D_set,
         DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2 ∧
         DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ u_x (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ u_xx (y, p.2)) p.1 ∧
         u_t p + β * (2 * u p * u_x p + u_xx p) = 0) := by
  simp only [isSTOBSolOn_iff, zero_mul, add_zero]

/-- Specialization of the STOB PDE (`eq22`, `CommutativeFactorizationTheory1.tex:267`) at
`β = 0` to the Sharma–Tasso–Olver (STO) equation
$u_t + \alpha(3 u_x^2 + 3 u^2 u_x + 3 u u_{xx} + u_{xxx}) = 0$. -/
theorem isSTOBSolOn_zero_beta_eq_sto (α : ℝ) (D_set : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    IsSTOBSolOn α 0 D_set u =
      (let u_t : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u (p.1, s)) p.2
       let u_x : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u (y, p.2)) p.1
       let u_xx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u_x (y, p.2)) p.1
       let u_xxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u_xx (y, p.2)) p.1
       ∀ p ∈ D_set,
         DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2 ∧
         DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ u_x (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ u_xx (y, p.2)) p.1 ∧
         u_t p + α * (3 * u_x p ^ 2 + 3 * u p ^ 2 * u_x p + 3 * u p * u_xx p + u_xxx p) = 0) := by
  simp only [isSTOBSolOn_def, zero_mul, add_zero]

/-- **Traveling-wave reduction (`eq23` → `eq22`)**: if `α ≠ 0`, `S` is open, and `U` solves the
Liénard ODE `U'' + (3U + β/α) U' + U(U^2 + (β/α)U - v/α) = 0` on `S`, then the traveling wave
`u(x, t) = U(x - v * t)` solves the STOB PDE `IsSTOBSolOn` on `{p | p.1 - v * p.2 ∈ S}`. -/
theorem isSTOBSolOn_travelingWave_of_isLienardSolOn {α β v : ℝ} {S : Set ℝ} {U : ℝ → ℝ}
    (hα : α ≠ 0) (hS : IsOpen S)
    (hU : ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α)
      (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U) :
    IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) := by
  rw [ODE.isLienardSolOn_iff] at hU
  rcases hU with ⟨U', hU, hU'⟩
  let U'' : ℝ → ℝ := fun z ↦ -((3 * U z + β / α) * U' z + U z * (U z ^ 2 + β / α * U z - v / α))
  let U''' : ℝ → ℝ := fun z ↦
    -((3 * U' z) * U' z + (3 * U z + β / α) * U'' z +
      U' z * (U z ^ 2 + β / α * U z - v / α) + U z * (2 * U z * U' z + β / α * U' z))
  have hU_der : ∀ z ∈ S, HasDerivAt U (U' z) z := fun z hz ↦
    (hU z hz).hasDerivAt (hS.mem_nhds hz)
  have hU'_der : ∀ z ∈ S, HasDerivAt U' (U'' z) z := fun z hz ↦
    (hU' z hz).hasDerivAt (hS.mem_nhds hz)
  have hU''_der : ∀ z ∈ S, HasDerivAt U'' (U''' z) z := by
    intro z hz
    have hdU := hU_der z hz
    have hdU' := hU'_der z hz
    have h1 := ((hdU.const_mul 3).add_const (β / α)).fun_mul hdU'
    have h2 := hdU.fun_mul (((hdU.fun_pow 2).fun_add (hdU.const_mul (β / α))).sub_const (v / α))
    refine (h1.fun_add h2).fun_neg.congr_deriv ?_
    dsimp only [U''']
    ring
  rw [isSTOBSolOn_iff]
  dsimp only
  rintro ⟨x, t⟩ hp
  change x - v * t ∈ S at hp
  have hut : HasDerivAt (fun s ↦ U (x - v * s)) (-v * U' (x - v * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ x - v * s) (-v) t := by
      simpa using ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul v))
    refine ((hU_der (x - v * t) hp).comp t hlin).congr_deriv ?_
    ring
  have hux_at : ∀ y : ℝ, y - v * t ∈ S →
      HasDerivAt (fun y' ↦ U (y' - v * t)) (U' (y - v * t)) y := by
    intro y hy
    have hlin : HasDerivAt (fun y' : ℝ ↦ y' - v * t) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (v * t)
    refine ((hU_der (y - v * t) hy).comp y hlin).congr_deriv ?_
    ring
  have hnhds : {y : ℝ | y - v * t ∈ S} ∈ 𝓝 x :=
    (hS.preimage (continuous_id.sub continuous_const)).mem_nhds hp
  have hux_eq : (fun y ↦ deriv (fun y' ↦ U (y' - v * t)) y) =ᶠ[𝓝 x]
      (fun y ↦ U' (y - v * t)) :=
    Filter.Eventually.mono hnhds fun y hy ↦ (hux_at y hy).deriv
  have huxx_at : ∀ y : ℝ, y - v * t ∈ S →
      HasDerivAt (fun y' ↦ deriv (fun y'' ↦ U (y'' - v * t)) y') (U'' (y - v * t)) y := by
    intro y hy
    have hnhds_y : {y' : ℝ | y' - v * t ∈ S} ∈ 𝓝 y :=
      (hS.preimage (continuous_id.sub continuous_const)).mem_nhds hy
    have heq_y : (fun y' ↦ deriv (fun y'' ↦ U (y'' - v * t)) y') =ᶠ[𝓝 y]
        (fun y' ↦ U' (y' - v * t)) :=
      Filter.Eventually.mono hnhds_y fun y' hy' ↦ (hux_at y' hy').deriv
    have hlin : HasDerivAt (fun y' : ℝ ↦ y' - v * t) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (v * t)
    refine (((hU'_der (y - v * t) hy).comp y hlin).congr_of_eventuallyEq heq_y).congr_deriv ?_
    ring
  have huxx_eq : (fun y ↦ deriv (fun y' ↦ deriv (fun y'' ↦ U (y'' - v * t)) y') y) =ᶠ[𝓝 x]
      (fun y ↦ U'' (y - v * t)) :=
    Filter.Eventually.mono hnhds fun y hy ↦ (huxx_at y hy).deriv
  have huxxx : HasDerivAt
      (fun y ↦ deriv (fun y' ↦ deriv (fun y'' ↦ U (y'' - v * t)) y') y)
      (U''' (x - v * t)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ y - v * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (v * t)
    refine (((hU''_der (x - v * t) hp).comp x hlin).congr_of_eventuallyEq huxx_eq).congr_deriv ?_
    ring
  refine ⟨hut.differentiableAt, (hux_at x hp).differentiableAt,
    (huxx_at x hp).differentiableAt, huxxx.differentiableAt, ?_⟩
  rw [hut.deriv, (hux_at x hp).deriv, (huxx_at x hp).deriv, huxxx.deriv]
  dsimp only [U''', U'']
  field_simp [hα]
  ring

/-- **First-integral derivative identity (`eq22` → `(eq23)'`)**: for any traveling-wave STOB
solution `u(x, t) = U(x - v * t)` on `{p | p.1 - v * p.2 ∈ S}` with `α ≠ 0`, the derivative
along `z ∈ S` of the `eq23` residual vanishes identically. -/
theorem stob_travelingWave_firstIntegral {α β v : ℝ} {S : Set ℝ} {U : ℝ → ℝ}
    (hα : α ≠ 0)
    (hu : IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2))) :
    ∀ z ∈ S, HasDerivAt
      (fun s ↦ deriv (deriv U) s + (3 * U s + β / α) * deriv U s +
        U s * (U s ^ 2 + β / α * U s - v / α)) 0 z := by
  rw [isSTOBSolOn_iff] at hu
  dsimp only at hu
  intro z hz
  have hz0 : (z, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} := by simpa using hz
  rcases hu (z, 0) hz0 with ⟨_, hU_diff, hU'_diff, hU''_diff, hpde⟩
  dsimp only at hU_diff hU'_diff hU''_diff hpde
  simp only [mul_zero, sub_zero] at hU_diff hU'_diff hU''_diff hpde
  have ht_der : HasDerivAt (fun s : ℝ ↦ U (z - v * s)) (-v * deriv U z) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ z - v * s) (-v) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) z).fun_sub ((hasDerivAt_id 0).const_mul v))
    have hU_at : HasDerivAt U (deriv U (z - v * 0)) (z - v * 0) := by
      simpa only [mul_zero, sub_zero] using hU_diff.hasDerivAt
    refine (hU_at.comp (0 : ℝ) hlin).congr_deriv ?_
    simp [mul_comm]
  rw [ht_der.deriv] at hpde
  have hder : HasDerivAt
      (fun s ↦ deriv (deriv U) s + (3 * U s + β / α) * deriv U s +
        U s * (U s ^ 2 + β / α * U s - v / α))
      (deriv (deriv (deriv U)) z +
        ((3 * deriv U z) * deriv U z + (3 * U z + β / α) * deriv (deriv U) z) +
        (deriv U z * (U z ^ 2 + β / α * U z - v / α) +
          U z * (2 * U z * deriv U z + β / α * deriv U z))) z := by
    have h1 := ((hU_diff.hasDerivAt.const_mul 3).add_const (β / α)).fun_mul hU'_diff.hasDerivAt
    have h2 := hU_diff.hasDerivAt.fun_mul
      (((hU_diff.hasDerivAt.fun_pow 2).fun_add (hU_diff.hasDerivAt.const_mul (β / α))).sub_const
        (v / α))
    exact ((hU''_diff.hasDerivAt.fun_add h1).fun_add h2).congr_deriv (by ring)
  refine hder.congr_deriv ?_
  have hpde' :
      -v * deriv U z +
        α * (3 * deriv U z ^ 2 + 3 * U z ^ 2 * deriv U z +
          3 * U z * deriv (deriv U) z + deriv (deriv (deriv U)) z) +
        β * (2 * U z * deriv U z + deriv (deriv U) z) = 0 := hpde
  calc
    deriv (deriv (deriv U)) z +
        ((3 * deriv U z) * deriv U z + (3 * U z + β / α) * deriv (deriv U) z) +
        (deriv U z * (U z ^ 2 + β / α * U z - v / α) +
          U z * (2 * U z * deriv U z + β / α * deriv U z))
        = (-v * deriv U z +
            α * (3 * deriv U z ^ 2 + 3 * U z ^ 2 * deriv U z +
              3 * U z * deriv (deriv U) z + deriv (deriv (deriv U)) z) +
            β * (2 * U z * deriv U z + deriv (deriv U) z)) / α := by
      field_simp [hα]
      ring
    _ = 0 := by rw [hpde', zero_div]

/-- First commutative factorization (`eq24a`) equivalence with the STOB Liénard ODE (`eq23`). -/
theorem stob_eq24a_iff_eq23 (α β v : ℝ) (S : Set ℝ) (U : ℝ → ℝ) :
    IsExtendedFactoredODEOn (fun u₀ ↦ -u₀) 0 (β / α) (v / α) 0 0 S U ↔
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α)
        (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U := by
  rw [isExtendedFactoredODEOn_iff, ODE.isLienardSolOn_iff]
  constructor <;> rintro ⟨U', hU, hU'⟩ <;> refine ⟨U', hU, fun z hz ↦ ?_⟩
  · have hmul := (hU z hz).fun_mul (hU z hz)
    refine (((hU' z hz).2.fun_sub hmul).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
    · ring
    · ring
    · ring
  · refine ⟨Or.inl rfl, ?_⟩
    have hmul := (hU z hz).fun_mul (hU z hz)
    refine (((hU' z hz).fun_add hmul).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
    · ring
    · ring
    · ring

/-- Second (symmetric) commutative factorization (`eq24b`) equivalence with `eq23`. -/
theorem stob_eq24b_iff_eq23 (α β v : ℝ) (S : Set ℝ) (U : ℝ → ℝ) :
    IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0
        ((β / (2 * α)) ^ 2 + v / α) 0 0 S U ↔
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α)
        (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U := by
  have h2B : 2 * (β / (2 * α)) = β / α := by
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  rw [isExtendedFactoredODEOn_iff, ODE.isLienardSolOn_iff]
  constructor <;> rintro ⟨U', hU, hU'⟩ <;> refine ⟨U', hU, fun z hz ↦ ?_⟩
  · have hlin : HasDerivWithinAt (fun s ↦ (U s + β / (2 * α)) * U s)
        (U' z * U z + (U z + β / (2 * α)) * U' z) S z :=
      ((hU z hz).add_const (β / (2 * α))).fun_mul (hU z hz)
    refine (((hU' z hz).2.fun_sub hlin).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
    · ring
    · ring
    · rw [← h2B]
      ring
  · refine ⟨Or.inl rfl, ?_⟩
    have hlin : HasDerivWithinAt (fun s ↦ (U s + β / (2 * α)) * U s)
        (U' z * U z + (U z + β / (2 * α)) * U' z) S z :=
      ((hU z hz).add_const (β / (2 * α))).fun_mul (hU z hz)
    refine (((hU' z hz).fun_add hlin).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
    · ring
    · ring
    · rw [← h2B]
      ring

/-- **Bernoulli–Riccati reduction (`eq24c`)**: if `w` solves `w' = C₀ - w^2` on `S` with
`C₀ = (β / (2 * α)) ^ 2 + v / α` and `U` solves `U' = (-U - β / (2 * α) + w) * U` on `S`, then
`U` solves `eq24b`, `eq23`, and (when `α ≠ 0` and `S` is open) `IsSTOBSolOn`. -/
theorem stob_of_bernoulli_eq24c {α β v : ℝ} {w U : ℝ → ℝ} {S : Set ℝ}
    (hα : α ≠ 0) (hS : IsOpen S)
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ (β / (2 * α)) ^ 2 + v / α) 0 (fun _ ↦ -1) w S)
    (hU : ∀ z ∈ S, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S z) :
    IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0
        ((β / (2 * α)) ^ 2 + v / α) 0 0 S U ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α)
        (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U ∧
      IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) := by
  have hw' : ODE.IsRiccatiSolOn (fun _ ↦ (β / (2 * α)) ^ 2 + v / α)
      (fun _ ↦ 0 - 2 * (0 : ℝ)) (fun _ ↦ (0 : ℝ) - 1) w S :=
    hw.congr (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ rfl)
  have hext : IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0
      ((β / (2 * α)) ^ 2 + v / α) 0 0 S U :=
    isExtendedFactoredODEOn_of_isRiccatiSolOn (c₁ := 0) (by ring) hw'
      fun z hz ↦ ⟨Or.inl rfl, by simpa only [add_zero] using hU z hz⟩
  have hlien := (stob_eq24b_iff_eq23 α β v S U).mp hext
  exact ⟨hext, hlien, isSTOBSolOn_travelingWave_of_isLienardSolOn hα hS hlien⟩

/-- **Quotient-to-Bernoulli bridge (`eq24c`)**: if `U = N / D` on an open set `S` with `D ≠ 0`,
`w` solves `w' = ((β/(2α))^2 + v/α) - w^2` on `S`, and `N' * D - N * D' = (w - β/(2α)) * N * D -
N^2` everywhere on `S`, then `U` solves `eq24c`, `eq24b`, `eq23`, and `IsSTOBSolOn`. -/
theorem stob_of_quotient_eq24c {α β v : ℝ} {w N N' D D' U : ℝ → ℝ} {S : Set ℝ}
    (hα : α ≠ 0) (hS : IsOpen S)
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ (β / (2 * α)) ^ 2 + v / α) 0 (fun _ ↦ -1) w S)
    (hU_eq : ∀ z ∈ S, U z = N z / D z)
    (hD_ne : ∀ z ∈ S, D z ≠ 0)
    (hN : ∀ z ∈ S, HasDerivWithinAt N (N' z) S z)
    (hD : ∀ z ∈ S, HasDerivWithinAt D (D' z) S z)
    (hid : ∀ z ∈ S, N' z * D z - N z * D' z = (w z - β / (2 * α)) * N z * D z - N z ^ 2) :
    (∀ z ∈ S, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S z) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ - β / (2 * α)) 0 0
          ((β / (2 * α)) ^ 2 + v / α) 0 0 S U ∧
        ODE.IsLienardSolOn (fun u₀ ↦ 3 * u₀ + β / α)
          (fun u₀ ↦ u₀ * (u₀ ^ 2 + β / α * u₀ - v / α)) S U ∧
        IsSTOBSolOn α β {p : ℝ × ℝ | p.1 - v * p.2 ∈ S} (fun p ↦ U (p.1 - v * p.2)) := by
  have hU_der : ∀ z ∈ S, HasDerivWithinAt U ((-U z - β / (2 * α) + w z) * U z) S z := by
    intro z hz
    have hDz : D z ≠ 0 := hD_ne z hz
    have hq := ((hN z hz).fun_div (hD z hz) hDz).congr (fun s hs ↦ hU_eq s hs) (hU_eq z hz)
    refine hq.congr_deriv ?_
    rw [hU_eq z hz, hid z hz]
    field_simp [hDz]
    ring
  have hmain := stob_of_bernoulli_eq24c hα hS hw hU_der
  exact ⟨hU_der, hmain.1, hmain.2.1, hmain.2.2⟩

/-- Counterexample to the literal coefficient-comparison equation at line 275 of
`CommutativeFactorizationTheory1.tex` (which prints `-(a₁ - b₁)` instead of `+(a₁ - b₁)`). -/
theorem stob_line275_counterexample :
    let φ₁ : ℝ → ℝ := fun u₀ ↦ -u₀
    let φ₁' : ℝ → ℝ := fun _ ↦ -1
    let α : ℝ := 1
    let β : ℝ := 2
    let a₁ : ℝ := 0
    let b₁ : ℝ := β / α
    let u₀ : ℝ := 1
    2 * φ₁ u₀ + u₀ * φ₁' u₀ - (a₁ - b₁) ≠ -3 * u₀ - β / α := by
  norm_num

/-- Counterexample to the literal coefficient-comparison equation at line 276 of
`CommutativeFactorizationTheory1.tex` (which omits `U^2 + (β/α) U` from `eq23`). -/
theorem stob_line276_counterexample :
    let φ₁ : ℝ → ℝ := fun u₀ ↦ -u₀
    let α : ℝ := 1
    let β : ℝ := 2
    let v : ℝ := 1
    let a₁ : ℝ := 0
    let b₁ : ℝ := β / α
    let C₀ : ℝ := v / α
    let u₀ : ℝ := 1
    φ₁ u₀ ^ 2 + (a₁ - b₁) * φ₁ u₀ - a₁ * b₁ - C₀ ≠ -v / α := by
  norm_num

/-- Sharp repaired coefficient-comparison identities matching `IsExtendedFactoredODEOn` to `eq23`,
verified for both parameterizations (`eq24a` and `eq24b`). -/
theorem stob_coeff_comparison_repaired (α β v u₀ : ℝ) :
    (let φ₁ : ℝ → ℝ := fun y ↦ -y
     let φ₁' : ℝ → ℝ := fun _ ↦ -1
     let a₁ : ℝ := 0
     let b₁ : ℝ := β / α
     let C₀ : ℝ := v / α
     2 * φ₁ u₀ + u₀ * φ₁' u₀ + (a₁ - b₁) = -3 * u₀ - β / α ∧
       φ₁ u₀ ^ 2 + (a₁ - b₁) * φ₁ u₀ - a₁ * b₁ - C₀ = u₀ ^ 2 + β / α * u₀ - v / α) ∧
    (let φ₁ : ℝ → ℝ := fun y ↦ -y - β / (2 * α)
     let φ₁' : ℝ → ℝ := fun _ ↦ -1
     let a₁ : ℝ := 0
     let b₁ : ℝ := 0
     let C₀ : ℝ := (β / (2 * α)) ^ 2 + v / α
     2 * φ₁ u₀ + u₀ * φ₁' u₀ + (a₁ - b₁) = -3 * u₀ - β / α ∧
       φ₁ u₀ ^ 2 + (a₁ - b₁) * φ₁ u₀ - a₁ * b₁ - C₀ = u₀ ^ 2 + β / α * u₀ - v / α) := by
  have h2B : 2 * (β / (2 * α)) = β / α := by
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  refine ⟨⟨by ring, by ring⟩, ⟨?_, ?_⟩⟩
  · dsimp only
    linarith [h2B]
  · dsimp only
    calc
      (-u₀ - β / (2 * α)) ^ 2 + (0 - 0) * (-u₀ - β / (2 * α)) - 0 * 0 -
          ((β / (2 * α)) ^ 2 + v / α)
          = u₀ ^ 2 + (2 * (β / (2 * α))) * u₀ - v / α := by ring
      _ = u₀ ^ 2 + β / α * u₀ - v / α := by rw [h2B]

end TravelingWaveAndFactorizations

end Papers.arxiv_2609_06932
