module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Hyperbolic,
   Trigonometric and Periodic Solutions of Local and Nonlocal Fokas-Lennels Equations",
   arXiv:2609.29019 (v1), https://arxiv.org/abs/2609.29019. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2609_29019.Defs
public import Papers.arxiv_2609_29019.HalfPowerSolutions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Formalization Notes Counterexamples and Joint PDE Non-Vacuity Witnesses (`arXiv:2609.29019v1`)

Formalizes concrete, compiling counterexamples demonstrating why 19 equations printed in
`esfle2.tex` fail as stated on their intended parameter domains,
together with 3 explicit joint intended-domain witnesses proving that `IsLocalFLESolution` and
`IsNonlocalFLESolution` are non-vacuously satisfied by genuine traveling-wave solutions from:

* Avinash Khare and Avadh Saxena, *"Hyperbolic, Trigonometric and Periodic Solutions of Local and
  Nonlocal Fokas-Lennels Equations"*, `arXiv:2609.29019v1` (2026).

## Main declarations

* `Papers.arxiv_2609_29019.erratum_sec3_sol17_non_solution`,
  `Papers.arxiv_2609_29019.erratum_sec3_sol18_non_solution`: refutations of the spurious
  `√(1 + cn)` and `√(1 + dn)` ansätze in Eqs. (`\ref{4.1}`)–(`\ref{4.4}`).
* `Papers.arxiv_2609_29019.erratum_sec3_sol8_non_quintic`,
  `Papers.arxiv_2609_29019.erratum_sec3_sol15_non_quintic`,
  `Papers.arxiv_2609_29019.erratum_sec3_sol16_non_quintic`: refutations of the cubic-degree
  ansätze printed as quintic solutions in Eqs. (`\ref{3.1}`)–(`\ref{3.2}`) and
  (`\ref{3.15}`)–(`\ref{3.18}`).
* `Papers.arxiv_2609_29019.erratum_sec2_sol4_c3_coeff`,
  `Papers.arxiv_2609_29019.erratum_sec3_sol6_coeffs`,
  `Papers.arxiv_2609_29019.erratum_sec3_sol10_c3`,
  `Papers.arxiv_2609_29019.erratum_sec3_sol12_c1`,
  `Papers.arxiv_2609_29019.erratum_sec3_sol19_c2`,
  `Papers.arxiv_2609_29019.erratum_sec3_sol31_c1`,
  `Papers.arxiv_2609_29019.erratum_sec3_sol33_c1`,
  `Papers.arxiv_2609_29019.erratum_sec3_sol34_coeffs`,
  `Papers.arxiv_2609_29019.erratum_sec5_sol4_coeffs`,
  `Papers.arxiv_2609_29019.erratum_appA_sol1_B`,
  `Papers.arxiv_2609_29019.erratum_appAI_sol25_c1`,
  `Papers.arxiv_2609_29019.erratum_appAI_sol28_c1`,
  `Papers.arxiv_2609_29019.erratum_appAI_sol29_c3`,
  `Papers.arxiv_2609_29019.erratum_appAI_sol36_c1`: refutations of coefficient typos across
  Sections 2.1, 3, 5.1, Appendix A, and Appendix AI.
* `Papers.arxiv_2609_29019.nonvacuity_localFLE_nonzeroA_sol7`,
  `Papers.arxiv_2609_29019.nonvacuity_localFLE_zeroA_sol13`,
  `Papers.arxiv_2609_29019.nonvacuity_nonlocalFLE_odd_sol2`: joint intended-domain witnesses
  showing `IsLocalFLESolution` (for both `A ≠ 0` and `A = 0`) and `IsNonlocalFLESolution` hold
  with nonzero parameters.
-/

public section

namespace Papers.arxiv_2609_29019

/-! ### Private Second-Derivative Pointwise Extraction Helpers -/

private theorem eq_of_isPhi6ODESolution_at {c₁ c₂ c₃ c₄ y d₂ : ℝ} {ϕ ϕ' : ℝ → ℝ}
    (h : IsPhi6ODESolution c₁ c₂ c₃ c₄ ϕ)
    (h1 : ∀ t : ℝ, HasDerivAt ϕ (ϕ' t) t) (h2 : HasDerivAt ϕ' d₂ y) :
    d₂ = c₁ * ϕ y ^ 5 + c₂ * ϕ y ^ 3 + c₃ * ϕ y + c₄ * (ϕ y ^ 3)⁻¹ := by
  rcases h with ⟨g₁, g₂, hg₁, hg₂, heq⟩
  have hfg : g₁ = ϕ' := funext fun t ↦ (hg₁ t).unique (h1 t)
  subst hfg
  rw [← (hg₂ y).unique h2]
  exact heq y

private theorem eq_of_isPhi6ZeroAODESolution_nhds {c₁ c₂ c₃ y d₂ : ℝ} {ϕ ϕ' : ℝ → ℝ}
    (h : IsPhi6ZeroAODESolution c₁ c₂ c₃ ϕ)
    (h1 : ∀ᶠ t in nhds y, HasDerivAt ϕ (ϕ' t) t) (h2 : HasDerivAt ϕ' d₂ y) :
    d₂ = c₁ * ϕ y ^ 5 + c₂ * ϕ y ^ 3 + c₃ * ϕ y := by
  rcases h with ⟨g₁, g₂, hg₁, hg₂, heq⟩
  have hfg : g₁ =ᶠ[nhds y] ϕ' := h1.mono fun t ht ↦ (hg₁ t).unique ht
  have hg₂' : HasDerivAt ϕ' (g₂ y) y := (hg₂ y).congr_of_eventuallyEq hfg.symm
  rw [← hg₂'.unique h2]
  exact heq y

private theorem eq_of_isPhi6ZeroAODESolution_at {c₁ c₂ c₃ y d₂ : ℝ} {ϕ ϕ' : ℝ → ℝ}
    (h : IsPhi6ZeroAODESolution c₁ c₂ c₃ ϕ)
    (h1 : ∀ t : ℝ, HasDerivAt ϕ (ϕ' t) t) (h2 : HasDerivAt ϕ' d₂ y) :
    d₂ = c₁ * ϕ y ^ 5 + c₂ * ϕ y ^ 3 + c₃ * ϕ y :=
  eq_of_isPhi6ZeroAODESolution_nhds h (Filter.Eventually.of_forall h1) h2

private theorem eq_of_isGenPhiZeroAODESolution_at {n c₁ c₂ c₃ y d₂ : ℝ} {ϕ ϕ' : ℝ → ℝ}
    (h : IsGenPhiZeroAODESolution n c₁ c₂ c₃ ϕ)
    (h1 : ∀ t : ℝ, HasDerivAt ϕ (ϕ' t) t) (h2 : HasDerivAt ϕ' d₂ y) :
    d₂ = c₁ * ϕ y ^ (4 * n + 1) + c₂ * ϕ y ^ (2 * n + 1) + c₃ * ϕ y := by
  rcases h with ⟨g₁, g₂, hg₁, hg₂, heq⟩
  have hfg : g₁ = ϕ' := funext fun t ↦ (hg₁ t).unique (h1 t)
  subst hfg
  rw [← (hg₂ y).unique h2]
  exact heq y

private theorem eq_of_isCubicPhiODESolution_at {c₁ c₂ c₃ y d₂ : ℝ} {ϕ ϕ' : ℝ → ℝ}
    (h : IsCubicPhiODESolution c₁ c₂ c₃ ϕ)
    (h1 : ∀ t : ℝ, HasDerivAt ϕ (ϕ' t) t) (h2 : HasDerivAt ϕ' d₂ y) :
    d₂ = c₁ * ϕ y ^ 3 + c₂ * ϕ y ^ 2 + c₃ * ϕ y := by
  rcases h with ⟨g₁, g₂, hg₁, hg₂, heq⟩
  have hfg : g₁ = ϕ' := funext fun t ↦ (hg₁ t).unique (h1 t)
  subst hfg
  rw [← (hg₂ y).unique h2]
  exact heq y

private theorem jSn_not_identically_zero (m : ℝ) : ¬ (∀ y : ℝ, jSn m y = 0) := by
  intro hall
  have h0 : HasDerivAt (jSn m) 0 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hall)
  have h1 : HasDerivAt (jSn m) 1 0 := by simpa using hasDerivAt_jSn m 0
  linarith [h0.unique h1]

private theorem hasDerivAt_tanh_zero : HasDerivAt Real.tanh 1 0 := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  refine ((Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0)
    (Real.cosh_pos 0).ne').congr_deriv ?_
  simp

private theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt2_pow4 : Real.sqrt 2 ^ 4 = 4 := by
  linear_combination (Real.sqrt 2 ^ 2 + 2) * sqrt2_sq

private theorem sqrt2_pow6 : Real.sqrt 2 ^ 6 = 8 := by
  linear_combination (Real.sqrt 2 ^ 4 + 2 * Real.sqrt 2 ^ 2 + 4) * sqrt2_sq

/-! ### Counterexamples 1–5: Structural Non-Solutions of the Quintic ODE (`\ref{2.1}`) -/

/-- Erratum 1 (`\ref{4.1}`–`\ref{4.2}`): for `m = 1 / 2, β = 1, A = 1`,
`ϕ(y) = √(1 + cn(y, 1/2))` fails the printed quintic ODE (`c₁ = -3/8, c₂ = -1, c₃ = -3/4`)
at `y = 0`, where `ϕ''(0) = -(√2 / 4)` while the RHS equals `-(17 * √2 / 4)`. -/
theorem erratum_sec3_sol17_non_solution :
    ¬ IsPhi6ZeroAODESolution (-3 / 8) (-1) (-3 / 4)
      (fun y ↦ Real.sqrt (1 + jCn (1 / 2) y)) := by
  intro h
  set R : ℝ → ℝ := fun t ↦ 1 + jCn (1 / 2) t
  set R' : ℝ → ℝ := fun t ↦ -jSn (1 / 2) t * jDn (1 / 2) t
  set ϕ' : ℝ → ℝ := fun t ↦ R' t / (2 * Real.sqrt (R t))
  have hR' : ∀ t : ℝ, HasDerivAt R (R' t) t := fun t ↦ (hasDerivAt_jCn (1 / 2) t).const_add 1
  have hR0 : 0 < R 0 := by simp [R]
  have hnhds : ∀ᶠ t in nhds (0 : ℝ), 0 < R t :=
    (hR' 0).continuousAt.eventually (Ioi_mem_nhds hR0)
  have h1 : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt (fun s ↦ Real.sqrt (R s)) (ϕ' t) t :=
    hnhds.mono fun t ht ↦ (hR' t).sqrt ht.ne'
  have hR''0 : HasDerivAt R' (-1) 0 := by
    have hd : HasDerivAt R'
        (-(jCn (1 / 2) 0 * jDn (1 / 2) 0) * jDn (1 / 2) 0 +
          -jSn (1 / 2) 0 * (-(1 / 2 : ℝ) * jSn (1 / 2) 0 * jCn (1 / 2) 0)) 0 :=
      ((hasDerivAt_jSn (1 / 2) 0).neg.mul (hasDerivAt_jDn (by norm_num) 0))
    refine hd.congr_deriv ?_
    simp
  have hs0 : Real.sqrt (R 0) ≠ 0 := (Real.sqrt_pos.mpr hR0).ne'
  have hden : HasDerivAt (fun t ↦ 2 * Real.sqrt (R t)) (2 * (R' 0 / (2 * Real.sqrt (R 0)))) 0 :=
    ((hR' 0).sqrt hR0.ne').const_mul 2
  have h2 : HasDerivAt ϕ' (-(Real.sqrt 2 / 4)) 0 := by
    refine (hR''0.div hden (mul_ne_zero two_ne_zero hs0)).congr_deriv ?_
    have hR0_val : R 0 = 2 := by simp [R]; norm_num
    have hR'0_val : R' 0 = 0 := by simp [R']
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hR0_val, hR'0_val]
    field_simp [hs2_ne]
    rw [sqrt2_pow4, sqrt2_sq]
    ring
  have heq := eq_of_isPhi6ZeroAODESolution_nhds h h1 h2
  have hϕ0 : Real.sqrt (R 0) = Real.sqrt 2 := by simp [R]; norm_num
  rw [hϕ0] at heq
  have hmul := congrArg (· * Real.sqrt 2) heq
  ring_nf at hmul
  simp only [sqrt2_pow6, sqrt2_pow4, sqrt2_sq] at hmul
  linarith

/-- Erratum 2 (`\ref{4.3}`–`\ref{4.4}`): for `m = 1 / 2, β = 1, A = 1`,
`ϕ(y) = √(1 + dn(y, 1/2))` fails the printed quintic ODE (`c₁ = -3/4, c₂ = -2, c₃ = -9/8`)
at `y = 0`, where `ϕ''(0) = -(√2 / 8)` while the RHS equals `-(65 * √2 / 8)`. -/
theorem erratum_sec3_sol18_non_solution :
    ¬ IsPhi6ZeroAODESolution (-3 / 4) (-2) (-9 / 8)
      (fun y ↦ Real.sqrt (1 + jDn (1 / 2) y)) := by
  intro h
  set R : ℝ → ℝ := fun t ↦ 1 + jDn (1 / 2) t
  set R' : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * jSn (1 / 2) t * jCn (1 / 2) t
  set ϕ' : ℝ → ℝ := fun t ↦ R' t / (2 * Real.sqrt (R t))
  have hR_pos : ∀ t : ℝ, 0 < R t := fun t ↦ by
    have hd := jDn_pos_of_mem_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) t
    dsimp [R]; linarith
  have hR' : ∀ t : ℝ, HasDerivAt R (R' t) t := fun t ↦
    (hasDerivAt_jDn (by norm_num) t).const_add 1
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sqrt (R s)) (ϕ' t) t := fun t ↦
    (hR' t).sqrt (hR_pos t).ne'
  have hR''0 : HasDerivAt R' (-1 / 2) 0 := by
    have hd := (((hasDerivAt_jSn (1 / 2) 0).const_mul (-(1 / 2 : ℝ))).mul
      (hasDerivAt_jCn (1 / 2) 0))
    refine hd.congr_deriv ?_
    simp; norm_num
  have hs0 : Real.sqrt (R 0) ≠ 0 := (Real.sqrt_pos.mpr (hR_pos 0)).ne'
  have hden : HasDerivAt (fun t ↦ 2 * Real.sqrt (R t)) (2 * (R' 0 / (2 * Real.sqrt (R 0)))) 0 :=
    ((hR' 0).sqrt (hR_pos 0).ne').const_mul 2
  have h2 : HasDerivAt ϕ' (-(Real.sqrt 2 / 8)) 0 := by
    refine (hR''0.div hden (mul_ne_zero two_ne_zero hs0)).congr_deriv ?_
    have hR0_val : R 0 = 2 := by simp [R]; norm_num
    have hR'0_val : R' 0 = 0 := by simp [R']
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hR0_val, hR'0_val]
    field_simp [hs2_ne]
    rw [sqrt2_pow4, sqrt2_sq]
    ring
  have heq := eq_of_isPhi6ZeroAODESolution_at h h1 h2
  have hϕ0 : Real.sqrt (R 0) = Real.sqrt 2 := by simp [R]; norm_num
  rw [hϕ0] at heq
  have hmul := congrArg (· * Real.sqrt 2) heq
  ring_nf at hmul
  simp only [sqrt2_pow6, sqrt2_pow4, sqrt2_sq] at hmul
  linarith

/-- Erratum 3 (`\ref{3.1}`–`\ref{3.2}`): for `B = 1, β = 1, A = 1`,
`ϕ(y) = (1 + cos^2 y)⁻¹` solves a cubic ODE rather than the printed quintic ODE
(`c₁ = -6, c₂ = 6, c₃ = -1`), failing at `y = 0` (`1 / 2 ≠ 1 / 16`). -/
theorem erratum_sec3_sol8_non_quintic :
    ¬ IsPhi6ZeroAODESolution (-6) 6 (-1) (fun y ↦ (1 + Real.cos y ^ 2)⁻¹) := by
  intro h
  set Q : ℝ → ℝ := fun t ↦ 1 + Real.cos t ^ 2
  set Q' : ℝ → ℝ := fun t ↦ -2 * Real.cos t * Real.sin t
  set ϕ' : ℝ → ℝ := fun t ↦ -(Q' t / Q t ^ 2)
  have hQ_ne : ∀ t : ℝ, Q t ≠ 0 := fun t ↦ by positivity
  have hQ' : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t ↦ by
    refine (((Real.hasDerivAt_cos t).pow 2).const_add 1).congr_deriv ?_
    dsimp [Q']; ring
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ (Q s)⁻¹) (ϕ' t) t := fun t ↦
    ((hQ' t).inv (hQ_ne t)).congr_deriv (by dsimp [ϕ']; ring)
  have hQ''0 : HasDerivAt Q' (-2) 0 := by
    have hd := (((Real.hasDerivAt_cos (0 : ℝ)).const_mul (-2)).mul (Real.hasDerivAt_sin 0))
    refine hd.congr_deriv ?_
    simp
  have h2 : HasDerivAt ϕ' (1 / 2) 0 := by
    have hden : HasDerivAt (fun t ↦ Q t ^ 2) (2 * Q 0 ^ 1 * Q' 0) 0 := (hQ' 0).pow 2
    refine (hQ''0.div hden (pow_ne_zero 2 (hQ_ne 0))).neg.congr_deriv ?_
    have hQ0 : Q 0 = 2 := by simp [Q]; norm_num
    have hQ'0 : Q' 0 = 0 := by simp [Q']
    rw [hQ0, hQ'0]
    norm_num
  have heq := eq_of_isPhi6ZeroAODESolution_at h h1 h2
  have hϕ0 : (Q 0)⁻¹ = 1 / 2 := by simp [Q]; norm_num
  rw [hϕ0] at heq
  norm_num at heq

/-- Erratum 4 (`\ref{3.15}`–`\ref{3.16}`): for `B = 1, A = 1`, `ϕ(y) = (1 + y^2)⁻¹`
solves a cubic ODE rather than the printed quintic ODE (`c₁ = -8, c₂ = 6, c₃ = 0`),
failing at `y = 2` (`22 / 125 ≠ 142 / 3125`). -/
theorem erratum_sec3_sol15_non_quintic :
    ¬ IsPhi6ZeroAODESolution (-8) 6 0 (fun y ↦ (1 + y ^ 2)⁻¹) := by
  intro h
  set Q : ℝ → ℝ := fun t ↦ 1 + t ^ 2
  set ϕ' : ℝ → ℝ := fun t ↦ -(2 * t / Q t ^ 2)
  have hQ_ne : ∀ t : ℝ, Q t ≠ 0 := fun t ↦ by positivity
  have hQ' : ∀ t : ℝ, HasDerivAt Q (2 * t) t := fun t ↦ by
    refine (((hasDerivAt_id t).pow 2).const_add 1).congr_deriv ?_
    simp
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ (Q s)⁻¹) (ϕ' t) t := fun t ↦
    ((hQ' t).inv (hQ_ne t)).congr_deriv (by dsimp [ϕ']; ring)
  have h2 : HasDerivAt ϕ' (22 / 125) 2 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).const_mul 2
    have hden : HasDerivAt (fun t ↦ Q t ^ 2) (2 * Q 2 ^ 1 * (2 * 2)) 2 := (hQ' 2).pow 2
    refine (hnum.div hden (pow_ne_zero 2 (hQ_ne 2))).neg.congr_deriv ?_
    have hQ2 : Q 2 = 5 := by simp [Q]; norm_num
    rw [hQ2]
    norm_num
  have heq := eq_of_isPhi6ZeroAODESolution_at h h1 h2
  have hϕ2 : (Q 2)⁻¹ = 1 / 5 := by simp [Q]; norm_num
  rw [hϕ2] at heq
  norm_num at heq

/-- Erratum 5 (`\ref{3.17}`–`\ref{3.18}`): for `B = 1, A = 1`, `ϕ(y) = y / (1 + y^2)`
solves a cubic ODE rather than the printed quintic ODE (`c₁ = -8, c₂ = 14, c₃ = -6`),
failing at `y = 1` (`-1 / 2 ≠ -3 / 2`). -/
theorem erratum_sec3_sol16_non_quintic :
    ¬ IsPhi6ZeroAODESolution (-8) 14 (-6) (fun y ↦ y / (1 + y ^ 2)) := by
  intro h
  set Q : ℝ → ℝ := fun t ↦ 1 + t ^ 2
  set ϕ' : ℝ → ℝ := fun t ↦ (1 - t ^ 2) / Q t ^ 2
  have hQ_ne : ∀ t : ℝ, Q t ≠ 0 := fun t ↦ by positivity
  have hQ' : ∀ t : ℝ, HasDerivAt Q (2 * t) t := fun t ↦ by
    refine (((hasDerivAt_id t).pow 2).const_add 1).congr_deriv ?_
    simp
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ s / Q s) (ϕ' t) t := fun t ↦ by
    refine ((hasDerivAt_id t).div (hQ' t) (hQ_ne t)).congr_deriv ?_
    dsimp [ϕ', Q]; ring
  have h2 : HasDerivAt ϕ' (-1 / 2) 1 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * 1) 1 := by
      refine (((hasDerivAt_id (1 : ℝ)).pow 2).const_sub 1).congr_deriv ?_
      simp
    have hden : HasDerivAt (fun t ↦ Q t ^ 2) (2 * Q 1 ^ 1 * (2 * 1)) 1 := (hQ' 1).pow 2
    refine (hnum.div hden (pow_ne_zero 2 (hQ_ne 1))).congr_deriv ?_
    have hQ1 : Q 1 = 2 := by simp [Q]; norm_num
    rw [hQ1]
    norm_num
  have heq := eq_of_isPhi6ZeroAODESolution_at h h1 h2
  have hϕ1 : (1 : ℝ) / Q 1 = 1 / 2 := by simp [Q]; norm_num
  rw [hϕ1] at heq
  norm_num at heq

/-! ### Counterexamples 6–19: Coefficient Typos in Sections 2, 3, 5, Appendix A, and Appendix AI -/

/-- Erratum 6 (`\ref{1.11}`): for `m = 1 / 2, β = 1, B = 2`, Eq. (`\ref{1.11}`) prints
`c₃ = -6` (omitting `m` in `6 * m * B^2`), failing for `ϕ(y) = (√(cn(y, 1/2) + 2))⁻¹` at `y = 0`. -/
theorem erratum_sec2_sol4_c3_coeff :
    ¬ IsPhi6ODESolution (-45 / 8) 8 (-6) (1 / 8)
      (fun y ↦ (Real.sqrt (jCn (1 / 2) y + 2))⁻¹) := by
  intro h
  set Q : ℝ → ℝ := fun t ↦ jCn (1 / 2) t + 2
  set Q' : ℝ → ℝ := fun t ↦ -jSn (1 / 2) t * jDn (1 / 2) t
  set ϕ' : ℝ → ℝ := fun t ↦ -(Q' t / (2 * Real.sqrt (Q t))) / Q t
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by
    have hc := (abs_le.mp (abs_jCn_le_one (1 / 2) t)).1
    dsimp [Q]; linarith
  have hQ' : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t ↦ (hasDerivAt_jCn (1 / 2) t).add_const 2
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ (Real.sqrt (Q s))⁻¹) (ϕ' t) t := fun t ↦ by
    have hs := (hQ' t).sqrt (hQ_pos t).ne'
    have hinv := hs.inv (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    refine hinv.congr_deriv ?_
    have hsq := Real.sq_sqrt (hQ_pos t).le
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    dsimp [ϕ']
    field_simp [hs0, (hQ_pos t).ne']
    rw [hsq]
  have hQ''0 : HasDerivAt Q' (-1) 0 := by
    have hd := ((hasDerivAt_jSn (1 / 2) 0).neg.mul (hasDerivAt_jDn (m := 1 / 2) (by norm_num) 0))
    refine hd.congr_deriv ?_
    simp
  have h2 : HasDerivAt ϕ' ((Real.sqrt 3)⁻¹ / 6) 0 := by
    have hS0 : Real.sqrt (Q 0) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos 0)).ne'
    have hden1 : HasDerivAt (fun t ↦ 2 * Real.sqrt (Q t)) (2 * (Q' 0 / (2 * Real.sqrt (Q 0)))) 0 :=
      ((hQ' 0).sqrt (hQ_pos 0).ne').const_mul 2
    have hq1 := (hQ''0.div hden1 (mul_ne_zero two_ne_zero hS0)).neg
    have hq2 := hq1.div (hQ' 0) (hQ_pos 0).ne'
    refine hq2.congr_deriv ?_
    have hQ0 : Q 0 = 3 := by simp [Q]; norm_num
    have hQ'0 : Q' 0 = 0 := by simp [Q']
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hQ0, hQ'0]
    field_simp [hs3]
    rw [hsq3]
    ring
  have heq := eq_of_isPhi6ODESolution_at h h1 h2
  have hϕ0 : (Real.sqrt (Q 0))⁻¹ = (Real.sqrt 3)⁻¹ := by simp [Q]; norm_num
  rw [hϕ0] at heq
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by linear_combination (Real.sqrt 3 ^ 2 + 3) * hsq3
  have hsq3_8 : Real.sqrt 3 ^ 8 = 81 := by linear_combination (Real.sqrt 3 ^ 4 + 9) * hsq3_4
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs3] at heq
  ring_nf at heq
  simp only [hsq3_8, hsq3_4, hsq3] at heq
  linarith

/-- Erratum 7 (`\ref{2.13}`): for `B = -9 / 16, β = 1, A = 1`, Eq. (`\ref{2.13}`) prints
`c₃ = -25/7, c₂ = 34/7, c₁ = -27/16`, failing for `ϕ(y) = sinh y / √(-9/16 + cosh^2 y)`
at `y = log 2` (`-1239 / 1024 ≠ -230715 / 114688`). -/
theorem erratum_sec3_sol6_coeffs :
    ¬ IsPhi6ZeroAODESolution (-27 / 16) (34 / 7) (-25 / 7)
      (fun y ↦ Real.sinh y / Real.sqrt (-9 / 16 + Real.cosh y ^ 2)) := by
  intro h
  set Q : ℝ → ℝ := fun t ↦ -9 / 16 + Real.cosh t ^ 2
  set Q' : ℝ → ℝ := fun t ↦ 2 * Real.cosh t * Real.sinh t
  set ϕ' : ℝ → ℝ := fun t ↦
    (Real.cosh t * Real.sqrt (Q t) - Real.sinh t * (Q' t / (2 * Real.sqrt (Q t)))) / Q t
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by
    have hc := Real.one_le_cosh t
    dsimp [Q]; nlinarith
  have hQ' : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t ↦ by
    refine (((Real.hasDerivAt_cosh t).pow 2).const_add (-9 / 16)).congr_deriv ?_
    dsimp [Q']; ring
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sinh s / Real.sqrt (Q s)) (ϕ' t) t := fun t ↦ by
    have hs := (hQ' t).sqrt (hQ_pos t).ne'
    have hq := (Real.hasDerivAt_sinh t).div hs (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    refine hq.congr_deriv ?_
    have hsq := Real.sq_sqrt (hQ_pos t).le
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    dsimp [ϕ']
    field_simp [hs0, (hQ_pos t).ne']
    rw [hsq]
    ring
  have hch : Real.cosh (Real.log 2) = 5 / 4 := by
    rw [Real.cosh_log (by norm_num)]; norm_num
  have hsh : Real.sinh (Real.log 2) = 3 / 4 := by
    rw [Real.sinh_log (by norm_num)]; norm_num
  have hQ_log : Q (Real.log 2) = 1 := by dsimp [Q]; rw [hch]; norm_num
  have hS_log : Real.sqrt (Q (Real.log 2)) = 1 := by rw [hQ_log, Real.sqrt_one]
  have hQ'_log : Q' (Real.log 2) = 15 / 8 := by dsimp [Q']; rw [hch, hsh]; norm_num
  have hQ''_log : HasDerivAt Q' (17 / 4) (Real.log 2) := by
    have hd := (((Real.hasDerivAt_cosh (Real.log 2)).const_mul 2).mul
      (Real.hasDerivAt_sinh (Real.log 2)))
    refine hd.congr_deriv ?_
    rw [hch, hsh]; norm_num
  have h2 : HasDerivAt ϕ' (-1239 / 1024) (Real.log 2) := by
    have hS0 : Real.sqrt (Q (Real.log 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (hQ_pos (Real.log 2))).ne'
    have hS' : HasDerivAt (fun t ↦ Real.sqrt (Q t))
        (Q' (Real.log 2) / (2 * Real.sqrt (Q (Real.log 2)))) (Real.log 2) :=
      (hQ' (Real.log 2)).sqrt (hQ_pos (Real.log 2)).ne'
    have h2S : HasDerivAt (fun t ↦ 2 * Real.sqrt (Q t))
        (2 * (Q' (Real.log 2) / (2 * Real.sqrt (Q (Real.log 2))))) (Real.log 2) :=
      hS'.const_mul 2
    have hdivQ : HasDerivAt (fun t ↦ Q' t / (2 * Real.sqrt (Q t)))
        ((17 / 4 * (2 * Real.sqrt (Q (Real.log 2))) -
          Q' (Real.log 2) * (2 * (Q' (Real.log 2) / (2 * Real.sqrt (Q (Real.log 2)))))) /
          (2 * Real.sqrt (Q (Real.log 2))) ^ 2) (Real.log 2) :=
      HasDerivAt.div (x := Real.log 2) hQ''_log h2S (mul_ne_zero two_ne_zero hS0)
    have hnum : HasDerivAt
        (fun t ↦ Real.cosh t * Real.sqrt (Q t) - Real.sinh t * (Q' t / (2 * Real.sqrt (Q t))))
        (Real.sinh (Real.log 2) * Real.sqrt (Q (Real.log 2)) +
          Real.cosh (Real.log 2) * (Q' (Real.log 2) / (2 * Real.sqrt (Q (Real.log 2)))) -
          (Real.cosh (Real.log 2) * (Q' (Real.log 2) / (2 * Real.sqrt (Q (Real.log 2)))) +
            Real.sinh (Real.log 2) *
              ((17 / 4 * (2 * Real.sqrt (Q (Real.log 2))) -
                Q' (Real.log 2) * (2 * (Q' (Real.log 2) / (2 * Real.sqrt (Q (Real.log 2)))))) /
                (2 * Real.sqrt (Q (Real.log 2))) ^ 2))) (Real.log 2) :=
      (((Real.hasDerivAt_cosh (Real.log 2)).mul hS').sub
        ((Real.hasDerivAt_sinh (Real.log 2)).mul hdivQ)).congr_deriv (by ring)
    refine (hnum.div (hQ' (Real.log 2)) (hQ_pos (Real.log 2)).ne').congr_deriv ?_
    rw [hS_log, hQ_log, hQ'_log, hch, hsh]
    norm_num
  have heq := eq_of_isPhi6ZeroAODESolution_at h h1 h2
  have hϕ_log : Real.sinh (Real.log 2) / Real.sqrt (Q (Real.log 2)) = 3 / 4 := by
    rw [hsh, hS_log]; norm_num
  rw [hϕ_log] at heq
  norm_num at heq

/-- Erratum 8 (`\ref{3.6}`): for `B = 2, β = 1, A = 1`, Eq. (`\ref{3.6}`) prints
`c₃ = -1/4` (wrong sign on `5 - B`), failing for `ϕ(y) = √((1 - cos y) / (2 + cos y))`
at `y = π / 2` (`3 * √2 / 32 ≠ -5 * √2 / 32`). -/
theorem erratum_sec3_sol10_c3 :
    ¬ IsPhi6ZeroAODESolution (-1 / 4) 0 (-1 / 4)
      (fun y ↦ Real.sqrt ((1 - Real.cos y) / (2 + Real.cos y))) := by
  intro h
  set R : ℝ → ℝ := fun t ↦ (1 - Real.cos t) / (2 + Real.cos t)
  set R' : ℝ → ℝ := fun t ↦ 3 * Real.sin t / (2 + Real.cos t) ^ 2
  set ϕ' : ℝ → ℝ := fun t ↦ R' t / (2 * Real.sqrt (R t))
  have hy0 : R (Real.pi / 2) = 1 / 2 := by simp [R]
  have hR' : ∀ t : ℝ, HasDerivAt R (R' t) t := fun t ↦ by
    have hnum : HasDerivAt (fun s ↦ 1 - Real.cos s) (Real.sin t) t := by
      simpa using (Real.hasDerivAt_cos t).const_sub 1
    have hden : HasDerivAt (fun s ↦ 2 + Real.cos s) (-Real.sin t) t :=
      (Real.hasDerivAt_cos t).const_add 2
    have hQ : 2 + Real.cos t ≠ 0 := by have := Real.neg_one_le_cos t; linarith
    refine (hnum.div hden hQ).congr_deriv ?_
    dsimp [R']; field_simp [hQ]; ring
  have hnhds : ∀ᶠ t in nhds (Real.pi / 2), 0 < R t :=
    (hR' (Real.pi / 2)).continuousAt.eventually (Ioi_mem_nhds (by linarith [hy0]))
  have h1 : ∀ᶠ t in nhds (Real.pi / 2), HasDerivAt (fun s ↦ Real.sqrt (R s)) (ϕ' t) t :=
    hnhds.mono fun t ht ↦ (hR' t).sqrt ht.ne'
  have hR''0 : HasDerivAt R' (3 / 4) (Real.pi / 2) := by
    have hQ : 2 + Real.cos (Real.pi / 2) ≠ 0 := by simp
    have hnum : HasDerivAt (fun t ↦ 3 * Real.sin t) (3 * Real.cos (Real.pi / 2)) (Real.pi / 2) :=
      (Real.hasDerivAt_sin (Real.pi / 2)).const_mul 3
    have hden : HasDerivAt (fun t ↦ (2 + Real.cos t) ^ 2)
        (2 * (2 + Real.cos (Real.pi / 2)) ^ 1 * (-Real.sin (Real.pi / 2))) (Real.pi / 2) :=
      ((Real.hasDerivAt_cos (Real.pi / 2)).const_add 2).pow 2
    refine (hnum.div hden (pow_ne_zero 2 hQ)).congr_deriv ?_
    simp; norm_num
  have h2 : HasDerivAt ϕ' (3 * Real.sqrt 2 / 32) (Real.pi / 2) := by
    have hR0_pos : 0 < R (Real.pi / 2) := by linarith [hy0]
    have hS0 : Real.sqrt (R (Real.pi / 2)) ≠ 0 := (Real.sqrt_pos.mpr hR0_pos).ne'
    have hden : HasDerivAt (fun t ↦ 2 * Real.sqrt (R t))
        (2 * (R' (Real.pi / 2) / (2 * Real.sqrt (R (Real.pi / 2))))) (Real.pi / 2) :=
      ((hR' (Real.pi / 2)).sqrt hR0_pos.ne').const_mul 2
    refine (hR''0.div hden (mul_ne_zero two_ne_zero hS0)).congr_deriv ?_
    have hR'0 : R' (Real.pi / 2) = 3 / 4 := by simp [R']; norm_num
    have hS_val : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs2]
      rw [sqrt2_sq]
    rw [hy0, hR'0, hS_val]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]
    rw [sqrt2_pow4, sqrt2_sq]
    ring
  have heq := eq_of_isPhi6ZeroAODESolution_nhds h h1 h2
  have hϕ_val : Real.sqrt (R (Real.pi / 2)) = Real.sqrt 2 / 2 := by
    rw [hy0, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]
    rw [sqrt2_sq]
  rw [hϕ_val] at heq
  have hmul := congrArg (· * Real.sqrt 2) heq
  ring_nf at hmul
  simp only [sqrt2_pow6, sqrt2_sq] at hmul
  linarith

/-- Erratum 9 (`\ref{3.10}`): for `B = 2, β = 1, A = 1`, Eq. (`\ref{3.10}`) prints
`c₁ = -2` (missing factor `B` in `-3 B^2 (B - 1) β^2`), failing for
`ϕ(y) = sin y / √(1 + 2 cos^2 y)` at `y = π / 2` (`-3 ≠ -1`). -/
theorem erratum_sec3_sol12_c1 :
    ¬ IsPhi6ZeroAODESolution (-2) 0 1
      (fun y ↦ Real.sin y / Real.sqrt (1 + 2 * Real.cos y ^ 2)) := by
  intro h
  set Q : ℝ → ℝ := fun t ↦ 1 + 2 * Real.cos t ^ 2
  set Q' : ℝ → ℝ := fun t ↦ -4 * Real.cos t * Real.sin t
  set ϕ' : ℝ → ℝ := fun t ↦
    (Real.cos t * Real.sqrt (Q t) - Real.sin t * (Q' t / (2 * Real.sqrt (Q t)))) / Q t
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by dsimp [Q]; positivity
  have hQ' : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t ↦ by
    refine ((((Real.hasDerivAt_cos t).pow 2).const_mul 2).const_add 1).congr_deriv ?_
    dsimp [Q']; ring
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin s / Real.sqrt (Q s)) (ϕ' t) t := fun t ↦ by
    have hs := (hQ' t).sqrt (hQ_pos t).ne'
    have hq := (Real.hasDerivAt_sin t).div hs (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    refine hq.congr_deriv ?_
    have hsq := Real.sq_sqrt (hQ_pos t).le
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    dsimp [ϕ']
    field_simp [hs0, (hQ_pos t).ne']
    rw [hsq]
    ring
  have hQ''0 : HasDerivAt Q' 4 (Real.pi / 2) := by
    have hd := (((Real.hasDerivAt_cos (Real.pi / 2)).const_mul (-4)).mul
      (Real.hasDerivAt_sin (Real.pi / 2)))
    refine hd.congr_deriv ?_
    simp
  have h2 : HasDerivAt ϕ' (-3) (Real.pi / 2) := by
    have hS0 : Real.sqrt (Q (Real.pi / 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (hQ_pos (Real.pi / 2))).ne'
    have hS' : HasDerivAt (fun t ↦ Real.sqrt (Q t))
        (Q' (Real.pi / 2) / (2 * Real.sqrt (Q (Real.pi / 2)))) (Real.pi / 2) :=
      (hQ' (Real.pi / 2)).sqrt (hQ_pos (Real.pi / 2)).ne'
    have h2S : HasDerivAt (fun t ↦ 2 * Real.sqrt (Q t))
        (2 * (Q' (Real.pi / 2) / (2 * Real.sqrt (Q (Real.pi / 2))))) (Real.pi / 2) :=
      hS'.const_mul 2
    have hdivQ : HasDerivAt (fun t ↦ Q' t / (2 * Real.sqrt (Q t)))
        ((4 * (2 * Real.sqrt (Q (Real.pi / 2))) -
          Q' (Real.pi / 2) * (2 * (Q' (Real.pi / 2) / (2 * Real.sqrt (Q (Real.pi / 2)))))) /
          (2 * Real.sqrt (Q (Real.pi / 2))) ^ 2) (Real.pi / 2) :=
      HasDerivAt.div (x := Real.pi / 2) hQ''0 h2S (mul_ne_zero two_ne_zero hS0)
    have hnum : HasDerivAt
        (fun t ↦ Real.cos t * Real.sqrt (Q t) - Real.sin t * (Q' t / (2 * Real.sqrt (Q t))))
        (-Real.sin (Real.pi / 2) * Real.sqrt (Q (Real.pi / 2)) +
          Real.cos (Real.pi / 2) * (Q' (Real.pi / 2) / (2 * Real.sqrt (Q (Real.pi / 2)))) -
          (Real.cos (Real.pi / 2) * (Q' (Real.pi / 2) / (2 * Real.sqrt (Q (Real.pi / 2)))) +
            Real.sin (Real.pi / 2) *
              ((4 * (2 * Real.sqrt (Q (Real.pi / 2))) -
                Q' (Real.pi / 2) * (2 * (Q' (Real.pi / 2) / (2 * Real.sqrt (Q (Real.pi / 2)))))) /
                (2 * Real.sqrt (Q (Real.pi / 2))) ^ 2))) (Real.pi / 2) :=
      (((Real.hasDerivAt_cos (Real.pi / 2)).mul hS').sub
        ((Real.hasDerivAt_sin (Real.pi / 2)).mul hdivQ)).congr_deriv (by ring)
    refine (hnum.div (hQ' (Real.pi / 2)) (hQ_pos (Real.pi / 2)).ne').congr_deriv ?_
    have hQ_val : Q (Real.pi / 2) = 1 := by simp [Q]
    have hS_val : Real.sqrt (Q (Real.pi / 2)) = 1 := by rw [hQ_val, Real.sqrt_one]
    have hQ'_val : Q' (Real.pi / 2) = 0 := by simp [Q']
    change _ = (-3 : ℝ)
    rw [hS_val, hQ_val, hQ'_val]
    simp; norm_num
  have heq := eq_of_isPhi6ZeroAODESolution_at h h1 h2
  have hϕ_val : Real.sin (Real.pi / 2) / Real.sqrt (Q (Real.pi / 2)) = 1 := by simp [Q]
  rw [hϕ_val] at heq
  norm_num at heq

/-- Erratum 10 (`\ref{4.6}`): for `m = 3 / 4, β = 1, A = 1`, Eq. (`\ref{4.6}`) prints
`c₂ A^2 = -2 √(1 - m) β^2 = -1` (wrong sign on `c₂`), failing for
`ϕ(y) = √(dn(y, 3/4) + √(1/4))` at `y = 0`. -/
theorem erratum_sec3_sol19_c2 :
    ¬ IsPhi6ZeroAODESolution (-3 / 4) (-1) (-1 / 16)
      (fun y ↦ Real.sqrt (jDn (3 / 4) y + Real.sqrt (1 - 3 / 4))) := by
  intro h
  set R : ℝ → ℝ := fun t ↦ jDn (3 / 4) t + Real.sqrt (1 - 3 / 4)
  set R' : ℝ → ℝ := fun t ↦ -(3 / 4 : ℝ) * jSn (3 / 4) t * jCn (3 / 4) t
  set ϕ' : ℝ → ℝ := fun t ↦ R' t / (2 * Real.sqrt (R t))
  have hr : Real.sqrt (1 - 3 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR_pos : ∀ t : ℝ, 0 < R t := fun t ↦ by
    have hd := jDn_pos_of_mem_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) t
    dsimp [R]; linarith [hr]
  have hR' : ∀ t : ℝ, HasDerivAt R (R' t) t := fun t ↦
    (hasDerivAt_jDn (by norm_num) t).add_const _
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sqrt (R s)) (ϕ' t) t := fun t ↦
    (hR' t).sqrt (hR_pos t).ne'
  have hR''0 : HasDerivAt R' (-3 / 4) 0 := by
    have hd := (((hasDerivAt_jSn (3 / 4) 0).const_mul (-(3 / 4 : ℝ))).mul
      (hasDerivAt_jCn (3 / 4) 0))
    refine hd.congr_deriv ?_
    simp; norm_num
  have hR0 : R 0 = 3 / 2 := by dsimp [R]; rw [jDn_zero, hr]; norm_num
  have hs0 : Real.sqrt (R 0) ≠ 0 := (Real.sqrt_pos.mpr (hR_pos 0)).ne'
  have h2 : HasDerivAt ϕ' (-3 / (8 * Real.sqrt (3 / 2))) 0 := by
    have hden : HasDerivAt (fun t ↦ 2 * Real.sqrt (R t)) (2 * (R' 0 / (2 * Real.sqrt (R 0)))) 0 :=
      ((hR' 0).sqrt (hR_pos 0).ne').const_mul 2
    refine (hR''0.div hden (mul_ne_zero two_ne_zero hs0)).congr_deriv ?_
    have hR'0 : R' 0 = 0 := by simp [R']
    have hsq : Real.sqrt (3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hs32 : Real.sqrt (3 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hR0, hR'0]
    field_simp [hs32]
    linarith [hsq]
  have heq := eq_of_isPhi6ZeroAODESolution_at h h1 h2
  change _ =
    -3 / 4 * Real.sqrt (R 0) ^ 5 + -1 * Real.sqrt (R 0) ^ 3 + -1 / 16 * Real.sqrt (R 0) at heq
  rw [hR0] at heq
  have hs32 : Real.sqrt (3 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt (3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hsq4 : Real.sqrt (3 / 2 : ℝ) ^ 4 = 9 / 4 := by
    linear_combination (Real.sqrt (3 / 2 : ℝ) ^ 2 + 3 / 2) * hsq
  have hsq6 : Real.sqrt (3 / 2 : ℝ) ^ 6 = 27 / 8 := by
    linear_combination (Real.sqrt (3 / 2 : ℝ) ^ 4 + (3 / 2) * Real.sqrt (3 / 2 : ℝ) ^ 2 +
      9 / 4) * hsq
  have hmul := congrArg (· * Real.sqrt (3 / 2)) heq
  ring_nf at hmul
  rw [mul_inv_cancel₀ hs32] at hmul
  simp only [hsq6, hsq] at hmul
  linarith

/-- Erratum 11 (`\ref{4.30}`): for `m = 1 / 2, B = 3, β = 1, A = 1` (`B > 1 / (1 - m) = 2`),
Eq. (`\ref{4.30}`) prints `c₁ = -9 / 2` (omitting `(B + 1)` on the LHS), whereas the true
quintic coefficient is `c₁ = -9 / 4`. -/
theorem erratum_sec3_sol31_c1 :
    ¬ IsPhi6ZeroAODESolution (-9 / 2) (-1 / 2) (3 / 4)
      (fun y ↦ jSn (1 / 2) y / Real.sqrt (1 + 3 * jCn (1 / 2) y ^ 2)) := by
  intro hbad
  have hgood : IsPhi6ZeroAODESolution (-9 / 4) (-1 / 2) (3 / 4)
      (fun y ↦ jSn (1 / 2) y / Real.sqrt (1 + 3 * jCn (1 / 2) y ^ 2)) := by
    have hQ : ∀ y : ℝ, 0 < 1 + 3 * jCn (1 / 2) y ^ 2 := fun y ↦ by positivity
    have hraw := isPhi6ZeroAODESolution_of_mul_sqrt_div
      (c₁ := -9 / 4) (c₂ := -1 / 2) (c₃ := 3 / 4) (A := 1) hQ
      (fun y ↦ hasDerivAt_jSn (1 / 2) y)
      (fun y ↦ (hasDerivAt_jCn (1 / 2) y).mul (hasDerivAt_jDn (m := 1 / 2) (by norm_num) y))
      (fun y ↦ by
        refine ((((hasDerivAt_jCn (1 / 2) y).pow 2).const_mul 3).const_add 1).congr_deriv ?_
        dsimp only [Pi.mul_apply]; ring)
      (fun y ↦ ((hasDerivAt_jSn (1 / 2) y).const_mul (-6)).mul
        ((hasDerivAt_jCn (1 / 2) y).mul (hasDerivAt_jDn (m := 1 / 2) (by norm_num) y)))
      (fun y ↦ by
        have hsc := jSn_sq_add_jCn_sq (1 / 2) y
        have hsd := jDn_sq_add_mul_jSn_sq (m := 1 / 2) (by norm_num) y
        simp only [Pi.mul_apply]
        set s := jSn (1 / 2) y
        set c := jCn (1 / 2) y
        set d := jDn (1 / 2) y
        ring_nf
        have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination hsc
        have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by linear_combination (c ^ 2 + 1 - s ^ 2) * hc2
        have hc6 : c ^ 6 = (1 - s ^ 2) ^ 3 := by
          linear_combination (c ^ 4 + c ^ 2 * (1 - s ^ 2) + (1 - s ^ 2) ^ 2) * hc2
        have hd2 : d ^ 2 = 1 - (1 / 2 : ℝ) * s ^ 2 := by linear_combination hsd
        simp only [hc6, hc4, hc2, hd2]
        ring)
    have heqfn :
        (fun y ↦ 1 * jSn (1 / 2) y / Real.sqrt (1 + 3 * jCn (1 / 2) y ^ 2)) =
          (fun y ↦ jSn (1 / 2) y / Real.sqrt (1 + 3 * jCn (1 / 2) y ^ 2)) :=
      funext fun y ↦ by simp
    rwa [heqfn] at hraw
  rcases hbad with ⟨g₁, g₂, hg₁, hg₂, heq1⟩
  rcases hgood with ⟨f₁, f₂, hf₁, hf₂, heq2⟩
  have h1 : g₁ = f₁ := funext fun y ↦ (hg₁ y).unique (hf₁ y)
  subst h1
  have h2 : g₂ = f₂ := funext fun y ↦ (hg₂ y).unique (hf₂ y)
  subst h2
  refine jSn_not_identically_zero (1 / 2) fun y ↦ ?_
  have hy := (heq1 y).symm.trans (heq2 y)
  have hpow : (jSn (1 / 2) y / Real.sqrt (1 + 3 * jCn (1 / 2) y ^ 2)) ^ 5 = 0 := by linarith
  have hdiv0 : jSn (1 / 2) y / Real.sqrt (1 + 3 * jCn (1 / 2) y ^ 2) = 0 := by
    by_contra hne
    exact pow_ne_zero 5 hne hpow
  have hden0 : Real.sqrt (1 + 3 * jCn (1 / 2) y ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  exact (div_eq_zero_iff.mp hdiv0).resolve_right hden0

/-- Erratum 12 (`\ref{4.34}`): for `m = 1 / 2, B = 2, β = 1, A = 1` (`B > m / (1 - m) = 1`),
Eq. (`\ref{4.34}`) prints `c₁ = -116` (omitting `(1 + B)` on the RHS), failing for
`ϕ(y) = dn(y, 1/2) / √(1 + 2 cn^2(y, 1/2))` at `y = 0`. -/
theorem erratum_sec3_sol33_c1 :
    ¬ IsPhi6ZeroAODESolution (-116) 26 (-9 / 2)
      (fun y ↦ jDn (1 / 2) y / Real.sqrt (1 + 2 * jCn (1 / 2) y ^ 2)) := by
  intro h
  set Q : ℝ → ℝ := fun t ↦ 1 + 2 * jCn (1 / 2) t ^ 2
  set Q' : ℝ → ℝ := fun t ↦ -4 * jSn (1 / 2) t * jCn (1 / 2) t * jDn (1 / 2) t
  set ϕ' : ℝ → ℝ := fun t ↦
    (-(1 / 2 : ℝ) * jSn (1 / 2) t * jCn (1 / 2) t * Real.sqrt (Q t) -
      jDn (1 / 2) t * (Q' t / (2 * Real.sqrt (Q t)))) / Q t
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by dsimp [Q]; positivity
  have hQ' : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t ↦ by
    refine ((((hasDerivAt_jCn (1 / 2) t).pow 2).const_mul 2).const_add 1).congr_deriv ?_
    dsimp [Q']; ring
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ jDn (1 / 2) s / Real.sqrt (Q s)) (ϕ' t) t := fun t ↦ by
    have hs := (hQ' t).sqrt (hQ_pos t).ne'
    have hq := HasDerivAt.div (x := t)
      (hasDerivAt_jDn (m := 1 / 2) (by norm_num) t) hs (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    refine hq.congr_deriv ?_
    have hsq := Real.sq_sqrt (hQ_pos t).le
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    dsimp [ϕ']
    field_simp [hs0, (hQ_pos t).ne']
    rw [hsq]
    ring
  have hN''0 : HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * jSn (1 / 2) t * jCn (1 / 2) t) (-1 / 2) 0 := by
    have hd := (((hasDerivAt_jSn (1 / 2) 0).const_mul (-(1 / 2 : ℝ))).mul
      (hasDerivAt_jCn (1 / 2) 0))
    refine hd.congr_deriv ?_
    simp; norm_num
  have hQ''0 : HasDerivAt Q' (-4) 0 := by
    have hd := (((hasDerivAt_jSn (1 / 2) 0).const_mul (-4)).mul
      (hasDerivAt_jCn (1 / 2) 0)).mul (hasDerivAt_jDn (m := 1 / 2) (by norm_num) 0)
    refine hd.congr_deriv ?_
    simp
  have h2 : HasDerivAt ϕ' ((Real.sqrt 3)⁻¹ / 6) 0 := by
    have hS0 : Real.sqrt (Q 0) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos 0)).ne'
    have hS' : HasDerivAt (fun t ↦ Real.sqrt (Q t)) (Q' 0 / (2 * Real.sqrt (Q 0))) 0 :=
      (hQ' 0).sqrt (hQ_pos 0).ne'
    have h2S : HasDerivAt (fun t ↦ 2 * Real.sqrt (Q t))
        (2 * (Q' 0 / (2 * Real.sqrt (Q 0)))) 0 := hS'.const_mul 2
    have hnum : HasDerivAt
        (fun t ↦ -(1 / 2 : ℝ) * jSn (1 / 2) t * jCn (1 / 2) t * Real.sqrt (Q t) -
          jDn (1 / 2) t * (Q' t / (2 * Real.sqrt (Q t))))
        ((-1 / 2) * Real.sqrt (Q 0) +
          -(1 / 2 : ℝ) * jSn (1 / 2) 0 * jCn (1 / 2) 0 * (Q' 0 / (2 * Real.sqrt (Q 0))) -
          (-(1 / 2 : ℝ) * jSn (1 / 2) 0 * jCn (1 / 2) 0 * (Q' 0 / (2 * Real.sqrt (Q 0))) +
            jDn (1 / 2) 0 * ((-4 * (2 * Real.sqrt (Q 0)) -
              Q' 0 * (2 * (Q' 0 / (2 * Real.sqrt (Q 0))))) / (2 * Real.sqrt (Q 0)) ^ 2))) 0 :=
      (hN''0.mul hS').sub
        ((hasDerivAt_jDn (m := 1 / 2) (by norm_num) 0).mul
          (hQ''0.div h2S (mul_ne_zero two_ne_zero hS0)))
    refine (hnum.div (hQ' 0) (hQ_pos 0).ne').congr_deriv ?_
    have hQ0 : Q 0 = 3 := by simp [Q]; norm_num
    have hQ'0 : Q' 0 = 0 := by simp [Q']
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hQ0, hQ'0]
    simp; field_simp [hs3]; norm_num
  have heq := eq_of_isPhi6ZeroAODESolution_at h h1 h2
  have hϕ0 : jDn (1 / 2) 0 / Real.sqrt (Q 0) = (Real.sqrt 3)⁻¹ := by simp [Q]; norm_num
  rw [hϕ0] at heq
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by linear_combination (Real.sqrt 3 ^ 2 + 3) * hsq3
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs3] at heq
  ring_nf at heq
  simp only [hsq3_4, hsq3] at heq
  linarith

/-- Erratum 13 (`\ref{4.36}`): for `m = 1 / 2, B = -1 / 2, β = 1, A = 1`, Eq. (`\ref{4.36}`)
prints `c₃ = -3, c₂ = 6, c₁ = -13 / 4`, failing for `ϕ(y) = (√(1 - (1/2) cn^2(y, 1/2)))⁻¹`
at `y = 0`. -/
theorem erratum_sec3_sol34_coeffs :
    ¬ IsPhi6ZeroAODESolution (-13 / 4) 6 (-3)
      (fun y ↦ (Real.sqrt (1 + (-1 / 2) * jCn (1 / 2) y ^ 2))⁻¹) := by
  intro h
  set Q : ℝ → ℝ := fun t ↦ 1 + (-1 / 2) * jCn (1 / 2) t ^ 2
  set Q' : ℝ → ℝ := fun t ↦ jSn (1 / 2) t * jCn (1 / 2) t * jDn (1 / 2) t
  set ϕ' : ℝ → ℝ := fun t ↦ -(Q' t / (2 * Real.sqrt (Q t))) / Q t
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by
    have hc : jCn (1 / 2) t ^ 2 ≤ 1 := by
      have := jSn_sq_add_jCn_sq (1 / 2) t
      nlinarith [sq_nonneg (jSn (1 / 2) t)]
    dsimp [Q]; linarith
  have hQ' : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t ↦ by
    refine ((((hasDerivAt_jCn (1 / 2) t).pow 2).const_mul (-1 / 2)).const_add 1).congr_deriv ?_
    dsimp [Q']; ring
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ (Real.sqrt (Q s))⁻¹) (ϕ' t) t := fun t ↦ by
    have hs := (hQ' t).sqrt (hQ_pos t).ne'
    have hinv := hs.inv (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    refine hinv.congr_deriv ?_
    have hsq := Real.sq_sqrt (hQ_pos t).le
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    dsimp [ϕ']
    field_simp [hs0, (hQ_pos t).ne']
    rw [hsq]
  have hQ''0 : HasDerivAt Q' 1 0 := by
    have hd := ((hasDerivAt_jSn (1 / 2) 0).mul (hasDerivAt_jCn (1 / 2) 0)).mul
      (hasDerivAt_jDn (m := 1 / 2) (by norm_num) 0)
    refine hd.congr_deriv ?_
    simp
  have h2 : HasDerivAt ϕ' (-(Real.sqrt (1 / 2))⁻¹) 0 := by
    have hS0 : Real.sqrt (Q 0) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos 0)).ne'
    have hden1 : HasDerivAt (fun t ↦ 2 * Real.sqrt (Q t)) (2 * (Q' 0 / (2 * Real.sqrt (Q 0)))) 0 :=
      ((hQ' 0).sqrt (hQ_pos 0).ne').const_mul 2
    have hdivQ := HasDerivAt.div (x := 0) hQ''0 hden1 (mul_ne_zero two_ne_zero hS0)
    have hq2 := hdivQ.neg.div (hQ' 0) (hQ_pos 0).ne'
    refine hq2.congr_deriv ?_
    have hQ0 : Q 0 = 1 / 2 := by simp [Q]; norm_num
    have hQ'0 : Q' 0 = 0 := by simp [Q']
    have hs : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hQ0, hQ'0]
    field_simp [hs]
    ring
  have heq := eq_of_isPhi6ZeroAODESolution_at h h1 h2
  have hϕ0 : (Real.sqrt (Q 0))⁻¹ = (Real.sqrt (1 / 2))⁻¹ := by simp [Q]; norm_num
  rw [hϕ0] at heq
  have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hsq4 : Real.sqrt (1 / 2 : ℝ) ^ 4 = 1 / 4 := by
    linear_combination (Real.sqrt (1 / 2 : ℝ) ^ 2 + 1 / 2) * hsq
  have hs : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs] at heq
  ring_nf at heq
  simp only [hsq4, hsq] at heq
  linarith

/-- Erratum 14 (`\ref{6.17}`): for `n = 1, B = 2, A = 1`, Eq. (`\ref{6.17}`) prints
`c₁ A^{4n} = -(B n + n + 1) / n^2 = -4` instead of `-(2 n + 1) B / n^2 = -6`, failing for
`ϕ(y) = (2 + y^2) ^ (-1 / 2)` at `y = 0`. -/
theorem erratum_sec5_sol4_coeffs :
    ¬ IsGenPhiZeroAODESolution 1 (-4) 2 0 (fun y ↦ (2 + y ^ 2) ^ (-(1 / 2 : ℝ))) := by
  intro h
  set Q : ℝ → ℝ := fun t ↦ 2 + t ^ 2
  set ϕ' : ℝ → ℝ := fun t ↦ -t * (Q t) ^ (-(3 / 2 : ℝ))
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by dsimp [Q]; positivity
  have hQ' : ∀ t : ℝ, HasDerivAt Q (2 * t) t := fun t ↦ by
    refine (((hasDerivAt_id t).pow 2).const_add 2).congr_deriv ?_
    simp
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ (Q s) ^ (-(1 / 2 : ℝ))) (ϕ' t) t := fun t ↦ by
    have hp := (hQ' t).rpow_const (Or.inl (hQ_pos t).ne') (p := -(1 / 2 : ℝ))
    refine hp.congr_deriv ?_
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; dsimp [ϕ']; ring
  have h2 : HasDerivAt ϕ' (-(2 : ℝ) ^ (-(3 / 2 : ℝ))) 0 := by
    have hp := (hQ' (0 : ℝ)).rpow_const (Or.inl (hQ_pos 0).ne') (p := -(3 / 2 : ℝ))
    have hm := (hasDerivAt_id (0 : ℝ)).neg.mul hp
    refine hm.congr_deriv ?_
    have hQ0 : Q 0 = 2 := by simp [Q]
    rw [hQ0]; simp
  have heq := eq_of_isGenPhiZeroAODESolution_at h h1 h2
  norm_num at heq
  have hpow5 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (5 : ℕ) = (2 : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hpow3 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 : ℕ) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [hpow5, hpow3] at heq
  have hrel : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 2 * (2 : ℝ) ^ (-(5 / 2 : ℝ)) := by
    have hmul := Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (-(5 / 2 : ℝ))
    norm_num at hmul
    exact hmul
  have hpos : 0 < (2 : ℝ) ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- Erratum 15 (`\ref{A4}`): for `A = 1, B = 1, β = 1, c₁ = -1, c₂ = -3, c₃ = -2`,
`ϕ(y) = 1 + sech y` fails the printed cubic ODE at `y = 0` (`-1 ≠ -24`). -/
theorem erratum_appA_sol1_B :
    ¬ IsCubicPhiODESolution (-1) (-3) (-2) (fun y ↦ 1 + sech y) := by
  intro h
  set ϕ' : ℝ → ℝ := fun t ↦ -Real.tanh t * sech t
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ 1 + sech s) (ϕ' t) t := fun t ↦
    (hasDerivAt_sech t).const_add 1
  have h2 : HasDerivAt ϕ' (-1) 0 := by
    have hd := (hasDerivAt_tanh_zero.neg.mul (hasDerivAt_sech 0))
    refine hd.congr_deriv ?_
    simp
  have heq := eq_of_isCubicPhiODESolution_at h h1 h2
  norm_num at heq

/-- Erratum 16 (`\ref{A81}`): for `A = 1, β = 1, c₁ = -1, c₃ = 1`, `ϕ(y) = sech y`
fails the printed symmetric cubic ODE (`c₁ A^2 = -β^2`) at `y = 0` (`-1 ≠ 0`). -/
theorem erratum_appAI_sol25_c1 :
    ¬ IsSymmetricCubicODESolution (-1) 1 sech := by
  rw [← isCubicPhiODESolution_zero_iff]
  intro h
  set ϕ' : ℝ → ℝ := fun t ↦ -Real.tanh t * sech t
  have h2 : HasDerivAt ϕ' (-1) 0 := by
    have hd := (hasDerivAt_tanh_zero.neg.mul (hasDerivAt_sech 0))
    refine hd.congr_deriv ?_
    simp
  have heq := eq_of_isCubicPhiODESolution_at h hasDerivAt_sech h2
  simp at heq

/-- Erratum 17 (`\ref{A87}`): for `m = 1 / 2, A = 1, β = 1, c₁ = -2, c₃ = 0`, `ϕ(y) = cn(y, 1/2)`
fails the printed symmetric cubic ODE (`c₁ A^2 = -2 β^2`) at `y = 0` (`-1 ≠ -2`). -/
theorem erratum_appAI_sol28_c1 :
    ¬ IsSymmetricCubicODESolution (-2) 0 (jCn (1 / 2)) := by
  rw [← isCubicPhiODESolution_zero_iff]
  intro h
  set ϕ' : ℝ → ℝ := fun t ↦ -jSn (1 / 2) t * jDn (1 / 2) t
  have h2 : HasDerivAt ϕ' (-1) 0 := by
    have hd := ((hasDerivAt_jSn (1 / 2) 0).neg.mul (hasDerivAt_jDn (m := 1 / 2) (by norm_num) 0))
    refine hd.congr_deriv ?_
    simp
  have heq := eq_of_isCubicPhiODESolution_at h (fun y ↦ hasDerivAt_jCn (1 / 2) y) h2
  simp at heq

/-- Erratum 18 (`\ref{A89}`): for `m = 1 / 4, A = 1, B = 1, β = 1, c₁ = -1 / 2, c₃ = -5 / 8`,
`ϕ(y) = dn(y, 1/4) + √(1/4) cn(y, 1/4)` fails the printed symmetric cubic ODE
(`c₃ = -(1 + m) β^2 / 2`) at `y = 0` (`-3 / 4 ≠ -21 / 8`). -/
theorem erratum_appAI_sol29_c3 :
    ¬ IsSymmetricCubicODESolution (-1 / 2) (-5 / 8)
      (fun y ↦ jDn (1 / 4) y + 1 * Real.sqrt (1 / 4) * jCn (1 / 4) y) := by
  rw [← isCubicPhiODESolution_zero_iff]
  intro h
  have hr : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set ϕ' : ℝ → ℝ := fun t ↦
    -(1 / 4 : ℝ) * jSn (1 / 4) t * jCn (1 / 4) t +
      (1 / 2 : ℝ) * (-jSn (1 / 4) t * jDn (1 / 4) t)
  have h1 : ∀ t : ℝ,
      HasDerivAt (fun s ↦ jDn (1 / 4) s + 1 * Real.sqrt (1 / 4) * jCn (1 / 4) s) (ϕ' t) t :=
    fun t ↦ by
      rw [hr]
      refine ((hasDerivAt_jDn (m := 1 / 4) (by norm_num) t).add
        ((hasDerivAt_jCn (1 / 4) t).const_mul (1 * (1 / 2 : ℝ)))).congr_deriv ?_
      dsimp [ϕ']; ring
  have h2 : HasDerivAt ϕ' (-3 / 4) 0 := by
    have hd1 := (((hasDerivAt_jSn (1 / 4) 0).const_mul (-(1 / 4 : ℝ))).mul
      (hasDerivAt_jCn (1 / 4) 0))
    have hd2 := (((hasDerivAt_jSn (1 / 4) 0).neg.mul
      (hasDerivAt_jDn (m := 1 / 4) (by norm_num) 0))).const_mul (1 / 2 : ℝ)
    refine (hd1.add hd2).congr_deriv ?_
    simp; norm_num
  have heq := eq_of_isCubicPhiODESolution_at h h1 h2
  rw [jDn_zero, jCn_zero, hr] at heq
  norm_num at heq

/-- Erratum 19 (`\ref{A103}`): for `m = 1 / 4, B = 1, A = 1, β = 1`, Eq. (`\ref{A103}`) prints
`c₁ A^2 = -8 √m β^2 = -4` instead of `-8 β^2 / √m = -16`, failing for
`ϕ(y) = √(1/4) sn(y, 1/4) / (1 + cn^2(y, 1/4))`. -/
theorem erratum_appAI_sol36_c1 :
    ¬ IsSymmetricCubicODESolution (-4) (7 / 4)
      (fun y ↦ 1 * Real.sqrt (1 / 4) * jSn (1 / 4) y / (1 + 1 * jCn (1 / 4) y ^ 2)) := by
  intro hbad
  have hr : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgood : IsSymmetricCubicODESolution (-16) (7 / 4)
      (fun y ↦ 1 * Real.sqrt (1 / 4) * jSn (1 / 4) y / (1 + 1 * jCn (1 / 4) y ^ 2)) := by
    convert halfGen_sym_sol36 (c₁ := -16) (c₃ := 7 / 4) (A := 1) (B := 1) (m := 1 / 4) (β := 1)
      (by norm_num) (by norm_num) (by rw [hr]; norm_num) (by rw [hr]; norm_num)
      (by rw [hr]; norm_num) using 2
    simp
  rcases hbad with ⟨g₁, g₂, hg₁, hg₂, heq1⟩
  rcases hgood with ⟨f₁, f₂, hf₁, hf₂, heq2⟩
  have h1 : g₁ = f₁ := funext fun y ↦ (hg₁ y).unique (hf₁ y)
  subst h1
  have h2 : g₂ = f₂ := funext fun y ↦ (hg₂ y).unique (hf₂ y)
  subst h2
  refine jSn_not_identically_zero (1 / 4) fun y ↦ ?_
  have hy := (heq1 y).symm.trans (heq2 y)
  have hpow : (1 * Real.sqrt (1 / 4) * jSn (1 / 4) y / (1 + 1 * jCn (1 / 4) y ^ 2)) ^ 3 = 0 := by
    linarith
  have hdiv0 : 1 * Real.sqrt (1 / 4) * jSn (1 / 4) y / (1 + 1 * jCn (1 / 4) y ^ 2) = 0 := by
    by_contra hne
    exact pow_ne_zero 3 hne hpow
  have hden0 : 1 + 1 * jCn (1 / 4) y ^ 2 ≠ 0 := by positivity
  have hnum0 := (div_eq_zero_iff.mp hdiv0).resolve_right hden0
  rw [hr] at hnum0
  linarith

/-! ### Joint Intended-Domain Non-Vacuity PDE Witnesses -/

private theorem isLocalFLESolution_of_coupled_ode {σ k ω v : ℝ} {ϕ ϕ' ϕ'' θ θ' θ'' : ℝ → ℝ}
    (hϕ' : ∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y)
    (hϕ'' : ∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y)
    (hθ' : ∀ y : ℝ, HasDerivAt θ (θ' y) y)
    (hθ'' : ∀ y : ℝ, HasDerivAt θ' (θ'' y) y)
    (hReal : ∀ y : ℝ,
      v * ϕ'' y = -σ * (k + θ' y) * ϕ y ^ 3 + (k * ω - 1) * ϕ y +
        v * θ' y ^ 2 * ϕ y + (ω + v * k) * θ' y * ϕ y)
    (hImag : ∀ y : ℝ,
      σ * ϕ y ^ 2 * ϕ' y = v * ϕ y * θ'' y + (ω + k * v + 2 * v * θ' y) * ϕ' y) :
    IsLocalFLESolution σ (travelingWaveAnsatz k ω v ϕ θ) := by
  let y : ℝ → ℝ → ℝ := fun x t ↦ x - v * t
  let ψ : ℝ → ℝ → ℝ := fun x t ↦ k * x - ω * t + θ (y x t)
  let E : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (Complex.I * ((ψ x t : ℝ) : ℂ))
  let ux : ℝ → ℝ → ℂ := fun x t ↦
    ((ϕ' (y x t) : ℂ) + Complex.I * ((k + θ' (y x t) : ℝ) : ℂ) * (ϕ (y x t) : ℂ)) * E x t
  let uxt : ℝ → ℝ → ℂ := fun x t ↦
    (((-v * ϕ'' (y x t) + (ω + v * θ' (y x t)) * (k + θ' (y x t)) * ϕ (y x t) : ℝ) : ℂ) +
      Complex.I * ((-v * θ'' (y x t) * ϕ (y x t) -
        (ω + k * v + 2 * v * θ' (y x t)) * ϕ' (y x t) : ℝ) : ℂ)) * E x t
  rw [isLocalFLESolution_def]
  refine ⟨ux, uxt, ?_, ?_, ?_⟩
  · intro x t
    have hyx : HasDerivAt (fun x' ↦ x' - v * t) 1 x := (hasDerivAt_id x).sub_const (v * t)
    have hϕx : HasDerivAt (fun x' ↦ ((ϕ (x' - v * t) : ℝ) : ℂ)) ((ϕ' (y x t) : ℝ) : ℂ) x := by
      simpa [y] using ((hϕ' (y x t)).comp x hyx).ofReal_comp
    have hψx : HasDerivAt (fun x' ↦ k * x' - ω * t + θ (x' - v * t)) (k + θ' (y x t)) x := by
      have hk : HasDerivAt (fun x' ↦ k * x' - ω * t) k x := by
        simpa using ((hasDerivAt_id x).const_mul k).sub_const (ω * t)
      have hθx : HasDerivAt (fun x' ↦ θ (x' - v * t)) (θ' (y x t)) x := by
        refine ((hθ' (y x t)).comp x hyx).congr_deriv ?_
        dsimp [y]
        ring
      exact hk.add hθx
    have hEx : HasDerivAt (fun x' ↦ Complex.exp (Complex.I * ((ψ x' t : ℝ) : ℂ)))
        ((Complex.I * ((k + θ' (y x t) : ℝ) : ℂ)) * E x t) x := by
      refine ((hψx.ofReal_comp.const_mul Complex.I).cexp).congr_deriv ?_
      dsimp [E, ψ]
      ring
    refine ((hϕx.mul hEx).congr_deriv ?_)
    dsimp [ux, E, y]
    push_cast
    ring
  · intro x t
    have hyt : HasDerivAt (fun t' ↦ x - v * t') (-v) t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_sub x
    have hϕt : HasDerivAt (fun t' ↦ ((ϕ (x - v * t') : ℝ) : ℂ))
        ((-v * ϕ' (y x t) : ℝ) : ℂ) t := by
      simpa [y, mul_comm] using ((hϕ' (y x t)).comp t hyt).ofReal_comp
    have hϕ't : HasDerivAt (fun t' ↦ ((ϕ' (x - v * t') : ℝ) : ℂ))
        ((-v * ϕ'' (y x t) : ℝ) : ℂ) t := by
      simpa [y, mul_comm] using ((hϕ'' (y x t)).comp t hyt).ofReal_comp
    have hθ't : HasDerivAt (fun t' ↦ ((k + θ' (x - v * t') : ℝ) : ℂ))
        ((-v * θ'' (y x t) : ℝ) : ℂ) t := by
      have h1 : HasDerivAt (fun t' ↦ k + θ' (x - v * t')) (-v * θ'' (y x t)) t := by
        simpa [y, mul_comm] using ((hθ'' (y x t)).comp t hyt).const_add k
      simpa using h1.ofReal_comp
    have hψt : HasDerivAt (fun t' ↦ k * x - ω * t' + θ (x - v * t')) (-(ω + v * θ' (y x t))) t := by
      have hω : HasDerivAt (fun t' ↦ k * x - ω * t') (-ω) t := by
        simpa using ((hasDerivAt_id t).const_mul ω).const_sub (k * x)
      have hθt : HasDerivAt (fun t' ↦ θ (x - v * t')) (-v * θ' (y x t)) t := by
        refine ((hθ' (y x t)).comp t hyt).congr_deriv ?_
        dsimp [y]
        ring
      refine (hω.add hθt).congr_deriv ?_
      ring
    have hEt : HasDerivAt (fun t' ↦ Complex.exp (Complex.I * ((ψ x t' : ℝ) : ℂ)))
        ((Complex.I * ((-(ω + v * θ' (y x t)) : ℝ) : ℂ)) * E x t) t := by
      refine ((hψt.ofReal_comp.const_mul Complex.I).cexp).congr_deriv ?_
      dsimp [E, ψ]
      ring
    have hpref : HasDerivAt
        (fun t' ↦ (ϕ' (y x t') : ℂ) + Complex.I * ((k + θ' (y x t') : ℝ) : ℂ) * (ϕ (y x t') : ℂ))
        (((-v * ϕ'' (y x t) : ℝ) : ℂ) +
          Complex.I * (((-v * θ'' (y x t) : ℝ) : ℂ) * (ϕ (y x t) : ℂ) +
            ((k + θ' (y x t) : ℝ) : ℂ) * ((-v * ϕ' (y x t) : ℝ) : ℂ))) t := by
      have hprod : HasDerivAt
          (fun t' ↦ Complex.I * ((k + θ' (y x t') : ℝ) : ℂ) * (ϕ (y x t') : ℂ))
          (Complex.I * (((-v * θ'' (y x t) : ℝ) : ℂ) * (ϕ (y x t) : ℂ) +
            ((k + θ' (y x t) : ℝ) : ℂ) * ((-v * ϕ' (y x t) : ℝ) : ℂ))) t := by
        simpa [y, mul_assoc] using (hθ't.mul hϕt).const_mul Complex.I
      exact hϕ't.add hprod
    refine (hpref.mul hEt).congr_deriv ?_
    dsimp [uxt, ux, E, y]
    push_cast
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      -(ϕ (x - v * t) : ℂ) * ((k : ℂ) + (θ' (x - v * t) : ℂ)) *
        ((ω : ℂ) + (v : ℂ) * (θ' (x - v * t) : ℂ)) * Complex.exp (Complex.I * (ψ x t : ℂ)) * hi2
  · intro x t
    rw [normSq_travelingWaveAnsatz]
    have hr := hReal (y x t)
    have hi := hImag (y x t)
    have hrc : (((v * ϕ'' (y x t) : ℝ) : ℂ)) =
        (((-σ * (k + θ' (y x t)) * ϕ (y x t) ^ 3 + (k * ω - 1) * ϕ (y x t) +
          v * θ' (y x t) ^ 2 * ϕ (y x t) + (ω + v * k) * θ' (y x t) * ϕ (y x t) : ℝ) : ℂ)) :=
      congrArg (fun r : ℝ ↦ (r : ℂ)) hr
    have hic : (((σ * ϕ (y x t) ^ 2 * ϕ' (y x t) : ℝ) : ℂ)) =
        (((v * ϕ (y x t) * θ'' (y x t) + (ω + k * v + 2 * v * θ' (y x t)) * ϕ' (y x t) : ℝ) : ℂ)) :=
      congrArg (fun r : ℝ ↦ (r : ℂ)) hi
    rw [travelingWaveAnsatz_apply]
    dsimp [uxt, ux, E, ψ, y]
    push_cast at hrc hic ⊢
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    set E0 := Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ) +
      (θ (x - v * t) : ℂ)))
    set p0 := (ϕ (x - v * t) : ℂ)
    set p1 := (ϕ' (x - v * t) : ℂ)
    set q1 := (θ' (x - v * t) : ℂ)
    linear_combination
      -E0 * hrc + Complex.I * E0 * hic +
        (σ : ℂ) * p0 ^ 3 * ((k : ℂ) + q1) * E0 * hi2

/-- Joint intended-domain non-vacuity witness 1 (`\ref{1.16}`–`\ref{1.17}` + `\ref{6}`):
for `σ = 1, k = 1, ω = 9 / 4, v = -3 / 4, A_int = 3 / 4`, the algebraic `A ≠ 0` profile
`ϕ(y) = √((y^2 + (9/8)^2) / ((3/8)^2 + y^2))` with closed-form `arctan` phase
`θ(y) = -(1/3) y - arctan(8 y / 3) + arctan(8 y / 9)` is a genuine classical solution of
the local Fokas–Lennels equation `u_{xt} = u - i |u|^2 u_x`. -/
theorem nonvacuity_localFLE_nonzeroA_sol7 :
    IsLocalFLESolution 1
      (travelingWaveAnsatz 1 (9 / 4) (-3 / 4)
        (fun y ↦ Real.sqrt ((y ^ 2 + (9 / 8) ^ 2) / ((3 / 8) ^ 2 + y ^ 2)))
        (fun y ↦ -(1 / 3) * y - Real.arctan (8 * y / 3) + Real.arctan (8 * y / 9))) := by
  set P : ℝ → ℝ := fun t ↦ t ^ 2 + (9 / 8) ^ 2
  set Q : ℝ → ℝ := fun t ↦ (3 / 8) ^ 2 + t ^ 2
  set R : ℝ → ℝ := fun t ↦ P t / Q t
  set R' : ℝ → ℝ := fun t ↦ (2 * t * Q t - P t * (2 * t)) / Q t ^ 2
  set R'' : ℝ → ℝ := fun t ↦
    ((2 * Q t - P t * 2) * Q t - 2 * (2 * t) * (2 * t * Q t - P t * (2 * t))) / Q t ^ 3
  set ϕ : ℝ → ℝ := fun t ↦ Real.sqrt (R t)
  set ϕ' : ℝ → ℝ := fun t ↦ R' t / (2 * Real.sqrt (R t))
  set ϕ'' : ℝ → ℝ := fun t ↦ (2 * R'' t * R t - R' t ^ 2) / (4 * Real.sqrt (R t) ^ 3)
  set θ : ℝ → ℝ := fun t ↦ -(1 / 3) * t - Real.arctan (8 * t / 3) + Real.arctan (8 * t / 9)
  set θ' : ℝ → ℝ := fun t ↦
    -(1 / 3) - (8 / 3) / (1 + (8 * t / 3) ^ 2) + (8 / 9) / (1 + (8 * t / 9) ^ 2)
  set θ'' : ℝ → ℝ := fun t ↦
    (8 / 3) * (2 * (8 * t / 3) * (8 / 3)) / (1 + (8 * t / 3) ^ 2) ^ 2 -
      (8 / 9) * (2 * (8 * t / 9) * (8 / 9)) / (1 + (8 * t / 9) ^ 2) ^ 2
  have hP_pos : ∀ t : ℝ, 0 < P t := fun t ↦ by dsimp [P]; positivity
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by dsimp [Q]; positivity
  have hR_pos : ∀ t : ℝ, 0 < R t := fun t ↦ div_pos (hP_pos t) (hQ_pos t)
  have hP' : ∀ t : ℝ, HasDerivAt P (2 * t) t := fun t ↦ by
    refine (((hasDerivAt_id t).pow 2).add_const _).congr_deriv ?_
    simp
  have hQ' : ∀ t : ℝ, HasDerivAt Q (2 * t) t := fun t ↦ by
    refine (((hasDerivAt_id t).pow 2).const_add _).congr_deriv ?_
    simp
  have hR' : ∀ t : ℝ, HasDerivAt R (R' t) t := fun t ↦ (hP' t).div (hQ' t) (hQ_pos t).ne'
  have hR'' : ∀ t : ℝ, HasDerivAt R' (R'' t) t := fun t ↦ by
    have hnum : HasDerivAt (fun s ↦ 2 * s * Q s - P s * (2 * s))
        (2 * Q t + 2 * t * (2 * t) - (2 * t * (2 * t) + P t * 2)) t := by
      have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      exact (h2s.mul (hQ' t)).sub ((hP' t).mul h2s)
    have hden : HasDerivAt (fun s ↦ Q s ^ 2) (2 * Q t ^ 1 * (2 * t)) t := (hQ' t).pow 2
    refine (hnum.div hden (pow_ne_zero 2 (hQ_pos t).ne')).congr_deriv ?_
    have hQ0 : Q t ≠ 0 := (hQ_pos t).ne'
    dsimp [R'']
    field_simp [hQ0]
    ring
  have hϕ' : ∀ t : ℝ, HasDerivAt ϕ (ϕ' t) t := fun t ↦ (hR' t).sqrt (hR_pos t).ne'
  have hϕ'' : ∀ t : ℝ, HasDerivAt ϕ' (ϕ'' t) t := fun t ↦ by
    have hs0 : Real.sqrt (R t) ≠ 0 := (Real.sqrt_pos.mpr (hR_pos t)).ne'
    have hden : HasDerivAt (fun s ↦ 2 * Real.sqrt (R s)) (2 * (R' t / (2 * Real.sqrt (R t)))) t :=
      ((hR' t).sqrt (hR_pos t).ne').const_mul 2
    refine ((hR'' t).div hden (mul_ne_zero two_ne_zero hs0)).congr_deriv ?_
    have hsq := Real.sq_sqrt (hR_pos t).le
    dsimp [ϕ'']
    field_simp [hs0]
    rw [hsq]
    ring
  have hθ' : ∀ t : ℝ, HasDerivAt θ (θ' t) t := fun t ↦ by
    have hd0 : HasDerivAt (fun s : ℝ ↦ -(1 / 3) * s) (-(1 / 3)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1 / 3 : ℝ))
    have hd1 :
        HasDerivAt (fun s ↦ Real.arctan (8 * s / 3)) ((8 / 3) / (1 + (8 * t / 3) ^ 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 8 * s / 3) (8 / 3) t := by
        simpa using ((hasDerivAt_id t).const_mul 8).div_const 3
      refine ((Real.hasDerivAt_arctan (8 * t / 3)).comp t hlin).congr_deriv ?_
      field_simp
    have hd2 :
        HasDerivAt (fun s ↦ Real.arctan (8 * s / 9)) ((8 / 9) / (1 + (8 * t / 9) ^ 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 8 * s / 9) (8 / 9) t := by
        simpa using ((hasDerivAt_id t).const_mul 8).div_const 9
      refine ((Real.hasDerivAt_arctan (8 * t / 9)).comp t hlin).congr_deriv ?_
      field_simp
    exact (hd0.sub hd1).add hd2
  have hθ'' : ∀ t : ℝ, HasDerivAt θ' (θ'' t) t := fun t ↦ by
    have hq1 : 1 + (8 * t / 3) ^ 2 ≠ 0 := by positivity
    have hq2 : 1 + (8 * t / 9) ^ 2 ≠ 0 := by positivity
    have ha1 : HasDerivAt (fun s ↦ 1 + (8 * s / 3) ^ 2) (2 * (8 * t / 3) ^ 1 * (8 / 3)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 8 * s / 3) (8 / 3) t := by
        simpa using ((hasDerivAt_id t).const_mul 8).div_const 3
      exact (hlin.pow 2).const_add 1
    have ha2 : HasDerivAt (fun s ↦ 1 + (8 * s / 9) ^ 2) (2 * (8 * t / 9) ^ 1 * (8 / 9)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 8 * s / 9) (8 / 9) t := by
        simpa using ((hasDerivAt_id t).const_mul 8).div_const 9
      exact (hlin.pow 2).const_add 1
    have h1 :=
      (hasDerivAt_const t (-(1 / 3 : ℝ))).sub ((hasDerivAt_const t (8 / 3 : ℝ)).div ha1 hq1)
    have h2 := (hasDerivAt_const t (8 / 9 : ℝ)).div ha2 hq2
    refine (h1.add h2).congr_deriv ?_
    dsimp [θ'']
    field_simp [hq1, hq2]
    ring
  refine isLocalFLESolution_of_coupled_ode hϕ' hϕ'' hθ' hθ'' (fun t ↦ ?_) (fun t ↦ ?_)
  · have hP0 : P t ≠ 0 := (hP_pos t).ne'
    have hQ0 : Q t ≠ 0 := (hQ_pos t).ne'
    have hs0 : Real.sqrt (R t) ≠ 0 := (Real.sqrt_pos.mpr (hR_pos t)).ne'
    have hsq : Real.sqrt (R t) ^ 2 = P t / Q t := Real.sq_sqrt (hR_pos t).le
    have hsq3 : Real.sqrt (R t) ^ 3 = (P t / Q t) * Real.sqrt (R t) := by
      calc
        Real.sqrt (R t) ^ 3 = Real.sqrt (R t) ^ 2 * Real.sqrt (R t) := by ring
        _ = (P t / Q t) * Real.sqrt (R t) := by rw [hsq]
    have h1 : 1 + (8 * t / 3) ^ 2 ≠ 0 := by positivity
    have h2 : 1 + (8 * t / 9) ^ 2 ≠ 0 := by positivity
    dsimp [ϕ'', ϕ, R'', R', θ']
    rw [hsq3]
    field_simp [hP0, hQ0, hs0, h1, h2]
    rw [hsq]
    dsimp [R, P, Q]
    field_simp [hP0, hQ0, h1, h2]
    ring
  · have hP0 : P t ≠ 0 := (hP_pos t).ne'
    have hQ0 : Q t ≠ 0 := (hQ_pos t).ne'
    have hs0 : Real.sqrt (R t) ≠ 0 := (Real.sqrt_pos.mpr (hR_pos t)).ne'
    have hsq : Real.sqrt (R t) ^ 2 = P t / Q t := Real.sq_sqrt (hR_pos t).le
    have h1 : 1 + (8 * t / 3) ^ 2 ≠ 0 := by positivity
    have h2 : 1 + (8 * t / 9) ^ 2 ≠ 0 := by positivity
    dsimp [ϕ', ϕ, R', θ'', θ']
    field_simp [hP0, hQ0, hs0, h1, h2]
    rw [hsq]
    dsimp [R, P, Q]
    field_simp [hP0, hQ0, h1, h2]
    ring

/-- Joint intended-domain non-vacuity witness 2 (`\ref{3.11}`–`\ref{3.12}`):
for `σ = 1, v = -4, k = 2, ω = -4, A_amp = 4, B = 1`, the algebraic `A = 0` pulse
`ϕ(y) = 4 / √(1 + y^2)` with phase `θ(y) = -arctan y - (3/2) y` is a genuine classical
solution of the local Fokas–Lennels equation `u_{xt} = u - i |u|^2 u_x`. -/
theorem nonvacuity_localFLE_zeroA_sol13 :
    IsLocalFLESolution 1
      (travelingWaveAnsatz 2 (-4) (-4)
        (fun y ↦ 4 / Real.sqrt (1 + y ^ 2))
        (fun y ↦ -Real.arctan y - (3 / 2) * y)) := by
  set Q : ℝ → ℝ := fun t ↦ 1 + t ^ 2
  set ϕ : ℝ → ℝ := fun t ↦ 4 / Real.sqrt (Q t)
  set ϕ' : ℝ → ℝ := fun t ↦ -4 * t / (Q t * Real.sqrt (Q t))
  set ϕ'' : ℝ → ℝ := fun t ↦ 4 * (2 * t ^ 2 - 1) / (Q t ^ 2 * Real.sqrt (Q t))
  set θ : ℝ → ℝ := fun t ↦ -Real.arctan t - (3 / 2) * t
  set θ' : ℝ → ℝ := fun t ↦ -(1 / Q t) - 3 / 2
  set θ'' : ℝ → ℝ := fun t ↦ 2 * t / Q t ^ 2
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by dsimp [Q]; positivity
  have hQ' : ∀ t : ℝ, HasDerivAt Q (2 * t) t := fun t ↦ by
    refine (((hasDerivAt_id t).pow 2).const_add 1).congr_deriv ?_
    simp
  have hϕ' : ∀ t : ℝ, HasDerivAt ϕ (ϕ' t) t := fun t ↦ by
    have hs := (hQ' t).sqrt (hQ_pos t).ne'
    have hq := (hasDerivAt_const t (4 : ℝ)).div hs (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    refine hq.congr_deriv ?_
    have hsq := Real.sq_sqrt (hQ_pos t).le
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    dsimp [ϕ']
    field_simp [hs0, (hQ_pos t).ne']
    rw [hsq]
    ring
  have hϕ'' : ∀ t : ℝ, HasDerivAt ϕ' (ϕ'' t) t := fun t ↦ by
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    have hnum : HasDerivAt (fun s : ℝ ↦ -4 * s) (-4) t := by
      simpa using (hasDerivAt_id t).const_mul (-4 : ℝ)
    have hden : HasDerivAt (fun s ↦ Q s * Real.sqrt (Q s))
        (2 * t * Real.sqrt (Q t) + Q t * (2 * t / (2 * Real.sqrt (Q t)))) t :=
      (hQ' t).mul ((hQ' t).sqrt (hQ_pos t).ne')
    refine (hnum.div hden (mul_ne_zero (hQ_pos t).ne' hs0)).congr_deriv ?_
    have hsq := Real.sq_sqrt (hQ_pos t).le
    dsimp [ϕ'', Q]
    field_simp [hs0, (hQ_pos t).ne']
    nlinarith [hsq]
  have hθ' : ∀ t : ℝ, HasDerivAt θ (θ' t) t := fun t ↦ by
    have hd := ((hasDerivAt_id t).const_mul (3 / 2 : ℝ))
    refine ((Real.hasDerivAt_arctan t).neg.sub hd).congr_deriv ?_
    dsimp [θ', Q]; ring
  have hθ'' : ∀ t : ℝ, HasDerivAt θ' (θ'' t) t := fun t ↦ by
    refine (((hasDerivAt_const t (1 : ℝ)).div (hQ' t) (hQ_pos t).ne').neg.sub_const
      (3 / 2)).congr_deriv ?_
    dsimp [θ'']; field_simp [(hQ_pos t).ne']; ring
  refine isLocalFLESolution_of_coupled_ode hϕ' hϕ'' hθ' hθ'' (fun t ↦ ?_) (fun t ↦ ?_)
  · have hQ0 : Q t ≠ 0 := (hQ_pos t).ne'
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    have hsq := Real.sq_sqrt (hQ_pos t).le
    dsimp [ϕ'', ϕ, θ', Q]
    field_simp [hQ0, hs0]
    nlinarith [hsq]
  · have hQ0 : Q t ≠ 0 := (hQ_pos t).ne'
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    have hsq : Real.sqrt (Q t) ^ 2 = Q t := Real.sq_sqrt (hQ_pos t).le
    dsimp [ϕ', ϕ, θ'', θ']
    field_simp [hQ0, hs0]
    rw [hsq]
    dsimp [Q]
    ring

/-- Joint intended-domain non-vacuity witness 3 (`\ref{5.14}`–`\ref{5.15}`):
for `σ = 1, v = 12, k = 2, ω = 12, A_amp = 4, B = 9`, the odd-parity kink profile
`ϕ(y) = 4 y / √(9 + y^2)` (`ϕ(-y) = -ϕ(y)`) with odd phase
`θ(y) = -(11 / 6) y + arctan(y / 3)` (`θ(-y) = -θ(y)`) is a genuine classical solution
of the integrable nonlocal Fokas–Lennels equation
`u_{xt}(x, t) = u(x, t) - i u(-x, -t) u(x, t) u_x(x, t)`. -/
theorem nonvacuity_nonlocalFLE_odd_sol2 :
    IsNonlocalFLESolution 1
      (travelingWaveAnsatz 2 12 12
        (fun y ↦ 4 * y / Real.sqrt (9 + y ^ 2))
        (fun y ↦ -(11 / 6) * y + Real.arctan (y / 3))) := by
  set Q : ℝ → ℝ := fun t ↦ 9 + t ^ 2
  set ϕ : ℝ → ℝ := fun t ↦ 4 * t / Real.sqrt (Q t)
  set ϕ' : ℝ → ℝ := fun t ↦ 36 / (Q t * Real.sqrt (Q t))
  set ϕ'' : ℝ → ℝ := fun t ↦ -108 * t / (Q t ^ 2 * Real.sqrt (Q t))
  set θ : ℝ → ℝ := fun t ↦ -(11 / 6) * t + Real.arctan (t / 3)
  set θ' : ℝ → ℝ := fun t ↦ -(11 / 6) + 3 / Q t
  set θ'' : ℝ → ℝ := fun t ↦ -6 * t / Q t ^ 2
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by dsimp [Q]; positivity
  have hQ' : ∀ t : ℝ, HasDerivAt Q (2 * t) t := fun t ↦ by
    refine (((hasDerivAt_id t).pow 2).const_add 9).congr_deriv ?_
    simp
  have hϕ' : ∀ t : ℝ, HasDerivAt ϕ (ϕ' t) t := fun t ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul 4
    have hs := (hQ' t).sqrt (hQ_pos t).ne'
    refine (hnum.div hs (Real.sqrt_pos.mpr (hQ_pos t)).ne').congr_deriv ?_
    have hsq := Real.sq_sqrt (hQ_pos t).le
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    dsimp [ϕ', Q]
    field_simp [hs0, (hQ_pos t).ne']
    nlinarith [hsq]
  have hϕ'' : ∀ t : ℝ, HasDerivAt ϕ' (ϕ'' t) t := fun t ↦ by
    have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    have hden : HasDerivAt (fun s ↦ Q s * Real.sqrt (Q s))
        (2 * t * Real.sqrt (Q t) + Q t * (2 * t / (2 * Real.sqrt (Q t)))) t :=
      (hQ' t).mul ((hQ' t).sqrt (hQ_pos t).ne')
    refine ((hasDerivAt_const t (36 : ℝ)).div hden (mul_ne_zero (hQ_pos t).ne' hs0)).congr_deriv ?_
    have hsq : Real.sqrt (Q t) ^ 2 = Q t := Real.sq_sqrt (hQ_pos t).le
    dsimp [ϕ'']
    field_simp [hs0, (hQ_pos t).ne']
    rw [hsq]
    dsimp [Q]
    ring
  have hθ' : ∀ t : ℝ, HasDerivAt θ (θ' t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(11 / 6) * s) (-(11 / 6)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(11 / 6 : ℝ))
    have hlin : HasDerivAt (fun s : ℝ ↦ s / 3) (1 / 3) t := by
      simpa using (hasDerivAt_id t).div_const 3
    have hd2 := (Real.hasDerivAt_arctan (t / 3)).comp t hlin
    refine (hd1.add hd2).congr_deriv ?_
    dsimp [θ', Q]
    field_simp [(hQ_pos t).ne']
    ring
  have hθ'' : ∀ t : ℝ, HasDerivAt θ' (θ'' t) t := fun t ↦ by
    refine (((hasDerivAt_const t (3 : ℝ)).div (hQ' t) (hQ_pos t).ne').const_add
      (-(11 / 6))).congr_deriv ?_
    dsimp [θ'']
    field_simp [(hQ_pos t).ne']
    ring
  have hloc : IsLocalFLESolution (-1) (travelingWaveAnsatz 2 12 12 ϕ θ) := by
    refine isLocalFLESolution_of_coupled_ode hϕ' hϕ'' hθ' hθ'' (fun t ↦ ?_) (fun t ↦ ?_)
    · have hQ0 : Q t ≠ 0 := (hQ_pos t).ne'
      have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
      have hsq : Real.sqrt (Q t) ^ 2 = Q t := Real.sq_sqrt (hQ_pos t).le
      dsimp [ϕ'', ϕ, θ']
      field_simp [hQ0, hs0]
      rw [hsq]
      dsimp [Q]
      ring
    · have hQ0 : Q t ≠ 0 := (hQ_pos t).ne'
      have hs0 : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
      have hsq : Real.sqrt (Q t) ^ 2 = Q t := Real.sq_sqrt (hQ_pos t).le
      dsimp [ϕ', ϕ, θ'', θ']
      field_simp [hQ0, hs0]
      rw [hsq]
      dsimp [Q]
      ring
  rw [isLocalFLESolution_def] at hloc
  rw [isNonlocalFLESolution_def]
  rcases hloc with ⟨ux, uxt, hux, huxt, hpde⟩
  refine ⟨ux, uxt, hux, huxt, fun x t ↦ ?_⟩
  have hp := hpde x t
  have hneg_arg : -x - 12 * -t = -(x - 12 * t) := by ring
  have hϕ_odd : ϕ (-(x - 12 * t)) = -ϕ (x - 12 * t) := by
    dsimp [ϕ, Q]
    have hsq' : (-(x - 12 * t)) ^ 2 = (x - 12 * t) ^ 2 := by ring
    rw [hsq']
    ring
  have hθ_odd : θ (-(x - 12 * t)) = -θ (x - 12 * t) := by
    dsimp [θ]
    rw [neg_div, Real.arctan_neg]
    ring
  have hu_prod :
      travelingWaveAnsatz 2 12 12 ϕ θ (-x) (-t) * travelingWaveAnsatz 2 12 12 ϕ θ x t =
        -((Complex.normSq (travelingWaveAnsatz 2 12 12 ϕ θ x t) : ℝ) : ℂ) := by
    rw [normSq_travelingWaveAnsatz]
    simp only [travelingWaveAnsatz_apply, hneg_arg, hϕ_odd, hθ_odd]
    push_cast
    set z1 := Complex.I * ((2 : ℂ) * -(x : ℂ) - (12 : ℂ) * -(t : ℂ) + -(θ (x - 12 * t) : ℂ))
    set z2 := Complex.I * ((2 : ℂ) * (x : ℂ) - (12 : ℂ) * (t : ℂ) + (θ (x - 12 * t) : ℂ))
    have hz : z1 + z2 = 0 := by dsimp [z1, z2]; ring
    calc
      -(ϕ (x - 12 * t) : ℂ) * Complex.exp z1 * ((ϕ (x - 12 * t) : ℂ) * Complex.exp z2) =
          -((ϕ (x - 12 * t) : ℂ) ^ 2) * (Complex.exp z1 * Complex.exp z2) := by ring
      _ = -((ϕ (x - 12 * t) : ℂ) ^ 2) * Complex.exp (z1 + z2) := by rw [← Complex.exp_add]
      _ = -((ϕ (x - 12 * t) : ℂ) ^ 2) := by
          rw [hz, Complex.exp_zero, mul_one]
  rw [hp]
  have hmul :
      Complex.I * ((1 : ℝ) : ℂ) *
        travelingWaveAnsatz 2 12 12 ϕ θ (-x) (-t) *
        travelingWaveAnsatz 2 12 12 ϕ θ x t * ux x t =
      Complex.I * ((1 : ℝ) : ℂ) *
        (travelingWaveAnsatz 2 12 12 ϕ θ (-x) (-t) *
          travelingWaveAnsatz 2 12 12 ϕ θ x t) * ux x t := by ring
  rw [hmul, hu_prod]
  push_cast
  ring

end Papers.arxiv_2609_29019
