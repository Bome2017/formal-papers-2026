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

public import Papers.arxiv_2609_29019.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Exact Solutions for `n = 1/2, A = 0` (`arXiv:2609.29019v1`, Appendix A & Appendix AI)

Formalizes the 15 symmetric cubic ODE solutions (`\ref{A78}`–`\ref{A109}`, Solutions XXV–XXXIX)
and the 24 asymmetric cubic ODE solutions (`\ref{A1}`–`\ref{A77}`, Solutions I–XXIV) for the
`n = 1/2, A = 0` specialization of the generalized Fokas–Lennels equation in:

* Avinash Khare and Avadh Saxena, *"Hyperbolic, Trigonometric and Periodic Solutions of Local and
  Nonlocal Fokas-Lennels Equations"*, `arXiv:2609.29019v1` (2026).

## Main declarations

* `Papers.arxiv_2609_29019.isCubicPhiODESolution_add_const`: constant-shift bridge taking any
  symmetric cubic ODE solution `F'' = c₁ F^3 + c₃' F` with `c₃' = -(c₁ * D₀ ^ 2)` to an
  asymmetric cubic ODE solution `ϕ(y) = D₀ + F(y)` solving
  `ϕ'' = c₁ ϕ^3 - 3 c₁ D₀ ϕ^2 + 2 c₁ D₀^2 ϕ`.
* `Papers.arxiv_2609_29019.halfGen_sym_sol25` through
  `Papers.arxiv_2609_29019.halfGen_sym_sol39`: Appendix AI exact solutions XXV–XXXIX.
* `Papers.arxiv_2609_29019.halfGen_sol1` through
  `Papers.arxiv_2609_29019.halfGen_sol24_special`: Appendix A exact solutions I–XXIV together
  with the cubic and quadratic parameter-ratio reductions (`\ref{A10}`–`\ref{A13}`,
  `\ref{A21}`–`\ref{A22}`, `\ref{A61}`–`\ref{A62}`, `\ref{A68}`–`\ref{A69}`,
  `\ref{A75}`–`\ref{A77}`).
-/

public section

namespace Papers.arxiv_2609_29019

/-! ### Private Scaled Second-Derivative Helpers and Constant-Shift Bridge -/

private theorem hasDerivAt_sech_mul (β y : ℝ) :
    HasDerivAt (fun t ↦ sech (β * t)) (-β * Real.tanh (β * y) * sech (β * y)) y :=
  ((hasDerivAt_sech (β * y)).comp y ((hasDerivAt_id y).const_mul β)).congr_deriv (by ring)

private theorem hasDerivAt_tanh_mul (β y : ℝ) :
    HasDerivAt (fun t ↦ Real.tanh (β * t)) (β * sech (β * y) ^ 2) y := by
  refine ((_root_.Real.hasDerivAt_tanh (β * y)).comp y
    ((hasDerivAt_id y).const_mul β)).congr_deriv ?_
  have h1 : 1 / Real.cosh (β * y) ^ 2 = 1 - Real.tanh (β * y) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos (β * y)).ne']
    linear_combination -Real.cosh_sq_sub_sinh_sq (β * y)
  have h2 := sech_sq_add_tanh_sq (β * y)
  have h3 : 1 / Real.cosh (β * y) ^ 2 = sech (β * y) ^ 2 := by linarith
  rw [h3]
  ring

private theorem jacobi_one_sub_identities {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (u : ℝ) :
    jCn m u ^ 2 = 1 - jSn m u ^ 2 ∧
    jDn m u ^ 2 = 1 - m * jSn m u ^ 2 ∧
    Real.sqrt (1 - m) ^ 2 = 1 - m :=
  ⟨by linear_combination jSn_sq_add_jCn_sq m u,
   by linear_combination jDn_sq_add_mul_jSn_sq hm0 u,
   Real.sq_sqrt (by linarith)⟩

private theorem jacobi_sq_identities {m : ℝ} (hm0 : 0 ≤ m) (u : ℝ) :
    jCn m u ^ 2 = 1 - jSn m u ^ 2 ∧
    jDn m u ^ 2 = 1 - m * jSn m u ^ 2 ∧
    Real.sqrt m ^ 2 = m :=
  ⟨by linear_combination jSn_sq_add_jCn_sq m u,
   by linear_combination jDn_sq_add_mul_jSn_sq hm0 u,
   Real.sq_sqrt hm0⟩

private theorem hasDerivAt_sech_mul_deriv2 (β y : ℝ) :
    HasDerivAt (fun t ↦ -β * Real.tanh (β * t) * sech (β * t))
      (β ^ 2 * sech (β * y) * (Real.tanh (β * y) ^ 2 - sech (β * y) ^ 2)) y :=
  (((hasDerivAt_tanh_mul β y).const_mul (-β)).mul (hasDerivAt_sech_mul β y)).congr_deriv (by ring)

private theorem hasDerivAt_tanh_mul_deriv2 (β y : ℝ) :
    HasDerivAt (fun t ↦ β * sech (β * t) ^ 2)
      (-2 * β ^ 2 * Real.tanh (β * y) * sech (β * y) ^ 2) y :=
  (((hasDerivAt_sech_mul β y).pow 2).const_mul β).congr_deriv (by ring)

private theorem hasDerivAt_cosh_mul (β y : ℝ) :
    HasDerivAt (fun t ↦ Real.cosh (β * t)) (β * Real.sinh (β * y)) y :=
  ((Real.hasDerivAt_cosh (β * y)).comp y ((hasDerivAt_id y).const_mul β)).congr_deriv (by ring)

private theorem hasDerivAt_sinh_mul (β y : ℝ) :
    HasDerivAt (fun t ↦ Real.sinh (β * t)) (β * Real.cosh (β * y)) y :=
  ((Real.hasDerivAt_sinh (β * y)).comp y ((hasDerivAt_id y).const_mul β)).congr_deriv (by ring)

private theorem hasDerivAt_cosh_sq_mul (β y : ℝ) :
    HasDerivAt (fun t ↦ Real.cosh (β * t) ^ 2)
      (2 * β * Real.cosh (β * y) * Real.sinh (β * y)) y :=
  ((hasDerivAt_cosh_mul β y).pow 2).congr_deriv (by ring)

private theorem hasDerivAt_cosh_sq_mul_deriv2 (β y : ℝ) :
    HasDerivAt (fun t ↦ 2 * β * Real.cosh (β * t) * Real.sinh (β * t))
      (2 * β ^ 2 * (Real.sinh (β * y) ^ 2 + Real.cosh (β * y) ^ 2)) y :=
  (((hasDerivAt_cosh_mul β y).const_mul (2 * β)).mul (hasDerivAt_sinh_mul β y)).congr_deriv
    (by ring)

private theorem hasDerivAt_cos_mul (β y : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (β * t)) (-β * Real.sin (β * y)) y :=
  ((Real.hasDerivAt_cos (β * y)).comp y ((hasDerivAt_id y).const_mul β)).congr_deriv (by ring)

private theorem hasDerivAt_cos_mul_deriv2 (β y : ℝ) :
    HasDerivAt (fun t ↦ -β * Real.sin (β * t)) (-β ^ 2 * Real.cos (β * y)) y :=
  (((Real.hasDerivAt_sin (β * y)).comp y ((hasDerivAt_id y).const_mul β)).const_mul
    (-β)).congr_deriv (by ring)

private theorem hasDerivAt_jSn_mul (m β y : ℝ) :
    HasDerivAt (fun t ↦ jSn m (β * t)) (β * jCn m (β * y) * jDn m (β * y)) y :=
  ((hasDerivAt_jSn m (β * y)).comp y ((hasDerivAt_id y).const_mul β)).congr_deriv (by ring)

private theorem hasDerivAt_jCn_mul (m β y : ℝ) :
    HasDerivAt (fun t ↦ jCn m (β * t)) (-β * jSn m (β * y) * jDn m (β * y)) y :=
  ((hasDerivAt_jCn m (β * y)).comp y ((hasDerivAt_id y).const_mul β)).congr_deriv (by ring)

private theorem hasDerivAt_jDn_mul {m : ℝ} (hm : 0 ≤ m) (β y : ℝ) :
    HasDerivAt (fun t ↦ jDn m (β * t)) (-m * β * jSn m (β * y) * jCn m (β * y)) y :=
  ((hasDerivAt_jDn hm (β * y)).comp y ((hasDerivAt_id y).const_mul β)).congr_deriv (by ring)

private theorem hasDerivAt_jSn_mul_deriv2 {m : ℝ} (hm : 0 ≤ m) (β y : ℝ) :
    HasDerivAt (fun t ↦ β * jCn m (β * t) * jDn m (β * t))
      (-β ^ 2 * jSn m (β * y) * (jDn m (β * y) ^ 2 + m * jCn m (β * y) ^ 2)) y :=
  (((hasDerivAt_jCn_mul m β y).const_mul β).mul (hasDerivAt_jDn_mul hm β y)).congr_deriv (by ring)

private theorem hasDerivAt_jCn_mul_deriv2 {m : ℝ} (hm : 0 ≤ m) (β y : ℝ) :
    HasDerivAt (fun t ↦ -β * jSn m (β * t) * jDn m (β * t))
      (β ^ 2 * jCn m (β * y) * (m * jSn m (β * y) ^ 2 - jDn m (β * y) ^ 2)) y :=
  (((hasDerivAt_jSn_mul m β y).const_mul (-β)).mul (hasDerivAt_jDn_mul hm β y)).congr_deriv
    (by ring)

private theorem hasDerivAt_jDn_mul_deriv2 {m : ℝ} (_hm : 0 ≤ m) (β y : ℝ) :
    HasDerivAt (fun t ↦ -m * β * jSn m (β * t) * jCn m (β * t))
      (m * β ^ 2 * jDn m (β * y) * (jSn m (β * y) ^ 2 - jCn m (β * y) ^ 2)) y :=
  (((hasDerivAt_jSn_mul m β y).const_mul (-m * β)).mul (hasDerivAt_jCn_mul m β y)).congr_deriv
    (by ring)

private theorem hasDerivAt_jCn_sq_mul (m β y : ℝ) :
    HasDerivAt (fun t ↦ jCn m (β * t) ^ 2)
      (-2 * β * jSn m (β * y) * jCn m (β * y) * jDn m (β * y)) y :=
  ((hasDerivAt_jCn_mul m β y).pow 2).congr_deriv (by ring)

private theorem hasDerivAt_jCn_sq_mul_deriv2 {m : ℝ} (hm : 0 ≤ m) (β y : ℝ) :
    HasDerivAt (fun t ↦ -2 * β * jSn m (β * t) * jCn m (β * t) * jDn m (β * t))
      (2 * β ^ 2 * ((jSn m (β * y) ^ 2 - jCn m (β * y) ^ 2) * jDn m (β * y) ^ 2 +
        m * jSn m (β * y) ^ 2 * jCn m (β * y) ^ 2)) y := by
  have h1 : HasDerivAt (fun t ↦ -2 * β * jSn m (β * t) * jCn m (β * t))
      (-2 * β * (β * jCn m (β * y) * jDn m (β * y)) * jCn m (β * y) +
        -2 * β * jSn m (β * y) * (-β * jSn m (β * y) * jDn m (β * y))) y :=
    ((hasDerivAt_jSn_mul m β y).const_mul (-2 * β)).mul (hasDerivAt_jCn_mul m β y)
  exact (h1.mul (hasDerivAt_jDn_mul hm β y)).congr_deriv (by ring)

private theorem hasDerivAt_jSn_jCn_mul (m β y : ℝ) :
    HasDerivAt (fun t ↦ jCn m (β * t) * jSn m (β * t))
      (β * jDn m (β * y) * (jCn m (β * y) ^ 2 - jSn m (β * y) ^ 2)) y :=
  ((hasDerivAt_jCn_mul m β y).mul (hasDerivAt_jSn_mul m β y)).congr_deriv (by ring)

private theorem hasDerivAt_jSn_jCn_mul_deriv2 {m : ℝ} (hm : 0 ≤ m) (β y : ℝ) :
    HasDerivAt (fun t ↦ β * jDn m (β * t) * (jCn m (β * t) ^ 2 - jSn m (β * t) ^ 2))
      (-β ^ 2 * jSn m (β * y) * jCn m (β * y) *
        (4 * jDn m (β * y) ^ 2 + m * (jCn m (β * y) ^ 2 - jSn m (β * y) ^ 2))) y := by
  have hdiff : HasDerivAt (fun t ↦ jCn m (β * t) ^ 2 - jSn m (β * t) ^ 2)
      (-4 * β * jSn m (β * y) * jCn m (β * y) * jDn m (β * y)) y :=
    (((hasDerivAt_jCn_mul m β y).pow 2).sub ((hasDerivAt_jSn_mul m β y).pow 2)).congr_deriv
      (by ring)
  exact (((hasDerivAt_jDn_mul hm β y).const_mul β).mul hdiff).congr_deriv (by ring)

private theorem isSymmetricCubicODESolution_of_direct
    {c₁ c₃ : ℝ} {N N' N'' : ℝ → ℝ}
    (hN' : ∀ y : ℝ, HasDerivAt N (N' y) y)
    (hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y)
    (hAlg : ∀ y : ℝ, N'' y = c₁ * N y ^ 3 + c₃ * N y) :
    IsSymmetricCubicODESolution c₁ c₃ N := by
  rw [isSymmetricCubicODESolution_def]
  exact ⟨N', N'', hN', hN'', hAlg⟩

private theorem isSymmetricCubicODESolution_of_div_jDn
    {c₁ c₃ m β : ℝ} {N N' N'' : ℝ → ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hN' : ∀ y : ℝ, HasDerivAt N (N' y) y)
    (hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y)
    (hAlg : ∀ y : ℝ,
      let s := jSn m (β * y)
      let c := jCn m (β * y)
      let d := jDn m (β * y)
      (N'' y * d - N y * (m * β ^ 2 * d * (s ^ 2 - c ^ 2))) * d -
        2 * (-m * β * s * c) * (N' y * d - N y * (-m * β * s * c)) =
      c₁ * N y ^ 3 + c₃ * N y * d ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃ (fun y ↦ N y / jDn m (β * y)) :=
  isSymmetricCubicODESolution_of_div
    (fun y ↦ (jDn_pos_of_mem_Icc hm0 hm1.le (β * y)).ne')
    hN' hN'' (fun y ↦ hasDerivAt_jDn_mul hm0 β y) (fun y ↦ hasDerivAt_jDn_mul_deriv2 hm0 β y) hAlg

private theorem isSymmetricCubicODESolution_of_div_add_jSn
    {c₁ c₃ D m β : ℝ} {N N' N'' : ℝ → ℝ}
    (hm0 : 0 ≤ m) (hD : 1 < D)
    (hN' : ∀ y : ℝ, HasDerivAt N (N' y) y)
    (hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y)
    (hAlg : ∀ y : ℝ,
      let s := jSn m (β * y)
      let c := jCn m (β * y)
      let d := jDn m (β * y)
      (N'' y * (D + s) - N y * (-β ^ 2 * s * (d ^ 2 + m * c ^ 2))) * (D + s) -
        2 * (β * c * d) * (N' y * (D + s) - N y * (β * c * d)) =
      c₁ * N y ^ 3 + c₃ * N y * (D + s) ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃ (fun y ↦ N y / (D + jSn m (β * y))) := by
  have hQ : ∀ y : ℝ, D + jSn m (β * y) ≠ 0 := fun y ↦ by
    have hs := (abs_le.mp (abs_jSn_le_one m (β * y))).1
    linarith
  exact isSymmetricCubicODESolution_of_div hQ hN' hN''
    (fun y ↦ (hasDerivAt_jSn_mul m β y).const_add D)
    (fun y ↦ hasDerivAt_jSn_mul_deriv2 hm0 β y) hAlg

private theorem isSymmetricCubicODESolution_of_div_one_add_mul_jCn_sq
    {c₁ c₃ B m β : ℝ} {N N' N'' : ℝ → ℝ}
    (hm0 : 0 ≤ m) (hB : 0 ≤ B)
    (hN' : ∀ y : ℝ, HasDerivAt N (N' y) y)
    (hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y)
    (hAlg : ∀ y : ℝ,
      let s := jSn m (β * y)
      let c := jCn m (β * y)
      let d := jDn m (β * y)
      let Q := 1 + B * c ^ 2
      (N'' y * Q - N y * (B * (2 * β ^ 2 * ((s ^ 2 - c ^ 2) * d ^ 2 + m * s ^ 2 * c ^ 2)))) * Q -
        2 * (B * (-2 * β * s * c * d)) * (N' y * Q - N y * (B * (-2 * β * s * c * d))) =
      c₁ * N y ^ 3 + c₃ * N y * Q ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃ (fun y ↦ N y / (1 + B * jCn m (β * y) ^ 2)) := by
  have hQ : ∀ y : ℝ, 1 + B * jCn m (β * y) ^ 2 ≠ 0 := fun y ↦ by
    have hnn : 0 ≤ B * jCn m (β * y) ^ 2 := mul_nonneg hB (sq_nonneg _)
    linarith
  exact isSymmetricCubicODESolution_of_div hQ hN' hN''
    (fun y ↦ ((hasDerivAt_jCn_sq_mul m β y).const_mul B).const_add 1)
    (fun y ↦ (hasDerivAt_jCn_sq_mul_deriv2 hm0 β y).const_mul B) hAlg

/-- Constant-shift bridge from the symmetric cubic ODE (`\ref{A78}`) to the asymmetric cubic ODE
(`\ref{A1}`): if `F'' = c₁ F^3 + c₃' F` with `c₃' = -(c₁ * D₀ ^ 2)`, then `ϕ(y) = D₀ + F(y)`
satisfies `ϕ'' = c₁ ϕ^3 + c₂ ϕ^2 + c₃ ϕ` whenever `c₂ = -(3 * c₁ * D₀)` and
`c₃ = 2 * c₁ * D₀ ^ 2`. -/
theorem isCubicPhiODESolution_add_const
    {c₁ c₂ c₃ c₃' D₀ : ℝ} {F : ℝ → ℝ}
    (hF : IsSymmetricCubicODESolution c₁ c₃' F)
    (hc₃' : c₃' = -(c₁ * D₀ ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * D₀))
    (hc₃ : c₃ = 2 * c₁ * D₀ ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ D₀ + F y) := by
  rw [isSymmetricCubicODESolution_def] at hF
  rcases hF with ⟨F', F'', hF', hF'', hODE⟩
  rw [isCubicPhiODESolution_def]
  refine ⟨F', F'', fun y ↦ (hF' y).const_add D₀, hF'', fun y ↦ ?_⟩
  rw [hODE y, hc₃', hc₂, hc₃]
  ring

/-! ### Appendix AI: Symmetric Cubic ODE Solutions (`\ref{A78}`–`\ref{A109}`, XXV–XXXIX) -/

/-- Appendix AI, Solution XXV (`\ref{A80}`–`\ref{A81}`), with the repaired coefficient relation
`c₁ * A ^ 2 = -(2 * β ^ 2)` (printed `c₁ A^2 = -β^2` in `\ref{A81}`). -/
theorem halfGen_sym_sol25
    {c₁ c₃ A β : ℝ}
    (hc₁ : c₁ * A ^ 2 = -(2 * β ^ 2))
    (hc₃ : c₃ = β ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃ (fun y ↦ A * sech (β * y)) := by
  refine isSymmetricCubicODESolution_of_direct
    (fun y ↦ (hasDerivAt_sech_mul β y).const_mul A)
    (fun y ↦ (hasDerivAt_sech_mul_deriv2 β y).const_mul A) fun y ↦ ?_
  have ht2 : Real.tanh (β * y) ^ 2 = 1 - sech (β * y) ^ 2 := by
    linear_combination sech_sq_add_tanh_sq (β * y)
  rw [hc₃, ht2]
  linear_combination -A * sech (β * y) ^ 3 * hc₁

/-- Appendix AI, Solution XXVI (`\ref{A82}`–`\ref{A83}`):
`ϕ(y) = A * sech(β y) / (D + tanh(β y))` for `D > 1`. -/
theorem halfGen_sym_sol26
    {c₁ c₃ A D β : ℝ}
    (hD : 1 < D)
    (hc₁ : c₁ * A ^ 2 = -(2 * (D ^ 2 - 1) * β ^ 2))
    (hc₃ : c₃ = β ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * sech (β * y) / (D + Real.tanh (β * y))) := by
  have hQ : ∀ y : ℝ, D + Real.tanh (β * y) ≠ 0 := fun y ↦ by
    have ht : -1 < Real.tanh (β * y) := (abs_lt.mp (Real.abs_tanh_lt_one (β * y))).1
    linarith
  refine isSymmetricCubicODESolution_of_div hQ
    (fun y ↦ (hasDerivAt_sech_mul β y).const_mul A)
    (fun y ↦ (hasDerivAt_sech_mul_deriv2 β y).const_mul A)
    (fun y ↦ (hasDerivAt_tanh_mul β y).const_add D)
    (fun y ↦ hasDerivAt_tanh_mul_deriv2 β y) fun y ↦ ?_
  set s := sech (β * y)
  set t := Real.tanh (β * y)
  have hs2 : s ^ 2 = 1 - t ^ 2 := by linear_combination sech_sq_add_tanh_sq (β * y)
  have hs3 : s ^ 3 = s * (1 - t ^ 2) := by linear_combination s * hs2
  have hs5 : s ^ 5 = s * (1 - t ^ 2) ^ 2 := by linear_combination s * (s ^ 2 + 1 - t ^ 2) * hs2
  rw [hc₃]
  ring_nf
  simp only [hs5, hs3]
  linear_combination -A * s * (1 - t ^ 2) * hc₁

/-- Appendix AI, Solution XXVII (`\ref{A84}`–`\ref{A85}`):
`ϕ(y) = A * dn(β y, m)` for `0 ≤ m ≤ 1`. -/
theorem halfGen_sym_sol27
    {c₁ c₃ A m β : ℝ}
    (hm0 : 0 ≤ m) (_hm1 : m ≤ 1)
    (hc₁ : c₁ * A ^ 2 = -(2 * β ^ 2))
    (hc₃ : c₃ = (2 - m) * β ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃ (fun y ↦ A * jDn m (β * y)) := by
  refine isSymmetricCubicODESolution_of_direct
    (fun y ↦ (hasDerivAt_jDn_mul hm0 β y).const_mul A)
    (fun y ↦ (hasDerivAt_jDn_mul_deriv2 hm0 β y).const_mul A) fun y ↦ ?_
  have hsc := jSn_sq_add_jCn_sq m (β * y)
  have hds := jDn_sq_add_mul_jSn_sq hm0 (β * y)
  rw [hc₃]
  linear_combination
    -A * m * β ^ 2 * jDn m (β * y) * hsc +
    2 * A * β ^ 2 * jDn m (β * y) * hds -
    A * jDn m (β * y) ^ 3 * hc₁

/-- Appendix AI, Solution XXVIII (`\ref{A86}`–`\ref{A87}`), with the repaired coefficient
relation `c₁ * A ^ 2 = -(2 * m * β ^ 2)` (printed `c₁ A^2 = -2 β^2` in `\ref{A87}`). -/
theorem halfGen_sym_sol28
    {c₁ c₃ A m β : ℝ}
    (hm0 : 0 ≤ m) (_hm1 : m ≤ 1)
    (hc₁ : c₁ * A ^ 2 = -(2 * m * β ^ 2))
    (hc₃ : c₃ = (2 * m - 1) * β ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃ (fun y ↦ A * jCn m (β * y)) := by
  refine isSymmetricCubicODESolution_of_direct
    (fun y ↦ (hasDerivAt_jCn_mul m β y).const_mul A)
    (fun y ↦ (hasDerivAt_jCn_mul_deriv2 hm0 β y).const_mul A) fun y ↦ ?_
  have hsc := jSn_sq_add_jCn_sq m (β * y)
  have hds := jDn_sq_add_mul_jSn_sq hm0 (β * y)
  rw [hc₃]
  linear_combination
    2 * A * m * β ^ 2 * jCn m (β * y) * hsc -
    A * β ^ 2 * jCn m (β * y) * hds -
    A * jCn m (β * y) ^ 3 * hc₁

/-- Appendix AI, Solution XXIX (`\ref{A88}`–`\ref{A89}`), with the repaired sign
`c₃ = (1 + m) * β ^ 2 / 2` (printed `-(1 + m) β^2 / 2` in `\ref{A89}`). -/
theorem halfGen_sym_sol29
    {c₁ c₃ A B m β : ℝ}
    (hm0 : 0 ≤ m) (_hm1 : m ≤ 1)
    (hB : B ^ 2 = A ^ 2)
    (hc₁ : 2 * c₁ * A ^ 2 = -(β ^ 2))
    (hc₃ : c₃ = (1 + m) * β ^ 2 / 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * jDn m (β * y) + B * Real.sqrt m * jCn m (β * y)) := by
  refine isSymmetricCubicODESolution_of_direct
    (fun y ↦ ((hasDerivAt_jDn_mul hm0 β y).const_mul A).add
      ((hasDerivAt_jCn_mul m β y).const_mul (B * Real.sqrt m)))
    (fun y ↦ ((hasDerivAt_jDn_mul_deriv2 hm0 β y).const_mul A).add
      ((hasDerivAt_jCn_mul_deriv2 hm0 β y).const_mul (B * Real.sqrt m))) fun y ↦ ?_
  obtain ⟨hc2, hd2, hr2⟩ := jacobi_sq_identities hm0 (β * y)
  set s := jSn m (β * y); set c := jCn m (β * y); set d := jDn m (β * y); set r := Real.sqrt m
  have hc3 : c ^ 3 = c * (1 - s ^ 2) := by linear_combination c * hc2
  have hd3 : d ^ 3 = d * (1 - m * s ^ 2) := by linear_combination d * hd2
  have hr3 : r ^ 3 = r * m := by linear_combination r * hr2
  have hc₁B : 2 * c₁ * B ^ 2 = -(β ^ 2) := by linear_combination hc₁ + 2 * c₁ * hB
  rw [hc₃]
  ring_nf
  simp only [hd3, hd2, hc3, hc2, hr3, hr2]
  linear_combination
    -(A * d * (1 - m * s ^ 2) + 3 * B * r * (1 - m * s ^ 2) * c) / 2 * hc₁ -
    (3 * A * m * d * (1 - s ^ 2) + B * r * m * c * (1 - s ^ 2)) / 2 * hc₁B

/-- Appendix AI, Solution XXX (`\ref{A90}`–`\ref{A91}`):
`ϕ(y) = A * √(1 - m) / dn(β y, m)` for `0 ≤ m < 1`. -/
theorem halfGen_sym_sol30
    {c₁ c₃ A m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hc₁ : c₁ * A ^ 2 = -(2 * β ^ 2))
    (hc₃ : c₃ = (2 - m) * β ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * Real.sqrt (1 - m) / jDn m (β * y)) := by
  refine isSymmetricCubicODESolution_of_div_jDn hm0 hm1
    (fun y ↦ hasDerivAt_const y (A * Real.sqrt (1 - m)))
    (fun y ↦ hasDerivAt_const y 0) fun y ↦ ?_
  dsimp only
  obtain ⟨hc2, hd2, hr2⟩ := jacobi_one_sub_identities hm0 hm1 (β * y)
  set s := jSn m (β * y); set c := jCn m (β * y); set d := jDn m (β * y); set r := Real.sqrt (1 - m)
  have hr3 : r ^ 3 = r * (1 - m) := by linear_combination r * hr2
  rw [hc₃]
  ring_nf
  simp only [hd2, hc2, hr3]
  linear_combination -A * r * (1 - m) * hc₁

/-- Appendix AI, Solution XXXI (`\ref{A92}`–`\ref{A93}`):
`ϕ(y) = A * dn(β y, m) + B * √(1 - m) / dn(β y, m)` for `0 ≤ m < 1` and `B = ±A`. -/
theorem halfGen_sym_sol31
    {c₁ c₃ A B σ m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hσ : σ ^ 2 = 1)
    (hB : B = σ * A)
    (hc₁ : c₁ * A ^ 2 = -(2 * β ^ 2))
    (hc₃ : c₃ = (2 - m + 6 * σ * Real.sqrt (1 - m)) * β ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * jDn m (β * y) + B * Real.sqrt (1 - m) / jDn m (β * y)) := by
  have hQ : ∀ y : ℝ, jDn m (β * y) ≠ 0 :=
    fun y ↦ (jDn_pos_of_mem_Icc hm0 hm1.le (β * y)).ne'
  have hdiv :
      (fun y ↦ A * jDn m (β * y) + B * Real.sqrt (1 - m) / jDn m (β * y)) =
      fun y ↦ (A * jDn m (β * y) ^ 2 + B * Real.sqrt (1 - m)) / jDn m (β * y) := by
    ext y; field_simp [hQ y]
  rw [hdiv]
  refine isSymmetricCubicODESolution_of_div_jDn hm0 hm1
    (N' := fun y ↦ A * (-2 * β * m * jSn m (β * y) * jCn m (β * y) * jDn m (β * y)))
    (N'' := fun y ↦ 2 * A * m * β ^ 2 * (m * jSn m (β * y) ^ 2 * jCn m (β * y) ^ 2 +
      jDn m (β * y) ^ 2 * (jSn m (β * y) ^ 2 - jCn m (β * y) ^ 2)))
    (fun y ↦ (((hasDerivAt_jDn_mul hm0 β y).pow 2).const_mul A).add_const
      (B * Real.sqrt (1 - m)) |>.congr_deriv (by ring))
    (fun y ↦ by
      have h2 := (hasDerivAt_jCn_sq_mul_deriv2 hm0 β y).const_mul (A * m)
      have hfn :
          (fun t ↦ A * m * (-2 * β * jSn m (β * t) * jCn m (β * t) * jDn m (β * t))) =
          (fun t ↦ A * (-2 * β * m * jSn m (β * t) * jCn m (β * t) * jDn m (β * t))) := by
        ext t; ring
      rw [hfn] at h2
      exact h2.congr_deriv (by ring)) fun y ↦ ?_
  dsimp only
  obtain ⟨hc2, hd2, hr2⟩ := jacobi_one_sub_identities hm0 hm1 (β * y)
  set s := jSn m (β * y); set c := jCn m (β * y); set d := jDn m (β * y); set r := Real.sqrt (1 - m)
  have hd4 : d ^ 4 = (1 - m * s ^ 2) ^ 2 := by linear_combination (d ^ 2 + 1 - m * s ^ 2) * hd2
  have hd6 : d ^ 6 = (1 - m * s ^ 2) ^ 3 := by
    linear_combination d ^ 2 * hd4 + (1 - m * s ^ 2) ^ 2 * hd2
  have hr3 : r ^ 3 = r * (1 - m) := by linear_combination r * hr2
  have hσ3 : σ ^ 3 = σ := by linear_combination σ * hσ
  rw [hB, hc₃]
  ring_nf
  simp only [hd6, hd4, hd2, hc2, hr3, hr2, hσ3, hσ]
  linear_combination
    -A * ((1 - m * s ^ 2) ^ 3 + 3 * σ * r * (1 - m * s ^ 2) ^ 2 +
      3 * (1 - m) * (1 - m * s ^ 2) + σ * r * (1 - m)) * hc₁

/-- Appendix AI, Solution XXXII (`\ref{A94}`–`\ref{A95}`):
`ϕ(y) = A * √(m * (1 - m)) * sn(β y, m) / dn(β y, m)` for `0 ≤ m < 1`. -/
theorem halfGen_sym_sol32
    {c₁ c₃ A m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hc₁ : c₁ * A ^ 2 = -(2 * β ^ 2))
    (hc₃ : c₃ = (2 * m - 1) * β ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * Real.sqrt (m * (1 - m)) * jSn m (β * y) / jDn m (β * y)) := by
  refine isSymmetricCubicODESolution_of_div_jDn hm0 hm1
    (fun y ↦ (hasDerivAt_jSn_mul m β y).const_mul (A * Real.sqrt (m * (1 - m))))
    (fun y ↦ (hasDerivAt_jSn_mul_deriv2 hm0 β y).const_mul (A * Real.sqrt (m * (1 - m)))) fun y ↦ ?_
  dsimp only
  set s := jSn m (β * y)
  set c := jCn m (β * y)
  set d := jDn m (β * y)
  set r := Real.sqrt (m * (1 - m))
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination jSn_sq_add_jCn_sq m (β * y)
  have hd2 : d ^ 2 = 1 - m * s ^ 2 := by linear_combination jDn_sq_add_mul_jSn_sq hm0 (β * y)
  have hd4 : d ^ 4 = (1 - m * s ^ 2) ^ 2 := by linear_combination (d ^ 2 + 1 - m * s ^ 2) * hd2
  have hr2 : r ^ 2 = m * (1 - m) := Real.sq_sqrt (mul_nonneg hm0 (by linarith))
  have hr3 : r ^ 3 = r * m * (1 - m) := by linear_combination r * hr2
  rw [hc₃]
  ring_nf
  simp only [hd4, hd2, hc2, hr3]
  linear_combination -A * r * m * (1 - m) * s ^ 3 * hc₁

/-- Appendix AI, Solution XXXIII (`\ref{A96}`–`\ref{A97}`), with the repaired first term
`A * √(1 - m) / dn(β y, m)` matching the prose `"not only 1/dn(y,m) and sn(y,m)/dn(y,m) but
even their superposition"` and repaired sign `c₃ = (1 + m) * β ^ 2 / 2`. -/
theorem halfGen_sym_sol33
    {c₁ c₃ A B m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hB : B ^ 2 = A ^ 2)
    (hc₁ : 2 * c₁ * A ^ 2 = -(β ^ 2))
    (hc₃ : c₃ = (1 + m) * β ^ 2 / 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * Real.sqrt (1 - m) / jDn m (β * y) +
        B * Real.sqrt (m * (1 - m)) * jSn m (β * y) / jDn m (β * y)) := by
  have hQ : ∀ y : ℝ, jDn m (β * y) ≠ 0 :=
    fun y ↦ (jDn_pos_of_mem_Icc hm0 hm1.le (β * y)).ne'
  have hrm : Real.sqrt (m * (1 - m)) = Real.sqrt m * Real.sqrt (1 - m) :=
    Real.sqrt_mul hm0 (1 - m)
  have hdiv :
      (fun y ↦ A * Real.sqrt (1 - m) / jDn m (β * y) +
        B * Real.sqrt (m * (1 - m)) * jSn m (β * y) / jDn m (β * y)) =
      fun y ↦ Real.sqrt (1 - m) * (A + B * Real.sqrt m * jSn m (β * y)) / jDn m (β * y) := by
    ext y; rw [hrm]; field_simp [hQ y]
  rw [hdiv]
  refine isSymmetricCubicODESolution_of_div_jDn hm0 hm1
    (fun y ↦ ((((hasDerivAt_jSn_mul m β y).const_mul (B * Real.sqrt m)).const_add A).const_mul
      (Real.sqrt (1 - m))).congr_deriv (by ring))
    (fun y ↦ (hasDerivAt_jSn_mul_deriv2 hm0 β y).const_mul
      (Real.sqrt (1 - m) * B * Real.sqrt m)) fun y ↦ ?_
  dsimp only
  set s := jSn m (β * y)
  set c := jCn m (β * y)
  set d := jDn m (β * y)
  set rm := Real.sqrt m
  set r1 := Real.sqrt (1 - m)
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination jSn_sq_add_jCn_sq m (β * y)
  have hd2 : d ^ 2 = 1 - m * s ^ 2 := by linear_combination jDn_sq_add_mul_jSn_sq hm0 (β * y)
  have hd4 : d ^ 4 = (1 - m * s ^ 2) ^ 2 := by linear_combination (d ^ 2 + 1 - m * s ^ 2) * hd2
  have hrm2 : rm ^ 2 = m := Real.sq_sqrt hm0
  have hrm3 : rm ^ 3 = rm * m := by linear_combination rm * hrm2
  have hr12 : r1 ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
  have hr13 : r1 ^ 3 = r1 * (1 - m) := by linear_combination r1 * hr12
  have hc₁B : 2 * c₁ * B ^ 2 = -(β ^ 2) := by linear_combination hc₁ + 2 * c₁ * hB
  rw [hc₃]
  ring_nf
  simp only [hd4, hd2, hc2, hrm3, hrm2, hr13]
  linear_combination
    -r1 * (1 - m) * (A + 3 * B * rm * s) / 2 * hc₁ -
    r1 * (1 - m) * s ^ 2 * (3 * A * m + B * m * rm * s) / 2 * hc₁B

/-- Appendix AI, Solution XXXIV (`\ref{A98}`–`\ref{A99}`):
`ϕ(y) = A * dn(β y, m) / (D + sn(β y, m))` for `0 < m < 1`, `D > 1`, and `m * D ^ 2 = 1`. -/
theorem halfGen_sym_sol34
    {c₁ c₃ A D m β : ℝ}
    (hm0 : 0 < m) (_hm1 : m < 1)
    (hD : 1 < D)
    (hmD : m * D ^ 2 = 1)
    (hc₁ : 2 * m * c₁ * A ^ 2 = -((1 - m) * β ^ 2))
    (hc₃ : c₃ = (1 + m) * β ^ 2 / 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * jDn m (β * y) / (D + jSn m (β * y))) := by
  refine isSymmetricCubicODESolution_of_div_add_jSn hm0.le hD
    (fun y ↦ (hasDerivAt_jDn_mul hm0.le β y).const_mul A)
    (fun y ↦ (hasDerivAt_jDn_mul_deriv2 hm0.le β y).const_mul A) fun y ↦ ?_
  dsimp only
  set s := jSn m (β * y)
  set c := jCn m (β * y)
  set d := jDn m (β * y)
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination jSn_sq_add_jCn_sq m (β * y)
  have hd2 : d ^ 2 = 1 - m * s ^ 2 := by linear_combination jDn_sq_add_mul_jSn_sq hm0.le (β * y)
  have hd3 : d ^ 3 = d * (1 - m * s ^ 2) := by linear_combination d * hd2
  have hD2 : D ^ 2 = 1 / m := by field_simp [hm0.ne']; linear_combination hmD
  have hrel :
      ((A * (m * β ^ 2 * d * (s ^ 2 - c ^ 2)) * (D + s) -
        A * d * (-β ^ 2 * s * (d ^ 2 + m * c ^ 2))) * (D + s) -
      2 * (β * c * d) * (A * (-m * β * s * c) * (D + s) - A * d * (β * c * d))) * m =
      (c₁ * (A * d) ^ 3 + c₃ * (A * d) * (D + s) ^ 2) * m := by
    rw [hc₃]
    ring_nf
    simp only [hd3, hc2, hD2]
    field_simp [hm0.ne']
    linear_combination -A * d * (1 - m * s ^ 2) * hc₁
  exact mul_right_cancel₀ hm0.ne' hrel

/-- Appendix AI, Solution XXXV (`\ref{A110}`–`\ref{A101}`):
`ϕ(y) = A * (dn(β y, m) + B * √m * cn(β y, m)) / (D + sn(β y, m))` for `0 < m < 1` and
`D > 1 / √m` (with `c₁` written as `b` and `A * B` abbreviated as `B` in `\ref{A101}`). -/
theorem halfGen_sym_sol35
    {c₁ c₃ A B D m β : ℝ}
    (hm0 : 0 < m) (_hm1 : m < 1)
    (hD : 1 / Real.sqrt m < D)
    (hc₁ : 2 * c₁ * A ^ 2 = -((D ^ 2 - 1) * β ^ 2))
    (hc₁B : 2 * m * c₁ * A ^ 2 * B ^ 2 = -((m * D ^ 2 - 1) * β ^ 2))
    (hc₃ : c₃ = (1 + m) * β ^ 2 / 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * (jDn m (β * y) + B * Real.sqrt m * jCn m (β * y)) /
        (D + jSn m (β * y))) := by
  have hD_gt_one : 1 < D := by
    have hrm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
    have hrm_lt_one : Real.sqrt m < 1 := by
      simpa using Real.sqrt_lt_sqrt hm0.le _hm1
    have hinv : 1 < 1 / Real.sqrt m := one_lt_one_div hrm_pos hrm_lt_one
    linarith
  refine isSymmetricCubicODESolution_of_div_add_jSn hm0.le hD_gt_one
    (fun y ↦ ((hasDerivAt_jDn_mul hm0.le β y).add
      ((hasDerivAt_jCn_mul m β y).const_mul (B * Real.sqrt m))).const_mul A)
    (fun y ↦ ((hasDerivAt_jDn_mul_deriv2 hm0.le β y).add
      ((hasDerivAt_jCn_mul_deriv2 hm0.le β y).const_mul (B * Real.sqrt m))).const_mul A) fun y ↦ ?_
  dsimp only
  obtain ⟨hc2, hd2, hr2⟩ := jacobi_sq_identities hm0.le (β * y)
  set s := jSn m (β * y); set c := jCn m (β * y); set d := jDn m (β * y); set r := Real.sqrt m
  have hc3 : c ^ 3 = c * (1 - s ^ 2) := by linear_combination c * hc2
  have hd3 : d ^ 3 = d * (1 - m * s ^ 2) := by linear_combination d * hd2
  have hr3 : r ^ 3 = r * m := by linear_combination r * hr2
  rw [hc₃]
  ring_nf
  simp only [hd3, hd2, hc3, hc2, hr3, hr2]
  linear_combination
    -A * (d * (1 - m * s ^ 2) + 3 * B * r * c * (1 - m * s ^ 2)) / 2 * hc₁ -
    A * (3 * d * (1 - s ^ 2) + B * r * c * (1 - s ^ 2)) / 2 * hc₁B

/-- Appendix AI, Solution XXXVI (`\ref{A102}`–`\ref{A103}`), with the repaired coefficient
relation `c₁ * A ^ 2 = -(8 * β ^ 2 / √m)` (printed `c₁ A^2 = -8 √m β^2` in `\ref{A103}`). -/
theorem halfGen_sym_sol36
    {c₁ c₃ A B m β : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1)
    (hB : B = Real.sqrt m / (1 - Real.sqrt m))
    (hc₁ : c₁ * A ^ 2 = -(8 * β ^ 2 / Real.sqrt m))
    (hc₃ : c₃ = (6 * Real.sqrt m - (1 + m)) * β ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * Real.sqrt m * jSn m (β * y) / (1 + B * jCn m (β * y) ^ 2)) := by
  have hrm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hrm_lt : Real.sqrt m < 1 := by simpa using Real.sqrt_lt_sqrt hm0.le hm1
  have h1m_ne : 1 - Real.sqrt m ≠ 0 := by linarith
  have hB_nn : 0 ≤ B := by rw [hB]; exact div_nonneg hrm_pos.le (by linarith)
  refine isSymmetricCubicODESolution_of_div_one_add_mul_jCn_sq hm0.le hB_nn
    (fun y ↦ (hasDerivAt_jSn_mul m β y).const_mul (A * Real.sqrt m))
    (fun y ↦ (hasDerivAt_jSn_mul_deriv2 hm0.le β y).const_mul (A * Real.sqrt m)) fun y ↦ ?_
  dsimp only
  obtain ⟨hc2, hd2, hr2⟩ := jacobi_sq_identities hm0.le (β * y)
  set s := jSn m (β * y); set c := jCn m (β * y); set d := jDn m (β * y); set r := Real.sqrt m
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by linear_combination (c ^ 2 + 1 - s ^ 2) * hc2
  have hc6 : c ^ 6 = (1 - s ^ 2) ^ 3 := by
    linear_combination c ^ 2 * hc4 + (1 - s ^ 2) ^ 2 * hc2
  have hm_eq : m = r ^ 2 := hr2.symm
  have hc₁r : c₁ * A ^ 2 * r = -(8 * β ^ 2) := by
    have h0 := congrArg (· * r) hc₁
    rwa [neg_mul, div_mul_cancel₀ _ hrm_pos.ne'] at h0
  rw [hc₃, hB]
  field_simp [h1m_ne]
  ring_nf
  simp only [hd2, hc6, hc4, hc2, hm_eq]
  linear_combination -A * r * s ^ 3 * (1 - r) ^ 2 * hc₁r

/-- Appendix AI, Solution XXXVII (`\ref{A104}`–`\ref{A105}`):
`ϕ(y) = A * dn(β y, m) / (1 + B * cn^2(β y, m))` for `0 ≤ m < 1` and
`B = (1 - √(1 - m)) / √(1 - m)`. -/
theorem halfGen_sym_sol37
    {c₁ c₃ A B m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hB : B = (1 - Real.sqrt (1 - m)) / Real.sqrt (1 - m))
    (hc₁ : c₁ * A ^ 2 = -(8 * β ^ 2 / Real.sqrt (1 - m)))
    (hc₃ : c₃ = (2 - m + 6 * Real.sqrt (1 - m)) * β ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * jDn m (β * y) / (1 + B * jCn m (β * y) ^ 2)) := by
  have hr_pos : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr (by linarith)
  have hr_le : Real.sqrt (1 - m) ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith : 1 - m ≤ 1)
  have hB_nn : 0 ≤ B := by rw [hB]; exact div_nonneg (by linarith) hr_pos.le
  refine isSymmetricCubicODESolution_of_div_one_add_mul_jCn_sq hm0 hB_nn
    (fun y ↦ (hasDerivAt_jDn_mul hm0 β y).const_mul A)
    (fun y ↦ (hasDerivAt_jDn_mul_deriv2 hm0 β y).const_mul A) fun y ↦ ?_
  dsimp only
  obtain ⟨hc2, hd2, hr2⟩ := jacobi_one_sub_identities hm0 hm1 (β * y)
  set s := jSn m (β * y); set c := jCn m (β * y); set d := jDn m (β * y); set r := Real.sqrt (1 - m)
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by linear_combination (c ^ 2 + 1 - s ^ 2) * hc2
  have hc6 : c ^ 6 = (1 - s ^ 2) ^ 3 := by
    linear_combination c ^ 2 * hc4 + (1 - s ^ 2) ^ 2 * hc2
  have hd3 : d ^ 3 = d * (1 - m * s ^ 2) := by linear_combination d * hd2
  have hm_eq : m = 1 - r ^ 2 := by linarith
  have hc₁r : c₁ * A ^ 2 * r = -(8 * β ^ 2) := by
    have h0 := congrArg (· * r) hc₁
    rwa [neg_mul, div_mul_cancel₀ _ hr_pos.ne'] at h0
  rw [hc₃, hB]
  field_simp [hr_pos.ne']
  ring_nf
  simp only [hd3, hc6, hc4, hc2, hm_eq]
  linear_combination -A * d * (1 - (1 - r ^ 2) * s ^ 2) * r * hc₁r

/-- Appendix AI, Solution XXXVIII (`\ref{A106}`–`\ref{A107}`):
`ϕ(y) = A * cn(β y, m) * sn(β y, m) / (1 + B * cn^2(β y, m))` for `0 ≤ m < 1`. -/
theorem halfGen_sym_sol38
    {c₁ c₃ A B m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hB : B = (1 - Real.sqrt (1 - m)) / Real.sqrt (1 - m))
    (hc₁ : c₁ * A ^ 2 = -(8 * (1 - Real.sqrt (1 - m)) ^ 2 * β ^ 2 / Real.sqrt (1 - m)))
    (hc₃ : c₃ = (2 - m - 6 * Real.sqrt (1 - m)) * β ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ A * jCn m (β * y) * jSn m (β * y) / (1 + B * jCn m (β * y) ^ 2)) := by
  have hr_pos : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr (by linarith)
  have hr_le : Real.sqrt (1 - m) ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith : 1 - m ≤ 1)
  have hB_nn : 0 ≤ B := by rw [hB]; exact div_nonneg (by linarith) hr_pos.le
  have hfn :
      (fun y ↦ A * jCn m (β * y) * jSn m (β * y) / (1 + B * jCn m (β * y) ^ 2)) =
      (fun y ↦ A * (jCn m (β * y) * jSn m (β * y)) / (1 + B * jCn m (β * y) ^ 2)) := by
    ext y; ring
  rw [hfn]
  refine isSymmetricCubicODESolution_of_div_one_add_mul_jCn_sq hm0 hB_nn
    (fun y ↦ (hasDerivAt_jSn_jCn_mul m β y).const_mul A)
    (fun y ↦ (hasDerivAt_jSn_jCn_mul_deriv2 hm0 β y).const_mul A) fun y ↦ ?_
  dsimp only
  obtain ⟨hc2, hd2, hr2⟩ := jacobi_one_sub_identities hm0 hm1 (β * y)
  set s := jSn m (β * y); set c := jCn m (β * y); set d := jDn m (β * y); set r := Real.sqrt (1 - m)
  have hc3 : c ^ 3 = c * (1 - s ^ 2) := by linear_combination c * hc2
  have hc5 : c ^ 5 = c * (1 - s ^ 2) ^ 2 := by linear_combination c * (c ^ 2 + 1 - s ^ 2) * hc2
  have hc7 : c ^ 7 = c * (1 - s ^ 2) ^ 3 := by
    linear_combination c ^ 3 * ((c ^ 2 + 1 - s ^ 2) * hc2) + c * (1 - s ^ 2) ^ 2 * hc2
  have hm_eq : m = 1 - r ^ 2 := by linarith
  have hc₁r : c₁ * A ^ 2 * r = -(8 * (1 - r) ^ 2 * β ^ 2) := by
    have h0 := congrArg (· * r) hc₁
    rwa [neg_mul, div_mul_cancel₀ _ hr_pos.ne'] at h0
  rw [hc₃, hB]
  field_simp [hr_pos.ne']
  ring_nf
  simp only [hd2, hc7, hc5, hc3, hm_eq]
  linear_combination -A * c * (1 - s ^ 2) * s ^ 3 * r * hc₁r

/-- Appendix AI, Solution XXXIX (`\ref{A108}`–`\ref{A109}`):
`ϕ(y) = B + A * sn(β y, m) / (D + sn(β y, m))` for `0 < m < 1`, `D > 1`, `A = -2 B`, and
`√m * D ^ 2 = 1`. -/
theorem halfGen_sym_sol39
    {c₁ c₃ A B D m β : ℝ}
    (hm0 : 0 < m) (_hm1 : m < 1)
    (hD : 1 < D)
    (hA : A = -(2 * B))
    (hmD : Real.sqrt m * D ^ 2 = 1)
    (hc₁ : c₁ * A ^ 2 = -(2 * (1 - Real.sqrt m) ^ 2 * β ^ 2))
    (hc₃ : c₃ = (1 + m + 6 * Real.sqrt m) * β ^ 2 / 2) :
    IsSymmetricCubicODESolution c₁ c₃
      (fun y ↦ B + A * jSn m (β * y) / (D + jSn m (β * y))) := by
  have hQ : ∀ y : ℝ, D + jSn m (β * y) ≠ 0 := fun y ↦ by
    have hs := (abs_le.mp (abs_jSn_le_one m (β * y))).1
    linarith
  have hdiv :
      (fun y ↦ B + A * jSn m (β * y) / (D + jSn m (β * y))) =
      fun y ↦ B * (D - jSn m (β * y)) / (D + jSn m (β * y)) := by
    ext y; rw [hA]; field_simp [hQ y]; ring
  rw [hdiv]
  refine isSymmetricCubicODESolution_of_div_add_jSn hm0.le hD
    (N' := fun y ↦ -B * (β * jCn m (β * y) * jDn m (β * y)))
    (N'' := fun y ↦ B * (β ^ 2 * jSn m (β * y) *
      (jDn m (β * y) ^ 2 + m * jCn m (β * y) ^ 2)))
    (fun y ↦ (((hasDerivAt_const y D).sub (hasDerivAt_jSn_mul m β y)).const_mul B).congr_deriv
      (by ring))
    (fun y ↦ ((hasDerivAt_jSn_mul_deriv2 hm0.le β y).const_mul (-B)).congr_deriv (by ring))
    fun y ↦ ?_
  dsimp only
  set s := jSn m (β * y)
  set c := jCn m (β * y)
  set d := jDn m (β * y)
  set r := Real.sqrt m
  have hrm_pos : 0 < r := Real.sqrt_pos.mpr hm0
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination jSn_sq_add_jCn_sq m (β * y)
  have hd2 : d ^ 2 = 1 - m * s ^ 2 := by linear_combination jDn_sq_add_mul_jSn_sq hm0.le (β * y)
  have hm_eq : m = r ^ 2 := (Real.sq_sqrt hm0.le).symm
  have hD2 : D ^ 2 = 1 / r := by field_simp [hrm_pos.ne']; linear_combination hmD
  have hD3 : D ^ 3 = D / r := by linear_combination D * hD2
  have hc₁B : 4 * c₁ * B ^ 2 = -(2 * (1 - r) ^ 2 * β ^ 2) := by
    rw [hA] at hc₁; linear_combination hc₁
  rw [hc₃]
  ring_nf
  simp only [hd2, hc2, hm_eq]
  rw [hD3, hD2]
  field_simp [hrm_pos.ne']
  linear_combination B * (-D + 3 * s - 3 * r * D * s ^ 2 + r * s ^ 3) / 2 * hc₁B

private theorem isCubicPhiODESolution_add_div_of_quartic
    {c₁ c₂ c₃ A B q₀ q₁ q₂ q₃ q₄ : ℝ} {Q Q' Q'' : ℝ → ℝ}
    (hQ_ne : ∀ y : ℝ, Q y ≠ 0)
    (hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y)
    (hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y)
    (hQ'_sq : ∀ y : ℝ,
      Q' y ^ 2 = q₀ + q₁ * Q y + q₂ * Q y ^ 2 + q₃ * Q y ^ 3 + q₄ * Q y ^ 4)
    (hQ''_eq : ∀ y : ℝ,
      2 * Q'' y = q₁ + 2 * q₂ * Q y + 3 * q₃ * Q y ^ 2 + 4 * q₄ * Q y ^ 3)
    (he0 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = A * q₃ / 2)
    (he1 : (c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2) * A = A * q₂)
    (he2 : (3 * c₁ * B + c₂) * A ^ 2 = 3 * A * q₁ / 2)
    (he3 : c₁ * A ^ 3 = 2 * A * q₀) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ B + A / Q y) := by
  have hdiv : (fun y ↦ B + A / Q y) = fun y ↦ (B * Q y + A) / Q y := by
    ext y; field_simp [hQ_ne y]
  rw [hdiv]
  refine isCubicPhiODESolution_of_div
    (N := fun y ↦ B * Q y + A) (N' := fun y ↦ B * Q' y) (N'' := fun y ↦ B * Q'' y)
    (Q := Q) (Q' := Q') (Q'' := Q'') hQ_ne
    (fun y ↦ ((hQ' y).const_mul B).add_const A) (fun y ↦ (hQ'' y).const_mul B) hQ' hQ'' fun y ↦ ?_
  have h1 := hQ'_sq y
  have h2 := hQ''_eq y
  linear_combination
    2 * A * h1 - A * Q y / 2 * h2 - Q y ^ 3 * he0 - Q y ^ 2 * he1 - Q y * he2 - he3

private theorem isCubicPhiODESolution_add_div_cosh_sq
    {c₁ c₂ c₃ A B D β : ℝ}
    (hB_gt : -1 < B) (hB_lt : B < 0)
    (he0 : (c₃ + c₂ * D + c₁ * D ^ 2) * D = 0)
    (he1 : (c₃ + 2 * c₂ * D + 3 * c₁ * D ^ 2) * A = 4 * A * β ^ 2)
    (he2 : (3 * c₁ * D + c₂) * A ^ 2 = -6 * A * (1 + 2 * B) * β ^ 2)
    (he3 : c₁ * A ^ 3 = 8 * A * B * (1 + B) * β ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ D + A / (B + Real.cosh (β * y) ^ 2)) := by
  have hQ : ∀ y : ℝ, B + Real.cosh (β * y) ^ 2 ≠ 0 := fun y ↦ by
    have hc1 : 1 ≤ Real.cosh (β * y) := Real.one_le_cosh (β * y)
    nlinarith
  refine isCubicPhiODESolution_add_div_of_quartic
    (q₀ := 4 * B * (1 + B) * β ^ 2) (q₁ := -4 * (1 + 2 * B) * β ^ 2)
    (q₂ := 4 * β ^ 2) (q₃ := 0) (q₄ := 0) hQ
    (fun y ↦ (hasDerivAt_cosh_sq_mul β y).const_add B)
    (fun y ↦ hasDerivAt_cosh_sq_mul_deriv2 β y)
    (fun y ↦ by
      have hid := Real.cosh_sq_sub_sinh_sq (β * y)
      linear_combination -4 * β ^ 2 * Real.cosh (β * y) ^ 2 * hid)
    (fun y ↦ by
      have hid := Real.cosh_sq_sub_sinh_sq (β * y)
      linear_combination -4 * β ^ 2 * hid)
    (by linear_combination he0) (by linear_combination he1) (by linear_combination he2)
      (by linear_combination he3)

private theorem isCubicPhiODESolution_add_div_cos
    {c₁ c₂ c₃ A B D β : ℝ}
    (hD : 1 < D)
    (he0 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = 0)
    (he1 : (c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2) * A = -(A * β ^ 2))
    (he2 : (3 * c₁ * B + c₂) * A ^ 2 = 3 * A * D * β ^ 2)
    (he3 : c₁ * A ^ 3 = -(2 * A * (D ^ 2 - 1) * β ^ 2)) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ B + A / (D + Real.cos (β * y))) := by
  have hQ : ∀ y : ℝ, D + Real.cos (β * y) ≠ 0 := fun y ↦ by
    have hc := Real.neg_one_le_cos (β * y)
    linarith
  refine isCubicPhiODESolution_add_div_of_quartic
    (q₀ := -(D ^ 2 - 1) * β ^ 2) (q₁ := 2 * D * β ^ 2)
    (q₂ := -(β ^ 2)) (q₃ := 0) (q₄ := 0) hQ
    (fun y ↦ (hasDerivAt_cos_mul β y).const_add D)
    (fun y ↦ hasDerivAt_cos_mul_deriv2 β y)
    (fun y ↦ by
      have hid := Real.sin_sq_add_cos_sq (β * y)
      linear_combination β ^ 2 * hid)
    (fun _ ↦ by ring)
    (by linear_combination he0) (by linear_combination he1) (by linear_combination he2)
      (by linear_combination he3)

/-! ### Appendix A: Asymmetric Cubic ODE Solutions (`\ref{A1}`–`\ref{A77}`, I–XXIV) -/

/-- Appendix A, Solution I (`\ref{A3}`–`\ref{A4}`), with repaired `c₁ * B ^ 2 = -(2 * β ^ 2)`
and `c₂ = -(3 * c₁ * A)` (printed `B^2 = A^2` and `c₂ = 3 c₁ A` in `\ref{A4}`). -/
theorem halfGen_sol1 {c₁ c₂ c₃ A B β : ℝ}
    (hc₁A : c₁ * A ^ 2 = -(β ^ 2)) (hc₁B : c₁ * B ^ 2 = -(2 * β ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * A)) (hc₃ : c₃ = 2 * c₁ * A ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ A + B * sech (β * y)) :=
  isCubicPhiODESolution_add_const (halfGen_sym_sol25 hc₁B rfl) (by linarith) hc₂ hc₃

/-- Appendix A, Solution II (`\ref{A5}`–`\ref{A9}`), with the consistent `+ c₂` signs in
`\ref{A6}`–`\ref{A8}`: `ϕ(y) = B + A / (D + sech(β y))` for `D > 1`. -/
theorem halfGen_sol2 {c₁ c₂ c₃ A B D β : ℝ} (hD : 1 < D)
    (hA6 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = 2 * A * D * β ^ 2)
    (hA7 : c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2 = (1 - 6 * D ^ 2) * β ^ 2)
    (hA8 : (3 * c₁ * B + c₂) * A = 3 * D * (2 * D ^ 2 - 1) * β ^ 2)
    (hA9 : c₁ * A ^ 2 = -(2 * D ^ 2 * (D ^ 2 - 1) * β ^ 2)) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ B + A / (D + sech (β * y))) := by
  have hQ : ∀ y : ℝ, D + sech (β * y) ≠ 0 := fun y ↦ by have hs := sech_pos (β * y); linarith
  refine isCubicPhiODESolution_add_div_of_quartic
    (q₀ := -D ^ 2 * (D ^ 2 - 1) * β ^ 2) (q₁ := 2 * D * (2 * D ^ 2 - 1) * β ^ 2)
    (q₂ := (1 - 6 * D ^ 2) * β ^ 2) (q₃ := 4 * D * β ^ 2) (q₄ := -β ^ 2) hQ
    (fun y ↦ (hasDerivAt_sech_mul β y).const_add D)
    (fun y ↦ hasDerivAt_sech_mul_deriv2 β y)
    (fun y ↦ by
      have hid := sech_sq_add_tanh_sq (β * y)
      linear_combination β ^ 2 * sech (β * y) ^ 2 * hid)
    (fun y ↦ by
      have hid := sech_sq_add_tanh_sq (β * y)
      linear_combination 2 * β ^ 2 * sech (β * y) * hid)
    (by linear_combination hA6) (by linear_combination A * hA7)
    (by linear_combination A * hA8) (by linear_combination A * hA9)

/-- Appendix A, Solution II cubic parameter reduction (`\ref{A10}`–`\ref{A11}`): eliminating
`c₁, c₂, c₃` from `\ref{A6}`–`\ref{A9}` yields the cubic `\ref{A10}` for `r = B / A`, whose
roots are `r = -1 / D` and `r = -((4 D^2 - 1) ± √(8 D^2 + 1)) / (4 D (D^2 - 1))`. -/
theorem halfGen_sol2_cubic_reduction {c₁ c₂ c₃ A B D β r : ℝ}
    (hD : 1 < D) (hA : A ≠ 0) (hβ : β ≠ 0) (hr : B = A * r)
    (hA6 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = 2 * A * D * β ^ 2)
    (hA7 : c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2 = (1 - 6 * D ^ 2) * β ^ 2)
    (hA8 : (3 * c₁ * B + c₂) * A = 3 * D * (2 * D ^ 2 - 1) * β ^ 2)
    (hA9 : c₁ * A ^ 2 = -(2 * D ^ 2 * (D ^ 2 - 1) * β ^ 2)) :
    2 * D ^ 2 * (D ^ 2 - 1) * r ^ 3 + 3 * D * (2 * D ^ 2 - 1) * r ^ 2 +
      (6 * D ^ 2 - 1) * r + 2 * D = 0 ∧
    (r = -1 / D ∨
      r = -((4 * D ^ 2 - 1) + Real.sqrt (8 * D ^ 2 + 1)) / (4 * D * (D ^ 2 - 1)) ∨
      r = -((4 * D ^ 2 - 1) - Real.sqrt (8 * D ^ 2 + 1)) / (4 * D * (D ^ 2 - 1))) := by
  have hcub :
      (2 * D ^ 2 * (D ^ 2 - 1) * r ^ 3 + 3 * D * (2 * D ^ 2 - 1) * r ^ 2 +
        (6 * D ^ 2 - 1) * r + 2 * D) * (A ^ 3 * β ^ 2) = 0 := by
    rw [hr] at hA6 hA7 hA8
    linear_combination -A ^ 2 * hA6 + A ^ 3 * r * hA7 - A ^ 3 * r ^ 2 * hA8 + A ^ 3 * r ^ 3 * hA9
  have hroot :
      2 * D ^ 2 * (D ^ 2 - 1) * r ^ 3 + 3 * D * (2 * D ^ 2 - 1) * r ^ 2 +
        (6 * D ^ 2 - 1) * r + 2 * D = 0 :=
    (mul_eq_zero.mp hcub).resolve_right (mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 2 hβ))
  refine ⟨hroot, ?_⟩
  have hfac : (D * r + 1) * (2 * D * (D ^ 2 - 1) * r ^ 2 + (4 * D ^ 2 - 1) * r + 2 * D) = 0 := by
    linear_combination hroot
  have hD0 : D ≠ 0 := by linarith
  have hD1 : D ^ 2 - 1 ≠ 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with hlin | hquad
  · left; field_simp [hD0]; linarith
  · right
    set s := Real.sqrt (8 * D ^ 2 + 1)
    have hsq : s ^ 2 = 8 * D ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hdiff :
        (4 * D * (D ^ 2 - 1) * r + (4 * D ^ 2 - 1) - s) *
        (4 * D * (D ^ 2 - 1) * r + (4 * D ^ 2 - 1) + s) = 0 := by
      linear_combination 8 * D * (D ^ 2 - 1) * hquad - hsq
    have hden : 4 * D * (D ^ 2 - 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD0) hD1
    rcases mul_eq_zero.mp hdiff with hm | hp
    · right; field_simp [hden]; linear_combination hm
    · left; field_simp [hden]; linear_combination hp

/-- Appendix A, Solution II Case I (`\ref{A12}`): when `B = -A / D`,
`ϕ(y) = B + A / (D + sech(β y))` solves `\ref{A1}` with `c₁ A^2 = -2 D^2 (D^2 - 1) β^2`,
`c₂ A = 3 D β^2`, and `c₃ = β^2`. -/
theorem halfGen_sol2_case1 {c₁ c₂ c₃ A B D β : ℝ}
    (hD : 1 < D) (hB : B = -A / D)
    (hc₁ : c₁ * A ^ 2 = -(2 * D ^ 2 * (D ^ 2 - 1) * β ^ 2))
    (hc₂ : c₂ * A = 3 * D * β ^ 2) (hc₃ : c₃ = β ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ B + A / (D + sech (β * y))) := by
  have hD0 : D ≠ 0 := by linarith
  refine halfGen_sol2 hD ?_ ?_ ?_ hc₁
  · rw [hB, hc₃]; field_simp [hD0]; linear_combination -A * hc₁ + A * D * hc₂
  · rw [hB, hc₃]; field_simp [hD0]; linear_combination -2 * D * hc₂ + 3 * hc₁
  · rw [hB]; field_simp [hD0]; linear_combination -3 * hc₁ + D * hc₂

/-- Appendix A, Solution II Case II (`\ref{A13}`): for either quadratic root `r` of
`2 D (D^2 - 1) r^2 + (4 D^2 - 1) r + 2 D = 0` with `B = A * r`, `ϕ(y) = B + A / (D + sech(β y))`
solves `\ref{A1}`. -/
theorem halfGen_sol2_case2 {c₁ c₂ c₃ A B D β r : ℝ}
    (hD : 1 < D) (hr : 2 * D * (D ^ 2 - 1) * r ^ 2 + (4 * D ^ 2 - 1) * r + 2 * D = 0)
    (hB : B = A * r) (hc₁ : c₁ * A ^ 2 = -(2 * D ^ 2 * (D ^ 2 - 1) * β ^ 2))
    (hc₂ : c₂ * A = -(3 * c₁ * A ^ 2 * r) + 3 * D * (2 * D ^ 2 - 1) * β ^ 2)
    (hc₃ : c₃ = 3 * c₁ * A ^ 2 * r ^ 2 - 6 * D * (2 * D ^ 2 - 1) * r * β ^ 2 -
      (6 * D ^ 2 - 1) * β ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ B + A / (D + sech (β * y))) := by
  refine halfGen_sol2 hD ?_ ?_ ?_ hc₁
  · rw [hB, hc₃]
    linear_combination r ^ 2 * A * hc₂ + r ^ 3 * A * hc₁ - A * β ^ 2 * (D * r + 1) * hr
  · rw [hB, hc₃]; linear_combination 2 * r * hc₂
  · rw [hB]; linear_combination hc₂

/-- Appendix A, Solution III (`\ref{A14}`–`\ref{A15}`), with repaired sign
`c₂ * A = -(6 * (1 - 2 * |B|) * β ^ 2)` (printed `+6 (1 - 2 |B|) β^2` in `\ref{A15}`). -/
theorem halfGen_sol3 {c₁ c₂ c₃ A B β : ℝ}
    (hB_gt : -1 < B) (hB_lt : B < 0)
    (hc₁ : c₁ * A ^ 2 = -(8 * |B| * (1 - |B|) * β ^ 2))
    (hc₂ : c₂ * A = -(6 * (1 - 2 * |B|) * β ^ 2)) (hc₃ : c₃ = 4 * β ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ A / (B + Real.cosh (β * y) ^ 2)) := by
  have hab : |B| = -B := abs_of_neg hB_lt
  have h := isCubicPhiODESolution_add_div_cosh_sq
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (A := A) (D := 0) (β := β) hB_gt hB_lt
    (by ring) (by rw [hc₃]; ring)
    (by rw [hab] at hc₂; linear_combination A * hc₂)
    (by rw [hab] at hc₁; linear_combination A * hc₁)
  simpa only [zero_add] using h

/-- Appendix A, Solution IV (`\ref{A16}`–`\ref{A20}`), with consistent `+ c₂` sign in
`\ref{A17}` and sign `+6 (1 - 2 |B|) β^2` in `\ref{A20}` matching the quadratic `\ref{A21}`. -/
theorem halfGen_sol4 {c₁ c₂ c₃ A B D β : ℝ}
    (hB_gt : -1 < B) (hB_lt : B < 0)
    (hA17 : (c₁ * D ^ 2 + c₂ * D + c₃) * D = 0)
    (hA18 : c₁ * A ^ 2 = -(8 * |B| * (1 - |B|) * β ^ 2))
    (hA19 : 3 * c₁ * D ^ 2 + 2 * c₂ * D + c₃ = 4 * β ^ 2)
    (hA20 : (3 * c₁ * D + c₂) * A = 6 * (1 - 2 * |B|) * β ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ D - A / (B + Real.cosh (β * y) ^ 2)) := by
  have hab : |B| = -B := abs_of_neg hB_lt
  have h := isCubicPhiODESolution_add_div_cosh_sq
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (A := -A) (D := D) (β := β) hB_gt hB_lt
    (by linear_combination hA17) (by linear_combination -A * hA19)
    (by rw [hab] at hA20; linear_combination A * hA20)
    (by rw [hab] at hA18; linear_combination -A * hA18)
  convert h using 1
  ext y; ring

/-- Appendix A, Solution IV quadratic parameter reduction (`\ref{A21}`–`\ref{A22}`): eliminating
`c₁, c₂, c₃` yields `4 |B| (1 - |B|) r^2 - 3 (2 |B| - 1) r - 2 = 0` for `r = D / A` (`D ≠ 0`),
solved by `r = (3 (2 |B| - 1) ± √(4 B^2 - 4 |B| + 9)) / (8 |B| (1 - |B|))`. -/
theorem halfGen_sol4_quadratic_reduction {c₁ c₂ c₃ A B D β r : ℝ}
    (hB_gt : -1 < B) (hB_lt : B < 0)
    (hA : A ≠ 0) (hD : D ≠ 0) (hβ : β ≠ 0) (hr : D = A * r)
    (hA17 : c₁ * D ^ 2 + c₂ * D + c₃ = 0)
    (hA18 : c₁ * A ^ 2 = -(8 * |B| * (1 - |B|) * β ^ 2))
    (hA19 : c₁ * D ^ 2 - c₃ = 4 * β ^ 2)
    (hA20 : (3 * c₁ * D + c₂) * A = 6 * (1 - 2 * |B|) * β ^ 2) :
    4 * |B| * (1 - |B|) * r ^ 2 - 3 * (2 * |B| - 1) * r - 2 = 0 ∧
    (r = (3 * (2 * |B| - 1) + Real.sqrt (4 * B ^ 2 - 4 * |B| + 9)) /
        (8 * |B| * (1 - |B|)) ∨
     r = (3 * (2 * |B| - 1) - Real.sqrt (4 * B ^ 2 - 4 * |B| + 9)) /
        (8 * |B| * (1 - |B|))) := by
  have hab : |B| = -B := abs_of_neg hB_lt
  have hquad0 :
      (4 * |B| * (1 - |B|) * r ^ 2 - 3 * (2 * |B| - 1) * r - 2) * (-(2 * β ^ 4)) = 0 := by
    rw [hr] at hA17 hA19 hA20
    linear_combination -β ^ 2 * hA17 - β ^ 2 * hA19 + β ^ 2 * r * hA20 - β ^ 2 * r ^ 2 * hA18
  have hquad : 4 * |B| * (1 - |B|) * r ^ 2 - 3 * (2 * |B| - 1) * r - 2 = 0 :=
    (mul_eq_zero.mp hquad0).resolve_right
      (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero 4 hβ)))
  have _ := hA; have _ := hD
  refine ⟨hquad, ?_⟩
  have hdisc_nn : 0 ≤ 4 * B ^ 2 - 4 * |B| + 9 := by
    rw [hab]; nlinarith [sq_nonneg (2 * B + 1)]
  set s := Real.sqrt (4 * B ^ 2 - 4 * |B| + 9)
  have hsq : s ^ 2 = 4 * B ^ 2 - 4 * |B| + 9 := Real.sq_sqrt hdisc_nn
  have hab_sq : |B| ^ 2 = B ^ 2 := sq_abs B
  have hdiff :
      (8 * |B| * (1 - |B|) * r - 3 * (2 * |B| - 1) - s) *
      (8 * |B| * (1 - |B|) * r - 3 * (2 * |B| - 1) + s) = 0 := by
    linear_combination 16 * |B| * (1 - |B|) * hquad - hsq + 4 * hab_sq
  have hB0 : B ≠ 0 := by linarith
  have h1B : 1 + B ≠ 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hm | hp
  · left; rw [hab] at hm ⊢; field_simp [hB0, h1B]; linear_combination -hm
  · right; rw [hab] at hp ⊢; field_simp [hB0, h1B]; linear_combination -hp

/-- Appendix A, Solution V (`\ref{A23}`–`\ref{A24}`), with repaired `c₂ = -(3 * c₁ * B)`
(printed `c₂ = 3 c₁ B` in `\ref{A24}`). -/
theorem halfGen_sol5 {c₁ c₂ c₃ A B D β : ℝ}
    (hD : 1 < D) (hc₁A : c₁ * A ^ 2 = -(2 * (D ^ 2 - 1) * β ^ 2))
    (hc₁B : c₁ * B ^ 2 = -(β ^ 2)) (hc₂ : c₂ = -(3 * c₁ * B)) (hc₃ : c₃ = 2 * c₁ * B ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ B + A * sech (β * y) / (D + Real.tanh (β * y))) :=
  isCubicPhiODESolution_add_const (halfGen_sym_sol26 hD hc₁A rfl) (by linarith) hc₂ hc₃

/-- Appendix A, Solution VI (`\ref{A25}`–`\ref{A26}`):
`ϕ(y) = A / (D + cos(β y))` for `D > 1` (with `c₂ * A = 3 * D * β ^ 2`, corresponding to `A < 0`
when `c₂ < 0` and `|c₂| * (-A) = 3 * D * β ^ 2`). -/
theorem halfGen_sol6 {c₁ c₂ c₃ A D β : ℝ}
    (hD : 1 < D) (hc₁ : c₁ * A ^ 2 = -(2 * (D ^ 2 - 1) * β ^ 2))
    (hc₂ : c₂ * A = 3 * D * β ^ 2) (hc₃ : c₃ = -(β ^ 2)) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ A / (D + Real.cos (β * y))) := by
  have h := isCubicPhiODESolution_add_div_cos
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (A := A) (B := 0) (β := β) hD
    (by ring) (by rw [hc₃]; ring)
    (by linear_combination A * hc₂) (by linear_combination A * hc₁)
  simpa only [zero_add] using h

/-- Appendix A, Solution VII (`\ref{A27}`–`\ref{A28}`):
`ϕ(y) = (A + B cos(β y)) / (D + cos(β y))` for `D > 1`, under the quadratic compatibility
condition `A ^ 2 + B * D * A - 2 * B ^ 2 = 0` implied by matching all four powers of
`D + cos(β y)`. -/
theorem halfGen_sol7 {c₁ c₂ c₃ A B D β : ℝ}
    (hD : 1 < D) (hB : B ≠ 0) (hBDA : B * D - A ≠ 0)
    (hcompat : A ^ 2 + B * D * A - 2 * B ^ 2 = 0)
    (hc₁ : (B * D - A) * c₁ * B ^ 2 = -((A + 2 * B * D) * β ^ 2))
    (hc₂ : (B * D - A) * c₂ * B = 3 * (A + B * D) * β ^ 2)
    (hc₃ : (B * D - A) * c₃ = -((2 * A + B * D) * β ^ 2)) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ (A + B * Real.cos (β * y)) / (D + Real.cos (β * y))) := by
  have hQ : ∀ y : ℝ, D + Real.cos (β * y) ≠ 0 := fun y ↦ by
    have hc := Real.neg_one_le_cos (β * y)
    linarith
  have he0 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = 0 := by
    have hmul : (B * D - A) * ((c₃ + c₂ * B + c₁ * B ^ 2) * B) = 0 := by
      linear_combination B * hc₃ + B * hc₂ + B * hc₁
    exact (mul_eq_zero.mp hmul).resolve_left hBDA
  have he1 : (c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2) * (A - B * D) = -((A - B * D) * β ^ 2) := by
    linear_combination -hc₃ - 2 * hc₂ - 3 * hc₁
  have he2 : (3 * c₁ * B + c₂) * (A - B * D) ^ 2 = 3 * (A - B * D) * D * β ^ 2 := by
    have hmul :
        B * ((3 * c₁ * B + c₂) * (A - B * D) ^ 2 - 3 * (A - B * D) * D * β ^ 2) = 0 := by
      linear_combination -(A - B * D) * (3 * hc₁ + hc₂)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hB)
  have he3 : c₁ * (A - B * D) ^ 3 = -(2 * (A - B * D) * (D ^ 2 - 1) * β ^ 2) := by
    have hmul :
        B ^ 2 * (c₁ * (A - B * D) ^ 3 + 2 * (A - B * D) * (D ^ 2 - 1) * β ^ 2) = 0 := by
      linear_combination -(A - B * D) ^ 2 * hc₁ + (A - B * D) * β ^ 2 * hcompat
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hB))
  have h := isCubicPhiODESolution_add_div_cos
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (A := A - B * D) (B := B) (β := β) hD he0 he1 he2 he3
  convert h using 1
  ext y; field_simp [hQ y]; ring

/-- Appendix A, Solution VIII (`\ref{A29}`–`\ref{A30}`):
`ϕ(y) = A / (B + y^2)` for `B > 0` (`c₁ * A ^ 2 = -8 * B`, `c₂ * A = 6`, `c₃ = 0`, so `A < 0`
gives `c₂ < 0` with `|c₂| * (-A) = 6`). -/
theorem halfGen_sol8 {c₁ c₂ c₃ A B : ℝ}
    (hB : 0 < B) (hc₁ : c₁ * A ^ 2 = -(8 * B)) (hc₂ : c₂ * A = 6) (hc₃ : c₃ = 0) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ A / (B + y ^ 2)) := by
  have hQ : ∀ y : ℝ, B + y ^ 2 ≠ 0 := fun y ↦ by positivity
  refine isCubicPhiODESolution_of_div
    (N := fun _ ↦ A) (N' := fun _ ↦ 0) (N'' := fun _ ↦ 0)
    (Q := fun y ↦ B + y ^ 2) (Q' := fun y ↦ 2 * y) (Q'' := fun _ ↦ 2)
    hQ (fun y ↦ hasDerivAt_const y A) (fun y ↦ hasDerivAt_const y 0)
    (fun y ↦ by
      have h : HasDerivAt (fun t ↦ B + t * t) (2 * y) y :=
        (((hasDerivAt_id y).mul (hasDerivAt_id y)).const_add B).congr_deriv
          (by change 1 * y + y * 1 = 2 * y; ring)
      convert h using 2; ring)
    (fun y ↦ ((hasDerivAt_id y).const_mul 2).congr_deriv (by ring)) fun y ↦ ?_
  rw [hc₃]
  linear_combination -A * hc₁ - A * (B + y ^ 2) * hc₂

/-- Appendix A, Solution IX (`\ref{A31}`–`\ref{A32}`), with the repaired numerator shift
`3 * B = -D` and amplitude relation `2 * D * c₁ * A ^ 2 = -9` (printed `B > 0` and
`|c₁| A^2 = -9 / D` in `\ref{A31}`–`\ref{A32}`). -/
theorem halfGen_sol9 {c₁ c₂ c₃ A B D : ℝ}
    (hD : 0 < D) (hB : 3 * B = -D) (hc₁ : 2 * D * c₁ * A ^ 2 = -9)
    (hc₂ : c₂ = -(2 * c₁ * A)) (hc₃ : c₃ = c₁ * A ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ A * (y ^ 2 + B) / (D + y ^ 2)) := by
  have hQ : ∀ y : ℝ, D + y ^ 2 ≠ 0 := fun y ↦ by positivity
  refine isCubicPhiODESolution_of_div
    (N := fun y ↦ A * (y ^ 2 + B)) (N' := fun y ↦ 2 * A * y) (N'' := fun _ ↦ 2 * A)
    (Q := fun y ↦ D + y ^ 2) (Q' := fun y ↦ 2 * y) (Q'' := fun _ ↦ 2) hQ
    (fun y ↦ by
      have h : HasDerivAt (fun t ↦ A * (t * t + B)) (2 * A * y) y :=
        ((((hasDerivAt_id y).mul (hasDerivAt_id y)).add_const B).const_mul A).congr_deriv
          (by change A * (1 * y + y * 1) = 2 * A * y; ring)
      convert h using 2; ring)
    (fun y ↦ ((hasDerivAt_id y).const_mul (2 * A)).congr_deriv (by ring))
    (fun y ↦ by
      have h : HasDerivAt (fun t ↦ D + t * t) (2 * y) y :=
        (((hasDerivAt_id y).mul (hasDerivAt_id y)).const_add D).congr_deriv
          (by change 1 * y + y * 1 = 2 * y; ring)
      convert h using 2; ring)
    (fun y ↦ ((hasDerivAt_id y).const_mul 2).congr_deriv (by ring)) fun y ↦ ?_
  have hB' : B = -D / 3 := by linarith
  rw [hB', hc₂, hc₃]
  linear_combination -8 * A * D * (3 * y ^ 2 - D) / 27 * hc₁

private theorem cubic_param_reduction
    {c₁ c₂ c₃ A B D β r z p₀ p₁ p₂ p₃ : ℝ}
    (hB : B ≠ 0) (hβ : β ≠ 0) (hr : A = B * r) (hz : r = z - D)
    (he0 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = p₀ * A * β ^ 2)
    (he1 : c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2 = p₁ * β ^ 2)
    (he2 : (3 * c₁ * B + c₂) * A = p₂ * β ^ 2)
    (he3 : c₁ * A ^ 2 = p₃ * β ^ 2) :
    p₀ * r ^ 3 - p₁ * r ^ 2 + p₂ * r - p₃ = 0 ∧
    p₀ * z ^ 3 - (3 * p₀ * D + p₁) * z ^ 2 +
      (3 * p₀ * D ^ 2 + 2 * p₁ * D + p₂) * z -
      (p₀ * D ^ 3 + p₁ * D ^ 2 + p₂ * D + p₃) = 0 := by
  have hcub0 : (p₀ * r ^ 3 - p₁ * r ^ 2 + p₂ * r - p₃) * (B * β ^ 2) = 0 := by
    rw [hr] at he0 he2 he3
    linear_combination -r ^ 2 * he0 + B * r ^ 2 * he1 - B * r * he2 + B * he3
  have hcub : p₀ * r ^ 3 - p₁ * r ^ 2 + p₂ * r - p₃ = 0 :=
    (mul_eq_zero.mp hcub0).resolve_right (mul_ne_zero hB (pow_ne_zero 2 hβ))
  refine ⟨hcub, ?_⟩
  rw [hz] at hcub
  linear_combination hcub

/-- Appendix A, Solution X (`\ref{A33}`–`\ref{A34}`), with repaired `c₂ = -(3 * c₁ * A)` and
`c₃ = 2 * c₁ * A ^ 2` (printed `c₃ = 2 c₂ A^2` and `c₂ = 3 c₁ A` in `\ref{A34}`). -/
theorem halfGen_sol10 {c₁ c₂ c₃ A B m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hc₁A : c₁ * A ^ 2 = -((2 - m) * β ^ 2)) (hc₁B : c₁ * B ^ 2 = -(2 * β ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * A)) (hc₃ : c₃ = 2 * c₁ * A ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ A + B * jDn m (β * y)) :=
  isCubicPhiODESolution_add_const (halfGen_sym_sol27 hm0 hm1 hc₁B rfl) (by linarith) hc₂ hc₃

/-- Appendix A, Solution XI (`\ref{A35}`–`\ref{A36}`), with repaired
`c₁ * B ^ 2 = -(2 * m * β ^ 2)`, `c₂ = -(3 * c₁ * A)`, and `c₃ = 2 * c₁ * A ^ 2`. -/
theorem halfGen_sol11 {c₁ c₂ c₃ A B m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hc₁A : c₁ * A ^ 2 = -((2 * m - 1) * β ^ 2)) (hc₁B : c₁ * B ^ 2 = -(2 * m * β ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * A)) (hc₃ : c₃ = 2 * c₁ * A ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ A + B * jCn m (β * y)) :=
  isCubicPhiODESolution_add_const (halfGen_sym_sol28 hm0 hm1 hc₁B rfl) (by linarith) hc₂ hc₃

/-- Appendix A, Solution XII (`\ref{A37}`–`\ref{A38}`), with repaired
`c₁ * A ^ 2 = -((1 + m) * β ^ 2 / 2)` and `c₂ = -(3 * c₁ * A)`. -/
theorem halfGen_sol12 {c₁ c₂ c₃ A B m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hc₁A : c₁ * A ^ 2 = -((1 + m) * β ^ 2 / 2)) (hc₁B : 2 * c₁ * B ^ 2 = -(β ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * A)) (hc₃ : c₃ = 2 * c₁ * A ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ A + B * (jDn m (β * y) + Real.sqrt m * jCn m (β * y))) := by
  convert isCubicPhiODESolution_add_const
    (halfGen_sym_sol29 hm0 hm1 rfl hc₁B rfl) (by linarith) hc₂ hc₃ using 1
  ext y; ring

/-- Appendix A, Solution XIII (`\ref{A39}`–`\ref{A40}`), with repaired `c₂ = -(3 * c₁ * A)` and
`c₃ = 2 * c₁ * A ^ 2`. -/
theorem halfGen_sol13 {c₁ c₂ c₃ A B m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hc₁A : c₁ * A ^ 2 = -((2 - m) * β ^ 2)) (hc₁B : c₁ * B ^ 2 = -(2 * β ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * A)) (hc₃ : c₃ = 2 * c₁ * A ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ A + B * Real.sqrt (1 - m) / jDn m (β * y)) :=
  isCubicPhiODESolution_add_const (halfGen_sym_sol30 hm0 hm1 hc₁B rfl) (by linarith) hc₂ hc₃

/-- Appendix A, Solution XIV (`\ref{A41}`–`\ref{A42}`):
`ϕ(y) = D + A * dn(β y, m) + B * √(1 - m) / dn(β y, m)` for `B = ±A`. -/
theorem halfGen_sol14 {c₁ c₂ c₃ A B D σ m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hσ : σ ^ 2 = 1) (hB : B = σ * A)
    (hc₁A : c₁ * A ^ 2 = -(2 * β ^ 2))
    (hc₁D : c₁ * D ^ 2 = -((2 - m + 6 * σ * Real.sqrt (1 - m)) * β ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * D)) (hc₃ : c₃ = 2 * c₁ * D ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ D + A * jDn m (β * y) + B * Real.sqrt (1 - m) / jDn m (β * y)) := by
  convert isCubicPhiODESolution_add_const
    (halfGen_sym_sol31 hm0 hm1 hσ hB hc₁A rfl) (by linarith) hc₂ hc₃ using 1
  ext y; ring

/-- Appendix A, Solution XV (`\ref{A43}`–`\ref{A44}`), with repaired `c₂ = -(3 * c₁ * A)` and
`c₃ = 2 * c₁ * A ^ 2`. -/
theorem halfGen_sol15 {c₁ c₂ c₃ A B m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hc₁A : c₁ * A ^ 2 = -((2 * m - 1) * β ^ 2)) (hc₁B : c₁ * B ^ 2 = -(2 * β ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * A)) (hc₃ : c₃ = 2 * c₁ * A ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ A + B * Real.sqrt (m * (1 - m)) * jSn m (β * y) / jDn m (β * y)) :=
  isCubicPhiODESolution_add_const (halfGen_sym_sol32 hm0 hm1 hc₁B rfl) (by linarith) hc₂ hc₃

/-- Appendix A, Solution XVI (`\ref{A45}`–`\ref{A45a}`), with the repaired `1/dn` term
`A * √(1 - m) / dn(β y, m)` matching the prose `"not only 1/dn(y,m) and sn/dn(y,m) but even
their superposition"`. -/
theorem halfGen_sol16 {c₁ c₂ c₃ A B D m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hB : B ^ 2 = A ^ 2)
    (hc₁A : 2 * c₁ * A ^ 2 = -(β ^ 2)) (hc₁D : c₁ * D ^ 2 = -((1 + m) * β ^ 2 / 2))
    (hc₂ : c₂ = -(3 * c₁ * D)) (hc₃ : c₃ = 2 * c₁ * D ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ D + A * Real.sqrt (1 - m) / jDn m (β * y) +
        B * Real.sqrt (m * (1 - m)) * jSn m (β * y) / jDn m (β * y)) := by
  convert isCubicPhiODESolution_add_const
    (halfGen_sym_sol33 hm0 hm1 hB hc₁A rfl) (by linarith) hc₂ hc₃ using 1
  ext y; ring

/-- Appendix A, Solution XVII (`\ref{A46}`–`\ref{A47}`), with repaired `c₂ = -(3 * c₁ * B)`:
`ϕ(y) = B + A * dn(β y, m) / (D + sn(β y, m))` for `0 < m < 1`, `D > 1`, and `m * D ^ 2 = 1`. -/
theorem halfGen_sol17 {c₁ c₂ c₃ A B D m β : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hD : 1 < D) (hmD : m * D ^ 2 = 1)
    (hc₁A : 2 * m * c₁ * A ^ 2 = -((1 - m) * β ^ 2))
    (hc₁B : c₁ * B ^ 2 = -((1 + m) * β ^ 2 / 2))
    (hc₂ : c₂ = -(3 * c₁ * B)) (hc₃ : c₃ = 2 * c₁ * B ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ B + A * jDn m (β * y) / (D + jSn m (β * y))) :=
  isCubicPhiODESolution_add_const
    (halfGen_sym_sol34 hm0 hm1 hD hmD hc₁A rfl) (by linarith) hc₂ hc₃

/-- Appendix A, Solution XVIII (`\ref{A48}`–`\ref{A49}`), with `F` in place of `B` in `c₂, c₃`
and repaired signs: `ϕ(y) = F + A * (dn(β y, m) + B * √m * cn(β y, m)) / (D + sn(β y, m))`. -/
theorem halfGen_sol18 {c₁ c₂ c₃ A B D F m β : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hD : 1 / Real.sqrt m < D)
    (hc₁A : 2 * c₁ * A ^ 2 = -((D ^ 2 - 1) * β ^ 2))
    (hc₁B : 2 * m * c₁ * A ^ 2 * B ^ 2 = -((m * D ^ 2 - 1) * β ^ 2))
    (hc₁F : c₁ * F ^ 2 = -((1 + m) * β ^ 2 / 2))
    (hc₂ : c₂ = -(3 * c₁ * F)) (hc₃ : c₃ = 2 * c₁ * F ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ F + A * (jDn m (β * y) + B * Real.sqrt m * jCn m (β * y)) /
        (D + jSn m (β * y))) :=
  isCubicPhiODESolution_add_const
    (halfGen_sym_sol35 hm0 hm1 hD hc₁A hc₁B rfl) (by linarith) hc₂ hc₃

/-- Appendix A, Solution XIX (`\ref{A50}`–`\ref{A51}`), with repaired
`c₁ * A ^ 2 = -(8 * β ^ 2 / √m)` and `c₂ = -(3 * c₁ * D)`. -/
theorem halfGen_sol19 {c₁ c₂ c₃ A B D m β : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hB : B = Real.sqrt m / (1 - Real.sqrt m))
    (hc₁A : c₁ * A ^ 2 = -(8 * β ^ 2 / Real.sqrt m))
    (hc₁D : c₁ * D ^ 2 = -((6 * Real.sqrt m - 1 - m) * β ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * D)) (hc₃ : c₃ = 2 * c₁ * D ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ D - A * Real.sqrt m * jSn m (β * y) / (1 + B * jCn m (β * y) ^ 2)) := by
  have hc₁nA : c₁ * (-A) ^ 2 = -(8 * β ^ 2 / Real.sqrt m) := by simpa using hc₁A
  convert isCubicPhiODESolution_add_const
    (halfGen_sym_sol36 hm0 hm1 hB hc₁nA rfl) (by linarith) hc₂ hc₃ using 1
  ext y; ring

/-- Appendix A, Solution XX (`\ref{A52}`–`\ref{A53}`), with repaired `6 * √(1 - m)` in `c₁ * D ^ 2`
and `c₂ = -(3 * c₁ * D)`. -/
theorem halfGen_sol20 {c₁ c₂ c₃ A B D m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hB : B = (1 - Real.sqrt (1 - m)) / Real.sqrt (1 - m))
    (hc₁A : c₁ * A ^ 2 = -(8 * β ^ 2 / Real.sqrt (1 - m)))
    (hc₁D : c₁ * D ^ 2 = -((2 - m + 6 * Real.sqrt (1 - m)) * β ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * D)) (hc₃ : c₃ = 2 * c₁ * D ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ D - A * jDn m (β * y) / (1 + B * jCn m (β * y) ^ 2)) := by
  have hc₁nA : c₁ * (-A) ^ 2 = -(8 * β ^ 2 / Real.sqrt (1 - m)) := by simpa using hc₁A
  convert isCubicPhiODESolution_add_const
    (halfGen_sym_sol37 hm0 hm1 hB hc₁nA rfl) (by linarith) hc₂ hc₃ using 1
  ext y; ring

/-- Appendix A, Solution XXI (`\ref{A54}`–`\ref{A55}`), with repaired `c₂ = -(3 * c₁ * D)`. -/
theorem halfGen_sol21 {c₁ c₂ c₃ A B D m β : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hB : B = (1 - Real.sqrt (1 - m)) / Real.sqrt (1 - m))
    (hc₁A : c₁ * A ^ 2 = -(8 * (1 - Real.sqrt (1 - m)) ^ 2 * β ^ 2 / Real.sqrt (1 - m)))
    (hc₁D : c₁ * D ^ 2 = -((2 - m - 6 * Real.sqrt (1 - m)) * β ^ 2))
    (hc₂ : c₂ = -(3 * c₁ * D)) (hc₃ : c₃ = 2 * c₁ * D ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃
      (fun y ↦ D - A * jCn m (β * y) * jSn m (β * y) / (1 + B * jCn m (β * y) ^ 2)) := by
  have hc₁nA : c₁ * (-A) ^ 2 =
      -(8 * (1 - Real.sqrt (1 - m)) ^ 2 * β ^ 2 / Real.sqrt (1 - m)) := by simpa using hc₁A
  convert isCubicPhiODESolution_add_const
    (halfGen_sym_sol38 hm0 hm1 hB hc₁nA rfl) (by linarith) hc₂ hc₃ using 1
  ext y; ring

/-- Appendix A, Solution XXII (`\ref{A56}`–`\ref{A60}`):
`ϕ(y) = B + A / (D + dn(β y, m))` whenever `D + dn(β y, m) ≠ 0` everywhere. -/
theorem halfGen_sol22 {c₁ c₂ c₃ A B D m β : ℝ}
    (hm0 : 0 ≤ m) (_hm1 : m ≤ 1) (hQ : ∀ y : ℝ, D + jDn m (β * y) ≠ 0)
    (hA57 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = 2 * A * D * β ^ 2)
    (hA58 : c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2 = (2 - m - 6 * D ^ 2) * β ^ 2)
    (hA59 : (3 * c₁ * B + c₂) * A = 3 * D * (2 * D ^ 2 - (2 - m)) * β ^ 2)
    (hA60 : c₁ * A ^ 2 = -(2 * (D ^ 2 - 1) * (D ^ 2 - (1 - m)) * β ^ 2)) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ B + A / (D + jDn m (β * y))) := by
  refine isCubicPhiODESolution_add_div_of_quartic
    (q₀ := -(D ^ 2 - 1) * (D ^ 2 - (1 - m)) * β ^ 2)
    (q₁ := 2 * D * (2 * D ^ 2 - (2 - m)) * β ^ 2)
    (q₂ := (2 - m - 6 * D ^ 2) * β ^ 2) (q₃ := 4 * D * β ^ 2) (q₄ := -(β ^ 2)) hQ
    (fun y ↦ (hasDerivAt_jDn_mul hm0 β y).const_add D)
    (fun y ↦ hasDerivAt_jDn_mul_deriv2 hm0 β y)
    (fun y ↦ by
      set s := jSn m (β * y); set c := jCn m (β * y); set d := jDn m (β * y)
      have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination jSn_sq_add_jCn_sq m (β * y)
      have hd2 : d ^ 2 = 1 - m * s ^ 2 := by linear_combination jDn_sq_add_mul_jSn_sq hm0 (β * y)
      have hd4 : d ^ 4 = (1 - m * s ^ 2) ^ 2 := by linear_combination (d ^ 2 + 1 - m * s ^ 2) * hd2
      ring_nf; simp only [hd4, hd2, hc2]; ring)
    (fun y ↦ by
      have hsc := jSn_sq_add_jCn_sq m (β * y)
      have hds := jDn_sq_add_mul_jSn_sq hm0 (β * y)
      linear_combination -2 * m * β ^ 2 * jDn m (β * y) * hsc + 4 * β ^ 2 * jDn m (β * y) * hds)
    (by linear_combination hA57) (by linear_combination A * hA58)
    (by linear_combination A * hA59) (by linear_combination A * hA60)

/-- Appendix A, Solution XXII cubic reduction (`\ref{A61}`–`\ref{A62}`), restoring the missing
factor `r` on the linear term in `\ref{A61}`: for `A = B * r` and `r = z - D`,
`\ref{A57}`–`\ref{A60}` reduce to `2 D z^3 - (2 - m) z^2 - (2 - m) D z + 2 (1 - m) = 0`. -/
theorem halfGen_sol22_cubic_reduction {c₁ c₂ c₃ A B D m β r z : ℝ}
    (hB : B ≠ 0) (hβ : β ≠ 0) (hr : A = B * r) (hz : r = z - D)
    (hA57 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = 2 * A * D * β ^ 2)
    (hA58 : c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2 = (2 - m - 6 * D ^ 2) * β ^ 2)
    (hA59 : (3 * c₁ * B + c₂) * A = 3 * D * (2 * D ^ 2 - (2 - m)) * β ^ 2)
    (hA60 : c₁ * A ^ 2 = -(2 * (D ^ 2 - 1) * (D ^ 2 - (1 - m)) * β ^ 2)) :
    2 * D * r ^ 3 + (6 * D ^ 2 - (2 - m)) * r ^ 2 +
      3 * D * (2 * D ^ 2 - (2 - m)) * r + 2 * (D ^ 2 - 1) * (D ^ 2 - (1 - m)) = 0 ∧
    2 * D * z ^ 3 - (2 - m) * z ^ 2 - (2 - m) * D * z + 2 * (1 - m) = 0 := by
  obtain ⟨h1, h2⟩ := cubic_param_reduction
    (p₀ := 2 * D) (p₃ := -(2 * (D ^ 2 - 1) * (D ^ 2 - (1 - m)))) hB hβ hr hz
    (by linear_combination hA57) hA58 hA59 (by linear_combination hA60)
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Appendix A, Solution XXIII (`\ref{A63}`–`\ref{A67}`):
`ϕ(y) = B + A / (D + cn(β y, m))` for `D > 1` and `0 ≤ m ≤ 1`. -/
theorem halfGen_sol23 {c₁ c₂ c₃ A B D m β : ℝ}
    (hm0 : 0 ≤ m) (_hm1 : m ≤ 1) (hD : 1 < D)
    (hA64 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = 2 * A * m * D * β ^ 2)
    (hA65 : c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2 = (2 * m - 1 - 6 * m * D ^ 2) * β ^ 2)
    (hA66 : (3 * c₁ * B + c₂) * A = 3 * D * (2 * m * D ^ 2 - (2 * m - 1)) * β ^ 2)
    (hA67 : c₁ * A ^ 2 = -(2 * (D ^ 2 - 1) * (m * D ^ 2 + (1 - m)) * β ^ 2)) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ B + A / (D + jCn m (β * y))) := by
  have hQ : ∀ y : ℝ, D + jCn m (β * y) ≠ 0 := fun y ↦ by
    have hc := (abs_le.mp (abs_jCn_le_one m (β * y))).1
    linarith
  refine isCubicPhiODESolution_add_div_of_quartic
    (q₀ := -(D ^ 2 - 1) * (m * D ^ 2 + (1 - m)) * β ^ 2)
    (q₁ := 2 * D * (2 * m * D ^ 2 - (2 * m - 1)) * β ^ 2)
    (q₂ := (2 * m - 1 - 6 * m * D ^ 2) * β ^ 2) (q₃ := 4 * m * D * β ^ 2) (q₄ := -(m * β ^ 2)) hQ
    (fun y ↦ (hasDerivAt_jCn_mul m β y).const_add D)
    (fun y ↦ hasDerivAt_jCn_mul_deriv2 hm0 β y)
    (fun y ↦ by
      set s := jSn m (β * y); set c := jCn m (β * y); set d := jDn m (β * y)
      have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination jSn_sq_add_jCn_sq m (β * y)
      have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by linear_combination (c ^ 2 + 1 - s ^ 2) * hc2
      have hd2 : d ^ 2 = 1 - m * s ^ 2 := by linear_combination jDn_sq_add_mul_jSn_sq hm0 (β * y)
      ring_nf; simp only [hc4, hc2, hd2]; ring)
    (fun y ↦ by
      have hsc := jSn_sq_add_jCn_sq m (β * y)
      have hds := jDn_sq_add_mul_jSn_sq hm0 (β * y)
      linear_combination 4 * m * β ^ 2 * jCn m (β * y) * hsc - 2 * β ^ 2 * jCn m (β * y) * hds)
    (by linear_combination hA64) (by linear_combination A * hA65)
    (by linear_combination A * hA66) (by linear_combination A * hA67)

/-- Appendix A, Solution XXIII cubic reduction (`\ref{A68}`–`\ref{A69}`), restoring the missing
factor `r` on the linear term in `\ref{A68}`, plus the explicit `m = 1 / 2` root
`z = D ^ (-(1 / 3 : ℝ))`. -/
theorem halfGen_sol23_cubic_reduction {c₁ c₂ c₃ A B D m β r z : ℝ}
    (hB : B ≠ 0) (hβ : β ≠ 0) (hr : A = B * r) (hz : r = z - D)
    (hA64 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = 2 * A * m * D * β ^ 2)
    (hA65 : c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2 = (2 * m - 1 - 6 * m * D ^ 2) * β ^ 2)
    (hA66 : (3 * c₁ * B + c₂) * A = 3 * D * (2 * m * D ^ 2 - (2 * m - 1)) * β ^ 2)
    (hA67 : c₁ * A ^ 2 = -(2 * (D ^ 2 - 1) * (m * D ^ 2 + (1 - m)) * β ^ 2)) :
    2 * m * D * r ^ 3 + (6 * m * D ^ 2 - (2 * m - 1)) * r ^ 2 +
      3 * D * (2 * m * D ^ 2 - (2 * m - 1)) * r +
      2 * (D ^ 2 - 1) * (m * D ^ 2 + (1 - m)) = 0 ∧
    2 * m * D * z ^ 3 - (2 * m - 1) * z ^ 2 - (2 * m - 1) * D * z - 2 * (1 - m) = 0 := by
  obtain ⟨h1, h2⟩ := cubic_param_reduction
    (p₀ := 2 * m * D) (p₃ := -(2 * (D ^ 2 - 1) * (m * D ^ 2 + (1 - m)))) hB hβ hr hz
    (by linear_combination hA64) hA65 hA66 (by linear_combination hA67)
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Appendix A, Solution XXIII explicit `m = 1 / 2` specialization (`\ref{A69}` prose):
`z = D ^ (-(1 / 3 : ℝ))` solves `\ref{A69}` at `m = 1 / 2` and `r = z - D < 0` for `D > 1`. -/
theorem halfGen_sol23_half_root {D : ℝ} (hD : 1 < D) :
    let z := D ^ (-(1 / 3 : ℝ))
    2 * (1 / 2 : ℝ) * D * z ^ 3 - (2 * (1 / 2 : ℝ) - 1) * z ^ 2 -
      (2 * (1 / 2 : ℝ) - 1) * D * z - 2 * (1 - (1 / 2 : ℝ)) = 0 ∧
    z - D < 0 := by
  dsimp only
  have hD_pos : 0 < D := by linarith
  have hz3 : (D ^ (-(1 / 3 : ℝ))) ^ 3 = D⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    norm_num
    exact Real.rpow_neg_one D
  refine ⟨?_, ?_⟩
  · rw [hz3]; field_simp [hD_pos.ne']; ring
  · have hz_lt_one : D ^ (-(1 / 3 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hD (by norm_num)
    linarith

/-- Appendix A, Solution XXIV (`\ref{A70}`–`\ref{A74}`), dropping the spurious extra `B` factor on
the LHS of `\ref{A72}` and `B`-missing typo in `\ref{A73}`:
`ϕ(y) = B + A / (D + sn(β y, m))` for `D > 1`. -/
theorem halfGen_sol24 {c₁ c₂ c₃ A B D m β : ℝ}
    (hm0 : 0 ≤ m) (hD : 1 < D)
    (hA71 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = -(2 * m * A * D * β ^ 2))
    (hA72 : c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2 = (6 * m * D ^ 2 - (1 + m)) * β ^ 2)
    (hA73 : (3 * c₁ * B + c₂) * A = -(3 * D * (2 * m * D ^ 2 - (1 + m)) * β ^ 2))
    (hA74 : c₁ * A ^ 2 = -(2 * (D ^ 2 - 1) * (1 - m * D ^ 2) * β ^ 2)) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ B + A / (D + jSn m (β * y))) := by
  have hQ : ∀ y : ℝ, D + jSn m (β * y) ≠ 0 := fun y ↦ by
    have hs := (abs_le.mp (abs_jSn_le_one m (β * y))).1
    linarith
  refine isCubicPhiODESolution_add_div_of_quartic
    (q₀ := -(D ^ 2 - 1) * (1 - m * D ^ 2) * β ^ 2)
    (q₁ := -2 * D * (2 * m * D ^ 2 - (1 + m)) * β ^ 2)
    (q₂ := (6 * m * D ^ 2 - (1 + m)) * β ^ 2) (q₃ := -4 * m * D * β ^ 2) (q₄ := m * β ^ 2) hQ
    (fun y ↦ (hasDerivAt_jSn_mul m β y).const_add D)
    (fun y ↦ hasDerivAt_jSn_mul_deriv2 hm0 β y)
    (fun y ↦ by
      set s := jSn m (β * y); set c := jCn m (β * y); set d := jDn m (β * y)
      have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination jSn_sq_add_jCn_sq m (β * y)
      have hd2 : d ^ 2 = 1 - m * s ^ 2 := by linear_combination jDn_sq_add_mul_jSn_sq hm0 (β * y)
      ring_nf; simp only [hc2, hd2]; ring)
    (fun y ↦ by
      have hsc := jSn_sq_add_jCn_sq m (β * y)
      have hds := jDn_sq_add_mul_jSn_sq hm0 (β * y)
      linear_combination -2 * m * β ^ 2 * jSn m (β * y) * hsc - 2 * β ^ 2 * jSn m (β * y) * hds)
    (by linear_combination hA71) (by linear_combination A * hA72)
    (by linear_combination A * hA73) (by linear_combination A * hA74)

/-- Appendix A, Solution XXIV cubic reduction (`\ref{A75}`–`\ref{A76}`), with repaired constant
term `+ 2` in `\ref{A76}` (printed `- 2` in `\ref{A76}`). -/
theorem halfGen_sol24_cubic_reduction {c₁ c₂ c₃ A B D m β r z : ℝ}
    (hB : B ≠ 0) (hβ : β ≠ 0) (hr : A = B * r) (hz : r = z - D)
    (hA71 : (c₃ + c₂ * B + c₁ * B ^ 2) * B = -(2 * m * A * D * β ^ 2))
    (hA72 : c₃ + 2 * c₂ * B + 3 * c₁ * B ^ 2 = (6 * m * D ^ 2 - (1 + m)) * β ^ 2)
    (hA73 : (3 * c₁ * B + c₂) * A = -(3 * D * (2 * m * D ^ 2 - (1 + m)) * β ^ 2))
    (hA74 : c₁ * A ^ 2 = -(2 * (D ^ 2 - 1) * (1 - m * D ^ 2) * β ^ 2)) :
    2 * m * D * r ^ 3 + (6 * m * D ^ 2 - (1 + m)) * r ^ 2 +
      3 * D * (2 * m * D ^ 2 - (1 + m)) * r + 2 * (D ^ 2 - 1) * (m * D ^ 2 - 1) = 0 ∧
    2 * m * D * z ^ 3 - (1 + m) * z ^ 2 - (1 + m) * D * z + 2 = 0 := by
  obtain ⟨h1, h2⟩ := cubic_param_reduction
    (p₀ := -(2 * m * D)) (p₂ := -(3 * D * (2 * m * D ^ 2 - (1 + m))))
    (p₃ := -(2 * (D ^ 2 - 1) * (1 - m * D ^ 2))) hB hβ hr hz
    (by linear_combination hA71) hA72 (by linear_combination hA73) (by linear_combination hA74)
  exact ⟨by linear_combination -h1, by linear_combination -h2⟩

/-- Appendix A, Solution XXIV special case `D = √2, m = 1 / 4` (`\ref{A77}`): the three values
`y₀ = -1 / (2 √2)` and `y_± = (-1 ± √17) / (2 √2)` listed in `\ref{A77}` are the exact roots for
the reciprocal ratio `y = B / A` (equivalently `r = A / B = 1 / y` solves `\ref{A75}`). -/
theorem halfGen_sol24_special {y : ℝ}
    (hy : y = -1 / (2 * Real.sqrt 2) ∨
      y = (-1 + Real.sqrt 17) / (2 * Real.sqrt 2) ∨
      y = (-1 - Real.sqrt 17) / (2 * Real.sqrt 2)) :
    let D := Real.sqrt 2
    let m : ℝ := 1 / 4
    let r := y⁻¹
    y ≠ 0 ∧
    2 * m * D * r ^ 3 + (6 * m * D ^ 2 - (1 + m)) * r ^ 2 +
      3 * D * (2 * m * D ^ 2 - (1 + m)) * r + 2 * (D ^ 2 - 1) * (m * D ^ 2 - 1) = 0 := by
  dsimp only
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by linear_combination (Real.sqrt 2 ^ 2 + 2) * hs2
  have hs17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs17_3 : Real.sqrt 17 ^ 3 = 17 * Real.sqrt 17 := by
    linear_combination Real.sqrt 17 * hs17
  have hs17_gt : 4 < Real.sqrt 17 := by
    have h1 : Real.sqrt 16 < Real.sqrt 17 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hy_ne : y ≠ 0 := by
    rcases hy with rfl | rfl | rfl
    · exact div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hs2_pos.ne')
    · exact div_ne_zero (by linarith) (mul_ne_zero two_ne_zero hs2_pos.ne')
    · exact div_ne_zero (by linarith) (mul_ne_zero two_ne_zero hs2_pos.ne')
  refine ⟨hy_ne, ?_⟩
  have hpoly_y :
      2 * (Real.sqrt 2 ^ 2 - 1) * ((1 / 4 : ℝ) * Real.sqrt 2 ^ 2 - 1) * y ^ 3 +
      3 * Real.sqrt 2 * (2 * (1 / 4 : ℝ) * Real.sqrt 2 ^ 2 - (1 + 1 / 4)) * y ^ 2 +
      (6 * (1 / 4 : ℝ) * Real.sqrt 2 ^ 2 - (1 + 1 / 4)) * y +
      2 * (1 / 4 : ℝ) * Real.sqrt 2 = 0 := by
    rcases hy with rfl | rfl | rfl
    · field_simp [hs2_pos.ne']; ring_nf; simp only [hs2_4]; ring
    · field_simp [hs2_pos.ne']; ring_nf; simp only [hs17_3, hs17, hs2_4, hs2]; ring
    · field_simp [hs2_pos.ne']; ring_nf; simp only [hs17_3, hs17, hs2_4, hs2]; ring
  field_simp [hy_ne]
  ring_nf at hpoly_y ⊢
  simp only [hs2_4, hs2] at hpoly_y ⊢
  linear_combination 4 * hpoly_y

end Papers.arxiv_2609_29019
