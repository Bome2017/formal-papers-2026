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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hyperbolic, Trigonometric, and Power-Law Solutions (`arXiv:2609.29019v1`, Sections 3.1–3.3)

Formalizes Solutions I–XVI of the `A = 0` reduced Fokas–Lennels amplitude ODE
$\phi''(y) = c_1 \phi(y)^5 + c_2 \phi(y)^3 + c_3 \phi(y)$, covering hyperbolic pulses and kinks
(Section 3.1), trigonometric pulses and kinks (Section 3.2), and rational/algebraic power-law
solutions (Section 3.3), together with localized ODE verification bridges off nodal zeros and
even/odd parity theorems for nonlocal FLE reductions.

## Main declarations

* `Papers.arxiv_2609_29019.IsPhi6ZeroAODESolutionOn`,
  `Papers.arxiv_2609_29019.isPhi6ZeroAODESolutionOn_of_sqrt_div`,
  `Papers.arxiv_2609_29019.isPhi6ZeroAODESolutionOn_of_linearFrac`: localized `A = 0` quintic ODE
  predicate and verification bridges on open domains where square-root numerators remain positive.
* `Papers.arxiv_2609_29019.fle_zeroA_sol1` through
  `Papers.arxiv_2609_29019.fle_zeroA_sol16_not_phi6ZeroA`: exact amplitude profiles and
  algebraic parameter relations for Solutions I–XVI (`\ref{2.2}`–`\ref{3.18}`).
* Parity identities `fle_zeroA_sol1_neg`, `fle_zeroA_sol2_neg`, `fle_zeroA_sol3_neg`,
  `fle_zeroA_sol4_neg`, `fle_zeroA_sol5_neg`, `fle_zeroA_sol6_neg`, `fle_zeroA_sol7_neg`,
  `fle_zeroA_sol8_neg`, `fle_zeroA_sol9_neg`, `fle_zeroA_sol10_neg`, `fle_zeroA_sol11_neg`,
  `fle_zeroA_sol12_neg`, `fle_zeroA_sol13_neg`, `fle_zeroA_sol14_neg`, `fle_zeroA_sol15_neg`,
  `fle_zeroA_sol16_neg`.

## Source correspondence

* `esfle2.tex`:
  - Eqs. (`\ref{2.2}`)–(`\ref{2.15}`): Solutions I–VII (`fle_zeroA_sol1`–`fle_zeroA_sol7`).
  - Eqs. (`\ref{3.1}`)–(`\ref{3.10}`): Solutions VIII–XII (`fle_zeroA_sol8`–`fle_zeroA_sol12`).
  - Eqs. (`\ref{3.11}`)–(`\ref{3.18}`): Solutions XIII–XVI
    (`fle_zeroA_sol13`–`fle_zeroA_sol16_neg`).

## Formalization Notes

* Eq. (`\ref{2.7}`) (Solution III) prints $c_3 A^4 = -3\beta^2/4$ where the $\phi^5$ coefficient is
  $c_1 A^4 = -3\beta^2/4$.
* Eq. (`\ref{2.13}`) (Solution VI) prints $(1 - |B|) c_2 A^2 = (2|B| + 1)\beta^2$ and
  $c_1 A^4 = -3|B|\beta^2$; differentiating $\phi = A \sinh(\beta y) / \sqrt{B + \cosh^2(\beta y)}$
  yields $(1 - |B|) c_2 A^2 = 2(2|B| + 1)\beta^2$ and $(1 - |B|) c_1 A^4 = -3|B|\beta^2$.
* Eq. (`\ref{2.15}`) (Solution VII) prints $|B| c A^4$ for $|B| c_1 A^4$; similarly Eqs.
  (`\ref{3.4}`) and (`\ref{3.6}`) print $c A^4$ for $c_1 A^4$.
* Eqs. (`\ref{3.1}`)–(`\ref{3.2}`) (Solution VIII) and Eqs. (`\ref{3.15}`)–(`\ref{3.16}`)
  (Solution XV) state that $\phi = A / (1 + B \cos^2(\beta y))$ and $\phi = A / (B + y^2)$ solve
  the quintic ODE (`\ref{2.1}`), whereas both solve the cubic ODE
  $\phi'' = c_1 \phi^3 + c_2 \phi^2 + c_3 \phi$ (`IsCubicPhiODESolution`).
* Eq. (`\ref{3.6}`) (Solution X) prints $(B + 1) c_3 = -(5 - B)\beta^2 / 4$ with the opposite sign;
  the exact coefficient satisfies $(B + 1) c_3 = (5 - B)\beta^2 / 4$.
* Eq. (`\ref{3.10}`) (Solution XII) prints $(B + 1) c_1 A^4 = -3 B (B - 1)\beta^2$ instead of
  $(B + 1) c_1 A^4 = -3 B^2 \beta^2$.
* Eqs. (`\ref{3.17}`)–(`\ref{3.18}`) (Solution XVI) claim $\phi = A y / (B + y^2)$ solves
  Eq. (`\ref{2.1}`); `fle_zeroA_sol16_not_phi6ZeroA` proves no $(c_1, c_2, c_3)$ satisfies
  Eq. (`\ref{2.1}`) globally for $A \ne 0, B > 0$.
-/

public section

namespace Papers.arxiv_2609_29019

/-! ### Localized Quintic ODE Predicate and Verification Bridges -/

/-- Localized twice-differentiable solution predicate for the `A = 0` quintic amplitude ODE
`ϕ''(y) = c₁ ϕ(y)^5 + c₂ ϕ(y)^3 + c₃ ϕ(y)` on a domain `S : Set ℝ` (used when `√P(y)` has
isolated nodal zeros where `P(y) = 0`). -/
def IsPhi6ZeroAODESolutionOn (S : Set ℝ) (c₁ c₂ c₃ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ ϕ' ϕ'' : ℝ → ℝ,
    (∀ y ∈ S, HasDerivAt ϕ (ϕ' y) y) ∧
    (∀ y ∈ S, HasDerivAt ϕ' (ϕ'' y) y) ∧
    (∀ y ∈ S, ϕ'' y = c₁ * ϕ y ^ 5 + c₂ * ϕ y ^ 3 + c₃ * ϕ y)

/-- Unfolding identity for `IsPhi6ZeroAODESolutionOn`. -/
theorem isPhi6ZeroAODESolutionOn_def (S : Set ℝ) (c₁ c₂ c₃ : ℝ) (ϕ : ℝ → ℝ) :
    IsPhi6ZeroAODESolutionOn S c₁ c₂ c₃ ϕ ↔
      ∃ ϕ' ϕ'' : ℝ → ℝ,
        (∀ y ∈ S, HasDerivAt ϕ (ϕ' y) y) ∧
        (∀ y ∈ S, HasDerivAt ϕ' (ϕ'' y) y) ∧
        (∀ y ∈ S, ϕ'' y = c₁ * ϕ y ^ 5 + c₂ * ϕ y ^ 3 + c₃ * ϕ y) :=
  Iff.rfl

/-- Every global solution of `IsPhi6ZeroAODESolution c₁ c₂ c₃` satisfies
`IsPhi6ZeroAODESolutionOn S c₁ c₂ c₃` on any set `S`. -/
theorem IsPhi6ZeroAODESolution.to_on {c₁ c₂ c₃ : ℝ} {ϕ : ℝ → ℝ}
    (h : IsPhi6ZeroAODESolution c₁ c₂ c₃ ϕ) (S : Set ℝ) :
    IsPhi6ZeroAODESolutionOn S c₁ c₂ c₃ ϕ := by
  rcases (isPhi6ZeroAODESolution_def c₁ c₂ c₃ ϕ).mp h with ⟨ϕ', ϕ'', h1, h2, h3⟩
  exact ⟨ϕ', ϕ'', fun y _ ↦ h1 y, fun y _ ↦ h2 y, fun y _ ↦ h3 y⟩

/-- Chain-rule scaling helper for first and second derivatives of `y ↦ f (β * y)`. -/
private lemma hasDerivAt_scale {f f' f'' : ℝ → ℝ}
    (hf' : ∀ u : ℝ, HasDerivAt f (f' u) u) (hf'' : ∀ u : ℝ, HasDerivAt f' (f'' u) u)
    (β : ℝ) :
    (∀ y : ℝ, HasDerivAt (fun t ↦ f (β * t)) (β * f' (β * y)) y) ∧
    (∀ y : ℝ, HasDerivAt (fun t ↦ β * f' (β * t)) (β ^ 2 * f'' (β * y)) y) := by
  refine ⟨?_, ?_⟩
  · intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    refine ((hf' (β * y)).comp y h1).congr_deriv ?_
    ring
  · intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have h2 := ((hf'' (β * y)).comp y h1).const_mul β
    refine h2.congr_deriv ?_
    ring

/-- Master localized verification bridge for square-root quotient ansätze
`ϕ(y) = A * √(P(y) / Q(y))` with `A ≠ 0`, `P(y) > 0`, and `Q(y) > 0` for `y ∈ S`. -/
theorem isPhi6ZeroAODESolutionOn_of_sqrt_div
    {S : Set ℝ} {A c₁ c₂ c₃ : ℝ} (hA : A ≠ 0) {P P' P'' Q Q' Q'' : ℝ → ℝ}
    (hP_pos : ∀ y ∈ S, 0 < P y) (hQ_pos : ∀ y ∈ S, 0 < Q y)
    (hP' : ∀ y ∈ S, HasDerivAt P (P' y) y)
    (hP'' : ∀ y ∈ S, HasDerivAt P' (P'' y) y)
    (hQ' : ∀ y ∈ S, HasDerivAt Q (Q' y) y)
    (hQ'' : ∀ y ∈ S, HasDerivAt Q' (Q'' y) y)
    (hAlg : ∀ y ∈ S,
      2 * P y * ((P'' y * Q y - P y * Q'' y) * Q y -
        2 * Q' y * (P' y * Q y - P y * Q' y)) - (P' y * Q y - P y * Q' y) ^ 2 =
      4 * (c₁ * A ^ 4 * P y ^ 4 + c₂ * A ^ 2 * P y ^ 3 * Q y +
        c₃ * P y ^ 2 * Q y ^ 2)) :
    IsPhi6ZeroAODESolutionOn S c₁ c₂ c₃ (fun y ↦ A * Real.sqrt (P y / Q y)) := by
  let R : ℝ → ℝ := fun y ↦ P y / Q y
  let R' : ℝ → ℝ := fun y ↦ (P' y * Q y - P y * Q' y) / Q y ^ 2
  let R'' : ℝ → ℝ := fun y ↦
    ((P'' y * Q y - P y * Q'' y) * Q y - 2 * Q' y * (P' y * Q y - P y * Q' y)) / Q y ^ 3
  have hR_pos : ∀ y ∈ S, 0 < R y := fun y hy ↦ div_pos (hP_pos y hy) (hQ_pos y hy)
  have hR' : ∀ y ∈ S, HasDerivAt R (R' y) y := fun y hy ↦
    (hP' y hy).div (hQ' y hy) (hQ_pos y hy).ne'
  have hR'' : ∀ y ∈ S, HasDerivAt R' (R'' y) y := by
    intro y hy
    have hnum : HasDerivAt (fun t ↦ P' t * Q t - P t * Q' t)
        (P'' y * Q y + P' y * Q' y - (P' y * Q' y + P y * Q'' y)) y :=
      ((hP'' y hy).mul (hQ' y hy)).sub ((hP' y hy).mul (hQ'' y hy))
    have hden : HasDerivAt (fun t ↦ Q t ^ 2) (2 * Q y ^ 1 * Q' y) y :=
      (hQ' y hy).pow 2
    have hq := hnum.div hden (pow_ne_zero 2 (hQ_pos y hy).ne')
    refine hq.congr_deriv ?_
    have hQ0 : Q y ≠ 0 := (hQ_pos y hy).ne'
    dsimp [R'']
    field_simp [hQ0]
    ring
  let ϕ' : ℝ → ℝ := fun y ↦ A * (R' y / (2 * Real.sqrt (R y)))
  let ϕ'' : ℝ → ℝ := fun y ↦
    A * ((2 * R'' y * R y - R' y ^ 2) / (4 * (Real.sqrt (R y)) ^ 3))
  refine ⟨ϕ', ϕ'', ?_, ?_, ?_⟩
  · intro y hy
    exact ((hR' y hy).sqrt (hR_pos y hy).ne').const_mul A
  · intro y hy
    have hsqR : ∀ t ∈ S, Real.sqrt (R t) ≠ 0 :=
      fun t ht ↦ (Real.sqrt_pos.mpr (hR_pos t ht)).ne'
    have hden : HasDerivAt (fun t ↦ 2 * Real.sqrt (R t))
        (2 * (R' y / (2 * Real.sqrt (R y)))) y :=
      ((hR' y hy).sqrt (hR_pos y hy).ne').const_mul 2
    have hq := ((hR'' y hy).div hden (mul_ne_zero two_ne_zero (hsqR y hy))).const_mul A
    refine hq.congr_deriv ?_
    have hs0 : Real.sqrt (R y) ≠ 0 := hsqR y hy
    have hs_sq : Real.sqrt (R y) ^ 2 = R y := Real.sq_sqrt (hR_pos y hy).le
    dsimp [ϕ'']
    have hrel :
        A * ((R'' y * (2 * Real.sqrt (R y)) - R' y * (2 * (R' y / (2 * Real.sqrt (R y))))) /
          (2 * Real.sqrt (R y)) ^ 2) * (4 * Real.sqrt (R y) ^ 3) =
        A * ((2 * R'' y * R y - R' y ^ 2) / (4 * Real.sqrt (R y) ^ 3)) *
          (4 * Real.sqrt (R y) ^ 3) := by
      field_simp [hs0]
      rw [hs_sq]
      ring
    exact mul_right_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs0)) hrel
  · intro y hy
    have hQ0 : Q y ≠ 0 := (hQ_pos y hy).ne'
    have hs_pos : 0 < Real.sqrt (R y) := Real.sqrt_pos.mpr (hR_pos y hy)
    have hs0 : Real.sqrt (R y) ≠ 0 := hs_pos.ne'
    have hs_sq : Real.sqrt (R y) ^ 2 = P y / Q y := Real.sq_sqrt (hR_pos y hy).le
    have halg_y := hAlg y hy
    dsimp [ϕ'', R'', R']
    change A * ((2 * (((P'' y * Q y - P y * Q'' y) * Q y -
        2 * Q' y * (P' y * Q y - P y * Q' y)) / Q y ^ 3) * (P y / Q y) -
        ((P' y * Q y - P y * Q' y) / Q y ^ 2) ^ 2) / (4 * Real.sqrt (R y) ^ 3)) =
      c₁ * (A * Real.sqrt (R y)) ^ 5 + c₂ * (A * Real.sqrt (R y)) ^ 3 +
        c₃ * (A * Real.sqrt (R y))
    have hsub4 : Real.sqrt (R y) ^ 4 = (P y / Q y) ^ 2 := by
      calc
        Real.sqrt (R y) ^ 4 = (Real.sqrt (R y) ^ 2) ^ 2 := by ring
        _ = (P y / Q y) ^ 2 := by rw [hs_sq]
    have hsub6 : Real.sqrt (R y) ^ 6 = (P y / Q y) ^ 3 := by
      calc
        Real.sqrt (R y) ^ 6 = (Real.sqrt (R y) ^ 2) ^ 3 := by ring
        _ = (P y / Q y) ^ 3 := by rw [hs_sq]
    have hsub8 : Real.sqrt (R y) ^ 8 = (P y / Q y) ^ 4 := by
      calc
        Real.sqrt (R y) ^ 8 = (Real.sqrt (R y) ^ 2) ^ 4 := by ring
        _ = (P y / Q y) ^ 4 := by rw [hs_sq]
    have hmul :
        A * ((2 * (((P'' y * Q y - P y * Q'' y) * Q y -
          2 * Q' y * (P' y * Q y - P y * Q' y)) / Q y ^ 3) * (P y / Q y) -
          ((P' y * Q y - P y * Q' y) / Q y ^ 2) ^ 2) / (4 * Real.sqrt (R y) ^ 3)) *
          (4 * Q y ^ 4 * Real.sqrt (R y) ^ 3) =
        (c₁ * (A * Real.sqrt (R y)) ^ 5 + c₂ * (A * Real.sqrt (R y)) ^ 3 +
          c₃ * (A * Real.sqrt (R y))) * (4 * Q y ^ 4 * Real.sqrt (R y) ^ 3) := by
      have hlhs :
          A * ((2 * (((P'' y * Q y - P y * Q'' y) * Q y -
            2 * Q' y * (P' y * Q y - P y * Q' y)) / Q y ^ 3) * (P y / Q y) -
            ((P' y * Q y - P y * Q' y) / Q y ^ 2) ^ 2) / (4 * Real.sqrt (R y) ^ 3)) *
            (4 * Q y ^ 4 * Real.sqrt (R y) ^ 3) =
          A * (2 * P y * ((P'' y * Q y - P y * Q'' y) * Q y -
            2 * Q' y * (P' y * Q y - P y * Q' y)) - (P' y * Q y - P y * Q' y) ^ 2) := by
        field_simp [hs0, hQ0]
      have hrhs :
          (c₁ * (A * Real.sqrt (R y)) ^ 5 + c₂ * (A * Real.sqrt (R y)) ^ 3 +
            c₃ * (A * Real.sqrt (R y))) * (4 * Q y ^ 4 * Real.sqrt (R y) ^ 3) =
          A * (4 * (c₁ * A ^ 4 * P y ^ 4 + c₂ * A ^ 2 * P y ^ 3 * Q y +
            c₃ * P y ^ 2 * Q y ^ 2)) := by
        calc
          (c₁ * (A * Real.sqrt (R y)) ^ 5 + c₂ * (A * Real.sqrt (R y)) ^ 3 +
              c₃ * (A * Real.sqrt (R y))) * (4 * Q y ^ 4 * Real.sqrt (R y) ^ 3) =
            A * (4 * c₁ * A ^ 4 * Q y ^ 4 * Real.sqrt (R y) ^ 8 +
              4 * c₂ * A ^ 2 * Q y ^ 4 * Real.sqrt (R y) ^ 6 +
              4 * c₃ * Q y ^ 4 * Real.sqrt (R y) ^ 4) := by ring
          _ = A * (4 * c₁ * A ^ 4 * Q y ^ 4 * (P y / Q y) ^ 4 +
              4 * c₂ * A ^ 2 * Q y ^ 4 * (P y / Q y) ^ 3 +
              4 * c₃ * Q y ^ 4 * (P y / Q y) ^ 2) := by rw [hsub8, hsub6, hsub4]
          _ = A * (4 * (c₁ * A ^ 4 * P y ^ 4 + c₂ * A ^ 2 * P y ^ 3 * Q y +
              c₃ * P y ^ 2 * Q y ^ 2)) := by field_simp [hQ0]
      rw [hlhs, hrhs, halg_y]
    exact mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hQ0)) (pow_ne_zero 3 hs0)) hmul

/-- Unified verification bridge for linear-fractional square-root ansätze
`ϕ(y) = A * √((a + b * g(β * y)) / (c + d * g(β * y)))` on `S : Set ℝ`. -/
theorem isPhi6ZeroAODESolutionOn_of_linearFrac
    {S : Set ℝ} {A β a b c d c₁ c₂ c₃ : ℝ} (hA : A ≠ 0)
    {g g' g'' : ℝ → ℝ}
    (hg' : ∀ u : ℝ, HasDerivAt g (g' u) u)
    (hg'' : ∀ u : ℝ, HasDerivAt g' (g'' u) u)
    (hP_pos : ∀ y ∈ S, 0 < a + b * g (β * y))
    (hQ_pos : ∀ y ∈ S, 0 < c + d * g (β * y))
    (hAlg : ∀ y ∈ S,
      let u := β * y
      let p := a + b * g u
      let q := c + d * g u
      β ^ 2 * (b * c - a * d) *
        (2 * p * q * g'' u - (b * c - a * d + 4 * d * p) * g' u ^ 2) =
      4 * (c₁ * A ^ 4 * p ^ 4 + c₂ * A ^ 2 * p ^ 3 * q + c₃ * p ^ 2 * q ^ 2)) :
    IsPhi6ZeroAODESolutionOn S c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((a + b * g (β * y)) / (c + d * g (β * y)))) := by
  rcases hasDerivAt_scale hg' hg'' β with ⟨hgs', hgs''⟩
  refine isPhi6ZeroAODESolutionOn_of_sqrt_div hA hP_pos hQ_pos
    (P' := fun y ↦ b * (β * g' (β * y)))
    (P'' := fun y ↦ b * (β ^ 2 * g'' (β * y)))
    (Q' := fun y ↦ d * (β * g' (β * y)))
    (Q'' := fun y ↦ d * (β ^ 2 * g'' (β * y)))
    (fun y _ ↦ ((hgs' y).const_mul b).const_add a)
    (fun y _ ↦ (hgs'' y).const_mul b)
    (fun y _ ↦ ((hgs' y).const_mul d).const_add c)
    (fun y _ ↦ (hgs'' y).const_mul d) ?_
  intro y hy
  have hrel :
      2 * (a + b * g (β * y)) *
        (((b * (β ^ 2 * g'' (β * y))) * (c + d * g (β * y)) -
          (a + b * g (β * y)) * (d * (β ^ 2 * g'' (β * y)))) * (c + d * g (β * y)) -
          2 * (d * (β * g' (β * y))) *
            ((b * (β * g' (β * y))) * (c + d * g (β * y)) -
              (a + b * g (β * y)) * (d * (β * g' (β * y))))) -
        ((b * (β * g' (β * y))) * (c + d * g (β * y)) -
          (a + b * g (β * y)) * (d * (β * g' (β * y)))) ^ 2 =
      β ^ 2 * (b * c - a * d) *
        (2 * (a + b * g (β * y)) * (c + d * g (β * y)) * g'' (β * y) -
          (b * c - a * d + 4 * d * (a + b * g (β * y))) * g' (β * y) ^ 2) := by
    ring
  rw [hrel]
  exact hAlg y hy

/-! ### Elementary Second-Derivative Polynomial Identities -/

private lemma sech_eq_inv_cosh (u : ℝ) : sech u = (Real.cosh u)⁻¹ := by
  have hs := sech_sq_add_tanh_sq u
  rw [Real.tanh_eq_sinh_div_cosh] at hs
  have hch := Real.cosh_sq_sub_sinh_sq u
  have hch0 : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hsq : (sech u * Real.cosh u) ^ 2 = 1 ^ 2 := by
    calc
      (sech u * Real.cosh u) ^ 2 =
          (sech u ^ 2 + (Real.sinh u / Real.cosh u) ^ 2) * Real.cosh u ^ 2 -
            Real.sinh u ^ 2 := by
        field_simp [hch0]
        ring
      _ = 1 * Real.cosh u ^ 2 - Real.sinh u ^ 2 := by rw [hs]
      _ = 1 ^ 2 := by linarith
  have hpos : 0 < sech u * Real.cosh u := mul_pos (sech_pos u) (Real.cosh_pos u)
  have h1 : sech u * Real.cosh u = 1 := by nlinarith
  exact eq_inv_of_mul_eq_one_left h1

private lemma hasDerivAt_sech_deriv (u : ℝ) :
    HasDerivAt (fun t ↦ -Real.tanh t * sech t) ((1 - 2 * sech u ^ 2) * sech u) u := by
  have ht : HasDerivAt Real.tanh (sech u ^ 2) u := by
    have h1 : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [h1]
    have hch0 : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hq := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hch0
    refine hq.congr_deriv ?_
    have hch := Real.cosh_sq_sub_sinh_sq u
    rw [sech_eq_inv_cosh u, inv_pow]
    field_simp [hch0]
    linarith
  have ht' : HasDerivAt (fun t ↦ -Real.tanh t) (-(sech u ^ 2)) u := ht.neg
  have hq := ht'.mul (hasDerivAt_sech u)
  refine hq.congr_deriv ?_
  have hs := sech_sq_add_tanh_sq u
  linear_combination sech u * hs

private lemma sech_deriv_sq (u : ℝ) :
    (-Real.tanh u * sech u) ^ 2 = sech u ^ 2 * (1 - sech u ^ 2) := by
  have hs := sech_sq_add_tanh_sq u
  linear_combination sech u ^ 2 * hs

private lemma hasDerivAt_cosh_deriv (u : ℝ) : HasDerivAt Real.sinh (Real.cosh u) u :=
  Real.hasDerivAt_sinh u

private lemma hasDerivAt_cos_deriv (u : ℝ) : HasDerivAt (fun t ↦ -Real.sin t) (-Real.cos u) u :=
  (Real.hasDerivAt_sin u).neg

/-! ### Section 3.1: Hyperbolic Solutions (Solutions I–VII) -/

/-- **Solution I** (`\ref{2.2}`–`\ref{2.3}`): `ϕ(y) = A / √(B + cosh(β y))` for `-1 < B`. -/
theorem fle_zeroA_sol1 {A B β c₁ c₂ c₃ : ℝ} (hA : A ≠ 0) (hB1 : -1 < B)
    (hc₁ : c₁ * A ^ 4 = -(3 * (1 - B ^ 2) * β ^ 2 / 4))
    (hc₂ : c₂ * A ^ 2 = -(B * β ^ 2))
    (hc₃ : c₃ = β ^ 2 / 4) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A / Real.sqrt (B + Real.cosh (β * y))) := by
  rw [← isPhi6ODESolution_zero_iff]
  have hQ_pos : ∀ y : ℝ, 0 < B + Real.cosh (β * y) := fun y ↦ by
    have := Real.one_le_cosh (β * y)
    linarith
  have h_eq : (fun y ↦ A / Real.sqrt (B + Real.cosh (β * y))) =
      (fun y ↦ A * Real.sqrt (1 / (B + Real.cosh (β * y)))) := by
    ext y
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
  rw [h_eq]
  rcases hasDerivAt_scale Real.hasDerivAt_cosh hasDerivAt_cosh_deriv β with ⟨hc', hc''⟩
  refine isPhi6ODESolution_of_sqrt_div (c₄ := 0) hA
    (P := fun _ ↦ 1) (P' := fun _ ↦ 0) (P'' := fun _ ↦ 0)
    (Q := fun y ↦ B + Real.cosh (β * y))
    (Q' := fun y ↦ β * Real.sinh (β * y))
    (Q'' := fun y ↦ β ^ 2 * Real.cosh (β * y))
    (fun _ ↦ zero_lt_one) hQ_pos
    (fun _ ↦ hasDerivAt_const _ _) (fun _ ↦ hasDerivAt_const _ _)
    (fun y ↦ (hc' y).const_add B) hc'' ?_
  intro y
  have hch := Real.cosh_sq_sub_sinh_sq (β * y)
  have halg :
      A ^ 4 * (2 * 1 * ((0 * (B + Real.cosh (β * y)) - 1 * (β ^ 2 * Real.cosh (β * y))) *
        (B + Real.cosh (β * y)) -
        2 * (β * Real.sinh (β * y)) * (0 * (B + Real.cosh (β * y)) - 1 * (β * Real.sinh (β * y)))) -
        (0 * (B + Real.cosh (β * y)) - 1 * (β * Real.sinh (β * y))) ^ 2) -
      4 * (c₁ * A ^ 8 * 1 ^ 4 + c₂ * A ^ 6 * 1 ^ 3 * (B + Real.cosh (β * y)) +
        c₃ * A ^ 4 * 1 ^ 2 * (B + Real.cosh (β * y)) ^ 2 +
        0 * (B + Real.cosh (β * y)) ^ 4) =
      -4 * A ^ 4 * ((c₁ * A ^ 4 + 3 * (1 - B ^ 2) * β ^ 2 / 4) +
        (c₂ * A ^ 2 + B * β ^ 2) * (B + Real.cosh (β * y)) +
        (c₃ - β ^ 2 / 4) * (B + Real.cosh (β * y)) ^ 2) -
      3 * A ^ 4 * β ^ 2 * (Real.cosh (β * y) ^ 2 - Real.sinh (β * y) ^ 2 - 1) := by
    ring
  exact sub_eq_zero.mp (by
    rw [halg]
    linear_combination
      -4 * A ^ 4 * hc₁ - 4 * A ^ 4 * (B + Real.cosh (β * y)) * hc₂ -
      4 * A ^ 4 * (B + Real.cosh (β * y)) ^ 2 * hc₃ - 3 * A ^ 4 * β ^ 2 * hch)

/-- Focusing sign `c₁ < 0` for **Solution I** (`\ref{2.3}`) when `-1 < B < 1`, `A ≠ 0`, `β ≠ 0`. -/
theorem fle_zeroA_sol1_c1_neg {A B β c₁ : ℝ} (hA : A ≠ 0) (hβ : β ≠ 0) (hB1 : -1 < B) (hB2 : B < 1)
    (hc₁ : c₁ * A ^ 4 = -(3 * (1 - B ^ 2) * β ^ 2 / 4)) : c₁ < 0 := by
  have h1 : 0 < 1 - B ^ 2 := by nlinarith
  have h2 : 0 < 3 * (1 - B ^ 2) * β ^ 2 / 4 := by positivity
  have hA4 : 0 < A ^ 4 := by positivity
  nlinarith

/-- Parity of **Solution I**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol1_neg (A B β y : ℝ) :
    A / Real.sqrt (B + Real.cosh (β * -y)) = A / Real.sqrt (B + Real.cosh (β * y)) := by
  simp [mul_neg]

/-- **Solution II** (`\ref{2.4}`–`\ref{2.5}`): `ϕ(y) = A * √(sech(β y))` (`B = 0` specialization
of Solution I). -/
theorem fle_zeroA_sol2 {A β c₁ c₂ c₃ : ℝ} (hA : A ≠ 0)
    (hc₁ : c₁ * A ^ 4 = -(3 * β ^ 2 / 4))
    (hc₂ : c₂ = 0)
    (hc₃ : c₃ = β ^ 2 / 4) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A * Real.sqrt (sech (β * y))) := by
  subst hc₂
  have h1 := fle_zeroA_sol1 (B := 0) (c₂ := 0) hA (by norm_num)
    (by simpa using hc₁) (by simp) hc₃
  have h_eq : (fun y ↦ A / Real.sqrt (0 + Real.cosh (β * y))) =
      (fun y ↦ A * Real.sqrt (sech (β * y))) := by
    ext y
    rw [zero_add, sech_eq_inv_cosh (β * y), Real.sqrt_inv, div_eq_mul_inv]
  rwa [← h_eq]

/-- Parity of **Solution II**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol2_neg (A β y : ℝ) :
    A * Real.sqrt (sech (β * -y)) = A * Real.sqrt (sech (β * y)) := by
  simp [mul_neg]

/-- **Solution III** (`\ref{2.6}`–`\ref{2.7}`): `ϕ(y) = A * √(1 + sech(β y))`
(repairing `c_3 A^4` → `c_1 A^4` in `\ref{2.7}`). -/
theorem fle_zeroA_sol3 {A β c₁ c₂ c₃ : ℝ} (hA : A ≠ 0)
    (hc₁ : c₁ * A ^ 4 = -(3 * β ^ 2 / 4))
    (hc₂ : c₂ * A ^ 2 = 2 * β ^ 2)
    (hc₃ : c₃ = -(5 * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A * Real.sqrt (1 + sech (β * y))) := by
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := Set.univ) (A := A) (β := β) (a := 1) (b := 1) (c := 1) (d := 0)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA hasDerivAt_sech hasDerivAt_sech_deriv
    (fun y _ ↦ by simpa using add_pos zero_lt_one (sech_pos (β * y)))
    (fun _ _ ↦ by norm_num) ?_
  · rcases hOn with ⟨ϕ', ϕ'', h1, h2, h3⟩
    have h_eq : (fun y ↦ A * Real.sqrt (1 + sech (β * y))) =
        (fun y ↦ A * Real.sqrt ((1 + 1 * sech (β * y)) / (1 + 0 * sech (β * y)))) := by
      ext y
      simp
    rw [h_eq]
    exact ⟨ϕ', ϕ'', fun y ↦ h1 y trivial, fun y ↦ h2 y trivial, fun y ↦ h3 y trivial⟩
  · intro y _
    dsimp only
    rw [sech_deriv_sq (β * y)]
    set s := sech (β * y)
    have hpoly :
        β ^ 2 * (1 * 1 - 1 * 0) *
          (2 * (1 + 1 * s) * (1 + 0 * s) * ((1 - 2 * s ^ 2) * s) -
            (1 * 1 - 1 * 0 + 4 * 0 * (1 + 1 * s)) * (s ^ 2 * (1 - s ^ 2))) -
        4 * (c₁ * A ^ 4 * (1 + 1 * s) ^ 4 + c₂ * A ^ 2 * (1 + 1 * s) ^ 3 * (1 + 0 * s) +
          c₃ * (1 + 1 * s) ^ 2 * (1 + 0 * s) ^ 2) =
        -4 * (1 + s) ^ 4 * (c₁ * A ^ 4 + 3 * β ^ 2 / 4) -
        4 * (1 + s) ^ 3 * (c₂ * A ^ 2 - 2 * β ^ 2) -
        4 * (1 + s) ^ 2 * (c₃ + 5 * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (by
      rw [hpoly]
      linear_combination -4 * (1 + s) ^ 4 * hc₁ - 4 * (1 + s) ^ 3 * hc₂ - 4 * (1 + s) ^ 2 * hc₃)

/-- Parity of **Solution III**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol3_neg (A β y : ℝ) :
    A * Real.sqrt (1 + sech (β * -y)) = A * Real.sqrt (1 + sech (β * y)) := by
  simp [mul_neg]

/-- **Solution IV** (`\ref{2.8}`–`\ref{2.9}`):
`ϕ(y) = A * √((1 - sech(β y)) / (B + sech(β y)))` for `B > 1`, valid off the nodal zero set
where `1 - sech(β y) = 0`. -/
theorem fle_zeroA_sol4 {A B β c₁ c₂ c₃ : ℝ} (hA : A ≠ 0) (hB : 1 < B)
    (hc₁ : (1 + B) * c₁ * A ^ 4 = -(3 * (B - 1) * B ^ 2 * β ^ 2 / 4))
    (hc₂ : (1 + B) * c₂ * A ^ 2 = B * (2 * B - 1) * β ^ 2)
    (hc₃ : (1 + B) * c₃ = -((5 * B - 1) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | 0 < 1 - sech (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 - sech (β * y)) / (B + sech (β * y)))) := by
  have hB1 : 1 + B ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | 0 < 1 - sech (β * y)}) (A := A) (β := β) (a := 1) (b := -1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA hasDerivAt_sech hasDerivAt_sech_deriv
    (fun y hy ↦ by simpa [sub_eq_add_neg] using hy)
    (fun y _ ↦ by
      have hs := sech_pos (β * y)
      linarith) ?_
  · have h_eq :
        (fun y ↦ A * Real.sqrt ((1 - sech (β * y)) / (B + sech (β * y)))) =
        (fun y ↦ A * Real.sqrt ((1 + -1 * sech (β * y)) / (B + 1 * sech (β * y)))) := by
      ext y
      ring_nf
    rwa [h_eq]
  · intro y _
    dsimp only
    rw [sech_deriv_sq (β * y)]
    set s := sech (β * y)
    have hpoly :
        (1 + B) * (β ^ 2 * (-1 * B - 1 * 1) *
          (2 * (1 + -1 * s) * (B + 1 * s) * ((1 - 2 * s ^ 2) * s) -
            (-1 * B - 1 * 1 + 4 * 1 * (1 + -1 * s)) * (s ^ 2 * (1 - s ^ 2))) -
          4 * (c₁ * A ^ 4 * (1 + -1 * s) ^ 4 + c₂ * A ^ 2 * (1 + -1 * s) ^ 3 * (B + 1 * s) +
            c₃ * (1 + -1 * s) ^ 2 * (B + 1 * s) ^ 2)) =
        -4 * (1 - s) ^ 4 * ((1 + B) * c₁ * A ^ 4 + 3 * (B - 1) * B ^ 2 * β ^ 2 / 4) -
        4 * (1 - s) ^ 3 * (B + s) * ((1 + B) * c₂ * A ^ 2 - B * (2 * B - 1) * β ^ 2) -
        4 * (1 - s) ^ 2 * (B + s) ^ 2 * ((1 + B) * c₃ + (5 * B - 1) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 - s) ^ 4 * hc₁ - 4 * (1 - s) ^ 3 * (B + s) * hc₂ -
        4 * (1 - s) ^ 2 * (B + s) ^ 2 * hc₃))

/-- Parity of **Solution IV**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol4_neg (A B β y : ℝ) :
    A * Real.sqrt ((1 - sech (β * -y)) / (B + sech (β * -y))) =
      A * Real.sqrt ((1 - sech (β * y)) / (B + sech (β * y))) := by
  simp [mul_neg]

/-- **Solution V** (`\ref{2.10}`–`\ref{2.11}`):
`ϕ(y) = A * √((1 + sech(β y)) / (B + sech(β y)))` for `B > 1`. -/
theorem fle_zeroA_sol5 {A B β c₁ c₂ c₃ : ℝ} (hA : A ≠ 0) (hB : 1 < B)
    (hc₁ : (B - 1) * c₁ * A ^ 4 = -(3 * (B + 1) * B ^ 2 * β ^ 2 / 4))
    (hc₂ : (B - 1) * c₂ * A ^ 2 = B * (2 * B + 1) * β ^ 2)
    (hc₃ : (B - 1) * c₃ = -((5 * B + 1) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 + sech (β * y)) / (B + sech (β * y)))) := by
  have hB1 : B - 1 ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := Set.univ) (A := A) (β := β) (a := 1) (b := 1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA hasDerivAt_sech hasDerivAt_sech_deriv
    (fun y _ ↦ by simpa using add_pos zero_lt_one (sech_pos (β * y)))
    (fun y _ ↦ by
      have hs := sech_pos (β * y)
      linarith) ?_
  · rcases hOn with ⟨ϕ', ϕ'', h1, h2, h3⟩
    have h_eq : (fun y ↦ A * Real.sqrt ((1 + sech (β * y)) / (B + sech (β * y)))) =
        (fun y ↦ A * Real.sqrt ((1 + 1 * sech (β * y)) / (B + 1 * sech (β * y)))) := by
      ext y
      simp
    rw [h_eq]
    exact ⟨ϕ', ϕ'', fun y ↦ h1 y trivial, fun y ↦ h2 y trivial, fun y ↦ h3 y trivial⟩
  · intro y _
    dsimp only
    rw [sech_deriv_sq (β * y)]
    set s := sech (β * y)
    have hpoly :
        (B - 1) * (β ^ 2 * (1 * B - 1 * 1) *
          (2 * (1 + 1 * s) * (B + 1 * s) * ((1 - 2 * s ^ 2) * s) -
            (1 * B - 1 * 1 + 4 * 1 * (1 + 1 * s)) * (s ^ 2 * (1 - s ^ 2))) -
          4 * (c₁ * A ^ 4 * (1 + 1 * s) ^ 4 + c₂ * A ^ 2 * (1 + 1 * s) ^ 3 * (B + 1 * s) +
            c₃ * (1 + 1 * s) ^ 2 * (B + 1 * s) ^ 2)) =
        -4 * (1 + s) ^ 4 * ((B - 1) * c₁ * A ^ 4 + 3 * (B + 1) * B ^ 2 * β ^ 2 / 4) -
        4 * (1 + s) ^ 3 * (B + s) * ((B - 1) * c₂ * A ^ 2 - B * (2 * B + 1) * β ^ 2) -
        4 * (1 + s) ^ 2 * (B + s) ^ 2 * ((B - 1) * c₃ + (5 * B + 1) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 + s) ^ 4 * hc₁ - 4 * (1 + s) ^ 3 * (B + s) * hc₂ -
        4 * (1 + s) ^ 2 * (B + s) ^ 2 * hc₃))

/-- Parity of **Solution V**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol5_neg (A B β y : ℝ) :
    A * Real.sqrt ((1 + sech (β * -y)) / (B + sech (β * -y))) =
      A * Real.sqrt ((1 + sech (β * y)) / (B + sech (β * y))) := by
  simp [mul_neg]

/-- **Solution VI** (`\ref{2.12}`–`\ref{2.13}`):
`ϕ(y) = A * sinh(β y) / √(B + cosh^2(β y))` for `-1 < B < 0` (with repaired coefficients
`(1 - |B|) c₂ A² = 2(2|B| + 1)β²` and `(1 - |B|) c₁ A⁴ = -3|B|β²`). -/
theorem fle_zeroA_sol6 {A B β c₁ c₂ c₃ : ℝ} (hB1 : -1 < B) (hB2 : B < 0)
    (hc₁ : (1 - |B|) * c₁ * A ^ 4 = -(3 * |B| * β ^ 2))
    (hc₂ : (1 - |B|) * c₂ * A ^ 2 = 2 * (2 * |B| + 1) * β ^ 2)
    (hc₃ : (1 - |B|) * c₃ = -((|B| + 2) * β ^ 2)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * Real.sinh (β * y) / Real.sqrt (B + Real.cosh (β * y) ^ 2)) := by
  have habs : |B| = -B := abs_of_neg hB2
  have h1B : 1 - |B| ≠ 0 := by linarith
  have hQ_pos : ∀ y : ℝ, 0 < B + Real.cosh (β * y) ^ 2 := fun y ↦ by
    have h1 : 1 ≤ Real.cosh (β * y) ^ 2 := by nlinarith [Real.one_le_cosh (β * y)]
    linarith
  rcases hasDerivAt_scale (f'' := Real.sinh) Real.hasDerivAt_sinh Real.hasDerivAt_cosh β with
    ⟨hs', hs''⟩
  rcases hasDerivAt_scale (f'' := Real.cosh) Real.hasDerivAt_cosh hasDerivAt_cosh_deriv β with
    ⟨hc', _⟩
  have hQ' : ∀ y : ℝ, HasDerivAt (fun t ↦ B + Real.cosh (β * t) ^ 2)
      (2 * β * Real.sinh (β * y) * Real.cosh (β * y)) y := by
    intro y
    refine ((hc' y).pow 2).const_add B |>.congr_deriv ?_
    ring
  have hQ'' : ∀ y : ℝ, HasDerivAt (fun t ↦ 2 * β * Real.sinh (β * t) * Real.cosh (β * t))
      (2 * β ^ 2 * (Real.cosh (β * y) ^ 2 + Real.sinh (β * y) ^ 2)) y := by
    intro y
    refine (((hs' y).const_mul (2 * β)).mul (hc' y)).congr_deriv ?_
    ring
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos
    (N := fun y ↦ Real.sinh (β * y))
    (N' := fun y ↦ β * Real.cosh (β * y))
    (N'' := fun y ↦ β ^ 2 * Real.sinh (β * y))
    (Q := fun y ↦ B + Real.cosh (β * y) ^ 2)
    (Q' := fun y ↦ 2 * β * Real.sinh (β * y) * Real.cosh (β * y))
    (Q'' := fun y ↦ 2 * β ^ 2 * (Real.cosh (β * y) ^ 2 + Real.sinh (β * y) ^ 2))
    hs' hs'' hQ' hQ'' ?_
  intro y
  set sh := Real.sinh (β * y)
  set ch := Real.cosh (β * y)
  have hch2 : ch ^ 2 = sh ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq (β * y)]
  have hc₁' : (1 + B) * c₁ * A ^ 4 = 3 * B * β ^ 2 := by
    have h := hc₁
    rw [habs] at h
    linear_combination h
  have hc₂' : (1 + B) * c₂ * A ^ 2 = 2 * (1 - 2 * B) * β ^ 2 := by
    have h := hc₂
    rw [habs] at h
    linear_combination h
  have hc₃' : (1 + B) * c₃ = (B - 2) * β ^ 2 := by
    have h := hc₃
    rw [habs] at h
    linear_combination h
  have hpoly :
      (1 - |B|) * ((4 * (β ^ 2 * sh) * (B + ch ^ 2) ^ 2 -
        4 * (β * ch) * (2 * β * sh * ch) * (B + ch ^ 2) -
        2 * sh * (2 * β ^ 2 * (ch ^ 2 + sh ^ 2)) * (B + ch ^ 2) +
        3 * sh * (2 * β * sh * ch) ^ 2) -
        4 * sh * (c₁ * A ^ 4 * sh ^ 4 + c₂ * A ^ 2 * sh ^ 2 * (B + ch ^ 2) +
          c₃ * (B + ch ^ 2) ^ 2)) =
      -4 * sh ^ 5 * ((1 + B) * c₁ * A ^ 4 - 3 * B * β ^ 2) -
      4 * sh ^ 3 * (B + (sh ^ 2 + 1)) * ((1 + B) * c₂ * A ^ 2 - 2 * (1 - 2 * B) * β ^ 2) -
      4 * sh * (B + (sh ^ 2 + 1)) ^ 2 * ((1 + B) * c₃ - (B - 2) * β ^ 2) := by
    calc
      (1 - |B|) * ((4 * (β ^ 2 * sh) * (B + ch ^ 2) ^ 2 -
          4 * (β * ch) * (2 * β * sh * ch) * (B + ch ^ 2) -
          2 * sh * (2 * β ^ 2 * (ch ^ 2 + sh ^ 2)) * (B + ch ^ 2) +
          3 * sh * (2 * β * sh * ch) ^ 2) -
          4 * sh * (c₁ * A ^ 4 * sh ^ 4 + c₂ * A ^ 2 * sh ^ 2 * (B + ch ^ 2) +
            c₃ * (B + ch ^ 2) ^ 2)) =
        (1 + B) * ((4 * β ^ 2 * sh * (B + ch ^ 2) ^ 2 -
          8 * β ^ 2 * sh * ch ^ 2 * (B + ch ^ 2) -
          4 * β ^ 2 * sh * (ch ^ 2 + sh ^ 2) * (B + ch ^ 2) +
          12 * β ^ 2 * sh ^ 3 * ch ^ 2) -
          4 * sh * (c₁ * A ^ 4 * sh ^ 4 + c₂ * A ^ 2 * sh ^ 2 * (B + ch ^ 2) +
            c₃ * (B + ch ^ 2) ^ 2)) := by
          rw [habs]
          ring
      _ = (1 + B) * ((4 * β ^ 2 * sh * (B + (sh ^ 2 + 1)) ^ 2 -
          8 * β ^ 2 * sh * (sh ^ 2 + 1) * (B + (sh ^ 2 + 1)) -
          4 * β ^ 2 * sh * ((sh ^ 2 + 1) + sh ^ 2) * (B + (sh ^ 2 + 1)) +
          12 * β ^ 2 * sh ^ 3 * (sh ^ 2 + 1)) -
          4 * sh * (c₁ * A ^ 4 * sh ^ 4 + c₂ * A ^ 2 * sh ^ 2 * (B + (sh ^ 2 + 1)) +
            c₃ * (B + (sh ^ 2 + 1)) ^ 2)) := by rw [hch2]
      _ = -4 * sh ^ 5 * ((1 + B) * c₁ * A ^ 4 - 3 * B * β ^ 2) -
          4 * sh ^ 3 * (B + (sh ^ 2 + 1)) * ((1 + B) * c₂ * A ^ 2 - 2 * (1 - 2 * B) * β ^ 2) -
          4 * sh * (B + (sh ^ 2 + 1)) ^ 2 * ((1 + B) * c₃ - (B - 2) * β ^ 2) := by ring
  exact sub_eq_zero.mp (mul_left_cancel₀ h1B (by
    rw [mul_zero, hpoly]
    linear_combination
      -4 * sh ^ 5 * hc₁' - 4 * sh ^ 3 * (B + (sh ^ 2 + 1)) * hc₂' -
      4 * sh * (B + (sh ^ 2 + 1)) ^ 2 * hc₃'))

/-- Parity of **Solution VI**: `ϕ(-y) = -ϕ(y)` (odd hyperbolic kink). -/
theorem fle_zeroA_sol6_neg (A B β y : ℝ) :
    A * Real.sinh (β * -y) / Real.sqrt (B + Real.cosh (β * -y) ^ 2) =
      -(A * Real.sinh (β * y) / Real.sqrt (B + Real.cosh (β * y) ^ 2)) := by
  simp [mul_neg, neg_div]

/-- **Solution VII** (`\ref{2.14}`–`\ref{2.15}`):
`ϕ(y) = A * cosh(β y) / √(B + cosh^2(β y))` for `-1 < B < 0`
(repairing `|B| c A^4` → `|B| c_1 A^4` in `\ref{2.15}`). -/
theorem fle_zeroA_sol7 {A B β c₁ c₂ c₃ : ℝ} (hB1 : -1 < B) (hB2 : B < 0)
    (hc₁ : |B| * c₁ * A ^ 4 = -(3 * (1 - |B|) * β ^ 2))
    (hc₂ : |B| * c₂ * A ^ 2 = 2 * (3 - 2 * |B|) * β ^ 2)
    (hc₃ : |B| * c₃ = -((3 - |B|) * β ^ 2)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * Real.cosh (β * y) / Real.sqrt (B + Real.cosh (β * y) ^ 2)) := by
  have habs : |B| = -B := abs_of_neg hB2
  have hB0 : |B| ≠ 0 := by linarith
  have hQ_pos : ∀ y : ℝ, 0 < B + Real.cosh (β * y) ^ 2 := fun y ↦ by
    have h1 : 1 ≤ Real.cosh (β * y) ^ 2 := by nlinarith [Real.one_le_cosh (β * y)]
    linarith
  rcases hasDerivAt_scale (f'' := Real.cosh) Real.hasDerivAt_cosh hasDerivAt_cosh_deriv β with
    ⟨hc', hc''⟩
  rcases hasDerivAt_scale (f'' := Real.sinh) Real.hasDerivAt_sinh Real.hasDerivAt_cosh β with
    ⟨hs', _⟩
  have hQ' : ∀ y : ℝ, HasDerivAt (fun t ↦ B + Real.cosh (β * t) ^ 2)
      (2 * β * Real.sinh (β * y) * Real.cosh (β * y)) y := by
    intro y
    refine ((hc' y).pow 2).const_add B |>.congr_deriv ?_
    ring
  have hQ'' : ∀ y : ℝ, HasDerivAt (fun t ↦ 2 * β * Real.sinh (β * t) * Real.cosh (β * t))
      (2 * β ^ 2 * (Real.cosh (β * y) ^ 2 + Real.sinh (β * y) ^ 2)) y := by
    intro y
    refine (((hs' y).const_mul (2 * β)).mul (hc' y)).congr_deriv ?_
    ring
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos
    (N := fun y ↦ Real.cosh (β * y))
    (N' := fun y ↦ β * Real.sinh (β * y))
    (N'' := fun y ↦ β ^ 2 * Real.cosh (β * y))
    (Q := fun y ↦ B + Real.cosh (β * y) ^ 2)
    (Q' := fun y ↦ 2 * β * Real.sinh (β * y) * Real.cosh (β * y))
    (Q'' := fun y ↦ 2 * β ^ 2 * (Real.cosh (β * y) ^ 2 + Real.sinh (β * y) ^ 2))
    hc' hc'' hQ' hQ'' ?_
  intro y
  set sh := Real.sinh (β * y)
  set ch := Real.cosh (β * y)
  have hsh2 : sh ^ 2 = ch ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (β * y)]
  have hc₁' : -B * c₁ * A ^ 4 = -(3 * (1 + B) * β ^ 2) := by
    have h := hc₁
    rw [habs] at h
    linear_combination h
  have hc₂' : -B * c₂ * A ^ 2 = 2 * (3 + 2 * B) * β ^ 2 := by
    have h := hc₂
    rw [habs] at h
    linear_combination h
  have hc₃' : -B * c₃ = -((3 + B) * β ^ 2) := by
    have h := hc₃
    rw [habs] at h
    linear_combination h
  have hpoly :
      |B| * ((4 * (β ^ 2 * ch) * (B + ch ^ 2) ^ 2 -
        4 * (β * sh) * (2 * β * sh * ch) * (B + ch ^ 2) -
        2 * ch * (2 * β ^ 2 * (ch ^ 2 + sh ^ 2)) * (B + ch ^ 2) +
        3 * ch * (2 * β * sh * ch) ^ 2) -
        4 * ch * (c₁ * A ^ 4 * ch ^ 4 + c₂ * A ^ 2 * ch ^ 2 * (B + ch ^ 2) +
          c₃ * (B + ch ^ 2) ^ 2)) =
      -4 * ch ^ 5 * (-B * c₁ * A ^ 4 + 3 * (1 + B) * β ^ 2) -
      4 * ch ^ 3 * (B + ch ^ 2) * (-B * c₂ * A ^ 2 - 2 * (3 + 2 * B) * β ^ 2) -
      4 * ch * (B + ch ^ 2) ^ 2 * (-B * c₃ + (3 + B) * β ^ 2) := by
    calc
      |B| * ((4 * (β ^ 2 * ch) * (B + ch ^ 2) ^ 2 -
          4 * (β * sh) * (2 * β * sh * ch) * (B + ch ^ 2) -
          2 * ch * (2 * β ^ 2 * (ch ^ 2 + sh ^ 2)) * (B + ch ^ 2) +
          3 * ch * (2 * β * sh * ch) ^ 2) -
          4 * ch * (c₁ * A ^ 4 * ch ^ 4 + c₂ * A ^ 2 * ch ^ 2 * (B + ch ^ 2) +
            c₃ * (B + ch ^ 2) ^ 2)) =
        (-B) * ((4 * β ^ 2 * ch * (B + ch ^ 2) ^ 2 -
          8 * β ^ 2 * ch * sh ^ 2 * (B + ch ^ 2) -
          4 * β ^ 2 * ch * (ch ^ 2 + sh ^ 2) * (B + ch ^ 2) +
          12 * β ^ 2 * ch ^ 3 * sh ^ 2) -
          4 * ch * (c₁ * A ^ 4 * ch ^ 4 + c₂ * A ^ 2 * ch ^ 2 * (B + ch ^ 2) +
            c₃ * (B + ch ^ 2) ^ 2)) := by
          rw [habs]
          ring
      _ = (-B) * ((4 * β ^ 2 * ch * (B + ch ^ 2) ^ 2 -
          8 * β ^ 2 * ch * (ch ^ 2 - 1) * (B + ch ^ 2) -
          4 * β ^ 2 * ch * (ch ^ 2 + (ch ^ 2 - 1)) * (B + ch ^ 2) +
          12 * β ^ 2 * ch ^ 3 * (ch ^ 2 - 1)) -
          4 * ch * (c₁ * A ^ 4 * ch ^ 4 + c₂ * A ^ 2 * ch ^ 2 * (B + ch ^ 2) +
            c₃ * (B + ch ^ 2) ^ 2)) := by rw [hsh2]
      _ = -4 * ch ^ 5 * (-B * c₁ * A ^ 4 + 3 * (1 + B) * β ^ 2) -
          4 * ch ^ 3 * (B + ch ^ 2) * (-B * c₂ * A ^ 2 - 2 * (3 + 2 * B) * β ^ 2) -
          4 * ch * (B + ch ^ 2) ^ 2 * (-B * c₃ + (3 + B) * β ^ 2) := by ring
  exact sub_eq_zero.mp (mul_left_cancel₀ hB0 (by
    rw [mul_zero, hpoly]
    linear_combination
      -4 * ch ^ 5 * hc₁' - 4 * ch ^ 3 * (B + ch ^ 2) * hc₂' -
      4 * ch * (B + ch ^ 2) ^ 2 * hc₃'))

/-- Parity of **Solution VII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol7_neg (A B β y : ℝ) :
    A * Real.cosh (β * -y) / Real.sqrt (B + Real.cosh (β * -y) ^ 2) =
      A * Real.cosh (β * y) / Real.sqrt (B + Real.cosh (β * y) ^ 2) := by
  simp [mul_neg]

/-! ### Section 3.2: Trigonometric Solutions (Solutions VIII–XII) -/

private lemma hasDerivAt_one_add_mul_cos_sq (B β : ℝ) :
    (∀ y : ℝ, HasDerivAt (fun t ↦ 1 + B * Real.cos (β * t) ^ 2)
      (-2 * B * β * Real.sin (β * y) * Real.cos (β * y)) y) ∧
    (∀ y : ℝ, HasDerivAt (fun t ↦ -2 * B * β * Real.sin (β * t) * Real.cos (β * t))
      (-2 * B * β ^ 2 * (Real.cos (β * y) ^ 2 - Real.sin (β * y) ^ 2)) y) := by
  rcases hasDerivAt_scale Real.hasDerivAt_cos hasDerivAt_cos_deriv β with ⟨hc', _⟩
  rcases hasDerivAt_scale Real.hasDerivAt_sin Real.hasDerivAt_cos β with ⟨hs', _⟩
  refine ⟨?_, ?_⟩
  · intro y
    refine (((hc' y).pow 2).const_mul B).const_add 1 |>.congr_deriv ?_
    ring
  · intro y
    refine (((hs' y).const_mul (-2 * B * β)).mul (hc' y)).congr_deriv ?_
    ring

/-- **Solution VIII** (`\ref{3.1}`–`\ref{3.2}`): `ϕ(y) = A / (1 + B cos^2(β y))` (`B > 0`)
solves the cubic amplitude ODE `ϕ'' = c₁ ϕ^3 + c₂ ϕ^2 + c₃ ϕ` with
`c₁ A² = -8(B + 1)β²`, `c₂ A = 6(B + 2)β²`, `c₃ = -4β²`. -/
theorem fle_zeroA_sol8 {A B β c₁ c₂ c₃ : ℝ} (hB : 0 < B)
    (hc₁ : c₁ * A ^ 2 = -(8 * (B + 1) * β ^ 2))
    (hc₂ : c₂ * A = 6 * (B + 2) * β ^ 2)
    (hc₃ : c₃ = -(4 * β ^ 2)) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ A / (1 + B * Real.cos (β * y) ^ 2)) := by
  have hQ_ne : ∀ y : ℝ, 1 + B * Real.cos (β * y) ^ 2 ≠ 0 := fun y ↦ by
    have : 0 ≤ B * Real.cos (β * y) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
    linarith
  rcases hasDerivAt_one_add_mul_cos_sq B β with ⟨hQ', hQ''⟩
  refine isCubicPhiODESolution_of_div hQ_ne
    (N := fun _ ↦ A) (N' := fun _ ↦ 0) (N'' := fun _ ↦ 0)
    (Q := fun y ↦ 1 + B * Real.cos (β * y) ^ 2)
    (Q' := fun y ↦ -2 * B * β * Real.sin (β * y) * Real.cos (β * y))
    (Q'' := fun y ↦ -2 * B * β ^ 2 * (Real.cos (β * y) ^ 2 - Real.sin (β * y) ^ 2))
    (fun _ ↦ hasDerivAt_const _ _) (fun _ ↦ hasDerivAt_const _ _) hQ' hQ'' ?_
  intro y
  set s := Real.sin (β * y)
  set c := Real.cos (β * y)
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith [Real.sin_sq_add_cos_sq (β * y)]
  have hpoly :
      ((0 * (1 + B * c ^ 2) - A * (-2 * B * β ^ 2 * (c ^ 2 - s ^ 2))) * (1 + B * c ^ 2) -
        2 * (-2 * B * β * s * c) * (0 * (1 + B * c ^ 2) - A * (-2 * B * β * s * c))) -
      (c₁ * A ^ 3 + c₂ * A ^ 2 * (1 + B * c ^ 2) + c₃ * A * (1 + B * c ^ 2) ^ 2) =
      -A * (c₁ * A ^ 2 + 8 * (B + 1) * β ^ 2) -
      A * (1 + B * c ^ 2) * (c₂ * A - 6 * (B + 2) * β ^ 2) -
      A * (1 + B * c ^ 2) ^ 2 * (c₃ + 4 * β ^ 2) := by
    calc
      ((0 * (1 + B * c ^ 2) - A * (-2 * B * β ^ 2 * (c ^ 2 - s ^ 2))) * (1 + B * c ^ 2) -
          2 * (-2 * B * β * s * c) * (0 * (1 + B * c ^ 2) - A * (-2 * B * β * s * c))) -
        (c₁ * A ^ 3 + c₂ * A ^ 2 * (1 + B * c ^ 2) + c₃ * A * (1 + B * c ^ 2) ^ 2) =
        (2 * A * B * β ^ 2 * (c ^ 2 - s ^ 2) * (1 + B * c ^ 2) +
          8 * A * B ^ 2 * β ^ 2 * s ^ 2 * c ^ 2) -
        (c₁ * A ^ 3 + c₂ * A ^ 2 * (1 + B * c ^ 2) + c₃ * A * (1 + B * c ^ 2) ^ 2) := by ring
      _ = (2 * A * B * β ^ 2 * (c ^ 2 - (1 - c ^ 2)) * (1 + B * c ^ 2) +
          8 * A * B ^ 2 * β ^ 2 * (1 - c ^ 2) * c ^ 2) -
        (c₁ * A ^ 3 + c₂ * A ^ 2 * (1 + B * c ^ 2) + c₃ * A * (1 + B * c ^ 2) ^ 2) := by rw [hs2]
      _ = -A * (c₁ * A ^ 2 + 8 * (B + 1) * β ^ 2) -
        A * (1 + B * c ^ 2) * (c₂ * A - 6 * (B + 2) * β ^ 2) -
        A * (1 + B * c ^ 2) ^ 2 * (c₃ + 4 * β ^ 2) := by ring
  exact sub_eq_zero.mp (by
    rw [hpoly]
    linear_combination -A * hc₁ - A * (1 + B * c ^ 2) * hc₂ - A * (1 + B * c ^ 2) ^ 2 * hc₃)

/-- Parity of **Solution VIII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol8_neg (A B β y : ℝ) :
    A / (1 + B * Real.cos (β * -y) ^ 2) = A / (1 + B * Real.cos (β * y) ^ 2) := by
  simp [mul_neg]

/-- **Solution IX** (`\ref{3.3}`–`\ref{3.4}`):
`ϕ(y) = A * √((1 + cos(β y)) / (B + cos(β y)))` for `B > 1`, valid off the nodal zeros where
`1 + cos(β y) = 0` (repairing `c A^4` → `c_1 A^4` in `\ref{3.4}`). -/
theorem fle_zeroA_sol9 {A B β c₁ c₂ c₃ : ℝ} (hA : A ≠ 0) (hB : 1 < B)
    (hc₁ : (B - 1) * c₁ * A ^ 4 = -(3 * (1 + B) * β ^ 2 / 4))
    (hc₂ : (B - 1) * c₂ * A ^ 2 = (B + 2) * β ^ 2)
    (hc₃ : (B - 1) * c₃ = -((B + 5) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | 0 < 1 + Real.cos (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 + Real.cos (β * y)) / (B + Real.cos (β * y)))) := by
  have hB1 : B - 1 ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | 0 < 1 + Real.cos (β * y)}) (A := A) (β := β) (a := 1) (b := 1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA Real.hasDerivAt_cos hasDerivAt_cos_deriv
    (fun y hy ↦ by simpa using hy)
    (fun y _ ↦ by linarith [Real.neg_one_le_cos (β * y)]) ?_
  · convert hOn using 2
    simp
  · intro y _
    dsimp only
    set c := Real.cos (β * y)
    have hs2 : (-Real.sin (β * y)) ^ 2 = 1 - c ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (β * y)]
    rw [hs2]
    have hpoly :
        (B - 1) * (β ^ 2 * (1 * B - 1 * 1) *
          (2 * (1 + 1 * c) * (B + 1 * c) * (-c) -
            (1 * B - 1 * 1 + 4 * 1 * (1 + 1 * c)) * (1 - c ^ 2)) -
          4 * (c₁ * A ^ 4 * (1 + 1 * c) ^ 4 + c₂ * A ^ 2 * (1 + 1 * c) ^ 3 * (B + 1 * c) +
            c₃ * (1 + 1 * c) ^ 2 * (B + 1 * c) ^ 2)) =
        -4 * (1 + c) ^ 4 * ((B - 1) * c₁ * A ^ 4 + 3 * (1 + B) * β ^ 2 / 4) -
        4 * (1 + c) ^ 3 * (B + c) * ((B - 1) * c₂ * A ^ 2 - (B + 2) * β ^ 2) -
        4 * (1 + c) ^ 2 * (B + c) ^ 2 * ((B - 1) * c₃ + (B + 5) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 + c) ^ 4 * hc₁ - 4 * (1 + c) ^ 3 * (B + c) * hc₂ -
        4 * (1 + c) ^ 2 * (B + c) ^ 2 * hc₃))

/-- Parity of **Solution IX**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol9_neg (A B β y : ℝ) :
    A * Real.sqrt ((1 + Real.cos (β * -y)) / (B + Real.cos (β * -y))) =
      A * Real.sqrt ((1 + Real.cos (β * y)) / (B + Real.cos (β * y))) := by
  simp [mul_neg]

/-- **Solution X** (`\ref{3.5}`–`\ref{3.6}`):
`ϕ(y) = A * √((1 - cos(β y)) / (B + cos(β y)))` for `B > 1`, valid off the nodal zeros where
`1 - cos(β y) = 0` (repairing `(B + 1) c_3 = (5 - B)β^2 / 4` and `c A^4` → `c_1 A^4` in
`\ref{3.6}`). -/
theorem fle_zeroA_sol10 {A B β c₁ c₂ c₃ : ℝ} (hA : A ≠ 0) (hB : 1 < B)
    (hc₁ : (B + 1) * c₁ * A ^ 4 = -(3 * (B - 1) * β ^ 2 / 4))
    (hc₂ : (B + 1) * c₂ * A ^ 2 = -((B - 2) * β ^ 2))
    (hc₃ : (B + 1) * c₃ = (5 - B) * β ^ 2 / 4) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | 0 < 1 - Real.cos (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 - Real.cos (β * y)) / (B + Real.cos (β * y)))) := by
  have hB1 : B + 1 ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | 0 < 1 - Real.cos (β * y)}) (A := A) (β := β) (a := 1) (b := -1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA Real.hasDerivAt_cos hasDerivAt_cos_deriv
    (fun y hy ↦ by simpa [sub_eq_add_neg] using hy)
    (fun y _ ↦ by linarith [Real.neg_one_le_cos (β * y)]) ?_
  · have h_eq :
        (fun y ↦ A * Real.sqrt ((1 - Real.cos (β * y)) / (B + Real.cos (β * y)))) =
        (fun y ↦ A * Real.sqrt ((1 + -1 * Real.cos (β * y)) / (B + 1 * Real.cos (β * y)))) := by
      ext y
      ring_nf
    rwa [h_eq]
  · intro y _
    dsimp only
    set c := Real.cos (β * y)
    have hs2 : (-Real.sin (β * y)) ^ 2 = 1 - c ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (β * y)]
    rw [hs2]
    have hpoly :
        (B + 1) * (β ^ 2 * (-1 * B - 1 * 1) *
          (2 * (1 + -1 * c) * (B + 1 * c) * (-c) -
            (-1 * B - 1 * 1 + 4 * 1 * (1 + -1 * c)) * (1 - c ^ 2)) -
          4 * (c₁ * A ^ 4 * (1 + -1 * c) ^ 4 + c₂ * A ^ 2 * (1 + -1 * c) ^ 3 * (B + 1 * c) +
            c₃ * (1 + -1 * c) ^ 2 * (B + 1 * c) ^ 2)) =
        -4 * (1 - c) ^ 4 * ((B + 1) * c₁ * A ^ 4 + 3 * (B - 1) * β ^ 2 / 4) -
        4 * (1 - c) ^ 3 * (B + c) * ((B + 1) * c₂ * A ^ 2 + (B - 2) * β ^ 2) -
        4 * (1 - c) ^ 2 * (B + c) ^ 2 * ((B + 1) * c₃ - (5 - B) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 - c) ^ 4 * hc₁ - 4 * (1 - c) ^ 3 * (B + c) * hc₂ -
        4 * (1 - c) ^ 2 * (B + c) ^ 2 * hc₃))

/-- Parity of **Solution X**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol10_neg (A B β y : ℝ) :
    A * Real.sqrt ((1 - Real.cos (β * -y)) / (B + Real.cos (β * -y))) =
      A * Real.sqrt ((1 - Real.cos (β * y)) / (B + Real.cos (β * y))) := by
  simp [mul_neg]

/-- **Solution XI** (`\ref{3.7}`–`\ref{3.8}`):
`ϕ(y) = A * cos(β y) / √(1 + B cos^2(β y))` for `B > 0`. -/
theorem fle_zeroA_sol11 {A B β c₁ c₂ c₃ : ℝ} (hB : 0 < B)
    (hc₁ : c₁ * A ^ 4 = -(3 * B ^ 2 * (B + 1) * β ^ 2))
    (hc₂ : c₂ * A ^ 2 = 2 * B * (2 + 3 * B) * β ^ 2)
    (hc₃ : c₃ = -((3 * B + 1) * β ^ 2)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * Real.cos (β * y) / Real.sqrt (1 + B * Real.cos (β * y) ^ 2)) := by
  have hQ_pos : ∀ y : ℝ, 0 < 1 + B * Real.cos (β * y) ^ 2 := fun y ↦ by
    have : 0 ≤ B * Real.cos (β * y) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
    linarith
  rcases hasDerivAt_scale Real.hasDerivAt_cos hasDerivAt_cos_deriv β with ⟨hc', hc''⟩
  rcases hasDerivAt_one_add_mul_cos_sq B β with ⟨hQ', hQ''⟩
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos
    (N := fun y ↦ Real.cos (β * y))
    (N' := fun y ↦ β * -Real.sin (β * y))
    (N'' := fun y ↦ β ^ 2 * -Real.cos (β * y))
    (Q := fun y ↦ 1 + B * Real.cos (β * y) ^ 2)
    (Q' := fun y ↦ -2 * B * β * Real.sin (β * y) * Real.cos (β * y))
    (Q'' := fun y ↦ -2 * B * β ^ 2 * (Real.cos (β * y) ^ 2 - Real.sin (β * y) ^ 2))
    hc' hc'' hQ' hQ'' ?_
  intro y
  set s := Real.sin (β * y)
  set c := Real.cos (β * y)
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith [Real.sin_sq_add_cos_sq (β * y)]
  have hpoly :
      (4 * (β ^ 2 * -c) * (1 + B * c ^ 2) ^ 2 -
        4 * (β * -s) * (-2 * B * β * s * c) * (1 + B * c ^ 2) -
        2 * c * (-2 * B * β ^ 2 * (c ^ 2 - s ^ 2)) * (1 + B * c ^ 2) +
        3 * c * (-2 * B * β * s * c) ^ 2) -
      4 * c * (c₁ * A ^ 4 * c ^ 4 + c₂ * A ^ 2 * c ^ 2 * (1 + B * c ^ 2) +
        c₃ * (1 + B * c ^ 2) ^ 2) =
      -4 * c ^ 5 * (c₁ * A ^ 4 + 3 * B ^ 2 * (B + 1) * β ^ 2) -
      4 * c ^ 3 * (1 + B * c ^ 2) * (c₂ * A ^ 2 - 2 * B * (2 + 3 * B) * β ^ 2) -
      4 * c * (1 + B * c ^ 2) ^ 2 * (c₃ + (3 * B + 1) * β ^ 2) := by
    calc
      (4 * (β ^ 2 * -c) * (1 + B * c ^ 2) ^ 2 -
          4 * (β * -s) * (-2 * B * β * s * c) * (1 + B * c ^ 2) -
          2 * c * (-2 * B * β ^ 2 * (c ^ 2 - s ^ 2)) * (1 + B * c ^ 2) +
          3 * c * (-2 * B * β * s * c) ^ 2) -
        4 * c * (c₁ * A ^ 4 * c ^ 4 + c₂ * A ^ 2 * c ^ 2 * (1 + B * c ^ 2) +
          c₃ * (1 + B * c ^ 2) ^ 2) =
        (-4 * β ^ 2 * c * (1 + B * c ^ 2) ^ 2 -
          8 * B * β ^ 2 * c * s ^ 2 * (1 + B * c ^ 2) +
          4 * B * β ^ 2 * c * (c ^ 2 - s ^ 2) * (1 + B * c ^ 2) +
          12 * B ^ 2 * β ^ 2 * c ^ 3 * s ^ 2) -
        4 * c * (c₁ * A ^ 4 * c ^ 4 + c₂ * A ^ 2 * c ^ 2 * (1 + B * c ^ 2) +
          c₃ * (1 + B * c ^ 2) ^ 2) := by ring
      _ = (-4 * β ^ 2 * c * (1 + B * c ^ 2) ^ 2 -
          8 * B * β ^ 2 * c * (1 - c ^ 2) * (1 + B * c ^ 2) +
          4 * B * β ^ 2 * c * (c ^ 2 - (1 - c ^ 2)) * (1 + B * c ^ 2) +
          12 * B ^ 2 * β ^ 2 * c ^ 3 * (1 - c ^ 2)) -
        4 * c * (c₁ * A ^ 4 * c ^ 4 + c₂ * A ^ 2 * c ^ 2 * (1 + B * c ^ 2) +
          c₃ * (1 + B * c ^ 2) ^ 2) := by rw [hs2]
      _ = -4 * c ^ 5 * (c₁ * A ^ 4 + 3 * B ^ 2 * (B + 1) * β ^ 2) -
        4 * c ^ 3 * (1 + B * c ^ 2) * (c₂ * A ^ 2 - 2 * B * (2 + 3 * B) * β ^ 2) -
        4 * c * (1 + B * c ^ 2) ^ 2 * (c₃ + (3 * B + 1) * β ^ 2) := by ring
  exact sub_eq_zero.mp (by
    rw [hpoly]
    linear_combination
      -4 * c ^ 5 * hc₁ - 4 * c ^ 3 * (1 + B * c ^ 2) * hc₂ - 4 * c * (1 + B * c ^ 2) ^ 2 * hc₃)

/-- Parity of **Solution XI**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol11_neg (A B β y : ℝ) :
    A * Real.cos (β * -y) / Real.sqrt (1 + B * Real.cos (β * -y) ^ 2) =
      A * Real.cos (β * y) / Real.sqrt (1 + B * Real.cos (β * y) ^ 2) := by
  simp [mul_neg]

/-- **Solution XII** (`\ref{3.9}`–`\ref{3.10}`):
`ϕ(y) = A * sin(β y) / √(1 + B cos^2(β y))` for `B > 1` (repairing
`(B + 1) c_1 A^4 = -3 B^2 β^2` in `\ref{3.10}`). -/
theorem fle_zeroA_sol12 {A B β c₁ c₂ c₃ : ℝ} (hB : 1 < B)
    (hc₁ : (B + 1) * c₁ * A ^ 4 = -(3 * B ^ 2 * β ^ 2))
    (hc₂ : (B + 1) * c₂ * A ^ 2 = -(2 * B * (2 - B) * β ^ 2))
    (hc₃ : (B + 1) * c₃ = (2 * B - 1) * β ^ 2) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * Real.sin (β * y) / Real.sqrt (1 + B * Real.cos (β * y) ^ 2)) := by
  have hB1 : B + 1 ≠ 0 := by linarith
  have hQ_pos : ∀ y : ℝ, 0 < 1 + B * Real.cos (β * y) ^ 2 := fun y ↦ by
    have : 0 ≤ B * Real.cos (β * y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  rcases hasDerivAt_scale Real.hasDerivAt_sin Real.hasDerivAt_cos β with ⟨hs', hs''⟩
  rcases hasDerivAt_one_add_mul_cos_sq B β with ⟨hQ', hQ''⟩
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos
    (N := fun y ↦ Real.sin (β * y))
    (N' := fun y ↦ β * Real.cos (β * y))
    (N'' := fun y ↦ β ^ 2 * -Real.sin (β * y))
    (Q := fun y ↦ 1 + B * Real.cos (β * y) ^ 2)
    (Q' := fun y ↦ -2 * B * β * Real.sin (β * y) * Real.cos (β * y))
    (Q'' := fun y ↦ -2 * B * β ^ 2 * (Real.cos (β * y) ^ 2 - Real.sin (β * y) ^ 2))
    hs' hs'' hQ' hQ'' ?_
  intro y
  set s := Real.sin (β * y)
  set c := Real.cos (β * y)
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq (β * y)]
  have hpoly :
      (B + 1) * ((4 * (β ^ 2 * -s) * (1 + B * c ^ 2) ^ 2 -
        4 * (β * c) * (-2 * B * β * s * c) * (1 + B * c ^ 2) -
        2 * s * (-2 * B * β ^ 2 * (c ^ 2 - s ^ 2)) * (1 + B * c ^ 2) +
        3 * s * (-2 * B * β * s * c) ^ 2) -
        4 * s * (c₁ * A ^ 4 * s ^ 4 + c₂ * A ^ 2 * s ^ 2 * (1 + B * c ^ 2) +
          c₃ * (1 + B * c ^ 2) ^ 2)) =
      -4 * s ^ 5 * ((B + 1) * c₁ * A ^ 4 + 3 * B ^ 2 * β ^ 2) -
      4 * s ^ 3 * (1 + B * (1 - s ^ 2)) * ((B + 1) * c₂ * A ^ 2 + 2 * B * (2 - B) * β ^ 2) -
      4 * s * (1 + B * (1 - s ^ 2)) ^ 2 * ((B + 1) * c₃ - (2 * B - 1) * β ^ 2) := by
    calc
      (B + 1) * ((4 * (β ^ 2 * -s) * (1 + B * c ^ 2) ^ 2 -
          4 * (β * c) * (-2 * B * β * s * c) * (1 + B * c ^ 2) -
          2 * s * (-2 * B * β ^ 2 * (c ^ 2 - s ^ 2)) * (1 + B * c ^ 2) +
          3 * s * (-2 * B * β * s * c) ^ 2) -
          4 * s * (c₁ * A ^ 4 * s ^ 4 + c₂ * A ^ 2 * s ^ 2 * (1 + B * c ^ 2) +
            c₃ * (1 + B * c ^ 2) ^ 2)) =
        (B + 1) * ((-4 * β ^ 2 * s * (1 + B * c ^ 2) ^ 2 +
          8 * B * β ^ 2 * s * c ^ 2 * (1 + B * c ^ 2) +
          4 * B * β ^ 2 * s * (c ^ 2 - s ^ 2) * (1 + B * c ^ 2) +
          12 * B ^ 2 * β ^ 2 * s ^ 3 * c ^ 2) -
          4 * s * (c₁ * A ^ 4 * s ^ 4 + c₂ * A ^ 2 * s ^ 2 * (1 + B * c ^ 2) +
            c₃ * (1 + B * c ^ 2) ^ 2)) := by ring
      _ = (B + 1) * ((-4 * β ^ 2 * s * (1 + B * (1 - s ^ 2)) ^ 2 +
          8 * B * β ^ 2 * s * (1 - s ^ 2) * (1 + B * (1 - s ^ 2)) +
          4 * B * β ^ 2 * s * ((1 - s ^ 2) - s ^ 2) * (1 + B * (1 - s ^ 2)) +
          12 * B ^ 2 * β ^ 2 * s ^ 3 * (1 - s ^ 2)) -
          4 * s * (c₁ * A ^ 4 * s ^ 4 + c₂ * A ^ 2 * s ^ 2 * (1 + B * (1 - s ^ 2)) +
            c₃ * (1 + B * (1 - s ^ 2)) ^ 2)) := by rw [hc2]
      _ = -4 * s ^ 5 * ((B + 1) * c₁ * A ^ 4 + 3 * B ^ 2 * β ^ 2) -
          4 * s ^ 3 * (1 + B * (1 - s ^ 2)) * ((B + 1) * c₂ * A ^ 2 + 2 * B * (2 - B) * β ^ 2) -
          4 * s * (1 + B * (1 - s ^ 2)) ^ 2 * ((B + 1) * c₃ - (2 * B - 1) * β ^ 2) := by ring
  exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
    rw [mul_zero, hpoly]
    linear_combination
      -4 * s ^ 5 * hc₁ - 4 * s ^ 3 * (1 + B * (1 - s ^ 2)) * hc₂ -
      4 * s * (1 + B * (1 - s ^ 2)) ^ 2 * hc₃))

/-- Parity of **Solution XII**: `ϕ(-y) = -ϕ(y)` (odd periodic trigonometric kink). -/
theorem fle_zeroA_sol12_neg (A B β y : ℝ) :
    A * Real.sin (β * -y) / Real.sqrt (1 + B * Real.cos (β * -y) ^ 2) =
      -(A * Real.sin (β * y) / Real.sqrt (1 + B * Real.cos (β * y) ^ 2)) := by
  simp [mul_neg, neg_div]

/-! ### Section 3.3: Power-Law Solutions (Solutions XIII–XVI) -/

/-- **Solution XIII** (`\ref{3.11}`–`\ref{3.12}`): `ϕ(y) = A / √(B + y^2)` for `B > 0`. -/
theorem fle_zeroA_sol13 {A B c₁ c₂ c₃ : ℝ} (hA : A ≠ 0) (hB : 0 < B)
    (hc₁ : c₁ * A ^ 4 = -(3 * B)) (hc₂ : c₂ * A ^ 2 = 2) (hc₃ : c₃ = 0) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A / Real.sqrt (B + y ^ 2)) := by
  rw [← isPhi6ODESolution_zero_iff]
  have hQ_pos : ∀ y : ℝ, 0 < B + y ^ 2 := fun y ↦ by nlinarith [sq_nonneg y]
  have h_eq : (fun y : ℝ ↦ A / Real.sqrt (B + y ^ 2)) =
      (fun y : ℝ ↦ A * Real.sqrt (1 / (B + y ^ 2))) := by
    ext y
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
  rw [h_eq]
  have hQ' : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ B + t ^ 2) (2 * y) y := fun y ↦ by
    simpa using ((hasDerivAt_id y).pow 2).const_add B
  have hQ'' : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := fun y ↦ by
    simpa using (hasDerivAt_id y).const_mul 2
  refine isPhi6ODESolution_of_sqrt_div (c₄ := 0) hA
    (P := fun _ ↦ 1) (P' := fun _ ↦ 0) (P'' := fun _ ↦ 0)
    (Q := fun y ↦ B + y ^ 2) (Q' := fun y ↦ 2 * y) (Q'' := fun _ ↦ 2)
    (fun _ ↦ zero_lt_one) hQ_pos
    (fun _ ↦ hasDerivAt_const _ _) (fun _ ↦ hasDerivAt_const _ _) hQ' hQ'' ?_
  intro y
  have hpoly :
      A ^ 4 * (2 * 1 * ((0 * (B + y ^ 2) - 1 * 2) * (B + y ^ 2) -
        2 * (2 * y) * (0 * (B + y ^ 2) - 1 * (2 * y))) -
        (0 * (B + y ^ 2) - 1 * (2 * y)) ^ 2) -
      4 * (c₁ * A ^ 8 * 1 ^ 4 + c₂ * A ^ 6 * 1 ^ 3 * (B + y ^ 2) +
        c₃ * A ^ 4 * 1 ^ 2 * (B + y ^ 2) ^ 2 + 0 * (B + y ^ 2) ^ 4) =
      -4 * A ^ 4 * (c₁ * A ^ 4 + 3 * B) -
      4 * A ^ 4 * (B + y ^ 2) * (c₂ * A ^ 2 - 2) -
      4 * A ^ 4 * (B + y ^ 2) ^ 2 * c₃ := by ring
  exact sub_eq_zero.mp (by
    rw [hpoly]
    linear_combination -4 * A ^ 4 * hc₁ - 4 * A ^ 4 * (B + y ^ 2) * hc₂ -
      4 * A ^ 4 * (B + y ^ 2) ^ 2 * hc₃)

/-- Parity of **Solution XIII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol13_neg (A B y : ℝ) :
    A / Real.sqrt (B + (-y) ^ 2) = A / Real.sqrt (B + y ^ 2) := by
  simp

/-- **Solution XIV** (`\ref{3.13}`–`\ref{3.14}`): `ϕ(y) = A y / √(B + y^2)` for `B > 0`. -/
theorem fle_zeroA_sol14 {A B c₁ c₂ c₃ : ℝ} (hB : 0 < B)
    (hc₁ : B * c₁ * A ^ 4 = -3) (hc₂ : B * c₂ * A ^ 2 = 6) (hc₃ : B * c₃ = -3) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A * y / Real.sqrt (B + y ^ 2)) := by
  have hB0 : B ≠ 0 := hB.ne'
  have hQ_pos : ∀ y : ℝ, 0 < B + y ^ 2 := fun y ↦ by nlinarith [sq_nonneg y]
  have hQ' : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ B + t ^ 2) (2 * y) y := fun y ↦ by
    simpa using ((hasDerivAt_id y).pow 2).const_add B
  have hQ'' : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := fun y ↦ by
    simpa using (hasDerivAt_id y).const_mul 2
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos
    (N := id) (N' := fun _ ↦ 1) (N'' := fun _ ↦ 0)
    (Q := fun y ↦ B + y ^ 2) (Q' := fun y ↦ 2 * y) (Q'' := fun _ ↦ 2)
    hasDerivAt_id (fun _ ↦ hasDerivAt_const _ _) hQ' hQ'' ?_
  intro y
  dsimp only [id_eq]
  have hpoly :
      B * ((0 * (B + y ^ 2) ^ 2 - 4 * 1 * (2 * y) * (B + y ^ 2) -
        2 * y * 2 * (B + y ^ 2) + 3 * y * (2 * y) ^ 2) -
        4 * y * (c₁ * A ^ 4 * y ^ 4 + c₂ * A ^ 2 * y ^ 2 * (B + y ^ 2) +
          c₃ * (B + y ^ 2) ^ 2)) =
      -4 * y ^ 5 * (B * c₁ * A ^ 4 + 3) -
      4 * y ^ 3 * (B + y ^ 2) * (B * c₂ * A ^ 2 - 6) -
      4 * y * (B + y ^ 2) ^ 2 * (B * c₃ + 3) := by ring
  exact sub_eq_zero.mp (mul_left_cancel₀ hB0 (by
    rw [mul_zero, hpoly]
    linear_combination -4 * y ^ 5 * hc₁ - 4 * y ^ 3 * (B + y ^ 2) * hc₂ -
      4 * y * (B + y ^ 2) ^ 2 * hc₃))

/-- Parity of **Solution XIV**: `ϕ(-y) = -ϕ(y)` (odd algebraic kink). -/
theorem fle_zeroA_sol14_neg (A B y : ℝ) :
    A * -y / Real.sqrt (B + (-y) ^ 2) = -(A * y / Real.sqrt (B + y ^ 2)) := by
  simp [neg_div]

/-- **Solution XV** (`\ref{3.15}`–`\ref{3.16}`): `ϕ(y) = A / (B + y^2)` (`B > 0`) solves the
cubic amplitude ODE `ϕ'' = c₁ ϕ^3 + c₂ ϕ^2 + c₃ ϕ` with `c₁ A² = -8 B`, `c₂ A = 6`, `c₃ = 0`. -/
theorem fle_zeroA_sol15 {A B c₁ c₂ c₃ : ℝ} (hB : 0 < B)
    (hc₁ : c₁ * A ^ 2 = -(8 * B)) (hc₂ : c₂ * A = 6) (hc₃ : c₃ = 0) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ A / (B + y ^ 2)) := by
  have hQ_ne : ∀ y : ℝ, B + y ^ 2 ≠ 0 := fun y ↦ by nlinarith [sq_nonneg y]
  have hQ' : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ B + t ^ 2) (2 * y) y := fun y ↦ by
    simpa using ((hasDerivAt_id y).pow 2).const_add B
  have hQ'' : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := fun y ↦ by
    simpa using (hasDerivAt_id y).const_mul 2
  refine isCubicPhiODESolution_of_div hQ_ne
    (N := fun _ ↦ A) (N' := fun _ ↦ 0) (N'' := fun _ ↦ 0)
    (Q := fun y ↦ B + y ^ 2) (Q' := fun y ↦ 2 * y) (Q'' := fun _ ↦ 2)
    (fun _ ↦ hasDerivAt_const _ _) (fun _ ↦ hasDerivAt_const _ _) hQ' hQ'' ?_
  intro y
  have hpoly :
      ((0 * (B + y ^ 2) - A * 2) * (B + y ^ 2) - 2 * (2 * y) * (0 * (B + y ^ 2) - A * (2 * y))) -
      (c₁ * A ^ 3 + c₂ * A ^ 2 * (B + y ^ 2) + c₃ * A * (B + y ^ 2) ^ 2) =
      -A * (c₁ * A ^ 2 + 8 * B) - A * (B + y ^ 2) * (c₂ * A - 6) - A * (B + y ^ 2) ^ 2 * c₃ := by
    ring
  exact sub_eq_zero.mp (by
    rw [hpoly]
    linear_combination -A * hc₁ - A * (B + y ^ 2) * hc₂ - A * (B + y ^ 2) ^ 2 * hc₃)

/-- Parity of **Solution XV**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol15_neg (A B y : ℝ) :
    A / (B + (-y) ^ 2) = A / (B + y ^ 2) := by
  simp

/-- **Solution XVI** (`\ref{3.17}`–`\ref{3.18}`): exact second-derivative identity for the
odd rational pulse `ϕ(y) = A y / (B + y^2)` (`B > 0`), showing
`ϕ''(y) = 2 A y (y^2 - 3 B) / (B + y^2)^3`. -/
theorem fle_zeroA_sol16_deriv2 {A B : ℝ} (hB : 0 < B) :
    ∃ ϕ' ϕ'' : ℝ → ℝ,
      (∀ y : ℝ, HasDerivAt (fun t ↦ A * t / (B + t ^ 2)) (ϕ' y) y) ∧
      (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
      (∀ y : ℝ, ϕ'' y = 2 * A * y * (y ^ 2 - 3 * B) / (B + y ^ 2) ^ 3) := by
  have hQ_ne : ∀ y : ℝ, B + y ^ 2 ≠ 0 := fun y ↦ by nlinarith [sq_nonneg y]
  have hQ' : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ B + t ^ 2) (2 * y) y := fun y ↦ by
    simpa using ((hasDerivAt_id y).pow 2).const_add B
  have hQ'' : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := fun y ↦ by
    simpa using (hasDerivAt_id y).const_mul 2
  let ϕ' : ℝ → ℝ := fun y ↦ A * (B - y ^ 2) / (B + y ^ 2) ^ 2
  let ϕ'' : ℝ → ℝ := fun y ↦ 2 * A * y * (y ^ 2 - 3 * B) / (B + y ^ 2) ^ 3
  refine ⟨ϕ', ϕ'', ?_, ?_, fun _ ↦ rfl⟩
  · intro y
    have hq := ((hasDerivAt_id y).const_mul A).div (hQ' y) (hQ_ne y)
    refine hq.congr_deriv ?_
    have hQ0 := hQ_ne y
    dsimp [ϕ']
    field_simp [hQ0]
    ring
  · intro y
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have hnum : HasDerivAt (fun t : ℝ ↦ A * (B - t ^ 2)) (-2 * A * y) y := by
      refine (((hasDerivAt_const y B).sub hsq).const_mul A).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun t : ℝ ↦ (B + t ^ 2) ^ 2) (2 * (B + y ^ 2) ^ 1 * (2 * y)) y :=
      (hQ' y).pow 2
    have hq := hnum.div hden (pow_ne_zero 2 (hQ_ne y))
    refine hq.congr_deriv ?_
    have hQ0 := hQ_ne y
    dsimp [ϕ'']
    field_simp [hQ0]
    ring

/-- Impossibility result for **Solution XVI** (`\ref{3.17}`–`\ref{3.18}`): for `A ≠ 0` and
`B > 0`, `ϕ(y) = A y / (B + y^2)` cannot satisfy `ϕ'' = c₁ ϕ^5 + c₂ ϕ^3 + c₃ ϕ` for any
`(c₁, c₂, c₃)`. -/
theorem fle_zeroA_sol16_not_phi6ZeroA {A B c₁ c₂ c₃ : ℝ} (hA : A ≠ 0) (hB : 0 < B) :
    ¬ IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A * y / (B + y ^ 2)) := by
  intro hsol
  rcases (isPhi6ZeroAODESolution_def c₁ c₂ c₃ _).mp hsol with ⟨ϕ', ϕ'', h1, h2, h3⟩
  rcases fle_zeroA_sol16_deriv2 (A := A) hB with ⟨ψ', ψ'', g1, g2, g3⟩
  have h1_eq : ϕ' = ψ' := funext fun y ↦ (h1 y).unique (g1 y)
  subst h1_eq
  have h2_eq : ϕ'' = ψ'' := funext fun y ↦ (h2 y).unique (g2 y)
  subst h2_eq
  have hid : ∀ y : ℝ,
      2 * A * y * (y ^ 2 - 3 * B) / (B + y ^ 2) ^ 3 =
        c₁ * (A * y / (B + y ^ 2)) ^ 5 + c₂ * (A * y / (B + y ^ 2)) ^ 3 +
          c₃ * (A * y / (B + y ^ 2)) := fun y ↦ (g3 y).symm.trans (h3 y)
  have hpoly : ∀ y : ℝ,
      2 * y * (y ^ 2 - 3 * B) * (B + y ^ 2) ^ 2 =
        c₁ * A ^ 4 * y ^ 5 + c₂ * A ^ 2 * y ^ 3 * (B + y ^ 2) ^ 2 +
          c₃ * y * (B + y ^ 2) ^ 4 := by
    intro y
    have hQ0 : B + y ^ 2 ≠ 0 := by nlinarith [sq_nonneg y]
    have hmul :
        (2 * A * y * (y ^ 2 - 3 * B) / (B + y ^ 2) ^ 3) * (B + y ^ 2) ^ 5 =
        (c₁ * (A * y / (B + y ^ 2)) ^ 5 + c₂ * (A * y / (B + y ^ 2)) ^ 3 +
          c₃ * (A * y / (B + y ^ 2))) * (B + y ^ 2) ^ 5 := by
      rw [hid y]
    have hsimp :
        A * (2 * y * (y ^ 2 - 3 * B) * (B + y ^ 2) ^ 2) =
        A * (c₁ * A ^ 4 * y ^ 5 + c₂ * A ^ 2 * y ^ 3 * (B + y ^ 2) ^ 2 +
          c₃ * y * (B + y ^ 2) ^ 4) := by
      calc
        A * (2 * y * (y ^ 2 - 3 * B) * (B + y ^ 2) ^ 2) =
          (2 * A * y * (y ^ 2 - 3 * B) / (B + y ^ 2) ^ 3) * (B + y ^ 2) ^ 5 := by
            field_simp [hQ0]
        _ = (c₁ * (A * y / (B + y ^ 2)) ^ 5 + c₂ * (A * y / (B + y ^ 2)) ^ 3 +
              c₃ * (A * y / (B + y ^ 2))) * (B + y ^ 2) ^ 5 := hmul
        _ = A * (c₁ * A ^ 4 * y ^ 5 + c₂ * A ^ 2 * y ^ 3 * (B + y ^ 2) ^ 2 +
              c₃ * y * (B + y ^ 2) ^ 4) := by
            field_simp [hQ0]
    exact mul_left_cancel₀ hA hsimp
  let s := Real.sqrt B
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hB
  have hs2 : s ^ 2 = B := Real.sq_sqrt hB.le
  have hscale : ∀ t : ℝ, 0 < t →
      2 * (t - 3) * (1 + t) ^ 2 * B ^ 3 =
        c₁ * A ^ 4 * t ^ 2 * B ^ 2 + c₂ * A ^ 2 * t * (1 + t) ^ 2 * B ^ 3 +
          c₃ * (1 + t) ^ 4 * B ^ 4 := by
    intro t ht
    let r := Real.sqrt t
    have hr2 : r ^ 2 = t := Real.sq_sqrt ht.le
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ht
    have hy_pos : 0 < r * s := mul_pos hr_pos hs_pos
    have hp := hpoly (r * s)
    have hlhs : 2 * (r * s) * ((r * s) ^ 2 - 3 * B) * (B + (r * s) ^ 2) ^ 2 =
        (r * s) * (2 * (t - 3) * (1 + t) ^ 2 * B ^ 3) := by
      calc
        2 * (r * s) * ((r * s) ^ 2 - 3 * B) * (B + (r * s) ^ 2) ^ 2 =
          (r * s) * (2 * (r ^ 2 * s ^ 2 - 3 * B) * (B + r ^ 2 * s ^ 2) ^ 2) := by ring
        _ = (r * s) * (2 * (t * B - 3 * B) * (B + t * B) ^ 2) := by rw [hr2, hs2]
        _ = (r * s) * (2 * (t - 3) * (1 + t) ^ 2 * B ^ 3) := by ring
    have hrhs : c₁ * A ^ 4 * (r * s) ^ 5 +
        c₂ * A ^ 2 * (r * s) ^ 3 * (B + (r * s) ^ 2) ^ 2 +
        c₃ * (r * s) * (B + (r * s) ^ 2) ^ 4 =
        (r * s) * (c₁ * A ^ 4 * t ^ 2 * B ^ 2 + c₂ * A ^ 2 * t * (1 + t) ^ 2 * B ^ 3 +
          c₃ * (1 + t) ^ 4 * B ^ 4) := by
      calc
        c₁ * A ^ 4 * (r * s) ^ 5 + c₂ * A ^ 2 * (r * s) ^ 3 * (B + (r * s) ^ 2) ^ 2 +
            c₃ * (r * s) * (B + (r * s) ^ 2) ^ 4 =
          (r * s) * (c₁ * A ^ 4 * (r ^ 2) ^ 2 * (s ^ 2) ^ 2 +
            c₂ * A ^ 2 * r ^ 2 * s ^ 2 * (B + r ^ 2 * s ^ 2) ^ 2 +
            c₃ * (B + r ^ 2 * s ^ 2) ^ 4) := by ring
        _ = (r * s) * (c₁ * A ^ 4 * t ^ 2 * B ^ 2 +
            c₂ * A ^ 2 * t * B * (B + t * B) ^ 2 +
            c₃ * (B + t * B) ^ 4) := by rw [hr2, hs2]
        _ = (r * s) * (c₁ * A ^ 4 * t ^ 2 * B ^ 2 + c₂ * A ^ 2 * t * (1 + t) ^ 2 * B ^ 3 +
            c₃ * (1 + t) ^ 4 * B ^ 4) := by ring
    rw [hlhs, hrhs] at hp
    exact mul_left_cancel₀ hy_pos.ne' hp
  have q1 := hscale 1 (by norm_num)
  have q2 := hscale 4 (by norm_num)
  have q3 := hscale 9 (by norm_num)
  have q4 := hscale 16 (by norm_num)
  have hB3 : 0 < B ^ 3 := pow_pos hB 3
  linarith

/-- Parity of **Solution XVI**: `ϕ(-y) = -ϕ(y)`. -/
theorem fle_zeroA_sol16_neg (A B y : ℝ) :
    A * -y / (B + (-y) ^ 2) = -(A * y / (B + y ^ 2)) := by
  simp [neg_div]

end Papers.arxiv_2609_29019
