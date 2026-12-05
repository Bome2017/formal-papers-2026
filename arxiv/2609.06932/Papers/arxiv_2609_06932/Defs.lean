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

public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import PaperLib.Analysis.ODE.Riccati
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Commutative Factorization of Nonlinear Second-Order ODEs
(`arXiv:2609.06932v1`)

Defines the foundational differential-equation predicates and Bäcklund operator for the
formalization of Gabriel Gonzalez, *"Commutative Factorization of Nonlinear Second-Order
Differential Equations: Theory and Applications"* (`arXiv:2609.06932v1`, 2026):

1. Factored second-order operator predicates `IsFactoredOrderTwoOn` and `IsFactoredOrderTwo`
   representing $[D - \phi_2(x)][D - \phi_1(x)] x = 0$.
2. Extended commutative factorization predicates `IsExtendedFactoredODEOn` and
   `IsExtendedFactoredODE` representing
   $[D - \varphi_1(x) + b_1][D - \varphi_1(x) - a_1] x = C_0 x + C_1 \Phi + (C_2 / x) \Phi^2$.
3. Riccati–Bernoulli equation predicates `IsRiccatiBernoulliSolOn` and `IsRiccatiBernoulliSol`
   together with the Möbius Bäcklund map `backlundTransform`.
4. Application equation predicates `IsSTOBSolOn` (Sharma–Tasso–Olver–Burgers PDE),
   `IsKunduEckhausSolOn` (Kundu–Eckhaus complex PDE), and `IsGeneralizedEmdenSolOn`
   (generalized Emden oscillator ODE).

## Main declarations

* `Papers.arxiv_2609_06932.IsFactoredOrderTwoOn`, `Papers.arxiv_2609_06932.IsFactoredOrderTwo`
* `Papers.arxiv_2609_06932.IsExtendedFactoredODEOn`,
  `Papers.arxiv_2609_06932.IsExtendedFactoredODE`
* `Papers.arxiv_2609_06932.IsRiccatiBernoulliSolOn`,
  `Papers.arxiv_2609_06932.IsRiccatiBernoulliSol`,
  `Papers.arxiv_2609_06932.backlundTransform`
* `Papers.arxiv_2609_06932.IsSTOBSolOn`, `Papers.arxiv_2609_06932.IsKunduEckhausSolOn`,
  `Papers.arxiv_2609_06932.IsGeneralizedEmdenSolOn`

## Source correspondence

* `CommutativeFactorizationTheory1.tex`:
  - `\label{eq2}`: `IsFactoredOrderTwoOn`, `IsFactoredOrderTwo`.
  - `\label{eq01}`, `\label{eq010}`: `IsExtendedFactoredODEOn`, `IsExtendedFactoredODE`.
  - `\label{eq03}`, `\label{eq13}`: `IsRiccatiBernoulliSolOn`, `IsRiccatiBernoulliSol`,
    `backlundTransform`.
  - `\label{eq22}`, `\label{eq15}`: `IsSTOBSolOn`, `IsKunduEckhausSolOn`,
    `IsGeneralizedEmdenSolOn`.

## Formalization Notes

None in the definitions (see `RiccatiBernoulliBacklund.lean`, `STOBEquation.lean`,
`KunduEckhausEquation.lean`, `EmdenOscillator.lean`, and `README.md#formalization-notes` for
statement errata).
-/

public section

namespace Papers.arxiv_2609_06932

/-! ### 1. Factored Second-Order Operator Predicates -/

section FactoredOrderTwo

/-- A function `x : ℝ → ℝ` solves the factored second-order differential equation
$[D - \phi_2(x)][D - \phi_1(x)] x = 0$ on `S ⊆ ℝ` if there exists a derivative function `x'`
for `x` within `S` such that `s ↦ x' s - ϕ₁ (x s) * x s` has derivative within `S` equal to
`ϕ₂ (x t) * (x' t - ϕ₁ (x t) * x t)` at every `t ∈ S`. -/
def IsFactoredOrderTwoOn (ϕ₁ ϕ₂ : ℝ → ℝ) (S : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ x' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (x' t) S t) ∧
    (∀ t ∈ S, HasDerivWithinAt (fun s ↦ x' s - ϕ₁ (x s) * x s)
      (ϕ₂ (x t) * (x' t - ϕ₁ (x t) * x t)) S t)

/-- Defining equality for `IsFactoredOrderTwoOn`. -/
theorem isFactoredOrderTwoOn_def (ϕ₁ ϕ₂ : ℝ → ℝ) (S : Set ℝ) (x : ℝ → ℝ) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x =
      (∃ x' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (x' t) S t) ∧
        (∀ t ∈ S, HasDerivWithinAt (fun s ↦ x' s - ϕ₁ (x s) * x s)
          (ϕ₂ (x t) * (x' t - ϕ₁ (x t) * x t)) S t)) := by rfl

/-- Equational characterization of `IsFactoredOrderTwoOn`. -/
@[simp, grind =]
theorem isFactoredOrderTwoOn_iff {ϕ₁ ϕ₂ : ℝ → ℝ} {S : Set ℝ} {x : ℝ → ℝ} :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x ↔
      ∃ x' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (x' t) S t) ∧
        (∀ t ∈ S, HasDerivWithinAt (fun s ↦ x' s - ϕ₁ (x s) * x s)
          (ϕ₂ (x t) * (x' t - ϕ₁ (x t) * x t)) S t) := by rfl

/-- Restricting a solution of `IsFactoredOrderTwoOn` to a subset `S₁ ⊆ S₂`. -/
theorem IsFactoredOrderTwoOn.mono {ϕ₁ ϕ₂ : ℝ → ℝ} {S₁ S₂ : Set ℝ} {x : ℝ → ℝ}
    (h : IsFactoredOrderTwoOn ϕ₁ ϕ₂ S₂ x) (hsub : S₁ ⊆ S₂) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S₁ x :=
  let ⟨x', hx, hx'⟩ := h
  ⟨x', fun t ht ↦ (hx t (hsub ht)).mono hsub, fun t ht ↦ (hx' t (hsub ht)).mono hsub⟩

/-- Congruence of `IsFactoredOrderTwoOn` under pointwise equality on `S`. -/
theorem IsFactoredOrderTwoOn.congr {ϕ₁ ϕ₂ : ℝ → ℝ} {S : Set ℝ} {x y : ℝ → ℝ}
    (h : IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x) (hxy : Set.EqOn x y S) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S y := by
  rcases h with ⟨x', hx, hx'⟩
  refine ⟨x', fun t ht ↦ (hx t ht).congr hxy.symm (hxy ht).symm, fun t ht ↦ ?_⟩
  refine ((hx' t ht).congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
  · rw [hxy hs]
  · rw [hxy ht]
  · rw [hxy ht]

/-- Global factored second-order solution predicate $[D - \phi_2(x)][D - \phi_1(x)] x = 0$
on `ℝ`. -/
def IsFactoredOrderTwo (ϕ₁ ϕ₂ : ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ x' : ℝ → ℝ, (∀ t : ℝ, HasDerivAt x (x' t) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ x' s - ϕ₁ (x s) * x s)
      (ϕ₂ (x t) * (x' t - ϕ₁ (x t) * x t)) t)

/-- Defining equality for `IsFactoredOrderTwo`. -/
theorem isFactoredOrderTwo_def (ϕ₁ ϕ₂ : ℝ → ℝ) (x : ℝ → ℝ) :
    IsFactoredOrderTwo ϕ₁ ϕ₂ x =
      (∃ x' : ℝ → ℝ, (∀ t : ℝ, HasDerivAt x (x' t) t) ∧
        (∀ t : ℝ, HasDerivAt (fun s ↦ x' s - ϕ₁ (x s) * x s)
          (ϕ₂ (x t) * (x' t - ϕ₁ (x t) * x t)) t)) := by rfl

/-- Equational characterization of `IsFactoredOrderTwo`. -/
@[simp, grind =]
theorem isFactoredOrderTwo_iff {ϕ₁ ϕ₂ : ℝ → ℝ} {x : ℝ → ℝ} :
    IsFactoredOrderTwo ϕ₁ ϕ₂ x ↔
      ∃ x' : ℝ → ℝ, (∀ t : ℝ, HasDerivAt x (x' t) t) ∧
        (∀ t : ℝ, HasDerivAt (fun s ↦ x' s - ϕ₁ (x s) * x s)
          (ϕ₂ (x t) * (x' t - ϕ₁ (x t) * x t)) t) := by rfl

/-- Solving the factored second-order equation on `Set.univ` is equivalent to solving it globally
on `ℝ`. -/
theorem isFactoredOrderTwoOn_univ_iff (ϕ₁ ϕ₂ : ℝ → ℝ) (x : ℝ → ℝ) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ Set.univ x ↔ IsFactoredOrderTwo ϕ₁ ϕ₂ x := by
  simp only [isFactoredOrderTwoOn_iff, isFactoredOrderTwo_iff, Set.mem_univ, forall_const,
    hasDerivWithinAt_univ]

/-- Restricting a global factored solution to any subset `S ⊆ ℝ`. -/
theorem IsFactoredOrderTwo.on {ϕ₁ ϕ₂ : ℝ → ℝ} {x : ℝ → ℝ}
    (h : IsFactoredOrderTwo ϕ₁ ϕ₂ x) (S : Set ℝ) : IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x :=
  ((isFactoredOrderTwoOn_univ_iff ϕ₁ ϕ₂ x).mpr h).mono (Set.subset_univ S)

end FactoredOrderTwo

/-! ### 2. Extended Commutative Factorization Predicates -/

section ExtendedFactoredODE

/-- A function `x : ℝ → ℝ` solves the extended commutative factored second-order equation
$[D - \varphi_1(x) + b_1][D - \varphi_1(x) - a_1] x = C_0 x + C_1 \Phi + (C_2 / x)\Phi^2$
on `S ⊆ ℝ` (with $\Phi = [D - \varphi_1(x) - a_1] x$) if `x` has derivative `x'` within `S`,
`C₂ = 0 ∨ x t ≠ 0` at every `t ∈ S` (guarding division by `x`), and the factor residue
`Φ s := x' s - (φ₁ (x s) + a₁) * x s` satisfies
`HasDerivWithinAt Φ ((φ₁ (x t) - b₁) * Φ t + C₀ * x t + C₁ * Φ t + C₂ / x t * (Φ t) ^ 2) S t`.
-/
def IsExtendedFactoredODEOn (φ₁ : ℝ → ℝ) (a₁ b₁ C₀ C₁ C₂ : ℝ) (S : Set ℝ)
    (x : ℝ → ℝ) : Prop :=
  ∃ x' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (x' t) S t) ∧
    (∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
      HasDerivWithinAt (fun s ↦ x' s - (φ₁ (x s) + a₁) * x s)
        ((φ₁ (x t) - b₁) * (x' t - (φ₁ (x t) + a₁) * x t) +
          C₀ * x t + C₁ * (x' t - (φ₁ (x t) + a₁) * x t) +
          C₂ / x t * (x' t - (φ₁ (x t) + a₁) * x t) ^ 2) S t)

/-- Defining equality for `IsExtendedFactoredODEOn`. -/
theorem isExtendedFactoredODEOn_def (φ₁ : ℝ → ℝ) (a₁ b₁ C₀ C₁ C₂ : ℝ) (S : Set ℝ)
    (x : ℝ → ℝ) :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S x =
      (∃ x' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (x' t) S t) ∧
        (∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
          HasDerivWithinAt (fun s ↦ x' s - (φ₁ (x s) + a₁) * x s)
            ((φ₁ (x t) - b₁) * (x' t - (φ₁ (x t) + a₁) * x t) +
              C₀ * x t + C₁ * (x' t - (φ₁ (x t) + a₁) * x t) +
              C₂ / x t * (x' t - (φ₁ (x t) + a₁) * x t) ^ 2) S t)) := by rfl

/-- Equational characterization of `IsExtendedFactoredODEOn`. -/
@[simp, grind =]
theorem isExtendedFactoredODEOn_iff {φ₁ : ℝ → ℝ} {a₁ b₁ C₀ C₁ C₂ : ℝ} {S : Set ℝ}
    {x : ℝ → ℝ} :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S x ↔
      ∃ x' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (x' t) S t) ∧
        (∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
          HasDerivWithinAt (fun s ↦ x' s - (φ₁ (x s) + a₁) * x s)
            ((φ₁ (x t) - b₁) * (x' t - (φ₁ (x t) + a₁) * x t) +
              C₀ * x t + C₁ * (x' t - (φ₁ (x t) + a₁) * x t) +
              C₂ / x t * (x' t - (φ₁ (x t) + a₁) * x t) ^ 2) S t) := by rfl

/-- Restricting an extended factored ODE solution to a subset `S₁ ⊆ S₂`. -/
theorem IsExtendedFactoredODEOn.mono {φ₁ : ℝ → ℝ} {a₁ b₁ C₀ C₁ C₂ : ℝ} {S₁ S₂ : Set ℝ}
    {x : ℝ → ℝ} (h : IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S₂ x) (hsub : S₁ ⊆ S₂) :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S₁ x :=
  let ⟨x', hx, hx'⟩ := h
  ⟨x', fun t ht ↦ (hx t (hsub ht)).mono hsub,
    fun t ht ↦ ⟨(hx' t (hsub ht)).1, (hx' t (hsub ht)).2.mono hsub⟩⟩

/-- Congruence of `IsExtendedFactoredODEOn` under pointwise equality on `S`. -/
theorem IsExtendedFactoredODEOn.congr {φ₁ : ℝ → ℝ} {a₁ b₁ C₀ C₁ C₂ : ℝ} {S : Set ℝ}
    {x y : ℝ → ℝ} (h : IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S x)
    (hxy : Set.EqOn x y S) :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S y := by
  rcases h with ⟨x', hx, hx'⟩
  refine ⟨x', fun t ht ↦ (hx t ht).congr hxy.symm (hxy ht).symm, fun t ht ↦ ?_⟩
  rcases hx' t ht with ⟨hguard, hder⟩
  refine ⟨by rwa [← hxy ht], ?_⟩
  refine (hder.congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
  · rw [hxy hs]
  · rw [hxy ht]
  · rw [hxy ht]

/-- Global extended commutative factored second-order equation predicate on `ℝ`. -/
def IsExtendedFactoredODE (φ₁ : ℝ → ℝ) (a₁ b₁ C₀ C₁ C₂ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ x' : ℝ → ℝ, (∀ t : ℝ, HasDerivAt x (x' t) t) ∧
    (∀ t : ℝ, (C₂ = 0 ∨ x t ≠ 0) ∧
      HasDerivAt (fun s ↦ x' s - (φ₁ (x s) + a₁) * x s)
        ((φ₁ (x t) - b₁) * (x' t - (φ₁ (x t) + a₁) * x t) +
          C₀ * x t + C₁ * (x' t - (φ₁ (x t) + a₁) * x t) +
          C₂ / x t * (x' t - (φ₁ (x t) + a₁) * x t) ^ 2) t)

/-- Defining equality for `IsExtendedFactoredODE`. -/
theorem isExtendedFactoredODE_def (φ₁ : ℝ → ℝ) (a₁ b₁ C₀ C₁ C₂ : ℝ) (x : ℝ → ℝ) :
    IsExtendedFactoredODE φ₁ a₁ b₁ C₀ C₁ C₂ x =
      (∃ x' : ℝ → ℝ, (∀ t : ℝ, HasDerivAt x (x' t) t) ∧
        (∀ t : ℝ, (C₂ = 0 ∨ x t ≠ 0) ∧
          HasDerivAt (fun s ↦ x' s - (φ₁ (x s) + a₁) * x s)
            ((φ₁ (x t) - b₁) * (x' t - (φ₁ (x t) + a₁) * x t) +
              C₀ * x t + C₁ * (x' t - (φ₁ (x t) + a₁) * x t) +
              C₂ / x t * (x' t - (φ₁ (x t) + a₁) * x t) ^ 2) t)) := by rfl

/-- Equational characterization of `IsExtendedFactoredODE`. -/
@[simp, grind =]
theorem isExtendedFactoredODE_iff {φ₁ : ℝ → ℝ} {a₁ b₁ C₀ C₁ C₂ : ℝ} {x : ℝ → ℝ} :
    IsExtendedFactoredODE φ₁ a₁ b₁ C₀ C₁ C₂ x ↔
      ∃ x' : ℝ → ℝ, (∀ t : ℝ, HasDerivAt x (x' t) t) ∧
        (∀ t : ℝ, (C₂ = 0 ∨ x t ≠ 0) ∧
          HasDerivAt (fun s ↦ x' s - (φ₁ (x s) + a₁) * x s)
            ((φ₁ (x t) - b₁) * (x' t - (φ₁ (x t) + a₁) * x t) +
              C₀ * x t + C₁ * (x' t - (φ₁ (x t) + a₁) * x t) +
              C₂ / x t * (x' t - (φ₁ (x t) + a₁) * x t) ^ 2) t) := by rfl

/-- Solving the extended factored ODE on `Set.univ` is equivalent to solving it globally. -/
theorem isExtendedFactoredODEOn_univ_iff (φ₁ : ℝ → ℝ) (a₁ b₁ C₀ C₁ C₂ : ℝ) (x : ℝ → ℝ) :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ Set.univ x ↔
      IsExtendedFactoredODE φ₁ a₁ b₁ C₀ C₁ C₂ x := by
  simp only [isExtendedFactoredODEOn_iff, isExtendedFactoredODE_iff, Set.mem_univ, forall_const,
    hasDerivWithinAt_univ]

/-- Restricting a global extended factored ODE solution to any subset `S ⊆ ℝ`. -/
theorem IsExtendedFactoredODE.on {φ₁ : ℝ → ℝ} {a₁ b₁ C₀ C₁ C₂ : ℝ} {x : ℝ → ℝ}
    (h : IsExtendedFactoredODE φ₁ a₁ b₁ C₀ C₁ C₂ x) (S : Set ℝ) :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ C₁ C₂ S x :=
  ((isExtendedFactoredODEOn_univ_iff φ₁ a₁ b₁ C₀ C₁ C₂ x).mpr h).mono (Set.subset_univ S)

end ExtendedFactoredODE

/-! ### 3. Riccati–Bernoulli Equation and Bäcklund Transformation -/

section RiccatiBernoulli

/-- A positive function `ζ : ℝ → ℝ` solves the Riccati–Bernoulli differential equation
$\zeta'(t) = a \zeta(t)^{2-m} + b \zeta(t) + c \zeta(t)^m$ on `S ⊆ ℝ` if `0 < ζ t` and
`HasDerivWithinAt ζ (a * (ζ t) ^ (2 - m) + b * ζ t + c * (ζ t) ^ m) S t` for all `t ∈ S`.
Positivity guards `Real.rpow` against branch/zero totalization defaults. -/
def IsRiccatiBernoulliSolOn (a b c m : ℝ) (ζ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, 0 < ζ t ∧ HasDerivWithinAt ζ (a * (ζ t) ^ (2 - m) + b * ζ t + c * (ζ t) ^ m) S t

/-- Defining equality for `IsRiccatiBernoulliSolOn`. -/
theorem isRiccatiBernoulliSolOn_def (a b c m : ℝ) (ζ : ℝ → ℝ) (S : Set ℝ) :
    IsRiccatiBernoulliSolOn a b c m ζ S =
      (∀ t ∈ S, 0 < ζ t ∧
        HasDerivWithinAt ζ (a * (ζ t) ^ (2 - m) + b * ζ t + c * (ζ t) ^ m) S t) := by rfl

/-- Equational characterization of `IsRiccatiBernoulliSolOn`. -/
@[simp, grind =]
theorem isRiccatiBernoulliSolOn_iff {a b c m : ℝ} {ζ : ℝ → ℝ} {S : Set ℝ} :
    IsRiccatiBernoulliSolOn a b c m ζ S ↔
      ∀ t ∈ S, 0 < ζ t ∧
        HasDerivWithinAt ζ (a * (ζ t) ^ (2 - m) + b * ζ t + c * (ζ t) ^ m) S t := by rfl

/-- Subset monotonicity for `IsRiccatiBernoulliSolOn`. -/
theorem IsRiccatiBernoulliSolOn.mono {a b c m : ℝ} {ζ : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (h : IsRiccatiBernoulliSolOn a b c m ζ S₂) (hsub : S₁ ⊆ S₂) :
    IsRiccatiBernoulliSolOn a b c m ζ S₁ :=
  fun t ht ↦ ⟨(h t (hsub ht)).1, (h t (hsub ht)).2.mono hsub⟩

/-- Global Riccati–Bernoulli solution predicate on `ℝ`. -/
def IsRiccatiBernoulliSol (a b c m : ℝ) (ζ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < ζ t ∧ HasDerivAt ζ (a * (ζ t) ^ (2 - m) + b * ζ t + c * (ζ t) ^ m) t

/-- Defining equality for `IsRiccatiBernoulliSol`. -/
theorem isRiccatiBernoulliSol_def (a b c m : ℝ) (ζ : ℝ → ℝ) :
    IsRiccatiBernoulliSol a b c m ζ =
      (∀ t : ℝ, 0 < ζ t ∧ HasDerivAt ζ (a * (ζ t) ^ (2 - m) + b * ζ t + c * (ζ t) ^ m) t) := by
  rfl

/-- Equational characterization of `IsRiccatiBernoulliSol`. -/
@[simp, grind =]
theorem isRiccatiBernoulliSol_iff {a b c m : ℝ} {ζ : ℝ → ℝ} :
    IsRiccatiBernoulliSol a b c m ζ ↔
      ∀ t : ℝ, 0 < ζ t ∧ HasDerivAt ζ (a * (ζ t) ^ (2 - m) + b * ζ t + c * (ζ t) ^ m) t := by
  rfl

/-- Solving the Riccati–Bernoulli equation on `Set.univ` is equivalent to solving it globally. -/
theorem isRiccatiBernoulliSolOn_univ_iff (a b c m : ℝ) (ζ : ℝ → ℝ) :
    IsRiccatiBernoulliSolOn a b c m ζ Set.univ ↔ IsRiccatiBernoulliSol a b c m ζ := by
  simp only [isRiccatiBernoulliSolOn_iff, isRiccatiBernoulliSol_iff, Set.mem_univ, forall_const,
    hasDerivWithinAt_univ]

/-- Möbius Bäcklund transformation on the Riccati variable $w = \zeta^{1 - m}$:
`backlundTransform a b c A₁ A₂ w = (-c * A₁ + a * A₂ * w) / (b * A₁ + a * A₂ + a * A₁ * w)`. -/
noncomputable def backlundTransform (a b c A₁ A₂ w : ℝ) : ℝ :=
  (-c * A₁ + a * A₂ * w) / (b * A₁ + a * A₂ + a * A₁ * w)

/-- Defining equality for `backlundTransform`. -/
theorem backlundTransform_def (a b c A₁ A₂ : ℝ) :
    backlundTransform a b c A₁ A₂ =
      fun w ↦ (-c * A₁ + a * A₂ * w) / (b * A₁ + a * A₂ + a * A₁ * w) := by rfl

/-- Pointwise evaluation formula for `backlundTransform`. -/
@[simp, grind =]
theorem backlundTransform_apply (a b c A₁ A₂ w : ℝ) :
    backlundTransform a b c A₁ A₂ w =
      (-c * A₁ + a * A₂ * w) / (b * A₁ + a * A₂ + a * A₁ * w) := by rfl

end RiccatiBernoulli

/-! ### 4. Application Differential-Equation Predicates -/

section Applications

/-- A function `u : ℝ × ℝ → ℝ` is a classical solution of the Sharma–Tasso–Olver–Burgers (STOB)
PDE $u_t + \alpha(3 u_x^2 + 3 u^2 u_x + 3 u u_{xx} + u_{xxx}) + \beta(2 u u_x + u_{xx}) = 0$
on a spacetime domain `D_set ⊆ ℝ × ℝ` if the required partial derivatives exist at every
`p = (x, t) ∈ D_set` and the PDE vanishes pointwise. -/
def IsSTOBSolOn (α β : ℝ) (D_set : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  let u_t : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u (p.1, s)) p.2
  let u_x : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u (y, p.2)) p.1
  let u_xx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u_x (y, p.2)) p.1
  let u_xxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u_xx (y, p.2)) p.1
  ∀ p ∈ D_set,
    DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2 ∧
    DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ u_x (y, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ u_xx (y, p.2)) p.1 ∧
    u_t p + α * (3 * u_x p ^ 2 + 3 * u p ^ 2 * u_x p + 3 * u p * u_xx p + u_xxx p) +
      β * (2 * u p * u_x p + u_xx p) = 0

/-- Defining equality for `IsSTOBSolOn`. -/
theorem isSTOBSolOn_def (α β : ℝ) (D_set : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    IsSTOBSolOn α β D_set u =
      (let u_t : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u (p.1, s)) p.2
       let u_x : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u (y, p.2)) p.1
       let u_xx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u_x (y, p.2)) p.1
       let u_xxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u_xx (y, p.2)) p.1
       ∀ p ∈ D_set,
         DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2 ∧
         DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ u_x (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ u_xx (y, p.2)) p.1 ∧
         u_t p + α * (3 * u_x p ^ 2 + 3 * u p ^ 2 * u_x p + 3 * u p * u_xx p + u_xxx p) +
           β * (2 * u p * u_x p + u_xx p) = 0) := by rfl

/-- Equational characterization of `IsSTOBSolOn`. -/
@[simp, grind =]
theorem isSTOBSolOn_iff {α β : ℝ} {D_set : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsSTOBSolOn α β D_set u ↔
      (let u_t : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u (p.1, s)) p.2
       let u_x : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u (y, p.2)) p.1
       let u_xx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u_x (y, p.2)) p.1
       let u_xxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u_xx (y, p.2)) p.1
       ∀ p ∈ D_set,
         DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2 ∧
         DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ u_x (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ u_xx (y, p.2)) p.1 ∧
         u_t p + α * (3 * u_x p ^ 2 + 3 * u p ^ 2 * u_x p + 3 * u p * u_xx p + u_xxx p) +
           β * (2 * u p * u_x p + u_xx p) = 0) := by rfl

/-- Subset monotonicity for `IsSTOBSolOn`. -/
theorem IsSTOBSolOn.mono {α β : ℝ} {D₁ D₂ : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (h : IsSTOBSolOn α β D₂ u) (hsub : D₁ ⊆ D₂) : IsSTOBSolOn α β D₁ u :=
  fun p hp ↦ h p (hsub hp)

/-- A complex-valued function `Ψ : ℝ × ℝ → ℂ` is a classical solution of the Kundu–Eckhaus PDE
$i \Psi_t + \Psi_{xx} + 2 (\lvert \Psi \rvert^2)_x \Psi + \lvert \Psi \rvert^4 \Psi = 0$
on a spacetime domain `D_set ⊆ ℝ × ℝ`. -/
def IsKunduEckhausSolOn (D_set : Set (ℝ × ℝ)) (Ψ : ℝ × ℝ → ℂ) : Prop :=
  let Ψ_t : ℝ × ℝ → ℂ := fun p ↦ deriv (fun s ↦ Ψ (p.1, s)) p.2
  let Ψ_x : ℝ × ℝ → ℂ := fun p ↦ deriv (fun y ↦ Ψ (y, p.2)) p.1
  let Ψ_xx : ℝ × ℝ → ℂ := fun p ↦ deriv (fun y ↦ Ψ_x (y, p.2)) p.1
  let modSq_x : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ Complex.normSq (Ψ (y, p.2))) p.1
  ∀ p ∈ D_set,
    DifferentiableAt ℝ (fun s ↦ Ψ (p.1, s)) p.2 ∧
    DifferentiableAt ℝ (fun y ↦ Ψ (y, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ Ψ_x (y, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ Complex.normSq (Ψ (y, p.2))) p.1 ∧
    Complex.I * Ψ_t p + Ψ_xx p + 2 * (modSq_x p : ℂ) * Ψ p +
      ((Complex.normSq (Ψ p) ^ 2 : ℝ) : ℂ) * Ψ p = 0

/-- Defining equality for `IsKunduEckhausSolOn`. -/
theorem isKunduEckhausSolOn_def (D_set : Set (ℝ × ℝ)) (Ψ : ℝ × ℝ → ℂ) :
    IsKunduEckhausSolOn D_set Ψ =
      (let Ψ_t : ℝ × ℝ → ℂ := fun p ↦ deriv (fun s ↦ Ψ (p.1, s)) p.2
       let Ψ_x : ℝ × ℝ → ℂ := fun p ↦ deriv (fun y ↦ Ψ (y, p.2)) p.1
       let Ψ_xx : ℝ × ℝ → ℂ := fun p ↦ deriv (fun y ↦ Ψ_x (y, p.2)) p.1
       let modSq_x : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ Complex.normSq (Ψ (y, p.2))) p.1
       ∀ p ∈ D_set,
         DifferentiableAt ℝ (fun s ↦ Ψ (p.1, s)) p.2 ∧
         DifferentiableAt ℝ (fun y ↦ Ψ (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ Ψ_x (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ Complex.normSq (Ψ (y, p.2))) p.1 ∧
         Complex.I * Ψ_t p + Ψ_xx p + 2 * (modSq_x p : ℂ) * Ψ p +
           ((Complex.normSq (Ψ p) ^ 2 : ℝ) : ℂ) * Ψ p = 0) := by rfl

/-- Equational characterization of `IsKunduEckhausSolOn`. -/
@[simp, grind =]
theorem isKunduEckhausSolOn_iff {D_set : Set (ℝ × ℝ)} {Ψ : ℝ × ℝ → ℂ} :
    IsKunduEckhausSolOn D_set Ψ ↔
      (let Ψ_t : ℝ × ℝ → ℂ := fun p ↦ deriv (fun s ↦ Ψ (p.1, s)) p.2
       let Ψ_x : ℝ × ℝ → ℂ := fun p ↦ deriv (fun y ↦ Ψ (y, p.2)) p.1
       let Ψ_xx : ℝ × ℝ → ℂ := fun p ↦ deriv (fun y ↦ Ψ_x (y, p.2)) p.1
       let modSq_x : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ Complex.normSq (Ψ (y, p.2))) p.1
       ∀ p ∈ D_set,
         DifferentiableAt ℝ (fun s ↦ Ψ (p.1, s)) p.2 ∧
         DifferentiableAt ℝ (fun y ↦ Ψ (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ Ψ_x (y, p.2)) p.1 ∧
         DifferentiableAt ℝ (fun y ↦ Complex.normSq (Ψ (y, p.2))) p.1 ∧
         Complex.I * Ψ_t p + Ψ_xx p + 2 * (modSq_x p : ℂ) * Ψ p +
           ((Complex.normSq (Ψ p) ^ 2 : ℝ) : ℂ) * Ψ p = 0) := by rfl

/-- Subset monotonicity for `IsKunduEckhausSolOn`. -/
theorem IsKunduEckhausSolOn.mono {D₁ D₂ : Set (ℝ × ℝ)} {Ψ : ℝ × ℝ → ℂ}
    (h : IsKunduEckhausSolOn D₂ Ψ) (hsub : D₁ ⊆ D₂) : IsKunduEckhausSolOn D₁ Ψ :=
  fun p hp ↦ h p (hsub hp)

/-- A function `x : ℝ → ℝ` solves the generalized Emden oscillator equation
$\ddot{x} - k[2(C_2 - 1) - q] x^q \dot{x} - \frac{4(C_2-1)C_0 - (C_1 - 2c_1)^2}{4(C_2-1)} x
+ k^2 (1 - C_2) x^{2q+1} = \frac{C_2}{x} \dot{x}^2$ on `S ⊆ ℝ` (with `C₂ = 0 ∨ x t ≠ 0`
guarding division by `x`). -/
def IsGeneralizedEmdenSolOn (k C₀ C₁ C₂ c₁ : ℝ) (q : ℕ) (S : Set ℝ)
    (x : ℝ → ℝ) : Prop :=
  ∃ x' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (x' t) S t) ∧
    (∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
      HasDerivWithinAt x'
        (k * (2 * (C₂ - 1) - (q : ℝ)) * x t ^ q * x' t +
          (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (4 * (C₂ - 1)) * x t -
          k ^ 2 * (1 - C₂) * x t ^ (2 * q + 1) +
          C₂ / x t * x' t ^ 2) S t)

/-- Defining equality for `IsGeneralizedEmdenSolOn`. -/
theorem isGeneralizedEmdenSolOn_def (k C₀ C₁ C₂ c₁ : ℝ) (q : ℕ) (S : Set ℝ)
    (x : ℝ → ℝ) :
    IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ q S x =
      (∃ x' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (x' t) S t) ∧
        (∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
          HasDerivWithinAt x'
            (k * (2 * (C₂ - 1) - (q : ℝ)) * x t ^ q * x' t +
              (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (4 * (C₂ - 1)) * x t -
              k ^ 2 * (1 - C₂) * x t ^ (2 * q + 1) +
              C₂ / x t * x' t ^ 2) S t)) := by rfl

/-- Equational characterization of `IsGeneralizedEmdenSolOn`. -/
@[simp, grind =]
theorem isGeneralizedEmdenSolOn_iff {k C₀ C₁ C₂ c₁ : ℝ} {q : ℕ} {S : Set ℝ}
    {x : ℝ → ℝ} :
    IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ q S x ↔
      ∃ x' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (x' t) S t) ∧
        (∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
          HasDerivWithinAt x'
            (k * (2 * (C₂ - 1) - (q : ℝ)) * x t ^ q * x' t +
              (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (4 * (C₂ - 1)) * x t -
              k ^ 2 * (1 - C₂) * x t ^ (2 * q + 1) +
              C₂ / x t * x' t ^ 2) S t) := by rfl

/-- Subset monotonicity for `IsGeneralizedEmdenSolOn`. -/
theorem IsGeneralizedEmdenSolOn.mono {k C₀ C₁ C₂ c₁ : ℝ} {q : ℕ} {S₁ S₂ : Set ℝ}
    {x : ℝ → ℝ} (h : IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ q S₂ x) (hsub : S₁ ⊆ S₂) :
    IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ q S₁ x :=
  let ⟨x', hx, hx'⟩ := h
  ⟨x', fun t ht ↦ (hx t (hsub ht)).mono hsub,
    fun t ht ↦ ⟨(hx' t (hsub ht)).1, (hx' t (hsub ht)).2.mono hsub⟩⟩

end Applications

end Papers.arxiv_2609_06932
