module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abbas Jaber Al Furaiji, Ghorbanali
   Haghighatdoost, Mustafa Bazghandi, "Similarity Solutions for the Flux limited Keller Segel
   System with Time Varying Chemical Decay Rate", arXiv:2605.21394 (arXiv:2605.21394v2),
   https://arxiv.org/abs/2605.21394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OptimalSubalgebra
public import Mathlib.Algebra.Lie.Solvable
public import Papers.arxiv_2605_21394.DeterminingEquations
public import Papers.arxiv_2605_21394.EquivalenceGroup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Group Classification and Kernel Lie Algebra of the Flux-Limited Keller--Segel System

Complete solution of the determining equations, ordinary kernel Lie algebra, Lie-algebraic
structure of symmetry extensions, equivalence-group conjugation isomorphism, and full group
classification for the `(1+1)`-dimensional flux-limited Keller--Segel system with logistic cell
growth and time-varying chemical degradation rate `κ(t)`, formalizing Sections 2.1, 2.2, and 4
of Al-Furaiji, Haghighatdoost, and Bazghandi (`arXiv:2605.21394v2`) under standard Lean axioms:

- Exact ODE uniqueness `eq_const_mul_decayFactor_iff_ode`, generator sufficiency lemmas, and the
  full characterization `isSystemPde2SymmetryOn_flksJet2_iff` on
  `Manifold.SmoothSystemPdeVectorField 2 2`;
- Maximal Lie invariance algebra `maximalSymmetryAlgebra`, identification with the 2D Abelian
  algebra `genericSymmetrySubalgebra` (`finrank = 2`) for nonconstant `κ` and with the 3D algebra
  `constDecaySymmetrySubalgebra` (`finrank = 3`) for constant `κ ≡ κ₀`;
- Ordinary kernel Lie algebras `kernelSymmetryAlgebra` (over all smooth `κ`) and
  `posKernelSymmetryAlgebra` (over all strictly positive smooth `κ`), both proved equal to the
  1-dimensional spatial-translation algebra `⟨∂_x⟩`;
- Solvability of `constDecaySymmetrySubalgebra τ κ₀` (`derivedSeries ... 2 = ⊥`), non-Abelianness,
  1-dimensional derived ideal `⟨exp(-κ₀ t / τ) ∂_v⟩`, and 1-dimensional center `⟨∂_x⟩` for
  `κ₀ ≠ 0`;
- Repaired group-classification threshold (`genericSymmetrySubalgebra < maximalSymmetryAlgebra ↔
  ∃ κ₀, κ = fun _ ↦ κ₀`, equivalently `finrank = 3`), complete three-case classification
  dichotomy, and the compiling counterexample `errata_thm2_literal_kernel_false` at `κ = exp`;
- Explicit equivalence-group pushforward `equivTransformLieEquiv` conjugating
  `maximalSymmetryAlgebra` of `κ` onto that of `transformedKappa g κ`
  (`EquivTransform.maximalSymmetryAlgebraEquiv`).

## Main declarations

- `Papers.arxiv_2605_21394.eq_const_mul_decayFactor_iff_ode`,
  `Papers.arxiv_2605_21394.isSystemPde2SymmetryOn_flksJet2_iff`.
- `Papers.arxiv_2605_21394.maximalSymmetryAlgebra`,
  `Papers.arxiv_2605_21394.maximalSymmetryAlgebra_eq_generic_of_nonconst`,
  `Papers.arxiv_2605_21394.maximalSymmetryAlgebra_const_eq`,
  `Papers.arxiv_2605_21394.finrank_maximalSymmetryAlgebra_of_nonconst`.
- `Papers.arxiv_2605_21394.kernelSymmetryAlgebra`,
  `Papers.arxiv_2605_21394.posKernelSymmetryAlgebra`,
  `Papers.arxiv_2605_21394.kernelSymmetryAlgebra_eq_span_spaceTransGen`,
  `Papers.arxiv_2605_21394.posKernelSymmetryAlgebra_eq_span_spaceTransGen`.
- `Papers.arxiv_2605_21394.not_isLieAbelian_constDecaySymmetrySubalgebra`,
  `Papers.arxiv_2605_21394.derivedSeries_constDecaySymmetrySubalgebra_two`,
  `Papers.arxiv_2605_21394.isSolvable_constDecaySymmetrySubalgebra`,
  `Papers.arxiv_2605_21394.center_constDecaySymmetrySubalgebra_eq`.
- `Papers.arxiv_2605_21394.genericSymmetrySubalgebra_lt_maximalSymmetryAlgebra_iff`,
  `Papers.arxiv_2605_21394.finrank_maximalSymmetryAlgebra_eq_three_iff`,
  `Papers.arxiv_2605_21394.flks_group_classification_dichotomy`,
  `Papers.arxiv_2605_21394.errata_thm2_literal_kernel_false`.
- `Papers.arxiv_2605_21394.equivTransformLieEquiv`,
  `Papers.arxiv_2605_21394.map_maximalSymmetryAlgebra_equivTransform`,
  `Papers.arxiv_2605_21394.EquivTransform.maximalSymmetryAlgebraEquiv`.

## Source correspondence

`Flux-limited_KS_3.tex` (`arXiv:2605.21394v2`):
Section 2.1 (kernel algebra definition),
Section 2.2 (isomorphism between `A^{\max}(\kappa)` and `A^{\max}(\widetilde{\kappa})`),
Section 4.1 (integration of the determining equations and `\eqref{eq:Theta-definition}`),
Section 4.2 (`\eqref{eq:kernel-algebra}`, `\eqref{eq:generic-algebra}`, Theorem 1
`\label{thm:kernel-algebra}`),
Section 4.3 (`A^{\max}_{\kappa_0}` and commutator relations for constant decay),
Section 4.5 (Table 1 `\label{tab:group-classification}`),
Section 4.6 (Theorem 2 `\label{thm:complete-classification}`).

## Formalization Notes

In Section 4.6, Theorem 2 states literally that
`A^{max}(κ)` is larger than the ordinary kernel algebra `A^{ker}` if and only if `κ(t) = κ_0` is
constant. However, Section 4.2 (Theorem 1) establishes that `A^{ker} = ⟨∂_x⟩` is 1-dimensional
whereas every fixed smooth member already admits the 2-dimensional Abelian generic algebra
`𝔤^{gen}_κ = ⟨∂_x, G_κ⟩`, so `A^{ker} < A^{max}(κ)` holds for every smooth `κ`, including
strictly positive nonconstant decay rates (`errata_thm2_literal_kernel_false` exhibits `κ = exp`).
The intended classification threshold for symmetry extension is strict enlargement beyond the
generic member algebra `𝔤^{gen}_κ < A^{max}(κ)` (equivalently `dim A^{max}(κ) = 3`), which
indeed holds if and only if `κ` is constant
(`genericSymmetrySubalgebra_lt_maximalSymmetryAlgebra_iff` and
`finrank_maximalSymmetryAlgebra_eq_three_iff`).
-/

public section

open Filter Topology Manifold
open scoped ContDiff

namespace Papers.arxiv_2605_21394

/-! ### 1. ODE uniqueness and complete solution of the determining equations -/

/-- A differentiable function `g : ℝ → ℝ` satisfies the homogeneous linear ODE
`τ g'(t) + κ(t) g(t) = 0` everywhere (`τ ≠ 0`, `κ` continuous) if and only if
`g(t) = g(t₀) * decayFactor τ κ t₀ t` for all `t`. -/
theorem eq_const_mul_decayFactor_iff_ode {τ : ℝ} (hτ : τ ≠ 0) {κ : ℝ → ℝ}
    (hκ : Continuous κ) {g : ℝ → ℝ} (hg : Differentiable ℝ g) (t₀ : ℝ) :
    (∀ t : ℝ, τ * deriv g t + κ t * g t = 0) ↔
      ∀ t : ℝ, g t = g t₀ * decayFactor τ κ t₀ t := by
  constructor
  · intro hode t
    let q : ℝ → ℝ := fun s ↦ g s / decayFactor τ κ t₀ s
    have hq_hd : ∀ s : ℝ, HasDerivAt q 0 s := fun s ↦ by
      have hne : decayFactor τ κ t₀ s ≠ 0 := decayFactor_ne_zero τ κ t₀ s
      have h0 : deriv g s + κ s / τ * g s = 0 := by
        have hstep : (deriv g s + κ s / τ * g s) * τ = 0 := by
          linear_combination hode s + (κ s * g s) * (by field_simp [hτ] : (1 / τ) * τ = 1)
        exact (mul_eq_zero.mp hstep).resolve_right hτ
      have hdiv := (hg s).hasDerivAt.fun_div (hasDerivAt_decayFactor τ hκ t₀ s) hne
      convert hdiv using 1
      rw [show deriv g s * decayFactor τ κ t₀ s -
            g s * (-(κ s / τ) * decayFactor τ κ t₀ s) =
          decayFactor τ κ t₀ s * (deriv g s + κ s / τ * g s) by ring,
        h0, mul_zero, zero_div]
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hq_hd s).differentiableAt)
      (fun s ↦ (hq_hd s).deriv) t t₀
    have hne_t : decayFactor τ κ t₀ t ≠ 0 := decayFactor_ne_zero τ κ t₀ t
    dsimp [q] at hconst
    rw [decayFactor_self, div_one] at hconst
    exact (div_eq_iff hne_t).mp hconst
  · intro hg_eq t
    have hfn : g = fun s ↦ g t₀ * decayFactor τ κ t₀ s := funext hg_eq
    have hd : deriv g t = g t₀ * (-(κ t / τ) * decayFactor τ κ t₀ t) := by
      calc deriv g t = deriv (fun s ↦ g t₀ * decayFactor τ κ t₀ s) t := by
            conv_lhs => rw [hfn]
        _ = g t₀ * deriv (decayFactor τ κ t₀) t := deriv_const_mul_field (g t₀)
        _ = g t₀ * (-(κ t / τ) * decayFactor τ κ t₀ t) := by rw [deriv_decayFactor τ hκ t₀ t]
    rw [hd, hg_eq t]
    field_simp [hτ]
    ring

/-- Spatial translation `∂_x` is an on-shell Lie point symmetry of `flksJet2 D τ r K κ` for
every differentiable `κ`. -/
theorem isSystemPde2SymmetryOn_spaceTransGen (D τ r K : ℝ) {κ : ℝ → ℝ}
    (hκ : Differentiable ℝ κ) :
    IsSystemPde2SymmetryOn Set.univ spaceTransGen.toVectorField (flksJet2 D τ r K κ) :=
  isSystemPde2SymmetryOn_of_determining spaceTransGen D τ r K 0 1 hκ
    (contDiff_const (c := (0 : ℝ)))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ ↦ zero_mul _) (fun _ ↦ by simp)

/-- Time-dependent chemoattractant gauge generator `G_κ = Θ_κ(t) ∂_v` is an on-shell Lie point
symmetry of `flksJet2 D τ r K κ` for every smooth `κ` and `τ ≠ 0`. -/
theorem isSystemPde2SymmetryOn_gaugeGen (D : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (r K : ℝ)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    IsSystemPde2SymmetryOn Set.univ (gaugeGen τ κ hκ t₀).toVectorField (flksJet2 D τ r K κ) :=
  isSystemPde2SymmetryOn_of_determining (gaugeGen τ κ hκ t₀) D τ r K 0 0
    (hκ.differentiable (by simp)) (contDiff_decayFactor τ hκ t₀)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ ↦ zero_mul _) (fun t ↦ decayFactor_ode hτ hκ.continuous t₀ t)

/-- Constant-decay gauge generator `exp(-κ₀ t / τ) ∂_v` is an on-shell Lie point symmetry of
`flksJet2 D τ r K (fun _ ↦ κ₀)` for `τ ≠ 0`. -/
theorem isSystemPde2SymmetryOn_constGaugeGen (D : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (r K κ₀ : ℝ) :
    IsSystemPde2SymmetryOn Set.univ (constGaugeGen τ κ₀).toVectorField
      (flksJet2 D τ r K (fun _ ↦ κ₀)) := by
  rw [← gaugeGen_const_zero_eq τ κ₀]
  exact isSystemPde2SymmetryOn_gaugeGen D hτ r K contDiff_const 0

/-- Time translation `∂_t` is an on-shell Lie point symmetry of `flksJet2 D τ r K (fun _ ↦ κ₀)`
whenever `κ` is constant. -/
theorem isSystemPde2SymmetryOn_timeTransGen_const (D τ r K κ₀ : ℝ) :
    IsSystemPde2SymmetryOn Set.univ timeTransGen.toVectorField
      (flksJet2 D τ r K (fun _ ↦ κ₀)) :=
  isSystemPde2SymmetryOn_of_determining timeTransGen D τ r K 1 0 (differentiable_const κ₀)
    (contDiff_const (c := (0 : ℝ)))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Complete characterization of smooth point symmetries of the FLKS system for positive
parameters `D, τ, r, K > 0` and smooth `κ`: `X` is an on-shell symmetry on `Set.univ` iff
`X = c₂ ∂_x + c₃ G_κ + c₁ ∂_t` with `∀ t, c₁ κ'(t) = 0`. -/
theorem isSystemPde2SymmetryOn_flksJet2_iff {X : SmoothSystemPdeVectorField 2 2}
    {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r) (hK : 0 < K)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ) ↔
      ∃ c₁ c₂ c₃ : ℝ, (∀ t : ℝ, c₁ * deriv κ t = 0) ∧
        X = c₂ • spaceTransGen + c₃ • gaugeGen τ κ hκ t₀ + c₁ • timeTransGen := by
  constructor
  · intro hsym
    rcases determining_equations_solution hD hτ hr hK hκ hsym with
      ⟨c₁, c₂, g, hg, hxi0, hxi1, hη0, hη1, hclass, hode⟩
    have hg_eq := (eq_const_mul_decayFactor_iff_ode hτ.ne' hκ.continuous
      (hg.differentiable (by simp)) t₀).mp hode
    refine ⟨c₁, c₂, g t₀, hclass, ?_⟩
    ext z w k
    · fin_cases k
      · simp [hxi0 z w]
      · simp [hxi1 z w]
    · fin_cases k
      · simp [hη0 z w]
      · simp [hη1 z w, hg_eq (z 1)]
  · rintro ⟨c₁, c₂, c₃, hclass, rfl⟩
    refine isSystemPde2SymmetryOn_of_determining _ D τ r K c₁ c₂
      (hκ.differentiable (by simp)) ((contDiff_decayFactor τ hκ t₀).const_smul c₃)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun z _ ↦ by simp [smul_eq_mul]) hclass (fun t ↦ ?_)
    have hd : deriv (fun s ↦ c₃ * decayFactor τ κ t₀ s) t =
        c₃ * deriv (decayFactor τ κ t₀) t := deriv_const_mul_field c₃
    change τ * deriv (fun s ↦ c₃ * decayFactor τ κ t₀ s) t +
        κ t * (c₃ * decayFactor τ κ t₀ t) = 0
    rw [hd]
    linear_combination c₃ * decayFactor_ode hτ.ne' hκ.continuous t₀ t

/-! ### 2. Maximal Lie invariance algebra and generic vs. constant cases -/

private lemma exists_deriv_ne_zero_of_not_const {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    (hnc : ¬ ∃ κ₀ : ℝ, κ = fun _ ↦ κ₀) : ∃ t : ℝ, deriv κ t ≠ 0 := by
  by_contra! h
  exact hnc ⟨κ 0, funext fun t ↦ is_const_of_deriv_eq_zero hκ h t 0⟩

/-- Underlying submodule identity for constant decay `κ ≡ κ₀`: the symmetry submodule of
`flksJet2 D τ r K (fun _ ↦ κ₀)` equals `constDecaySymmetrySubalgebra τ κ₀`. -/
theorem smoothSystemSymmetrySubmodule_eq_constDecay {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) (κ₀ : ℝ) :
    smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K (fun _ ↦ κ₀)) =
      (constDecaySymmetrySubalgebra τ κ₀).toSubmodule := by
  ext X
  rw [mem_smoothSystemSymmetrySubmodule, LieSubalgebra.mem_toSubmodule,
    mem_constDecaySymmetrySubalgebra_iff,
    isSystemPde2SymmetryOn_flksJet2_iff hD hτ hr hK contDiff_const 0]
  simp only [gaugeGen_const_zero_eq, deriv_const', mul_zero, implies_true, true_and]
  exact ⟨fun ⟨c₁, c₂, c₃, hX⟩ ↦ ⟨c₂, c₃, c₁, hX.symm⟩,
    fun ⟨a, b, c, hX⟩ ↦ ⟨c, a, b, hX.symm⟩⟩

/-- Underlying submodule identity for nonconstant smooth `κ`: the symmetry submodule of
`flksJet2 D τ r K κ` equals `genericSymmetrySubalgebra τ κ hκ t₀`. -/
theorem smoothSystemSymmetrySubmodule_eq_generic {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hnc : ¬ ∃ κ₀ : ℝ, κ = fun _ ↦ κ₀) (t₀ : ℝ) :
    smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K κ) =
      (genericSymmetrySubalgebra τ κ hκ t₀).toSubmodule := by
  ext X
  rw [mem_smoothSystemSymmetrySubmodule, LieSubalgebra.mem_toSubmodule,
    mem_genericSymmetrySubalgebra_iff,
    isSystemPde2SymmetryOn_flksJet2_iff hD hτ hr hK hκ t₀]
  constructor
  · rintro ⟨c₁, c₂, c₃, hclass, hX⟩
    rcases exists_deriv_ne_zero_of_not_const (hκ.differentiable (by simp)) hnc with ⟨t, ht⟩
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp (hclass t)).resolve_right ht
    refine ⟨c₂, c₃, ?_⟩
    rw [hX, hc₁, zero_smul, add_zero]
  · rintro ⟨a, b, hX⟩
    refine ⟨0, a, b, fun _ ↦ zero_mul _, ?_⟩
    rw [hX, zero_smul, add_zero]

/-- Maximal Lie invariance algebra `A^{max}(κ)` of the `(1+1)`-dimensional FLKS system on
`Set.univ` for fixed positive constants `D, τ, r, K > 0` and smooth decay rate `κ`. -/
noncomputable def maximalSymmetryAlgebra (D τ r K : ℝ) (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r)
    (hK : 0 < K) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) :
    LieSubalgebra ℝ (SmoothSystemPdeVectorField 2 2) where
  toSubmodule := smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K κ)
  lie_mem' {X Y} hX hY := by
    by_cases hc : ∃ κ₀ : ℝ, κ = fun _ ↦ κ₀
    · rcases hc with ⟨κ₀, rfl⟩
      have heq := smoothSystemSymmetrySubmodule_eq_constDecay hD hτ hr hK κ₀
      change X ∈ smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K fun _ ↦ κ₀) at hX
      change Y ∈ smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K fun _ ↦ κ₀) at hY
      change ⁅X, Y⁆ ∈
        smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K fun _ ↦ κ₀)
      rw [heq, LieSubalgebra.mem_toSubmodule] at hX hY ⊢
      exact (constDecaySymmetrySubalgebra τ κ₀).lie_mem hX hY
    · have heq := smoothSystemSymmetrySubmodule_eq_generic hD hτ hr hK hκ hc 0
      change X ∈ smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K κ) at hX
      change Y ∈ smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K κ) at hY
      change ⁅X, Y⁆ ∈ smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K κ)
      rw [heq, LieSubalgebra.mem_toSubmodule] at hX hY ⊢
      exact (genericSymmetrySubalgebra τ κ hκ 0).lie_mem hX hY

/-- Membership in `maximalSymmetryAlgebra` is equivalent to `IsSystemPde2SymmetryOn Set.univ`. -/
@[simp] lemma mem_maximalSymmetryAlgebra_iff {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (X : SmoothSystemPdeVectorField 2 2) :
    X ∈ maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ ↔
      IsSystemPde2SymmetryOn Set.univ X.toVectorField (flksJet2 D τ r K κ) := by
  change X ∈ smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K κ) ↔ _
  exact mem_smoothSystemSymmetrySubmodule Set.univ (flksJet2 D τ r K κ) X

/-- Dimension of `genericSymmetrySubalgebra τ κ hκ t₀`: always `2`. -/
theorem finrank_genericSymmetrySubalgebra (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (t₀ : ℝ) :
    Module.finrank ℝ (genericSymmetrySubalgebra τ κ hκ t₀) = 2 := by
  rw [Module.finrank_eq_card_basis (genericBasis τ κ hκ t₀), Fintype.card_fin]

/-- Dimension of `constDecaySymmetrySubalgebra τ κ₀`: always `3`. -/
theorem finrank_constDecaySymmetrySubalgebra (τ κ₀ : ℝ) :
    Module.finrank ℝ (constDecaySymmetrySubalgebra τ κ₀) = 3 := by
  rw [Module.finrank_eq_card_basis (constDecayBasis τ κ₀), Fintype.card_fin]

/-- For nonconstant smooth `κ`, `maximalSymmetryAlgebra` equals `genericSymmetrySubalgebra`. -/
theorem maximalSymmetryAlgebra_eq_generic_of_nonconst {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hnc : ¬ ∃ κ₀ : ℝ, κ = fun _ ↦ κ₀) (t₀ : ℝ) :
    maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ = genericSymmetrySubalgebra τ κ hκ t₀ :=
  LieSubalgebra.toSubmodule_injective
    (smoothSystemSymmetrySubmodule_eq_generic hD hτ hr hK hκ hnc t₀)

/-- For nonconstant smooth `κ`, `maximalSymmetryAlgebra` is Abelian. -/
theorem isLieAbelian_maximalSymmetryAlgebra_of_nonconst {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hnc : ¬ ∃ κ₀ : ℝ, κ = fun _ ↦ κ₀) :
    IsLieAbelian (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ) := by
  rw [maximalSymmetryAlgebra_eq_generic_of_nonconst hD hτ hr hK hκ hnc 0]
  exact instIsLieAbelianGenericSymmetrySubalgebra τ κ hκ 0

/-- For nonconstant smooth `κ`, `maximalSymmetryAlgebra` has dimension `2`. -/
theorem finrank_maximalSymmetryAlgebra_of_nonconst {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hnc : ¬ ∃ κ₀ : ℝ, κ = fun _ ↦ κ₀) :
    Module.finrank ℝ (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ) = 2 := by
  rw [maximalSymmetryAlgebra_eq_generic_of_nonconst hD hτ hr hK hκ hnc 0]
  exact finrank_genericSymmetrySubalgebra τ κ hκ 0

/-- For constant decay `κ ≡ κ₀`, `maximalSymmetryAlgebra` equals
`constDecaySymmetrySubalgebra τ κ₀`. -/
theorem maximalSymmetryAlgebra_const_eq {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r)
    (hK : 0 < K) (κ₀ : ℝ) :
    maximalSymmetryAlgebra D τ r K hD hτ hr hK (fun _ ↦ κ₀) contDiff_const =
      constDecaySymmetrySubalgebra τ κ₀ :=
  LieSubalgebra.toSubmodule_injective
    (smoothSystemSymmetrySubmodule_eq_constDecay hD hτ hr hK κ₀)

/-- For any `κ` equal to a constant function `fun _ ↦ κ₀`, `maximalSymmetryAlgebra` equals
`constDecaySymmetrySubalgebra τ κ₀`. -/
theorem maximalSymmetryAlgebra_eq_constDecay_of_const {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) {κ₀ : ℝ}
    (hc : κ = fun _ ↦ κ₀) :
    maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ = constDecaySymmetrySubalgebra τ κ₀ := by
  subst hc
  exact maximalSymmetryAlgebra_const_eq hD hτ hr hK κ₀

/-- For constant decay `κ ≡ κ₀`, `maximalSymmetryAlgebra` has dimension `3`. -/
theorem finrank_maximalSymmetryAlgebra_const {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) (κ₀ : ℝ) :
    Module.finrank ℝ (maximalSymmetryAlgebra D τ r K hD hτ hr hK (fun _ ↦ κ₀) contDiff_const) =
      3 := by
  rw [maximalSymmetryAlgebra_const_eq hD hτ hr hK κ₀]
  exact finrank_constDecaySymmetrySubalgebra τ κ₀

/-! ### 3. Ordinary kernel Lie invariance algebra -/

private lemma mem_iInf_lieSubalgebra {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (f : ι → LieSubalgebra R L) (x : L) :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by
  rw [iInf, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

private lemma spaceTransGen_ne_zero : spaceTransGen ≠ 0 := by
  intro h
  have h0 : spaceTransGen.toVectorField.xi 0 0 0 =
      (0 : SmoothSystemPdeVectorField 2 2).toVectorField.xi 0 0 0 := by
    rw [h]
  simp at h0

private lemma constGaugeGen_ne_zero (τ κ₀ : ℝ) : constGaugeGen τ κ₀ ≠ 0 := by
  intro h
  have h0 : (constGaugeGen τ κ₀).toVectorField.eta 0 0 1 =
      (0 : SmoothSystemPdeVectorField 2 2).toVectorField.eta 0 0 1 := by
    rw [h]
  simp at h0

private lemma exp_not_const : ¬ ∃ κ₀ : ℝ, Real.exp = fun _ ↦ κ₀ := by
  rintro ⟨κ₀, h⟩
  have h01 : Real.exp 0 = Real.exp 1 := by simp [h]
  exact (Real.exp_strictMono zero_lt_one).ne h01

/-- Ordinary kernel Lie invariance algebra `A^{ker}` intersected over all smooth decay-rate
functions `κ : ℝ → ℝ`. -/
noncomputable def kernelSymmetryAlgebra (D τ r K : ℝ) (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r)
    (hK : 0 < K) : LieSubalgebra ℝ (SmoothSystemPdeVectorField 2 2) :=
  ⨅ (κ : {f : ℝ → ℝ // ContDiff ℝ ∞ f}), maximalSymmetryAlgebra D τ r K hD hτ hr hK κ.1 κ.2

/-- Physical-class ordinary kernel Lie invariance algebra intersected over all strictly positive
smooth decay-rate functions `κ(t) > 0`. -/
noncomputable def posKernelSymmetryAlgebra (D τ r K : ℝ) (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r)
    (hK : 0 < K) : LieSubalgebra ℝ (SmoothSystemPdeVectorField 2 2) :=
  ⨅ (κ : {f : ℝ → ℝ // ContDiff ℝ ∞ f ∧ ∀ t, 0 < f t}),
    maximalSymmetryAlgebra D τ r K hD hτ hr hK κ.1 κ.2.1

/-- Membership characterization for `kernelSymmetryAlgebra`. -/
@[simp] lemma mem_kernelSymmetryAlgebra_iff {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) (X : SmoothSystemPdeVectorField 2 2) :
    X ∈ kernelSymmetryAlgebra D τ r K hD hτ hr hK ↔
      ∀ (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ),
        X ∈ maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ := by
  rw [kernelSymmetryAlgebra, mem_iInf_lieSubalgebra]
  exact ⟨fun h κ hκ ↦ h ⟨κ, hκ⟩, fun h ⟨κ, hκ⟩ ↦ h κ hκ⟩

/-- Membership characterization for `posKernelSymmetryAlgebra`. -/
@[simp] lemma mem_posKernelSymmetryAlgebra_iff {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) (X : SmoothSystemPdeVectorField 2 2) :
    X ∈ posKernelSymmetryAlgebra D τ r K hD hτ hr hK ↔
      ∀ (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ), (∀ t, 0 < κ t) →
        X ∈ maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ := by
  rw [posKernelSymmetryAlgebra, mem_iInf_lieSubalgebra]
  exact ⟨fun h κ hκ hp ↦ h ⟨κ, hκ, hp⟩, fun h ⟨κ, hκ, hp⟩ ↦ h κ hκ hp⟩

/-- The full-class kernel algebra is contained in the positive-decay kernel algebra. -/
theorem kernelSymmetryAlgebra_le_posKernelSymmetryAlgebra {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) :
    kernelSymmetryAlgebra D τ r K hD hτ hr hK ≤
      posKernelSymmetryAlgebra D τ r K hD hτ hr hK := fun X hX ↦ by
  rw [mem_posKernelSymmetryAlgebra_iff]
  rw [mem_kernelSymmetryAlgebra_iff] at hX
  exact fun κ hκ _ ↦ hX κ hκ

private lemma oneDim_spaceTransGen_le_kernel {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) :
    LieAlgebra.oneDimSubalgebra ℝ spaceTransGen ≤
      kernelSymmetryAlgebra D τ r K hD hτ hr hK := by
  intro X hX
  rw [LieAlgebra.mem_oneDimSubalgebra_iff] at hX
  rcases hX with ⟨c, rfl⟩
  rw [mem_kernelSymmetryAlgebra_iff]
  intro κ hκ
  have hspace : spaceTransGen ∈ maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ := by
    rw [mem_maximalSymmetryAlgebra_iff]
    exact isSystemPde2SymmetryOn_spaceTransGen D τ r K (hκ.differentiable (by simp))
  exact (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ).smul_mem c hspace

private lemma posKernel_le_oneDim_spaceTransGen {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) :
    posKernelSymmetryAlgebra D τ r K hD hτ hr hK ≤
      LieAlgebra.oneDimSubalgebra ℝ spaceTransGen := by
  intro X hX
  rw [mem_posKernelSymmetryAlgebra_iff] at hX
  have h1 : X ∈ constDecaySymmetrySubalgebra τ 1 := by
    rw [← maximalSymmetryAlgebra_const_eq hD hτ hr hK 1]
    exact hX (fun _ ↦ 1) contDiff_const fun _ ↦ zero_lt_one
  have h2 : X ∈ constDecaySymmetrySubalgebra τ 2 := by
    rw [← maximalSymmetryAlgebra_const_eq hD hτ hr hK 2]
    exact hX (fun _ ↦ 2) contDiff_const fun _ ↦ two_pos
  have hexp : X ∈ genericSymmetrySubalgebra τ Real.exp Real.contDiff_exp 0 := by
    rw [← maximalSymmetryAlgebra_eq_generic_of_nonconst hD hτ hr hK Real.contDiff_exp
      exp_not_const 0]
    exact hX Real.exp Real.contDiff_exp Real.exp_pos
  rcases (mem_constDecaySymmetrySubalgebra_iff τ 1 X).mp h1 with ⟨a₁, b₁, c₁, hX1⟩
  rcases (mem_constDecaySymmetrySubalgebra_iff τ 2 X).mp h2 with ⟨a₂, b₂, c₂, hX2⟩
  rcases (mem_genericSymmetrySubalgebra_iff τ Real.exp Real.contDiff_exp 0 X).mp hexp with
    ⟨a, b, hXe⟩
  have heta0 : (a₁ • spaceTransGen + b₁ • constGaugeGen τ 1 + c₁ • timeTransGen).toVectorField.eta
      ![0, 0] 0 1 =
      (a₂ • spaceTransGen + b₂ • constGaugeGen τ 2 + c₂ • timeTransGen).toVectorField.eta
      ![0, 0] 0 1 := by
    rw [hX1, hX2]
  simp only [SmoothSystemPdeVectorField.toVectorField_add,
    SmoothSystemPdeVectorField.toVectorField_smul, SystemPdeVectorField.add_eta,
    SystemPdeVectorField.smul_eta, spaceTransGen_eta, constGaugeGen_eta, timeTransGen_eta,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same, smul_eq_mul, mul_zero,
    zero_add, add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, zero_div] at heta0
  rw [neg_zero, Real.exp_zero, mul_one, mul_one] at heta0
  have hb12 : b₁ = b₂ := heta0
  have hetaτ : (a₁ • spaceTransGen + b₁ • constGaugeGen τ 1 + c₁ • timeTransGen).toVectorField.eta
      ![0, τ] 0 1 =
      (a₂ • spaceTransGen + b₂ • constGaugeGen τ 2 + c₂ • timeTransGen).toVectorField.eta
      ![0, τ] 0 1 := by
    rw [hX1, hX2]
  simp only [SmoothSystemPdeVectorField.toVectorField_add,
    SmoothSystemPdeVectorField.toVectorField_smul, SystemPdeVectorField.add_eta,
    SystemPdeVectorField.smul_eta, spaceTransGen_eta, constGaugeGen_eta, timeTransGen_eta,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same, smul_eq_mul, mul_zero,
    zero_add, add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hetaτ
  rw [one_mul, div_self hτ.ne', show (2 : ℝ) * τ / τ = 2 by field_simp [hτ.ne'],
    ← hb12] at hetaτ
  have hexp_ne : Real.exp (-1) - Real.exp (-2) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_strictMono (by norm_num : (-2 : ℝ) < -1)).ne'
  have hb1 : b₁ = 0 := by
    have hmul : b₁ * (Real.exp (-1) - Real.exp (-2)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hexp_ne
  have heta_e : (a • spaceTransGen + b • gaugeGen τ Real.exp Real.contDiff_exp 0).toVectorField.eta
      ![0, 0] 0 1 =
      (a₁ • spaceTransGen + b₁ • constGaugeGen τ 1 + c₁ • timeTransGen).toVectorField.eta
      ![0, 0] 0 1 := by
    rw [hXe, hX1]
  simp only [SmoothSystemPdeVectorField.toVectorField_add,
    SmoothSystemPdeVectorField.toVectorField_smul, SystemPdeVectorField.add_eta,
    SystemPdeVectorField.smul_eta, spaceTransGen_eta, gaugeGen_eta, constGaugeGen_eta,
    timeTransGen_eta, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same,
    smul_eq_mul, mul_zero, zero_add, add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    decayFactor_self, mul_one, zero_div, hb1] at heta_e
  rw [LieAlgebra.mem_oneDimSubalgebra_iff]
  refine ⟨a, ?_⟩
  rw [← hXe, heta_e, zero_mul, zero_smul, add_zero]

/-- For the physical class of strictly positive smooth decay rates, the ordinary kernel algebra
equals `⟨∂_x⟩`. -/
theorem posKernelSymmetryAlgebra_eq_span_spaceTransGen {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) :
    posKernelSymmetryAlgebra D τ r K hD hτ hr hK =
      LieAlgebra.oneDimSubalgebra ℝ spaceTransGen :=
  le_antisymm (posKernel_le_oneDim_spaceTransGen hD hτ hr hK)
    ((oneDim_spaceTransGen_le_kernel hD hτ hr hK).trans
      (kernelSymmetryAlgebra_le_posKernelSymmetryAlgebra hD hτ hr hK))

/-- Over all smooth decay rates, the ordinary kernel Lie invariance algebra equals `⟨∂_x⟩`. -/
theorem kernelSymmetryAlgebra_eq_span_spaceTransGen {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) :
    kernelSymmetryAlgebra D τ r K hD hτ hr hK =
      LieAlgebra.oneDimSubalgebra ℝ spaceTransGen :=
  le_antisymm
    ((kernelSymmetryAlgebra_le_posKernelSymmetryAlgebra hD hτ hr hK).trans
      (posKernel_le_oneDim_spaceTransGen hD hτ hr hK))
    (oneDim_spaceTransGen_le_kernel hD hτ hr hK)

/-- Dimension of `kernelSymmetryAlgebra`: always `1`. -/
theorem finrank_kernelSymmetryAlgebra {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r)
    (hK : 0 < K) :
    Module.finrank ℝ (kernelSymmetryAlgebra D τ r K hD hτ hr hK) = 1 := by
  rw [kernelSymmetryAlgebra_eq_span_spaceTransGen hD hτ hr hK]
  exact LieAlgebra.finrank_oneDimSubalgebra spaceTransGen_ne_zero

/-- Dimension of `posKernelSymmetryAlgebra`: always `1`. -/
theorem finrank_posKernelSymmetryAlgebra {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r)
    (hK : 0 < K) :
    Module.finrank ℝ (posKernelSymmetryAlgebra D τ r K hD hτ hr hK) = 1 := by
  rw [posKernelSymmetryAlgebra_eq_span_spaceTransGen hD hτ hr hK]
  exact LieAlgebra.finrank_oneDimSubalgebra spaceTransGen_ne_zero

/-! ### 4. Lie-algebraic structure of extensions, repaired classification, and Errata Item 2 -/

/-- Spatial translation `∂_x` belongs to `constDecaySymmetrySubalgebra τ κ₀`. -/
lemma spaceTransGen_mem_constDecay (τ κ₀ : ℝ) :
    spaceTransGen ∈ constDecaySymmetrySubalgebra τ κ₀ :=
  (mem_constDecaySymmetrySubalgebra_iff τ κ₀ spaceTransGen).mpr
    ⟨1, 0, 0, by simp⟩

/-- Constant-decay gauge generator `X₂` belongs to `constDecaySymmetrySubalgebra τ κ₀`. -/
lemma constGaugeGen_mem_constDecay (τ κ₀ : ℝ) :
    constGaugeGen τ κ₀ ∈ constDecaySymmetrySubalgebra τ κ₀ :=
  (mem_constDecaySymmetrySubalgebra_iff τ κ₀ (constGaugeGen τ κ₀)).mpr
    ⟨0, 1, 0, by simp⟩

/-- Time translation `∂_t` belongs to `constDecaySymmetrySubalgebra τ κ₀`. -/
lemma timeTransGen_mem_constDecay (τ κ₀ : ℝ) :
    timeTransGen ∈ constDecaySymmetrySubalgebra τ κ₀ :=
  (mem_constDecaySymmetrySubalgebra_iff τ κ₀ timeTransGen).mpr
    ⟨0, 0, 1, by simp⟩

private lemma bracket_constDecay_formula (τ κ₀ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⁅a₁ • spaceTransGen + b₁ • constGaugeGen τ κ₀ + c₁ • timeTransGen,
      a₂ • spaceTransGen + b₂ • constGaugeGen τ κ₀ + c₂ • timeTransGen⁆ =
      ((b₁ * c₂ - c₁ * b₂) * (κ₀ / τ)) • constGaugeGen τ κ₀ := by
  simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, smul_zero, add_zero, zero_add,
    bracket_spaceTransGen_constGaugeGen, bracket_constGaugeGen_spaceTransGen,
    bracket_spaceTransGen_timeTransGen, bracket_timeTransGen_spaceTransGen,
    bracket_constGaugeGen_timeTransGen, bracket_timeTransGen_constGaugeGen]
  rw [smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

/-- For nonzero constant decay `κ₀ ≠ 0` (`τ ≠ 0`), `constDecaySymmetrySubalgebra τ κ₀` is
non-Abelian. -/
theorem not_isLieAbelian_constDecaySymmetrySubalgebra {τ κ₀ : ℝ} (hτ : τ ≠ 0) (hκ₀ : κ₀ ≠ 0) :
    ¬ IsLieAbelian (constDecaySymmetrySubalgebra τ κ₀) := by
  intro hAb
  let X₂ : constDecaySymmetrySubalgebra τ κ₀ :=
    ⟨constGaugeGen τ κ₀, constGaugeGen_mem_constDecay τ κ₀⟩
  let X₃ : constDecaySymmetrySubalgebra τ κ₀ := ⟨timeTransGen, timeTransGen_mem_constDecay τ κ₀⟩
  have hbr : (⁅X₂, X₃⁆ : SmoothSystemPdeVectorField 2 2) = 0 := by
    have hz : ⁅X₂, X₃⁆ = 0 := trivial_lie_zero _ _ X₂ X₃
    exact congrArg Subtype.val hz
  change ⁅constGaugeGen τ κ₀, timeTransGen⁆ = 0 at hbr
  rw [bracket_constGaugeGen_timeTransGen] at hbr
  have hzero : ((κ₀ / τ) • constGaugeGen τ κ₀) = 0 := hbr
  have heta : ((κ₀ / τ) • constGaugeGen τ κ₀).toVectorField.eta 0 0 1 = 0 := by
    rw [hzero]; rfl
  simp only [SmoothSystemPdeVectorField.toVectorField_smul, SystemPdeVectorField.smul_eta,
    constGaugeGen_eta, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same, smul_eq_mul, mul_zero,
    zero_div, neg_zero, Real.exp_zero, mul_one] at heta
  exact div_ne_zero hκ₀ hτ heta

private lemma mem_derivedSeries_one_constDecay_le (τ κ₀ : ℝ)
    (x : constDecaySymmetrySubalgebra τ κ₀)
    (hx : x ∈ LieAlgebra.derivedSeries ℝ (constDecaySymmetrySubalgebra τ κ₀) 1) :
    ∃ c : ℝ, c • constGaugeGen τ κ₀ = (x : SmoothSystemPdeVectorField 2 2) := by
  have hx' : x ∈ (LieAlgebra.derivedSeries ℝ (constDecaySymmetrySubalgebra τ κ₀) 1 :
      Submodule ℝ (constDecaySymmetrySubalgebra τ κ₀)) := hx
  rw [LieAlgebra.coe_derivedSeries_one_eq ℝ (constDecaySymmetrySubalgebra τ κ₀)] at hx'
  let spanX₂ : Submodule ℝ (constDecaySymmetrySubalgebra τ κ₀) :=
    Submodule.span ℝ {⟨constGaugeGen τ κ₀, constGaugeGen_mem_constDecay τ κ₀⟩}
  have hsub : Submodule.span ℝ
      {⁅u, v⁆ | (u : constDecaySymmetrySubalgebra τ κ₀)
        (v : constDecaySymmetrySubalgebra τ κ₀)} ≤ spanX₂ := by
    rw [Submodule.span_le]
    rintro z ⟨u, v, rfl⟩
    rcases (mem_constDecaySymmetrySubalgebra_iff τ κ₀ u.1).mp u.2 with ⟨a₁, b₁, c₁, hu⟩
    rcases (mem_constDecaySymmetrySubalgebra_iff τ κ₀ v.1).mp v.2 with ⟨a₂, b₂, c₂, hv⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨(b₁ * c₂ - c₁ * b₂) * (κ₀ / τ), Subtype.ext ?_⟩
    change ((b₁ * c₂ - c₁ * b₂) * (κ₀ / τ)) • constGaugeGen τ κ₀ = ⁅u.1, v.1⁆
    rw [← hu, ← hv, bracket_constDecay_formula]
  rcases Submodule.mem_span_singleton.mp (hsub hx') with ⟨c, hc⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- First derived ideal of `constDecaySymmetrySubalgebra τ κ₀` for `κ₀ ≠ 0`, `τ ≠ 0`: its
elements are precisely the scalar multiples of `constGaugeGen τ κ₀`. -/
theorem mem_derivedSeries_one_constDecaySymmetrySubalgebra_iff {τ κ₀ : ℝ} (hτ : τ ≠ 0)
    (hκ₀ : κ₀ ≠ 0) (x : constDecaySymmetrySubalgebra τ κ₀) :
    x ∈ LieAlgebra.derivedSeries ℝ (constDecaySymmetrySubalgebra τ κ₀) 1 ↔
      ∃ c : ℝ, c • constGaugeGen τ κ₀ = (x : SmoothSystemPdeVectorField 2 2) := by
  constructor
  · exact mem_derivedSeries_one_constDecay_le τ κ₀ x
  · rintro ⟨c, hc⟩
    change x ∈ (LieAlgebra.derivedSeries ℝ (constDecaySymmetrySubalgebra τ κ₀) 1 :
      Submodule ℝ (constDecaySymmetrySubalgebra τ κ₀))
    rw [LieAlgebra.coe_derivedSeries_one_eq ℝ (constDecaySymmetrySubalgebra τ κ₀)]
    have hX₂ : (⟨constGaugeGen τ κ₀, constGaugeGen_mem_constDecay τ κ₀⟩ :
        constDecaySymmetrySubalgebra τ κ₀) ∈
        Submodule.span ℝ {⁅u, v⁆ | (u : constDecaySymmetrySubalgebra τ κ₀)
          (v : constDecaySymmetrySubalgebra τ κ₀)} := by
      let u : constDecaySymmetrySubalgebra τ κ₀ :=
        ⟨constGaugeGen τ κ₀, constGaugeGen_mem_constDecay τ κ₀⟩
      let v : constDecaySymmetrySubalgebra τ κ₀ := ⟨timeTransGen, timeTransGen_mem_constDecay τ κ₀⟩
      have huv : ⁅u, v⁆ = (κ₀ / τ) • u := Subtype.ext (by
        change ⁅constGaugeGen τ κ₀, timeTransGen⁆ = (κ₀ / τ) • constGaugeGen τ κ₀
        exact bracket_constGaugeGen_timeTransGen τ κ₀)
      have hmem : (κ₀ / τ) • u ∈ Submodule.span ℝ
          {⁅u, v⁆ | (u : constDecaySymmetrySubalgebra τ κ₀)
            (v : constDecaySymmetrySubalgebra τ κ₀)} :=
        Submodule.subset_span ⟨u, v, huv⟩
      have hsm := Submodule.smul_mem _ (κ₀ / τ)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ (div_ne_zero hκ₀ hτ), one_smul] at hsm
    have hsm := Submodule.smul_mem _ c hX₂
    have heq : c • (⟨constGaugeGen τ κ₀, constGaugeGen_mem_constDecay τ κ₀⟩ :
        constDecaySymmetrySubalgebra τ κ₀) = x := Subtype.ext hc
    rwa [heq] at hsm

/-- As a Lie subalgebra of `constDecaySymmetrySubalgebra τ κ₀` (`κ₀ ≠ 0`, `τ ≠ 0`), the derived
ideal equals the 1-dimensional subalgebra generated by `constGaugeGen τ κ₀`. -/
theorem derivedSeries_constDecaySymmetrySubalgebra_one {τ κ₀ : ℝ} (hτ : τ ≠ 0) (hκ₀ : κ₀ ≠ 0) :
    (LieAlgebra.derivedSeries ℝ (constDecaySymmetrySubalgebra τ κ₀) 1 :
        LieSubalgebra ℝ (constDecaySymmetrySubalgebra τ κ₀)) =
      LieAlgebra.oneDimSubalgebra ℝ
        ⟨constGaugeGen τ κ₀, constGaugeGen_mem_constDecay τ κ₀⟩ := by
  ext x
  rw [LieIdeal.mem_toLieSubalgebra,
    mem_derivedSeries_one_constDecaySymmetrySubalgebra_iff hτ hκ₀,
    LieAlgebra.mem_oneDimSubalgebra_iff]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩
  · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩

/-- The second derived ideal of `constDecaySymmetrySubalgebra τ κ₀` vanishes (`D² = ⊥`). -/
theorem derivedSeries_constDecaySymmetrySubalgebra_two (τ κ₀ : ℝ) :
    LieAlgebra.derivedSeries ℝ (constDecaySymmetrySubalgebra τ κ₀) 2 = ⊥ := by
  rw [LieAlgebra.derivedSeries_def,
    LieAlgebra.derivedSeriesOfIdeal_succ ℝ (constDecaySymmetrySubalgebra τ κ₀)
      (⊤ : LieIdeal ℝ (constDecaySymmetrySubalgebra τ κ₀)) 1,
    LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  rcases mem_derivedSeries_one_constDecay_le τ κ₀ x hx with ⟨c₁, hc₁⟩
  rcases mem_derivedSeries_one_constDecay_le τ κ₀ y hy with ⟨c₂, hc₂⟩
  ext1
  change ⁅x.1, y.1⁆ = 0
  rw [← hc₁, ← hc₂, lie_smul, smul_lie, lie_self, smul_zero, smul_zero]

/-- `constDecaySymmetrySubalgebra τ κ₀` is a solvable real Lie algebra. -/
theorem isSolvable_constDecaySymmetrySubalgebra (τ κ₀ : ℝ) :
    LieAlgebra.IsSolvable (constDecaySymmetrySubalgebra τ κ₀) :=
  LieAlgebra.IsSolvable.mk (derivedSeries_constDecaySymmetrySubalgebra_two τ κ₀)

/-- Membership in the center of `constDecaySymmetrySubalgebra τ κ₀` (`κ₀ ≠ 0`, `τ ≠ 0`):
precisely the scalar multiples of `spaceTransGen`. -/
theorem mem_center_constDecaySymmetrySubalgebra_iff {τ κ₀ : ℝ} (hτ : τ ≠ 0) (hκ₀ : κ₀ ≠ 0)
    (x : constDecaySymmetrySubalgebra τ κ₀) :
    x ∈ LieAlgebra.center ℝ (constDecaySymmetrySubalgebra τ κ₀) ↔
      ∃ a : ℝ, a • spaceTransGen = (x : SmoothSystemPdeVectorField 2 2) := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx
    rcases (mem_constDecaySymmetrySubalgebra_iff τ κ₀ x.1).mp x.2 with ⟨a, b, c, hxa⟩
    have hX₂ : ⁅(⟨constGaugeGen τ κ₀, constGaugeGen_mem_constDecay τ κ₀⟩ :
        constDecaySymmetrySubalgebra τ κ₀), x⁆ = 0 := hx _
    have hX₃ : ⁅(⟨timeTransGen, timeTransGen_mem_constDecay τ κ₀⟩ :
        constDecaySymmetrySubalgebra τ κ₀), x⁆ = 0 := hx _
    have hX₂' : (c * (κ₀ / τ)) • constGaugeGen τ κ₀ = 0 := by
      have hval : ⁅constGaugeGen τ κ₀, x.1⁆ = 0 := congrArg Subtype.val hX₂
      have hlhs : constGaugeGen τ κ₀ =
          (0 : ℝ) • spaceTransGen + (1 : ℝ) • constGaugeGen τ κ₀ + (0 : ℝ) • timeTransGen := by
        simp
      rw [hlhs, ← hxa, bracket_constDecay_formula] at hval
      simpa using hval
    have hX₃' : (-(b * (κ₀ / τ))) • constGaugeGen τ κ₀ = 0 := by
      have hval : ⁅timeTransGen, x.1⁆ = 0 := congrArg Subtype.val hX₃
      have hlhs : timeTransGen =
          (0 : ℝ) • spaceTransGen + (0 : ℝ) • constGaugeGen τ κ₀ + (1 : ℝ) • timeTransGen := by
        simp
      rw [hlhs, ← hxa, bracket_constDecay_formula] at hval
      simpa using hval
    have hne : constGaugeGen τ κ₀ ≠ 0 := constGaugeGen_ne_zero τ κ₀
    have hc : c = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp hX₂').resolve_right hne)).resolve_right
        (div_ne_zero hκ₀ hτ)
    have hb : b = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp ((smul_eq_zero.mp hX₃').resolve_right hne))).resolve_right
        (div_ne_zero hκ₀ hτ)
    refine ⟨a, ?_⟩
    rw [← hxa, hb, hc, zero_smul, zero_smul, add_zero, add_zero]
  · rintro ⟨a, ha⟩ y
    rcases (mem_constDecaySymmetrySubalgebra_iff τ κ₀ y.1).mp y.2 with ⟨a', b', c', hy⟩
    ext1
    change ⁅y.1, x.1⁆ = 0
    have ha' : a • spaceTransGen =
        a • spaceTransGen + (0 : ℝ) • constGaugeGen τ κ₀ + (0 : ℝ) • timeTransGen := by simp
    rw [← hy, ← ha, ha', bracket_constDecay_formula]
    simp

/-- For `κ₀ ≠ 0`, `τ ≠ 0`, the center of `constDecaySymmetrySubalgebra τ κ₀` equals `⟨∂_x⟩`. -/
theorem center_constDecaySymmetrySubalgebra_eq {τ κ₀ : ℝ} (hτ : τ ≠ 0) (hκ₀ : κ₀ ≠ 0) :
    (LieAlgebra.center ℝ (constDecaySymmetrySubalgebra τ κ₀) :
        LieSubalgebra ℝ (constDecaySymmetrySubalgebra τ κ₀)) =
      LieAlgebra.oneDimSubalgebra ℝ ⟨spaceTransGen, spaceTransGen_mem_constDecay τ κ₀⟩ := by
  ext x
  rw [LieIdeal.mem_toLieSubalgebra,
    mem_center_constDecaySymmetrySubalgebra_iff hτ hκ₀,
    LieAlgebra.mem_oneDimSubalgebra_iff]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩
  · rintro ⟨a, ha⟩; exact ⟨a, congrArg Subtype.val ha⟩

/-- Dimension of `constDecaySymmetrySubalgebra τ 0`: `3` (and Abelian by
`instIsLieAbelianConstDecayZero`). -/
theorem finrank_constDecaySymmetrySubalgebra_zero (τ : ℝ) :
    Module.finrank ℝ (constDecaySymmetrySubalgebra τ 0) = 3 :=
  finrank_constDecaySymmetrySubalgebra τ 0

/-- For every smooth decay rate `κ`, the 2D Abelian generic algebra `𝔤^{gen}_κ` is contained in
`maximalSymmetryAlgebra`. -/
theorem genericSymmetrySubalgebra_le_maximalSymmetryAlgebra {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    genericSymmetrySubalgebra τ κ hκ t₀ ≤ maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ := by
  intro X hX
  rw [mem_genericSymmetrySubalgebra_iff] at hX
  rcases hX with ⟨a, b, rfl⟩
  rw [mem_maximalSymmetryAlgebra_iff, isSystemPde2SymmetryOn_flksJet2_iff hD hτ hr hK hκ t₀]
  exact ⟨0, a, b, fun _ ↦ zero_mul _, by rw [zero_smul, add_zero]⟩

/-- Repaired symmetry-extension criterion: `maximalSymmetryAlgebra` strictly exceeds the generic
member algebra `genericSymmetrySubalgebra` if and only if `κ` is constant. -/
theorem genericSymmetrySubalgebra_lt_maximalSymmetryAlgebra_iff {D τ r K : ℝ} (hD : 0 < D)
    (hτ : 0 < τ) (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    genericSymmetrySubalgebra τ κ hκ t₀ <
        maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ ↔
      ∃ κ₀ : ℝ, κ = fun _ ↦ κ₀ := by
  constructor
  · intro hlt
    by_contra hnc
    rw [maximalSymmetryAlgebra_eq_generic_of_nonconst hD hτ hr hK hκ hnc t₀] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨κ₀, rfl⟩
    refine lt_of_le_not_ge
      (genericSymmetrySubalgebra_le_maximalSymmetryAlgebra hD hτ hr hK hκ t₀) ?_
    intro hle
    have ht_max : timeTransGen ∈
        maximalSymmetryAlgebra D τ r K hD hτ hr hK (fun _ ↦ κ₀) hκ := by
      rw [mem_maximalSymmetryAlgebra_iff]
      exact isSystemPde2SymmetryOn_timeTransGen_const D τ r K κ₀
    rcases (mem_genericSymmetrySubalgebra_iff τ (fun _ ↦ κ₀) hκ t₀ timeTransGen).mp
        (hle ht_max) with ⟨a, b, hab⟩
    have hxi : (a • spaceTransGen + b • gaugeGen τ (fun _ ↦ κ₀) hκ t₀).toVectorField.xi 0 0 1 =
        timeTransGen.toVectorField.xi 0 0 1 := by
      rw [hab]
    simp at hxi

/-- Dimension characterization of symmetry extension: `maximalSymmetryAlgebra` has dimension `3`
if and only if `κ` is constant. -/
theorem finrank_maximalSymmetryAlgebra_eq_three_iff {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) :
    Module.finrank ℝ (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ) = 3 ↔
      ∃ κ₀ : ℝ, κ = fun _ ↦ κ₀ := by
  constructor
  · intro h3
    by_contra hnc
    have h2 := finrank_maximalSymmetryAlgebra_of_nonconst hD hτ hr hK hκ hnc
    omega
  · rintro ⟨κ₀, rfl⟩
    exact finrank_maximalSymmetryAlgebra_const hD hτ hr hK κ₀

/-- Complete three-case group classification dichotomy for smooth decay rates `κ : ℝ → ℝ` with
positive system parameters `D, τ, r, K > 0`:
1. Nonconstant `κ`: `maximalSymmetryAlgebra = genericSymmetrySubalgebra` (2D Abelian);
2. Nonzero constant `κ ≡ κ₀` (`κ₀ ≠ 0`): `maximalSymmetryAlgebra = constDecaySymmetrySubalgebra`
   (3D non-Abelian solvable);
3. Zero constant `κ ≡ 0`: `maximalSymmetryAlgebra = constDecaySymmetrySubalgebra τ 0`
   (3D Abelian). -/
theorem flks_group_classification_dichotomy {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hr : 0 < r)
    (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    ((¬ ∃ κ₀ : ℝ, κ = fun _ ↦ κ₀) ∧
        maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ =
          genericSymmetrySubalgebra τ κ hκ t₀ ∧
        IsLieAbelian (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ) ∧
        Module.finrank ℝ (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ) = 2) ∨
    (∃ κ₀ : ℝ, κ₀ ≠ 0 ∧ κ = (fun _ ↦ κ₀) ∧
        maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ =
          constDecaySymmetrySubalgebra τ κ₀ ∧
        ¬ IsLieAbelian (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ) ∧
        LieAlgebra.IsSolvable (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ) ∧
        Module.finrank ℝ (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ) = 3) ∨
    (κ = (fun _ ↦ (0 : ℝ)) ∧
        maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ =
          constDecaySymmetrySubalgebra τ 0 ∧
        IsLieAbelian (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ) ∧
        Module.finrank ℝ (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ) = 3) := by
  by_cases hc : ∃ κ₀ : ℝ, κ = fun _ ↦ κ₀
  · rcases hc with ⟨κ₀, rfl⟩
    by_cases h0 : κ₀ = 0
    · subst h0
      refine Or.inr (Or.inr ⟨rfl, ?_, ?_, ?_⟩)
      · exact maximalSymmetryAlgebra_const_eq hD hτ hr hK 0
      · rw [maximalSymmetryAlgebra_const_eq hD hτ hr hK 0]
        exact instIsLieAbelianConstDecayZero τ
      · exact finrank_maximalSymmetryAlgebra_const hD hτ hr hK 0
    · refine Or.inr (Or.inl ⟨κ₀, h0, rfl, ?_, ?_, ?_, ?_⟩)
      · exact maximalSymmetryAlgebra_const_eq hD hτ hr hK κ₀
      · rw [maximalSymmetryAlgebra_const_eq hD hτ hr hK κ₀]
        exact not_isLieAbelian_constDecaySymmetrySubalgebra hτ.ne' h0
      · rw [maximalSymmetryAlgebra_const_eq hD hτ hr hK κ₀]
        exact isSolvable_constDecaySymmetrySubalgebra τ κ₀
      · exact finrank_maximalSymmetryAlgebra_const hD hτ hr hK κ₀
  · refine Or.inl ⟨hc, ?_, ?_, ?_⟩
    · exact maximalSymmetryAlgebra_eq_generic_of_nonconst hD hτ hr hK hκ hc t₀
    · exact isLieAbelian_maximalSymmetryAlgebra_of_nonconst hD hτ hr hK hκ hc
    · exact finrank_maximalSymmetryAlgebra_of_nonconst hD hτ hr hK hκ hc

/-- Counterexample refuting the literal kernel-exceedance biconditional for nonconstant decay rates:
for `D = τ = r = K = 1` and the strictly positive smooth nonconstant decay rate `κ = Real.exp`,
both `kernelSymmetryAlgebra < maximalSymmetryAlgebra` and
`posKernelSymmetryAlgebra < maximalSymmetryAlgebra` hold strictly, witnessed by the gauge generator
`gaugeGen 1 Real.exp Real.contDiff_exp 0`. -/
theorem errata_thm2_literal_kernel_false :
    (∀ t : ℝ, 0 < Real.exp t) ∧
    (¬ ∃ κ₀ : ℝ, Real.exp = fun _ ↦ κ₀) ∧
    kernelSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one <
      maximalSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        Real.exp Real.contDiff_exp ∧
    posKernelSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one <
      maximalSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        Real.exp Real.contDiff_exp ∧
    gaugeGen 1 Real.exp Real.contDiff_exp 0 ∈
      maximalSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        Real.exp Real.contDiff_exp ∧
    gaugeGen 1 Real.exp Real.contDiff_exp 0 ∉
      kernelSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one ∧
    gaugeGen 1 Real.exp Real.contDiff_exp 0 ∉
      posKernelSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one := by
  have hg_mem : gaugeGen 1 Real.exp Real.contDiff_exp 0 ∈
      maximalSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        Real.exp Real.contDiff_exp := by
    rw [mem_maximalSymmetryAlgebra_iff]
    exact isSystemPde2SymmetryOn_gaugeGen 1 one_ne_zero 1 1 Real.contDiff_exp 0
  have hg_not_pos : gaugeGen 1 Real.exp Real.contDiff_exp 0 ∉
      posKernelSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one := by
    rw [posKernelSymmetryAlgebra_eq_span_spaceTransGen, LieAlgebra.mem_oneDimSubalgebra_iff]
    rintro ⟨c, hc⟩
    have heta : (c • spaceTransGen).toVectorField.eta ![0, 0] 0 1 =
        (gaugeGen 1 Real.exp Real.contDiff_exp 0).toVectorField.eta ![0, 0] 0 1 := by
      rw [hc]
    simp at heta
  have hg_not_ker : gaugeGen 1 Real.exp Real.contDiff_exp 0 ∉
      kernelSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one :=
    fun hmem ↦ hg_not_pos
      (kernelSymmetryAlgebra_le_posKernelSymmetryAlgebra
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one hmem)
  have hle_ker : kernelSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one ≤
      maximalSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        Real.exp Real.contDiff_exp :=
    iInf_le (fun κ : {f : ℝ → ℝ // ContDiff ℝ ∞ f} ↦
      maximalSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one κ.1 κ.2)
      ⟨Real.exp, Real.contDiff_exp⟩
  have hle_pos : posKernelSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one ≤
      maximalSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        Real.exp Real.contDiff_exp :=
    iInf_le (fun κ : {f : ℝ → ℝ // ContDiff ℝ ∞ f ∧ ∀ t, 0 < f t} ↦
      maximalSymmetryAlgebra 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one κ.1 κ.2.1)
      ⟨Real.exp, Real.contDiff_exp, Real.exp_pos⟩
  exact ⟨Real.exp_pos, exp_not_const,
    lt_of_le_not_ge hle_ker fun hge ↦ hg_not_ker (hge hg_mem),
    lt_of_le_not_ge hle_pos fun hge ↦ hg_not_pos (hge hg_mem),
    hg_mem, hg_not_ker, hg_not_pos⟩

/-! ### 5. Conjugation isomorphism of maximal symmetry algebras under the equivalence group -/

private lemma equivTransform_inv_eps (g : EquivTransform) : g⁻¹.ε = g.ε := by
  have h1 := EquivTransform.actX_inv_apply g 1
  have h0 := EquivTransform.actX_inv_apply g 0
  simp only [EquivTransform.actX_def] at h1 h0
  linarith

private lemma equivTransform_inv_delta (g : EquivTransform) : g⁻¹.δ = -g.ε * g.δ := by
  have h0 := EquivTransform.actX_inv_apply g 0
  simp only [EquivTransform.actX_def] at h0
  linarith

private lemma equivTransform_inv_beta (g : EquivTransform) : g⁻¹.β = -g.β := by
  have h0 := EquivTransform.actT_inv_apply g 0
  simp only [EquivTransform.actT_def] at h0
  linarith

private def equivInvZ (g : EquivTransform) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![g.ε * (z 0 - g.δ), z 1 - g.β]

private def equivLinearProd (g : EquivTransform) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  toFun r := (![g.ε * r.1 0, r.1 1], r.2)
  map_add' r₁ r₂ := by
    ext i
    · fin_cases i <;> simp [mul_add]
    · rfl
  map_smul' c r := by
    ext i
    · fin_cases i <;> simp [mul_left_comm]
    · rfl
  cont := by
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) continuous_snd
    fin_cases i
    · exact continuous_const.mul ((continuous_apply 0).comp continuous_fst)
    · dsimp; exact (continuous_apply 1).comp continuous_fst

private lemma equivLinearProd_invol (g : EquivTransform) (r : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    equivLinearProd g (equivLinearProd g r) = r := by
  ext i
  · fin_cases i
    · simp [equivLinearProd, ← mul_assoc]
    · rfl
  · rfl

private def equivInvProd (g : EquivTransform) (r : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (equivInvZ g r.1, r.2)

private lemma equivInvProd_eq_add (g : EquivTransform) :
    equivInvProd g = fun r ↦ equivLinearProd g r + (![-g.ε * g.δ, -g.β], 0) := by
  funext r
  ext i
  · fin_cases i <;> simp [equivInvProd, equivInvZ, equivLinearProd] <;> ring
  · simp [equivInvProd, equivLinearProd]

private lemma contDiff_equivInvZ (g : EquivTransform) : ContDiff ℝ ∞ (equivInvZ g) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.sub contDiff_const)
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.sub
      contDiff_const

private lemma contDiff_equivInvProd (g : EquivTransform) : ContDiff ℝ ∞ (equivInvProd g) :=
  ((contDiff_equivInvZ g).comp contDiff_fst).prodMk contDiff_snd

private lemma hasFDerivAt_equivInvProd (g : EquivTransform) (r : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    HasFDerivAt (equivInvProd g) (equivLinearProd g) r := by
  rw [equivInvProd_eq_add g]
  simpa using (equivLinearProd g).hasFDerivAt.add_const (![-g.ε * g.δ, -g.β], (0 : Fin 2 → ℝ))

private lemma equivInvZ_inv_cancel (g : EquivTransform) (z : Fin 2 → ℝ) :
    equivInvZ g⁻¹ (equivInvZ g z) = z := by
  ext i
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rw [show equivInvZ g⁻¹ (equivInvZ g z) 0 = g⁻¹.ε * (g.ε * (z 0 - g.δ) - g⁻¹.δ) from rfl,
      equivTransform_inv_eps, equivTransform_inv_delta]
    linear_combination z 0 * g.ε_mul_self
  · simp [equivInvZ, equivTransform_inv_beta]

private lemma isSmooth_equivTransformPush (g : EquivTransform)
    (X : SmoothSystemPdeVectorField 2 2) :
    ({ xi := fun z w ↦ ![g.ε * X.toVectorField.xi (equivInvZ g z) w 0,
          X.toVectorField.xi (equivInvZ g z) w 1]
       eta := fun z w ↦ X.toVectorField.eta (equivInvZ g z) w } :
      SystemPdeVectorField 2 2).IsSmooth := by
  rw [SystemPdeVectorField.isSmooth_iff]
  refine ⟨contDiff_pi.mpr fun i ↦ ?_,
    X.isSmooth.contDiff_eta.comp (contDiff_equivInvProd g)⟩
  fin_cases i
  · exact contDiff_const.mul
      ((X.isSmooth.contDiff_xi_coord 0).comp (contDiff_equivInvProd g))
  · exact (X.isSmooth.contDiff_xi_coord 1).comp (contDiff_equivInvProd g)

private noncomputable def equivTransformPush (g : EquivTransform)
    (X : SmoothSystemPdeVectorField 2 2) : SmoothSystemPdeVectorField 2 2 :=
  ⟨_, isSmooth_equivTransformPush g X⟩

private lemma equivTransformPush_xi_zero (g : EquivTransform)
    (X : SmoothSystemPdeVectorField 2 2) (z w : Fin 2 → ℝ) :
    (equivTransformPush g X).toVectorField.xi z w 0 =
      g.ε * X.toVectorField.xi (equivInvZ g z) w 0 := rfl

private lemma equivTransformPush_xi_one (g : EquivTransform)
    (X : SmoothSystemPdeVectorField 2 2) (z w : Fin 2 → ℝ) :
    (equivTransformPush g X).toVectorField.xi z w 1 =
      X.toVectorField.xi (equivInvZ g z) w 1 := rfl

private lemma equivTransformPush_eta (g : EquivTransform)
    (X : SmoothSystemPdeVectorField 2 2) (z w : Fin 2 → ℝ) (k : Fin 2) :
    (equivTransformPush g X).toVectorField.eta z w k =
      X.toVectorField.eta (equivInvZ g z) w k := rfl

private lemma actionBase_equivTransformPush (g : EquivTransform)
    (X : SmoothSystemPdeVectorField 2 2) {G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ}
    (hG : Differentiable ℝ G) (z w : Fin 2 → ℝ) :
    (equivTransformPush g X).toVectorField.actionBase (fun r ↦ G (equivInvProd g r)) z w =
      X.toVectorField.actionBase G (equivInvZ g z) w := by
  rw [SystemPdeVectorField.actionBase_def, SystemPdeVectorField.actionBase_def]
  have hf : HasFDerivAt (fun r ↦ G (equivInvProd g r))
      ((fderiv ℝ G (equivInvProd g (z, w))).comp (equivLinearProd g)) (z, w) :=
    (hG (equivInvProd g (z, w))).hasFDerivAt.comp (z, w) (hasFDerivAt_equivInvProd g (z, w))
  rw [hf.fderiv]
  have hvec : ((equivTransformPush g X).toVectorField.xi z w,
        (equivTransformPush g X).toVectorField.eta z w) =
      equivLinearProd g (X.toVectorField.xi (equivInvZ g z) w,
        X.toVectorField.eta (equivInvZ g z) w) := by
    ext i
    · fin_cases i <;> rfl
    · rfl
  rw [hvec, ContinuousLinearMap.comp_apply, equivLinearProd_invol]
  rfl

private lemma equivTransformPush_bracket (g : EquivTransform)
    (X Y : SmoothSystemPdeVectorField 2 2) :
    equivTransformPush g ⁅X, Y⁆ = ⁅equivTransformPush g X, equivTransformPush g Y⁆ := by
  have hYxi : ∀ i : Fin 2, Differentiable ℝ (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      Y.toVectorField.xi r.1 r.2 i) := fun i ↦ (Y.isSmooth.contDiff_xi_coord i).differentiable
    (by simp)
  have hXxi : ∀ i : Fin 2, Differentiable ℝ (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      X.toVectorField.xi r.1 r.2 i) := fun i ↦ (X.isSmooth.contDiff_xi_coord i).differentiable
    (by simp)
  have hYeta : ∀ α : Fin 2, Differentiable ℝ (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      Y.toVectorField.eta r.1 r.2 α) := fun α ↦ (Y.isSmooth.contDiff_eta_coord α).differentiable
    (by simp)
  have hXeta : ∀ α : Fin 2, Differentiable ℝ (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      X.toVectorField.eta r.1 r.2 α) := fun α ↦ (X.isSmooth.contDiff_eta_coord α).differentiable
    (by simp)
  ext z w k
  · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · rw [equivTransformPush_xi_zero,
        Manifold.SmoothSystemPdeVectorField.toVectorField_bracket,
        Manifold.SmoothSystemPdeVectorField.toVectorField_bracket,
        Manifold.SystemPdeVectorField.lieBracket_xi,
        Manifold.SystemPdeVectorField.lieBracket_xi]
      have ha : (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
            (equivTransformPush g Y).toVectorField.xi r.1 r.2 0) =
          fun r ↦ g.ε * Y.toVectorField.xi (equivInvProd g r).1 (equivInvProd g r).2 0 := rfl
      have hb : (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
            (equivTransformPush g X).toVectorField.xi r.1 r.2 0) =
          fun r ↦ g.ε * X.toVectorField.xi (equivInvProd g r).1 (equivInvProd g r).2 0 := rfl
      rw [ha, hb, SystemPdeVectorField.actionBase_smul_right,
        SystemPdeVectorField.actionBase_smul_right,
        actionBase_equivTransformPush g X (hYxi 0),
        actionBase_equivTransformPush g Y (hXxi 0)]
      ring
    · rw [equivTransformPush_xi_one,
        Manifold.SmoothSystemPdeVectorField.toVectorField_bracket,
        Manifold.SmoothSystemPdeVectorField.toVectorField_bracket,
        Manifold.SystemPdeVectorField.lieBracket_xi,
        Manifold.SystemPdeVectorField.lieBracket_xi]
      have ha : (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
            (equivTransformPush g Y).toVectorField.xi r.1 r.2 1) =
          fun r ↦ Y.toVectorField.xi (equivInvProd g r).1 (equivInvProd g r).2 1 := rfl
      have hb : (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
            (equivTransformPush g X).toVectorField.xi r.1 r.2 1) =
          fun r ↦ X.toVectorField.xi (equivInvProd g r).1 (equivInvProd g r).2 1 := rfl
      rw [ha, hb, actionBase_equivTransformPush g X (hYxi 1),
        actionBase_equivTransformPush g Y (hXxi 1)]
  · rw [equivTransformPush_eta,
      Manifold.SmoothSystemPdeVectorField.toVectorField_bracket,
      Manifold.SmoothSystemPdeVectorField.toVectorField_bracket,
      Manifold.SystemPdeVectorField.lieBracket_eta,
      Manifold.SystemPdeVectorField.lieBracket_eta]
    have ha : (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          (equivTransformPush g Y).toVectorField.eta r.1 r.2 k) =
        fun r ↦ Y.toVectorField.eta (equivInvProd g r).1 (equivInvProd g r).2 k := rfl
    have hb : (fun r : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          (equivTransformPush g X).toVectorField.eta r.1 r.2 k) =
        fun r ↦ X.toVectorField.eta (equivInvProd g r).1 (equivInvProd g r).2 k := rfl
    rw [ha, hb, actionBase_equivTransformPush g X (hYeta k),
      actionBase_equivTransformPush g Y (hXeta k)]

/-- Lie algebra automorphism of `SmoothSystemPdeVectorField 2 2` induced by pushforward along
`g : EquivTransform`. -/
noncomputable def equivTransformLieEquiv (g : EquivTransform) :
    SmoothSystemPdeVectorField 2 2 ≃ₗ⁅ℝ⁆ SmoothSystemPdeVectorField 2 2 where
  toFun := equivTransformPush g
  invFun := equivTransformPush g⁻¹
  left_inv X := by
    have hinv : ∀ z, equivInvZ g (equivInvZ g⁻¹ z) = z := fun z ↦ by
      simpa using equivInvZ_inv_cancel g⁻¹ z
    ext z w k
    · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · rw [equivTransformPush_xi_zero, equivTransformPush_xi_zero, hinv, ← mul_assoc,
          equivTransform_inv_eps, g.ε_mul_self, one_mul]
      · rw [equivTransformPush_xi_one, equivTransformPush_xi_one, hinv]
    · rw [equivTransformPush_eta, equivTransformPush_eta, hinv]
  right_inv X := by
    ext z w k
    · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · rw [equivTransformPush_xi_zero, equivTransformPush_xi_zero, equivInvZ_inv_cancel,
          ← mul_assoc, equivTransform_inv_eps, g.ε_mul_self, one_mul]
      · rw [equivTransformPush_xi_one, equivTransformPush_xi_one, equivInvZ_inv_cancel]
    · rw [equivTransformPush_eta, equivTransformPush_eta, equivInvZ_inv_cancel]
  map_add' X Y := by
    ext z w k
    · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · simp [equivTransformPush_xi_zero]; ring
      · simp [equivTransformPush_xi_one]
    · simp [equivTransformPush_eta]
  map_smul' c X := by
    ext z w k
    · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · simp [equivTransformPush_xi_zero, mul_left_comm]
      · simp [equivTransformPush_xi_one]
    · simp [equivTransformPush_eta]
  map_lie' {X Y} := equivTransformPush_bracket g X Y

private lemma equivTransformLieEquiv_apply (g : EquivTransform)
    (X : SmoothSystemPdeVectorField 2 2) :
    equivTransformLieEquiv g X = equivTransformPush g X := rfl

/-- Smoothness of `transformedKappa g κ` whenever `κ` is smooth. -/
theorem contDiff_transformedKappa (g : EquivTransform) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (transformedKappa g κ) := by
  rw [show transformedKappa g κ = fun s ↦ κ (s - g.β) from
    funext (transformedKappa_apply g κ)]
  exact hκ.comp (contDiff_id.sub contDiff_const)

/-- Shifting reference time `t₀` to `t₀ + g.β` relates `decayFactor` under `transformedKappa g κ`
to `decayFactor` under `κ` at `t - g.β`. -/
theorem decayFactor_transformedKappa (τ : ℝ) (g : EquivTransform) (κ : ℝ → ℝ) (t₀ t : ℝ) :
    decayFactor τ (transformedKappa g κ) (t₀ + g.β) t = decayFactor τ κ t₀ (t - g.β) := by
  rw [decayFactor_def, decayFactor_def,
    show transformedKappa g κ = fun s ↦ κ (s - g.β) from
      funext (transformedKappa_apply g κ),
    intervalIntegral.integral_comp_sub_right κ g.β]
  simp

/-- Equivalence pushforward maps `spaceTransGen` to `g.ε • spaceTransGen`. -/
@[simp] theorem equivTransformLieEquiv_spaceTransGen (g : EquivTransform) :
    equivTransformLieEquiv g spaceTransGen = g.ε • spaceTransGen := by
  rw [equivTransformLieEquiv_apply]
  ext z w i
  · fin_cases i
    · simp [equivTransformPush_xi_zero]
    · simp [equivTransformPush_xi_one]
  · simp [equivTransformPush_eta]

/-- Equivalence pushforward fixes `timeTransGen`. -/
@[simp] theorem equivTransformLieEquiv_timeTransGen (g : EquivTransform) :
    equivTransformLieEquiv g timeTransGen = timeTransGen := by
  rw [equivTransformLieEquiv_apply]
  ext z w i
  · fin_cases i
    · simp [equivTransformPush_xi_zero]
    · simp [equivTransformPush_xi_one]
  · simp [equivTransformPush_eta]

/-- Equivalence pushforward maps `gaugeGen τ κ hκ t₀` to `gaugeGen` for `transformedKappa g κ`
based at `t₀ + g.β`. -/
@[simp] theorem equivTransformLieEquiv_gaugeGen (g : EquivTransform) (τ : ℝ) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    equivTransformLieEquiv g (gaugeGen τ κ hκ t₀) =
      gaugeGen τ (transformedKappa g κ) (contDiff_transformedKappa g hκ) (t₀ + g.β) := by
  rw [equivTransformLieEquiv_apply]
  ext z w i
  · fin_cases i
    · simp [equivTransformPush_xi_zero]
    · simp [equivTransformPush_xi_one]
  · fin_cases i
    · simp [equivTransformPush_eta]
    · simp [equivTransformPush_eta, equivInvZ, decayFactor_transformedKappa]

/-- Pushforward under `equivTransformLieEquiv g` preserves and reflects membership in
`maximalSymmetryAlgebra` while reparametrizing `κ` to `transformedKappa g κ`. -/
theorem equivTransformLieEquiv_mem_maximalSymmetryAlgebra_iff {D τ r K : ℝ} (hD : 0 < D)
    (hτ : 0 < τ) (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (g : EquivTransform) (X : SmoothSystemPdeVectorField 2 2) :
    equivTransformLieEquiv g X ∈
        maximalSymmetryAlgebra D τ r K hD hτ hr hK (transformedKappa g κ)
          (contDiff_transformedKappa g hκ) ↔
      X ∈ maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ := by
  have hfwd : ∀ {κ₁ : ℝ → ℝ} (hκ₁ : ContDiff ℝ ∞ κ₁) (g₁ : EquivTransform)
      {Y : SmoothSystemPdeVectorField 2 2},
      Y ∈ maximalSymmetryAlgebra D τ r K hD hτ hr hK κ₁ hκ₁ →
      equivTransformLieEquiv g₁ Y ∈
        maximalSymmetryAlgebra D τ r K hD hτ hr hK (transformedKappa g₁ κ₁)
          (contDiff_transformedKappa g₁ hκ₁) := by
    intro κ₁ hκ₁ g₁ Y hY
    rw [mem_maximalSymmetryAlgebra_iff, isSystemPde2SymmetryOn_flksJet2_iff hD hτ hr hK hκ₁ 0]
      at hY
    rcases hY with ⟨c₁, c₂, c₃, hclass, rfl⟩
    rw [mem_maximalSymmetryAlgebra_iff,
      isSystemPde2SymmetryOn_flksJet2_iff hD hτ hr hK (contDiff_transformedKappa g₁ hκ₁)
        (0 + g₁.β)]
    refine ⟨c₁, g₁.ε * c₂, c₃, fun t ↦ ?_, ?_⟩
    · have hd := (((hκ₁.differentiable (by simp) (t - g₁.β)).hasDerivAt).comp t
        ((hasDerivAt_id t).sub_const g₁.β)).deriv
      change deriv (fun s ↦ κ₁ (s - g₁.β)) t = _ at hd
      rw [show transformedKappa g₁ κ₁ = fun s ↦ κ₁ (s - g₁.β) from
        funext (transformedKappa_apply g₁ κ₁), hd]
      simpa using hclass (t - g₁.β)
    · simp only [map_add, map_smul, equivTransformLieEquiv_spaceTransGen,
        equivTransformLieEquiv_gaugeGen, equivTransformLieEquiv_timeTransGen, smul_smul]
      rw [mul_comm c₂ g₁.ε]
  refine ⟨fun h ↦ ?_, hfwd hκ g⟩
  have hback := hfwd (contDiff_transformedKappa g hκ) g⁻¹ h
  have hX : equivTransformLieEquiv g⁻¹ (equivTransformLieEquiv g X) = X :=
    (equivTransformLieEquiv g).left_inv X
  rw [hX, mem_maximalSymmetryAlgebra_iff, transformedKappa_inv_cancel g κ] at hback
  exact (mem_maximalSymmetryAlgebra_iff hD hτ hr hK hκ X).mpr hback

/-- Image of `maximalSymmetryAlgebra` under `equivTransformLieEquiv g` equals
`maximalSymmetryAlgebra` for `transformedKappa g κ`. -/
theorem map_maximalSymmetryAlgebra_equivTransform {D τ r K : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (g : EquivTransform) :
    (maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ).map
        (equivTransformLieEquiv g : SmoothSystemPdeVectorField 2 2 →ₗ⁅ℝ⁆ _) =
      maximalSymmetryAlgebra D τ r K hD hτ hr hK (transformedKappa g κ)
        (contDiff_transformedKappa g hκ) := by
  ext Y
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (equivTransformLieEquiv_mem_maximalSymmetryAlgebra_iff hD hτ hr hK hκ g X).mpr hX
  · intro hY
    refine ⟨equivTransformLieEquiv g⁻¹ Y, ?_, (equivTransformLieEquiv g).right_inv Y⟩
    have hY' : equivTransformLieEquiv g (equivTransformLieEquiv g⁻¹ Y) ∈
        maximalSymmetryAlgebra D τ r K hD hτ hr hK (transformedKappa g κ)
          (contDiff_transformedKappa g hκ) := by
      have hrt : equivTransformLieEquiv g (equivTransformLieEquiv g⁻¹ Y) = Y :=
        (equivTransformLieEquiv g).right_inv Y
      rwa [hrt]
    exact (equivTransformLieEquiv_mem_maximalSymmetryAlgebra_iff hD hτ hr hK hκ g
      (equivTransformLieEquiv g⁻¹ Y)).mp hY'

/-- **Equivalence conjugation isomorphism**: any `g : EquivTransform` induces a Lie algebra
isomorphism between `maximalSymmetryAlgebra` for `κ` and for `transformedKappa g κ`. -/
noncomputable def EquivTransform.maximalSymmetryAlgebraEquiv {D τ r K : ℝ} (hD : 0 < D)
    (hτ : 0 < τ) (hr : 0 < r) (hK : 0 < K) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (g : EquivTransform) :
    maximalSymmetryAlgebra D τ r K hD hτ hr hK κ hκ ≃ₗ⁅ℝ⁆
      maximalSymmetryAlgebra D τ r K hD hτ hr hK (transformedKappa g κ)
        (contDiff_transformedKappa g hκ) where
  toFun X := ⟨equivTransformLieEquiv g X.1,
    (equivTransformLieEquiv_mem_maximalSymmetryAlgebra_iff hD hτ hr hK hκ g X.1).mpr X.2⟩
  invFun Y := ⟨equivTransformLieEquiv g⁻¹ Y.1, by
    have hY' : equivTransformLieEquiv g (equivTransformLieEquiv g⁻¹ Y.1) ∈
        maximalSymmetryAlgebra D τ r K hD hτ hr hK (transformedKappa g κ)
          (contDiff_transformedKappa g hκ) := by
      have hrt : equivTransformLieEquiv g (equivTransformLieEquiv g⁻¹ Y.1) = Y.1 :=
        (equivTransformLieEquiv g).right_inv Y.1
      rw [hrt]
      exact Y.2
    exact (equivTransformLieEquiv_mem_maximalSymmetryAlgebra_iff hD hτ hr hK hκ g
      (equivTransformLieEquiv g⁻¹ Y.1)).mp hY'⟩
  left_inv X := Subtype.ext ((equivTransformLieEquiv g).left_inv X.1)
  right_inv Y := Subtype.ext ((equivTransformLieEquiv g).right_inv Y.1)
  map_add' X Y := Subtype.ext (map_add (equivTransformLieEquiv g) X.1 Y.1)
  map_smul' c X := Subtype.ext (map_smul (equivTransformLieEquiv g) c X.1)
  map_lie' {X Y} := Subtype.ext ((equivTransformLieEquiv g).map_lie X.1 Y.1)

end Papers.arxiv_2605_21394
