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
public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import PaperLib.Analysis.ODE.Riccati

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Commutative Factorization of Nonlinear Second-Order ODEs (`arXiv:2609.06932v1`, Section 2)

Formalizes Section 2 (Eqs. (1)–(13)) of Gabriel Gonzalez, *"Commutative Factorization of
Nonlinear Second-Order Differential Equations: Theory and Applications"* (`arXiv:2609.06932v1`,
2026), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2609_06932.isFactoredOrderTwoOn_iff_isLienardSolOn`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwo_iff_isLienardSol`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwoOn_swap_iff_isLienardSolOn`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwo_swap_iff_isLienardSol`:
  Equivalence between the factored equations $[D - \phi_2(x)][D - \phi_1(x)]x = 0$ (and its
  bracket swap) and Liénard equations $\ddot{x} + G(x)\dot{x} + F(x) = 0$.
* `Papers.arxiv_2609_06932.commutativity_iff_diff_const`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwoOn_comm_of_diff_const`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwo_comm_of_diff_const`:
  Commutativity criterion $g = G \iff \phi_2 - \phi_1 = -2c_1$ on open convex sets in `ℝ`
  (handling `0 ∈ I` via left/right continuity) and bracket-swap invariance.
* `Papers.arxiv_2609_06932.isFactoredOrderTwoOn_of_field_pde`,
  `Papers.arxiv_2609_06932.hasFDerivAt_fieldAnsatz`,
  `Papers.arxiv_2609_06932.field_ansatz_bernoulli_residual`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwoOn_of_bernoulli_ansatz`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwoOn_of_zeta_sol`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwo_of_zeta_sol`,
  `Papers.arxiv_2609_06932.isRiccatiSol_zeta_zero`,
  `Papers.arxiv_2609_06932.isRiccatiSol_zeta_neg_two_mul`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwoOn_of_firstOrder_left`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwoOn_of_firstOrder_right`:
  Field-method PDE reduction, separable Bernoulli ansatz, Riccati/Bernoulli first-order
  solution method, and constant particular solutions.
* `Papers.arxiv_2609_06932.isFactoredOrderTwoOn_general_comm_iff_isLienardSolOn`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwo_general_comm_iff_isLienardSol`,
  `Papers.arxiv_2609_06932.isFactoredOrderTwoOn_general_comm_swap`,
  `Papers.arxiv_2609_06932.isExtendedFactoredODEOn_zero_iff_isFactoredOrderTwoOn`,
  `Papers.arxiv_2609_06932.isExtendedFactoredODE_zero_iff_isFactoredOrderTwo`:
  General commutative parameterization $[D - \varphi_1(x) + b_1][D - \varphi_1(x) - a_1] x = 0$
  and zero-parameter bridge to `IsExtendedFactoredODEOn` / `IsExtendedFactoredODE`.
* `Papers.arxiv_2609_06932.witness_global_general_comm`,
  `Papers.arxiv_2609_06932.witness_bernoulli_ansatz_Ioi`:
  Non-trivial global and non-constant-ansatz solution witnesses.

## Source correspondence

* `CommutativeFactorizationTheory1.tex` Section 2 (Eqs. (1)–(13)):
  - Eqs. (1)–(4):
    `isFactoredOrderTwoOn_iff_isLienardSolOn`, `isFactoredOrderTwo_iff_isLienardSol`.
  - Eqs. (5)–(7):
    `isFactoredOrderTwoOn_swap_iff_isLienardSolOn`, `isFactoredOrderTwo_swap_iff_isLienardSol`.
  - Commutativity condition ($g = G \iff \phi_2 - \phi_1 = -2c_1$):
    `commutativity_iff_diff_const`, `isFactoredOrderTwoOn_comm_of_diff_const`.
  - Eq. (8): `isFactoredOrderTwoOn_of_field_pde`.
  - Eq. (9): `hasFDerivAt_fieldAnsatz`, `field_ansatz_bernoulli_residual`,
    `isFactoredOrderTwoOn_of_bernoulli_ansatz`.
  - Eqs. (10)–(11): `isFactoredOrderTwoOn_of_zeta_sol`,
    `isRiccatiSol_zeta_zero`, `isRiccatiSol_zeta_neg_two_mul`,
    `isFactoredOrderTwoOn_of_firstOrder_left`, `isFactoredOrderTwoOn_of_firstOrder_right`.
  - Eqs. (12)–(13):
    `isFactoredOrderTwoOn_general_comm_iff_isLienardSolOn`,
    `isFactoredOrderTwo_general_comm_iff_isLienardSol`,
    `isExtendedFactoredODEOn_zero_iff_isFactoredOrderTwoOn`.
-/

public section

namespace Papers.arxiv_2609_06932

open Filter Topology

/-! ### 1. Equivalence of Factored Form and Liénard Equations -/

section FactorizationEquivalence

/-- Equivalence between the factored second-order ODE $[D - \phi_2(x)][D - \phi_1(x)]x = 0$
on `S ⊆ ℝ` and the Liénard equation $\ddot{x} + G(x)\dot{x} + F(x) = 0$ on `S` under the
factorization identities $\phi_1(y) + \phi_2(y) + y\phi_1'(y) = -G(y)$ and
$\phi_1(y)\phi_2(y) y = F(y)$ along `x '' S`. -/
theorem isFactoredOrderTwoOn_iff_isLienardSolOn {ϕ₁ ϕ₂ ϕ₁' G F : ℝ → ℝ}
    {S : Set ℝ} {x : ℝ → ℝ}
    (hϕ₁ : ∀ t ∈ S, HasDerivAt ϕ₁ (ϕ₁' (x t)) (x t))
    (hGF : ∀ y ∈ x '' S, ϕ₁ y + ϕ₂ y + y * ϕ₁' y = -G y ∧ ϕ₁ y * ϕ₂ y * y = F y) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x ↔ ODE.IsLienardSolOn G F S x := by
  rw [isFactoredOrderTwoOn_iff, ODE.isLienardSolOn_iff]
  constructor <;> rintro ⟨x', hx, hx'⟩ <;> refine ⟨x', hx, fun t ht ↦ ?_⟩
  · obtain ⟨hG, hF⟩ := hGF (x t) ⟨t, ht, rfl⟩
    have hG' : G (x t) = -(ϕ₁ (x t) + ϕ₂ (x t) + x t * ϕ₁' (x t)) := by linarith
    have hcomp : HasDerivWithinAt (fun s ↦ ϕ₁ (x s) * x s)
        ((ϕ₁' (x t) * x' t) * x t + ϕ₁ (x t) * x' t) S t :=
      ((hϕ₁ t ht).comp_hasDerivWithinAt t (hx t ht)).fun_mul (hx t ht)
    refine (((hx' t ht).fun_add hcomp).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
    · ring
    · ring
    · rw [hG', ← hF]
      ring
  · obtain ⟨hG, hF⟩ := hGF (x t) ⟨t, ht, rfl⟩
    have hG' : G (x t) = -(ϕ₁ (x t) + ϕ₂ (x t) + x t * ϕ₁' (x t)) := by linarith
    have hcomp : HasDerivWithinAt (fun s ↦ ϕ₁ (x s) * x s)
        ((ϕ₁' (x t) * x' t) * x t + ϕ₁ (x t) * x' t) S t :=
      ((hϕ₁ t ht).comp_hasDerivWithinAt t (hx t ht)).fun_mul (hx t ht)
    refine ((hx' t ht).fun_sub hcomp).congr_deriv ?_
    rw [hG', ← hF]
    ring

/-- Global equivalence between `[D - ϕ₂(x)][D - ϕ₁(x)]x = 0` and the Liénard equation
`x'' + G(x)x' + F(x) = 0` on `ℝ`. -/
theorem isFactoredOrderTwo_iff_isLienardSol {ϕ₁ ϕ₂ ϕ₁' G F : ℝ → ℝ} {x : ℝ → ℝ}
    (hϕ₁ : ∀ t : ℝ, HasDerivAt ϕ₁ (ϕ₁' (x t)) (x t))
    (hGF : ∀ y ∈ Set.range x, ϕ₁ y + ϕ₂ y + y * ϕ₁' y = -G y ∧ ϕ₁ y * ϕ₂ y * y = F y) :
    IsFactoredOrderTwo ϕ₁ ϕ₂ x ↔ ODE.IsLienardSol G F x := by
  rw [← isFactoredOrderTwoOn_univ_iff, ← ODE.isLienardSolOn_univ_iff]
  exact isFactoredOrderTwoOn_iff_isLienardSolOn (fun t _ ↦ hϕ₁ t)
    (fun y hy ↦ hGF y (Set.image_univ (f := x) ▸ hy))

/-- Swapped-bracket factorization equivalence between $[D - \phi_1(x)][D - \phi_2(x)]x = 0$ on `S`
and the Liénard equation $\ddot{x} + g(x)\dot{x} + f(x) = 0$ under
$\phi_1 + \phi_2 + y\phi_2' = -g$ and $\phi_1 \phi_2 y = f$. -/
theorem isFactoredOrderTwoOn_swap_iff_isLienardSolOn {ϕ₁ ϕ₂ ϕ₂' g f : ℝ → ℝ}
    {S : Set ℝ} {x : ℝ → ℝ}
    (hϕ₂ : ∀ t ∈ S, HasDerivAt ϕ₂ (ϕ₂' (x t)) (x t))
    (hgf : ∀ y ∈ x '' S, ϕ₁ y + ϕ₂ y + y * ϕ₂' y = -g y ∧ ϕ₁ y * ϕ₂ y * y = f y) :
    IsFactoredOrderTwoOn ϕ₂ ϕ₁ S x ↔ ODE.IsLienardSolOn g f S x :=
  isFactoredOrderTwoOn_iff_isLienardSolOn hϕ₂ fun y hy ↦ by
    obtain ⟨hg, hf⟩ := hgf y hy
    exact ⟨by linarith, by linear_combination hf⟩

/-- Global swapped-bracket factorization equivalence on `ℝ`. -/
theorem isFactoredOrderTwo_swap_iff_isLienardSol {ϕ₁ ϕ₂ ϕ₂' g f : ℝ → ℝ} {x : ℝ → ℝ}
    (hϕ₂ : ∀ t : ℝ, HasDerivAt ϕ₂ (ϕ₂' (x t)) (x t))
    (hgf : ∀ y ∈ Set.range x, ϕ₁ y + ϕ₂ y + y * ϕ₂' y = -g y ∧ ϕ₁ y * ϕ₂ y * y = f y) :
    IsFactoredOrderTwo ϕ₂ ϕ₁ x ↔ ODE.IsLienardSol g f x :=
  isFactoredOrderTwo_iff_isLienardSol hϕ₂ fun y hy ↦ by
    obtain ⟨hg, hf⟩ := hgf y hy
    exact ⟨by linarith, by linear_combination hf⟩

end FactorizationEquivalence

/-! ### 2. Commutativity Criterion -/

section CommutativityCriterion

private lemma eq_const_on_convex_of_deriv_eq_zero {ψ ψ' : ℝ → ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J) (hψ : ∀ y ∈ J, HasDerivAt ψ (ψ' y) y) (h0 : ∀ y ∈ J, ψ' y = 0)
    {y₀ y : ℝ} (hy₀ : y₀ ∈ J) (hy : y ∈ J) : ψ y = ψ y₀ := by
  have hd : ∀ z ∈ J, HasDerivWithinAt ψ 0 J z := fun z hz ↦
    (h0 z hz ▸ (hψ z hz).hasDerivWithinAt)
  have hbound := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0)
    (fun _ _ ↦ norm_zero.le) hy₀ hy
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound

/-- **Commutativity criterion** on an open convex set `I : Set ℝ`: when `ϕ₁` and `ϕ₂` are
differentiable on `I` with derivatives `ϕ₁'` and `ϕ₂'`, the swapped Liénard damping
`g y = -(ϕ₁ y + ϕ₂ y + y * ϕ₂' y)` agrees with `G y = -(ϕ₁ y + ϕ₂ y + y * ϕ₁' y)` everywhere
on `I` if and only if `ϕ₂ - ϕ₁` is constant (`ϕ₂ y - ϕ₁ y = -2 * c₁`) on `I`.

The case `0 ∈ I` is handled rigorously by showing constancy separately on `I ∩ Ioi 0` and
`I ∩ Iio 0` and matching both constants to the value at `0` using continuity at `0`. -/
theorem commutativity_iff_diff_const {ϕ₁ ϕ₂ ϕ₁' ϕ₂' : ℝ → ℝ} {I : Set ℝ}
    (hIopen : IsOpen I) (hIconv : Convex ℝ I)
    (hϕ : ∀ y ∈ I, HasDerivAt ϕ₁ (ϕ₁' y) y ∧ HasDerivAt ϕ₂ (ϕ₂' y) y) :
    (∀ y ∈ I, -(ϕ₁ y + ϕ₂ y + y * ϕ₂' y) = -(ϕ₁ y + ϕ₂ y + y * ϕ₁' y)) ↔
      ∃ c₁ : ℝ, ∀ y ∈ I, ϕ₂ y - ϕ₁ y = -2 * c₁ := by
  let ψ : ℝ → ℝ := fun y ↦ ϕ₂ y - ϕ₁ y
  have hψ : ∀ y ∈ I, HasDerivAt ψ (ϕ₂' y - ϕ₁' y) y :=
    fun y hy ↦ (hϕ y hy).2.sub (hϕ y hy).1
  constructor
  · intro hcomm
    have hder0 : ∀ y ∈ I, y ≠ 0 → ϕ₂' y - ϕ₁' y = 0 := fun y hy hy0 ↦
      (mul_eq_zero.mp (by linarith [hcomm y hy] : y * (ϕ₂' y - ϕ₁' y) = 0)).resolve_left hy0
    have hpos : ∀ ⦃x y : ℝ⦄, x ∈ I ∩ Set.Ioi 0 → y ∈ I ∩ Set.Ioi 0 → ψ y = ψ x :=
      fun x y hx hy ↦ eq_const_on_convex_of_deriv_eq_zero (hIconv.inter (convex_Ioi 0))
        (fun z hz ↦ hψ z hz.1) (fun z hz ↦ hder0 z hz.1 hz.2.ne') hx hy
    have hneg : ∀ ⦃x y : ℝ⦄, x ∈ I ∩ Set.Iio 0 → y ∈ I ∩ Set.Iio 0 → ψ y = ψ x :=
      fun x y hx hy ↦ eq_const_on_convex_of_deriv_eq_zero (hIconv.inter (convex_Iio 0))
        (fun z hz ↦ hψ z hz.1) (fun z hz ↦ hder0 z hz.1 hz.2.ne) hx hy
    by_cases h0 : (0 : ℝ) ∈ I
    · refine ⟨-ψ 0 / 2, fun y hy ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hIopen 0 h0
      have hψ0 : ContinuousAt ψ 0 := (hψ 0 h0).continuousAt
      have hsub_pos : Set.Ioo 0 δ ⊆ I ∩ Set.Ioi 0 := fun z hz ↦
        ⟨hball (mem_ball_zero_iff.mpr (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩)), hz.1⟩
      have hsub_neg : Set.Ioo (-δ) 0 ⊆ I ∩ Set.Iio 0 := fun z hz ↦
        ⟨hball (mem_ball_zero_iff.mpr (abs_lt.mpr ⟨hz.1, by linarith [hz.2]⟩)), hz.2⟩
      have heq0 : ψ y = ψ 0 := by
        rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
        · have hev : ∀ᶠ z in 𝓝[<] (0 : ℝ), ψ y = ψ z :=
            Filter.Eventually.mono (Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ))
              fun z hz ↦ (hneg ⟨hy, hy_neg⟩ (hsub_neg hz)).symm
          exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev)
            (hψ0.continuousWithinAt.tendsto)
        · rfl
        · have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), ψ y = ψ z :=
            Filter.Eventually.mono (Ioo_mem_nhdsGT hδ)
              fun z hz ↦ (hpos ⟨hy, hy_pos⟩ (hsub_pos hz)).symm
          exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev)
            (hψ0.continuousWithinAt.tendsto)
      change ψ y = -2 * (-ψ 0 / 2)
      linarith
    · by_cases hpos_ne : (I ∩ Set.Ioi 0).Nonempty
      · obtain ⟨y₀, hy₀I, hy₀_pos⟩ := hpos_ne
        refine ⟨-ψ y₀ / 2, fun y hy ↦ ?_⟩
        have hy_pos : 0 < y := by
          by_contra hy_le
          have hy_neg : y < 0 := lt_of_le_of_ne (not_lt.mp hy_le) (fun h ↦ h0 (h ▸ hy))
          exact h0 (hIconv.ordConnected.out hy hy₀I ⟨hy_neg.le, hy₀_pos.le⟩)
        have heq : ψ y = ψ y₀ := hpos ⟨hy₀I, hy₀_pos⟩ ⟨hy, hy_pos⟩
        change ψ y = -2 * (-ψ y₀ / 2)
        linarith
      · by_cases hIne : I.Nonempty
        · obtain ⟨y₀, hy₀I⟩ := hIne
          have hy_neg_all : ∀ y ∈ I, y < 0 := fun y hy ↦ by
            by_contra hy_ge
            have hy_pos : 0 < y :=
              lt_of_le_of_ne (not_lt.mp hy_ge) (fun (h : 0 = y) ↦ h0 (h.symm ▸ hy))
            exact hpos_ne ⟨y, hy, hy_pos⟩
          refine ⟨-ψ y₀ / 2, fun y hy ↦ ?_⟩
          have heq : ψ y = ψ y₀ := hneg ⟨hy₀I, hy_neg_all y₀ hy₀I⟩ ⟨hy, hy_neg_all y hy⟩
          change ψ y = -2 * (-ψ y₀ / 2)
          linarith
        · refine ⟨0, fun y hy ↦ False.elim (hIne ⟨y, hy⟩)⟩
  · rintro ⟨c₁, hc₁⟩ y hy
    have hev : ψ =ᶠ[𝓝 y] (fun _ ↦ -2 * c₁) :=
      Filter.Eventually.mono (hIopen.mem_nhds hy) fun z hz ↦ hc₁ z hz
    have hconst : HasDerivAt ψ 0 y :=
      (hasDerivAt_const y (-2 * c₁)).congr_of_eventuallyEq hev
    have hd0 : ϕ₂' y - ϕ₁' y = 0 := (hψ y hy).unique hconst
    rw [sub_eq_zero.mp hd0]

/-- If `ϕ₂ y - ϕ₁ y = -2 * c₁` on `x '' S`, then the factored differential equations
$[D - \phi_2(x)][D - \phi_1(x)]x = 0$ and $[D - \phi_1(x)][D - \phi_2(x)]x = 0$ are equivalent on
`S`. -/
theorem isFactoredOrderTwoOn_comm_of_diff_const {ϕ₁ ϕ₂ : ℝ → ℝ} {c₁ : ℝ}
    {S : Set ℝ} {x : ℝ → ℝ} (hdiff : ∀ y ∈ x '' S, ϕ₂ y - ϕ₁ y = -2 * c₁) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x ↔ IsFactoredOrderTwoOn ϕ₂ ϕ₁ S x := by
  have forward : ∀ (f₁ f₂ : ℝ → ℝ) (k : ℝ),
      (∀ y ∈ x '' S, f₂ y - f₁ y = -2 * k) →
      IsFactoredOrderTwoOn f₁ f₂ S x → IsFactoredOrderTwoOn f₂ f₁ S x := by
    intro f₁ f₂ k hk hsol
    rw [isFactoredOrderTwoOn_iff] at hsol ⊢
    rcases hsol with ⟨x', hx, hx'⟩
    refine ⟨x', hx, fun t ht ↦ ?_⟩
    have heq : ∀ s ∈ S,
        x' s - f₂ (x s) * x s = (x' s - f₁ (x s) * x s) + 2 * k * x s := fun s hs ↦ by
      have hks : f₂ (x s) = f₁ (x s) - 2 * k := by linarith [hk (x s) ⟨s, hs, rfl⟩]
      rw [hks]; ring
    have hsum := (hx' t ht).fun_add ((hx t ht).const_mul (2 * k))
    refine (hsum.congr heq (heq t ht)).congr_deriv ?_
    have hkt : f₂ (x t) = f₁ (x t) - 2 * k := by linarith [hk (x t) ⟨t, ht, rfl⟩]
    rw [hkt]; ring
  exact ⟨forward ϕ₁ ϕ₂ c₁ hdiff,
    forward ϕ₂ ϕ₁ (-c₁) (fun y hy ↦ by linarith [hdiff y hy])⟩

/-- Global commutativity of `IsFactoredOrderTwo` when `ϕ₂ - ϕ₁ = -2 * c₁` along `Set.range x`. -/
theorem isFactoredOrderTwo_comm_of_diff_const {ϕ₁ ϕ₂ : ℝ → ℝ} {c₁ : ℝ} {x : ℝ → ℝ}
    (hdiff : ∀ y ∈ Set.range x, ϕ₂ y - ϕ₁ y = -2 * c₁) :
    IsFactoredOrderTwo ϕ₁ ϕ₂ x ↔ IsFactoredOrderTwo ϕ₂ ϕ₁ x := by
  rw [← isFactoredOrderTwoOn_univ_iff, ← isFactoredOrderTwoOn_univ_iff]
  exact isFactoredOrderTwoOn_comm_of_diff_const
    (fun y hy ↦ hdiff y (Set.image_univ (f := x) ▸ hy))

end CommutativityCriterion

/-! ### 3. Field-Method PDE, Bernoulli Ansatz, and Particular Solutions -/

section FieldMethodAndAnsatz

/-- Recovering the `x`-partial derivative of `Φ` from its total Fréchet derivative on `ℝ × ℝ`. -/
theorem hasDerivAt_partial_x_of_hasFDerivAt {Φ Φ_x Φ_t : ℝ → ℝ → ℝ} {y t : ℝ}
    (hΦ : HasFDerivAt (Function.uncurry Φ)
      (Φ_x y t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Φ_t y t • ContinuousLinearMap.snd ℝ ℝ ℝ) (y, t)) :
    HasDerivAt (fun z ↦ Φ z t) (Φ_x y t) y := by
  have hline : HasDerivAt (fun z : ℝ ↦ (z, t)) (1, 0) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
  simpa [Function.comp_def] using hΦ.comp_hasDerivAt y hline

/-- Recovering the `t`-partial derivative of `Φ` from its total Fréchet derivative on `ℝ × ℝ`. -/
theorem hasDerivAt_partial_t_of_hasFDerivAt {Φ Φ_x Φ_t : ℝ → ℝ → ℝ} {y t : ℝ}
    (hΦ : HasFDerivAt (Function.uncurry Φ)
      (Φ_x y t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Φ_t y t • ContinuousLinearMap.snd ℝ ℝ ℝ) (y, t)) :
    HasDerivAt (fun s ↦ Φ y s) (Φ_t y t) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ (y, s)) (0, 1) t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  simpa [Function.comp_def] using hΦ.comp_hasDerivAt t hline

/-- **Field-method PDE reduction** (`eq6`): if `x' = Φ(x, t) + x * ϕ₁(x)` within `S` and `Φ`
satisfies the quasi-linear PDE $\Phi_t + \Phi_x (\Phi + x\phi_1) = \phi_2 \Phi$ along `(x t, t)`
with joint Fréchet derivative `(Φ_x, Φ_t)`, then `x` solves `[D - ϕ₂(x)][D - ϕ₁(x)]x = 0` on `S`.
-/
theorem isFactoredOrderTwoOn_of_field_pde {ϕ₁ ϕ₂ : ℝ → ℝ} {Φ Φ_x Φ_t : ℝ → ℝ → ℝ}
    {S : Set ℝ} {x : ℝ → ℝ}
    (hx : ∀ t ∈ S, HasDerivWithinAt x (Φ (x t) t + x t * ϕ₁ (x t)) S t)
    (hΦ : ∀ t ∈ S, HasFDerivAt (Function.uncurry Φ)
      (Φ_x (x t) t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Φ_t (x t) t • ContinuousLinearMap.snd ℝ ℝ ℝ) (x t, t))
    (hpde : ∀ t ∈ S,
      Φ_t (x t) t + Φ_x (x t) t * (Φ (x t) t + x t * ϕ₁ (x t)) = ϕ₂ (x t) * Φ (x t) t) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x := by
  rw [isFactoredOrderTwoOn_iff]
  refine ⟨fun s ↦ Φ (x s) s + x s * ϕ₁ (x s), hx, fun t ht ↦ ?_⟩
  have hpair : HasDerivWithinAt (fun s ↦ (x s, s)) (Φ (x t) t + x t * ϕ₁ (x t), 1) S t :=
    (hx t ht).prodMk (hasDerivWithinAt_id t S)
  have hcomp : HasDerivWithinAt (fun s ↦ Φ (x s) s)
      (Φ_x (x t) t * (Φ (x t) t + x t * ϕ₁ (x t)) + Φ_t (x t) t) S t := by
    simpa [Function.comp_def, smul_eq_mul, mul_one] using
      (hΦ t ht).comp_hasDerivWithinAt (f := fun s ↦ (x s, s)) t hpair
  refine (hcomp.congr (fun s _ ↦ by ring) (by ring)).congr_deriv ?_
  calc
    Φ_x (x t) t * (Φ (x t) t + x t * ϕ₁ (x t)) + Φ_t (x t) t
        = Φ_t (x t) t + Φ_x (x t) t * (Φ (x t) t + x t * ϕ₁ (x t)) := add_comm _ _
    _ = ϕ₂ (x t) * Φ (x t) t := hpde t ht
    _ = ϕ₂ (x t) * (Φ (x t) t + x t * ϕ₁ (x t) - ϕ₁ (x t) * x t) := by ring

/-- Joint Fréchet derivative of the separable ansatz `Φ(y, t) = y * ζ(t)` when
`HasDerivAt ζ (ζ' t) t`. -/
theorem hasFDerivAt_fieldAnsatz {ζ ζ' : ℝ → ℝ} {y t : ℝ} (hζ : HasDerivAt ζ (ζ' t) t) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * ζ p.2)
      (ζ t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (y * ζ' t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (y, t) := by
  have hcomp := hζ.hasFDerivAt.comp (y, t)
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (y, t))
  refine (hasFDerivAt_fst.fun_mul hcomp).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p ↦ ?_
  simp [smul_eq_mul]
  ring

/-- Algebraic PDE residual identity for the separable Bernoulli ansatz `Φ(y, t) = y * ζ(t)`
(`eq7`): the field-method PDE residual equals `y * (ζ'(t) + ζ(t)^2 - (ϕ₂(y) - ϕ₁(y)) * ζ(t))`. -/
theorem field_ansatz_bernoulli_residual (ϕ₁ ϕ₂ ζ ζ' : ℝ → ℝ) (y t : ℝ) :
    let Φ : ℝ → ℝ → ℝ := fun u s ↦ u * ζ s
    let Φ_x : ℝ → ℝ → ℝ := fun _ s ↦ ζ s
    let Φ_t : ℝ → ℝ → ℝ := fun u s ↦ u * ζ' s
    Φ_t y t + Φ_x y t * (Φ y t + y * ϕ₁ y) - ϕ₂ y * Φ y t =
      y * (ζ' t + ζ t ^ 2 - (ϕ₂ y - ϕ₁ y) * ζ t) := by
  dsimp only
  ring

/-- **General Bernoulli-ansatz reduction** (`eq7` + `eq10`): if `ζ` solves
`ζ'(t) = (ϕ₂(x t) - ϕ₁(x t)) * ζ(t) - ζ(t)^2` within `S` and `x` solves `[D - ϕ₁(x)]x = x * ζ`
within `S`, then `x` solves `[D - ϕ₂(x)][D - ϕ₁(x)]x = 0` on `S`. -/
theorem isFactoredOrderTwoOn_of_bernoulli_ansatz {ϕ₁ ϕ₂ ζ : ℝ → ℝ} {S : Set ℝ} {x : ℝ → ℝ}
    (hζ : ∀ t ∈ S, HasDerivWithinAt ζ ((ϕ₂ (x t) - ϕ₁ (x t)) * ζ t - ζ t ^ 2) S t)
    (hx : ∀ t ∈ S, HasDerivWithinAt x ((ϕ₁ (x t) + ζ t) * x t) S t) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x := by
  rw [isFactoredOrderTwoOn_iff]
  refine ⟨fun s ↦ (ϕ₁ (x s) + ζ s) * x s, hx, fun t ht ↦ ?_⟩
  refine (((hζ t ht).fun_mul (hx t ht)).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
  · ring
  · ring
  · ring

/-- **Commutative Riccati-to-factorization solution bridge** (`eq8`, `eq10`): when
`ϕ₂ - ϕ₁ = -2 * c₁` along `x '' S`, any solution `ζ` on `S` of
`ζ'(t) + ζ(t)^2 + 2 * c₁ * ζ(t) = 0` paired with a solution `x` of the first-order ODE
$\dot{x} - \phi_1(x) x = \zeta(t) x$ yields a solution of $[D - \phi_2(x)][D - \phi_1(x)]x = 0$
on `S`. -/
theorem isFactoredOrderTwoOn_of_zeta_sol {ϕ₁ ϕ₂ ζ : ℝ → ℝ} {c₁ : ℝ}
    {S : Set ℝ} {x : ℝ → ℝ}
    (hdiff : ∀ y ∈ x '' S, ϕ₂ y - ϕ₁ y = -2 * c₁)
    (hζ : ODE.IsRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ -(2 * c₁)) (fun _ ↦ -1) ζ S)
    (hx : ∀ t ∈ S, HasDerivWithinAt x ((ϕ₁ (x t) + ζ t) * x t) S t) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x := by
  rw [ODE.isRiccatiSolOn_iff] at hζ
  refine isFactoredOrderTwoOn_of_bernoulli_ansatz (fun t ht ↦ ?_) hx
  refine (hζ t ht).congr_deriv ?_
  rw [hdiff (x t) ⟨t, ht, rfl⟩]
  ring

/-- Global commutative Riccati-to-factorization bridge on `ℝ`. -/
theorem isFactoredOrderTwo_of_zeta_sol {ϕ₁ ϕ₂ ζ : ℝ → ℝ} {c₁ : ℝ} {x : ℝ → ℝ}
    (hdiff : ∀ y ∈ Set.range x, ϕ₂ y - ϕ₁ y = -2 * c₁)
    (hζ : ODE.IsRiccatiSol (fun _ ↦ 0) (fun _ ↦ -(2 * c₁)) (fun _ ↦ -1) ζ)
    (hx : ∀ t : ℝ, HasDerivAt x ((ϕ₁ (x t) + ζ t) * x t) t) :
    IsFactoredOrderTwo ϕ₁ ϕ₂ x := by
  rw [← isFactoredOrderTwoOn_univ_iff]
  rw [← ODE.isRiccatiSolOn_univ] at hζ
  exact isFactoredOrderTwoOn_of_zeta_sol
    (fun y hy ↦ hdiff y (Set.image_univ (f := x) ▸ hy))
    hζ (fun t _ ↦ (hx t).hasDerivWithinAt)

/-- First particular constant solution $\zeta_{p1} \equiv 0$ of $\zeta' + \zeta^2 + 2c_1\zeta = 0$.
-/
theorem isRiccatiSol_zeta_zero (c₁ : ℝ) :
    ODE.IsRiccatiSol (fun _ ↦ 0) (fun _ ↦ -(2 * c₁)) (fun _ ↦ -1) (fun _ ↦ 0) := by
  rw [ODE.isRiccatiSol_iff]
  exact fun t ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)

/-- Second particular constant solution $\zeta_{p2} \equiv -2c_1$ of
$\zeta' + \zeta^2 + 2c_1\zeta = 0$. -/
theorem isRiccatiSol_zeta_neg_two_mul (c₁ : ℝ) :
    ODE.IsRiccatiSol (fun _ ↦ 0) (fun _ ↦ -(2 * c₁)) (fun _ ↦ -1) (fun _ ↦ -2 * c₁) := by
  rw [ODE.isRiccatiSol_iff]
  exact fun t ↦ (hasDerivAt_const t (-2 * c₁)).congr_deriv (by ring)

/-- Particular solution from `[D - ϕ₁(x)] x = 0` (`ζ_{p1} = 0`): holds unconditionally for any
`ϕ₂`. -/
theorem isFactoredOrderTwoOn_of_firstOrder_left {ϕ₁ ϕ₂ : ℝ → ℝ} {S : Set ℝ} {x : ℝ → ℝ}
    (hx : ∀ t ∈ S, HasDerivWithinAt x (ϕ₁ (x t) * x t) S t) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x := by
  rw [isFactoredOrderTwoOn_iff]
  refine ⟨fun s ↦ ϕ₁ (x s) * x s, hx, fun t _ ↦ ?_⟩
  exact (hasDerivWithinAt_const t S (0 : ℝ)).congr (fun s _ ↦ by ring) (by ring)
    |>.congr_deriv (by ring)

/-- Particular solution from `[D - ϕ₂(x)] x = 0` (`ζ_{p2} = -2 * c₁`) under the commutativity
condition `ϕ₂ - ϕ₁ = -2 * c₁` along `x '' S`. -/
theorem isFactoredOrderTwoOn_of_firstOrder_right {ϕ₁ ϕ₂ : ℝ → ℝ} {c₁ : ℝ}
    {S : Set ℝ} {x : ℝ → ℝ}
    (hdiff : ∀ y ∈ x '' S, ϕ₂ y - ϕ₁ y = -2 * c₁)
    (hx : ∀ t ∈ S, HasDerivWithinAt x (ϕ₂ (x t) * x t) S t) :
    IsFactoredOrderTwoOn ϕ₁ ϕ₂ S x := by
  refine isFactoredOrderTwoOn_of_zeta_sol hdiff
    ((isRiccatiSol_zeta_neg_two_mul c₁).isRiccatiSolOn S) fun t ht ↦ ?_
  refine (hx t ht).congr_deriv ?_
  rw [show ϕ₂ (x t) = ϕ₁ (x t) + -2 * c₁ by linarith [hdiff (x t) ⟨t, ht, rfl⟩]]

end FieldMethodAndAnsatz

/-! ### 4. General Commutative Parameterization, Extended Bridge, and Witnesses -/

section GeneralParameterization

/-- **General commutative parameterization equivalence** (`eq11`, `eq11a`):
$[D - \varphi_1(x) + b_1][D - \varphi_1(x) - a_1]x = 0$ on `S` is equivalent to the Liénard
equation $\ddot{x} - \dot{x}(2\varphi_1(x) + x\varphi_1'(x) + a_1 - b_1) +
x(\varphi_1(x)^2 + (a_1 - b_1)\varphi_1(x) - a_1 b_1) = 0$. -/
theorem isFactoredOrderTwoOn_general_comm_iff_isLienardSolOn {φ₁ φ₁' : ℝ → ℝ} {a₁ b₁ : ℝ}
    {S : Set ℝ} {x : ℝ → ℝ} (hφ₁ : ∀ t ∈ S, HasDerivAt φ₁ (φ₁' (x t)) (x t)) :
    IsFactoredOrderTwoOn (fun y ↦ φ₁ y + a₁) (fun y ↦ φ₁ y - b₁) S x ↔
      ODE.IsLienardSolOn (fun y ↦ -(2 * φ₁ y + y * φ₁' y + a₁ - b₁))
        (fun y ↦ y * (φ₁ y ^ 2 + (a₁ - b₁) * φ₁ y - a₁ * b₁)) S x :=
  isFactoredOrderTwoOn_iff_isLienardSolOn
    (fun t ht ↦ ((hφ₁ t ht).add_const a₁).congr_deriv rfl)
    (fun y _ ↦ ⟨by ring, by ring⟩)

/-- Global version of the general commutative parameterization equivalence (`eq11a`) on `ℝ`. -/
theorem isFactoredOrderTwo_general_comm_iff_isLienardSol {φ₁ φ₁' : ℝ → ℝ} {a₁ b₁ : ℝ}
    {x : ℝ → ℝ} (hφ₁ : ∀ t : ℝ, HasDerivAt φ₁ (φ₁' (x t)) (x t)) :
    IsFactoredOrderTwo (fun y ↦ φ₁ y + a₁) (fun y ↦ φ₁ y - b₁) x ↔
      ODE.IsLienardSol (fun y ↦ -(2 * φ₁ y + y * φ₁' y + a₁ - b₁))
        (fun y ↦ y * (φ₁ y ^ 2 + (a₁ - b₁) * φ₁ y - a₁ * b₁)) x := by
  rw [← isFactoredOrderTwoOn_univ_iff, ← ODE.isLienardSolOn_univ_iff]
  exact isFactoredOrderTwoOn_general_comm_iff_isLienardSolOn fun t _ ↦ hφ₁ t

/-- Commutativity of the general parameterization `[D - φ₁(x) + b₁][D - φ₁(x) - a₁] x = 0`
(where `2 * c₁ = a₁ + b₁`). -/
theorem isFactoredOrderTwoOn_general_comm_swap (φ₁ : ℝ → ℝ) (a₁ b₁ : ℝ) (S : Set ℝ)
    (x : ℝ → ℝ) :
    IsFactoredOrderTwoOn (fun y ↦ φ₁ y + a₁) (fun y ↦ φ₁ y - b₁) S x ↔
      IsFactoredOrderTwoOn (fun y ↦ φ₁ y - b₁) (fun y ↦ φ₁ y + a₁) S x :=
  isFactoredOrderTwoOn_comm_of_diff_const (c₁ := (a₁ + b₁) / 2) fun y _ ↦ by ring

/-- Bridge between the Section 3 extended commutative factored ODE (`C₀ = C₁ = C₂ = 0`) and
`IsFactoredOrderTwoOn` on `S`. -/
theorem isExtendedFactoredODEOn_zero_iff_isFactoredOrderTwoOn (φ₁ : ℝ → ℝ) (a₁ b₁ : ℝ)
    (S : Set ℝ) (x : ℝ → ℝ) :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ 0 0 0 S x ↔
      IsFactoredOrderTwoOn (fun y ↦ φ₁ y + a₁) (fun y ↦ φ₁ y - b₁) S x := by
  rw [isExtendedFactoredODEOn_iff, isFactoredOrderTwoOn_iff]
  simp only [zero_mul, zero_div, add_zero, true_or, true_and]

/-- Global bridge between `IsExtendedFactoredODE φ₁ a₁ b₁ 0 0 0 x` and `IsFactoredOrderTwo`. -/
theorem isExtendedFactoredODE_zero_iff_isFactoredOrderTwo (φ₁ : ℝ → ℝ) (a₁ b₁ : ℝ)
    (x : ℝ → ℝ) :
    IsExtendedFactoredODE φ₁ a₁ b₁ 0 0 0 x ↔
      IsFactoredOrderTwo (fun y ↦ φ₁ y + a₁) (fun y ↦ φ₁ y - b₁) x := by
  rw [← isExtendedFactoredODEOn_univ_iff, ← isFactoredOrderTwoOn_univ_iff]
  exact isExtendedFactoredODEOn_zero_iff_isFactoredOrderTwoOn φ₁ a₁ b₁ Set.univ x

/-- Global non-trivial witness: for `φ₁ y = y`, `a₁ = 0`, `b₁ = 1` (`c₁ = 1/2`),
`x(t) = (1 + exp t)⁻¹` lies strictly in `(0, 1)` everywhere on `ℝ` and solves both bracket orders
of `[D - (x - 1)][D - x] x = 0`, `IsExtendedFactoredODE id 0 1 0 0 0 x`, and the Liénard
equation `x'' + (1 - 3x) x' + x^3 - x^2 = 0`. -/
theorem witness_global_general_comm :
    let x : ℝ → ℝ := fun t ↦ (1 + Real.exp t)⁻¹
    (∀ t : ℝ, 0 < x t ∧ x t < 1) ∧
    IsFactoredOrderTwo (fun y ↦ y) (fun y ↦ y - 1) x ∧
    IsFactoredOrderTwo (fun y ↦ y - 1) (fun y ↦ y) x ∧
    IsExtendedFactoredODE id 0 1 0 0 0 x ∧
    ODE.IsLienardSol (fun y ↦ 1 - 3 * y) (fun y ↦ y ^ 3 - y ^ 2) x := by
  intro x
  have hden_pos : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t ↦ add_pos zero_lt_one (Real.exp_pos t)
  have hrange : ∀ t : ℝ, 0 < x t ∧ x t < 1 := fun t ↦ by
    refine ⟨inv_pos.mpr (hden_pos t), ?_⟩
    exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos t))
  have hx : ∀ t : ℝ, HasDerivAt x ((x t - 1) * x t) t := fun t ↦ by
    have hd : HasDerivAt x (-Real.exp t / (1 + Real.exp t) ^ 2) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_exp t)).fun_inv
        (hden_pos t).ne').congr_deriv ?_
      ring
    refine hd.congr_deriv ?_
    have hne : 1 + Real.exp t ≠ 0 := (hden_pos t).ne'
    dsimp only [x]
    field_simp [hne]
    ring
  have hfact : IsFactoredOrderTwo (fun y ↦ y) (fun y ↦ y - 1) x := by
    rw [← isFactoredOrderTwoOn_univ_iff]
    exact isFactoredOrderTwoOn_of_firstOrder_right (c₁ := 1 / 2)
      (fun y _ ↦ by ring) (fun t _ ↦ (hx t).hasDerivWithinAt)
  have hfact0 : IsFactoredOrderTwo (fun y ↦ id y + 0) (fun y ↦ id y - 1) x := by
    simpa only [id_eq, add_zero] using hfact
  have hswap : IsFactoredOrderTwo (fun y ↦ y - 1) (fun y ↦ y) x := by
    rw [← isFactoredOrderTwoOn_univ_iff]
    have h1 := (isFactoredOrderTwoOn_general_comm_swap id 0 1 Set.univ x).mp
      ((isFactoredOrderTwoOn_univ_iff _ _ _).mpr hfact0)
    simpa only [id_eq, add_zero] using h1
  have hext : IsExtendedFactoredODE id 0 1 0 0 0 x :=
    (isExtendedFactoredODE_zero_iff_isFactoredOrderTwo id 0 1 x).mpr hfact0
  have hlien : ODE.IsLienardSol (fun y ↦ 1 - 3 * y) (fun y ↦ y ^ 3 - y ^ 2) x := by
    have hiff := isFactoredOrderTwo_general_comm_iff_isLienardSol (φ₁ := id) (φ₁' := fun _ ↦ 1)
      (a₁ := 0) (b₁ := 1) (fun t ↦ hasDerivAt_id (x t))
    have hlien' : ODE.IsLienardSol (fun y ↦ -(2 * y + y * 1 + 0 - 1))
        (fun y ↦ y * (y ^ 2 + (0 - 1) * y - 0 * 1)) x :=
      hiff.mp hfact0
    have heqG : (fun y : ℝ ↦ -(2 * y + y * 1 + 0 - 1)) = fun y ↦ 1 - 3 * y := by
      ext y; ring
    have heqF : (fun y : ℝ ↦ y * (y ^ 2 + (0 - 1) * y - 0 * 1)) = fun y ↦ y ^ 3 - y ^ 2 := by
      ext y; ring
    rwa [heqG, heqF] at hlien'
  exact ⟨hrange, hfact, hswap, hext, hlien⟩

/-- Non-constant Bernoulli-ansatz witness on `Set.Ioi (0 : ℝ)`: for `φ₁ y = -y`, `a₁ = 0`,
`b₁ = 0`, the non-constant Riccati solution `ζ(t) = t⁻¹` produces
`x(t) = 2 * t / (t ^ 2 + 1)`, for which the first factor `[D + x] x = 2 / (t ^ 2 + 1) ≠ 0`,
yet `x` solves `[D + x][D + x] x = 0`, `IsExtendedFactoredODEOn`, and the Liénard equation
`x'' + 3 x x' + x^3 = 0` on `(0, ∞)`. -/
theorem witness_bernoulli_ansatz_Ioi :
    let ζ : ℝ → ℝ := fun t ↦ t⁻¹
    let x : ℝ → ℝ := fun t ↦ 2 * t / (t ^ 2 + 1)
    let x' : ℝ → ℝ := fun t ↦ 2 * (1 - t ^ 2) / (t ^ 2 + 1) ^ 2
    ODE.IsRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ -1) ζ (Set.Ioi 0) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ),
      x t ≠ 0 ∧ HasDerivWithinAt x (x' t) (Set.Ioi 0) t ∧ x' t - (-x t) * x t ≠ 0) ∧
    IsFactoredOrderTwoOn (fun y ↦ -y) (fun y ↦ -y) (Set.Ioi 0) x ∧
    IsExtendedFactoredODEOn (fun y ↦ -y) 0 0 0 0 0 (Set.Ioi 0) x ∧
    ODE.IsLienardSolOn (fun y ↦ 3 * y) (fun y ↦ y ^ 3) (Set.Ioi 0) x := by
  intro ζ x x'
  have hζ : ODE.IsRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ -1) ζ (Set.Ioi 0) := by
    rw [ODE.isRiccatiSolOn_iff]
    intro t (ht : 0 < t)
    refine ((hasDerivAt_inv ht.ne').hasDerivWithinAt).congr_deriv ?_
    ring
  have hdx : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt x (x' t) (Set.Ioi 0) t := by
    intro t (ht : 0 < t)
    have hden : t ^ 2 + 1 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hden_d : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
    refine (hnum.fun_div hden_d hden).hasDerivWithinAt.congr_deriv ?_
    dsimp only [x']
    ring
  have hnondeg : ∀ t ∈ Set.Ioi (0 : ℝ),
      x t ≠ 0 ∧ HasDerivWithinAt x (x' t) (Set.Ioi 0) t ∧ x' t - (-x t) * x t ≠ 0 := by
    intro t (ht : 0 < t)
    have hden : t ^ 2 + 1 ≠ 0 := by positivity
    refine ⟨div_ne_zero (mul_ne_zero two_ne_zero ht.ne') hden, hdx t ht, ?_⟩
    have hid : x' t - (-x t) * x t = 2 / (t ^ 2 + 1) := by
      dsimp only [x, x']
      field_simp [hden]
      ring
    rw [hid]
    exact div_ne_zero two_ne_zero hden
  have hx : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt x ((-x t + ζ t) * x t) (Set.Ioi 0) t := by
    intro t (ht : 0 < t)
    have hden : t ^ 2 + 1 ≠ 0 := by positivity
    refine (hdx t ht).congr_deriv ?_
    dsimp only [x, x', ζ]
    field_simp [ht.ne', hden]
    ring
  have hfact : IsFactoredOrderTwoOn (fun y ↦ -y) (fun y ↦ -y) (Set.Ioi 0) x :=
    isFactoredOrderTwoOn_of_zeta_sol (c₁ := 0) (fun y _ ↦ by ring)
      (by simpa only [mul_zero, neg_zero] using hζ) hx
  have hfact0 : IsFactoredOrderTwoOn (fun y ↦ -y + 0) (fun y ↦ -y - 0) (Set.Ioi 0) x := by
    simpa only [add_zero, sub_zero] using hfact
  have hext : IsExtendedFactoredODEOn (fun y ↦ -y) 0 0 0 0 0 (Set.Ioi 0) x :=
    (isExtendedFactoredODEOn_zero_iff_isFactoredOrderTwoOn
      (fun y ↦ -y) 0 0 (Set.Ioi 0) x).mpr hfact0
  have hlien : ODE.IsLienardSolOn (fun y ↦ 3 * y) (fun y ↦ y ^ 3) (Set.Ioi 0) x := by
    have hiff := isFactoredOrderTwoOn_general_comm_iff_isLienardSolOn (φ₁ := fun y ↦ -y)
      (φ₁' := fun _ ↦ -1) (a₁ := 0) (b₁ := 0) (S := Set.Ioi 0) (x := x)
      fun t _ ↦ (hasDerivAt_id (x t)).neg
    have hlien' := hiff.mp hfact0
    have heqG : (fun y : ℝ ↦ -(2 * -y + y * -1 + 0 - 0)) = fun y ↦ 3 * y := by
      ext y; ring
    have heqF : (fun y : ℝ ↦ y * ((-y) ^ 2 + (0 - 0) * -y - 0 * 0)) = fun y ↦ y ^ 3 := by
      ext y; ring
    rwa [heqG, heqF] at hlien'
  exact ⟨hζ, hnondeg, hfact, hext, hlien⟩

end GeneralParameterization

end Papers.arxiv_2609_06932
