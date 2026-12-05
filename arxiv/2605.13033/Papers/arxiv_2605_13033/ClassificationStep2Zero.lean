module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13033.ClassificationStep1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Separable Critical Points of the Dirichlet Energy: Section 4 (`m = 0`)

Reduction of Eq. `\eqref{eq4}` to the separation-of-variables ODE `\eqref{mm}` and complete
analysis of the case `m = 0`, formalized under standard Lean axioms from Section 4 (Subsection
4.1) of Rafael López, *"Separable surfaces that are critical points of the Dirichlet energy"*
(`arXiv:2605.13033`).

## Main declarations
- `Papers.arxiv_2605_13033.eq_mm_of_planeSectionZero`: separation constant `m` in
  Eq. `\eqref{mm}` when `X'' ≠ 0` and `Y'' ≠ 0`.
- `Papers.arxiv_2605_13033.exists_cubic_of_deriv4_eq_zero`,
  `Papers.arxiv_2605_13033.cubic_coeff_ne_zero_of_deriv2_ne_zero`: integration of `X'''' = 0` to
  cubics on open intervals and non-vanishing of `a₁ ^ 2 + a₂ ^ 2` when `X'' ≠ 0`.
- `Papers.arxiv_2605_13033.eq33_cubic_identity`,
  `Papers.arxiv_2605_13033.eq33_cubic_coeffs_zero_of_planeSectionZero`: algebraic form of Eq.
  `\eqref{eq33}` on cubics and vanishing of all five coefficients `A₂, B₂, A₁, B₁, A₀`.
- `Papers.arxiv_2605_13033.not_planeSectionZero_m_eq_zero_cubic`: impossibility of the genuine
  cubic subcase `a₁ = b₁ ≠ 0`.
- `Papers.arxiv_2605_13033.not_planeSectionZero_m_eq_zero_eq_quad`: impossibility of the
  same-sign quadratic subcase `a₁ = b₁ = 0, b₂ = a₂ ≠ 0`.
- `Papers.arxiv_2605_13033.classification_step2_m_eq_zero`: complete `m = 0` classification,
  isolating the opposite-sign quadratic branch (`b₂ = -a₂`, `\Lambda' = 0`,
  `a₃^2 - b₃^2 = 4 a₂ (a₄ + b₄)`).
- `Papers.arxiv_2605_13033.planeSectionZero_m_eq_zero_quad_witness`,
  `Papers.arxiv_2605_13033.exists_nondegenerate_m_eq_zero_quad_planeSection`: explicit
  non-degenerate witness for the `m = 0` quadratic branch (`cosh x + sin y - exp(-z) = 0`).

## Source correspondence
- `separable-harmonic-for-arxiv.tex`, Section 4, lines 344–396:
  Eq. `\eqref{mm}` and Subsection 4.1 ("Case `m = 0`").

## Formalization Notes
- In the formula for `A₀` in Subsection 4.1 (`arXiv:2605.13033`), the paper writes a stray
  `- b₄` inside `a₃ - b₃ - b₄`; the true identity from `\eqref{eq33}` is
  `A₀ = 4 (a₂^2 - b₂^2) - 6 (a₁ + b₁)(a₃ - b₃)`, independent of `a₄, b₄`.
- In Case 1 (`a₁ = 0`) of Subsection 4.1, the paper concludes `b₂ = ± a₂` and asserts that
  `\eqref{eq32}` yields `± 4 a₂ Z' = 0`, ruling out both signs. For `b₂ = -a₂`, however,
  `X'' + Y'' = 2 a₂ - 2 a₂ = 0`, so `\eqref{eq32}` vanishes identically. Instead, `\eqref{eq3}`
  and `\eqref{eq0}` give `\Lambda' = 0`, `a₃^2 - b₃^2 = 4 a₂ (a₄ + b₄)`, and
  `Z(w) = c₁ (-2 a₂ w + a₃ - b₃)^2` (`c₁ > 0`), realized by `cosh x + sin y - exp(-z) = 0`.
-/

public section

namespace Papers.arxiv_2605_13033

open Set Filter Topology
open scoped ContDiff

/-! ### Private calculus, polynomial, and ODE helpers -/

section Helpers

private lemma hasDerivAt_of_cd1 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  exact ((hf.differentiableOn hn0).differentiableAt (hs.mem_nhds hx)).hasDerivAt

private lemma hasDerivAt_of_cd4 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f s) {x : ℝ} (hx : x ∈ s) : HasDerivAt f (deriv f x) x :=
  hasDerivAt_of_cd1 hs (by norm_num) hf hx

private lemma deriv_eq_on_open {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (h : ∀ x ∈ s, f x = g x) {x : ℝ} (hx : x ∈ s) : deriv f x = deriv g x :=
  Filter.EventuallyEq.deriv_eq (eventually_of_mem (hs.mem_nhds hx) h)

private lemma exists_const_of_hasDerivAt_zero {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {g : ℝ → ℝ} (hg : ∀ x ∈ s, HasDerivAt g 0 x) : ∃ c : ℝ, ∀ x ∈ s, g x = c :=
  hs.exists_is_const_of_deriv_eq_zero hsc.convex.isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)

private lemma hasDerivAt_cubic (a₁ a₂ a₃ a₄ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a₁ * t ^ 3 + a₂ * t ^ 2 + a₃ * t + a₄)
      (3 * a₁ * x ^ 2 + 2 * a₂ * x + a₃) x := by
  have h3 : HasDerivAt (fun t : ℝ ↦ a₁ * t ^ 3) (a₁ * ((3 : ℕ) * x ^ 2 * 1)) x := by
    simpa using ((hasDerivAt_id x).pow 3).const_mul a₁
  have h2 : HasDerivAt (fun t : ℝ ↦ a₂ * t ^ 2) (a₂ * ((2 : ℕ) * x ^ 1 * 1)) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_mul a₂
  have h1 : HasDerivAt (fun t : ℝ ↦ a₃ * t) a₃ x := by
    simpa using (hasDerivAt_id x).const_mul a₃
  exact (((h3.add h2).add h1).add_const a₄).congr_deriv (by ring)

private lemma hasDerivAt_quad (c₂ c₁ c₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 2 + c₁ * t + c₀) (2 * c₂ * x + c₁) x := by
  have h2 : HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 2) (c₂ * ((2 : ℕ) * x ^ 1 * 1)) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_mul c₂
  have h1 : HasDerivAt (fun t : ℝ ↦ c₁ * t) c₁ x := by
    simpa using (hasDerivAt_id x).const_mul c₁
  exact ((h2.add h1).add_const c₀).congr_deriv (by ring)

private lemma hasDerivAt_affine (c₁ c₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₁ * t + c₀) c₁ x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c₁ * t) c₁ x := by
    simpa using (hasDerivAt_id x).const_mul c₁
  exact h1.add_const c₀

private lemma deriv_cubic_on_open {U : Set ℝ} (hU : IsOpen U) {X : ℝ → ℝ}
    {a₁ a₂ a₃ a₄ : ℝ} (hX : ∀ u ∈ U, X u = a₁ * u ^ 3 + a₂ * u ^ 2 + a₃ * u + a₄) :
    (∀ u ∈ U, deriv X u = 3 * a₁ * u ^ 2 + 2 * a₂ * u + a₃) ∧
    (∀ u ∈ U, deriv (deriv X) u = 6 * a₁ * u + 2 * a₂) ∧
    (∀ u ∈ U, deriv (deriv (deriv X)) u = 6 * a₁) := by
  have h1 : ∀ u ∈ U, deriv X u = 3 * a₁ * u ^ 2 + 2 * a₂ * u + a₃ := fun u hu ↦ by
    rw [deriv_eq_on_open hU hX hu]
    exact (hasDerivAt_cubic a₁ a₂ a₃ a₄ u).deriv
  have h2 : ∀ u ∈ U, deriv (deriv X) u = 6 * a₁ * u + 2 * a₂ := fun u hu ↦ by
    rw [deriv_eq_on_open hU h1 hu]
    exact ((hasDerivAt_quad (3 * a₁) (2 * a₂) a₃ u).deriv).trans (by ring)
  have h3 : ∀ u ∈ U, deriv (deriv (deriv X)) u = 6 * a₁ := fun u hu ↦ by
    rw [deriv_eq_on_open hU h2 hu]
    exact (hasDerivAt_affine (6 * a₁) (2 * a₂) u).deriv
  exact ⟨h1, h2, h3⟩

private lemma deriv_quad_on_open {U : Set ℝ} (hU : IsOpen U) {X : ℝ → ℝ}
    {a₂ a₃ a₄ : ℝ} (hX : ∀ u ∈ U, X u = a₂ * u ^ 2 + a₃ * u + a₄) :
    (∀ u ∈ U, deriv X u = 2 * a₂ * u + a₃) ∧
    (∀ u ∈ U, deriv (deriv X) u = 2 * a₂) ∧
    (∀ u ∈ U, deriv (deriv (deriv X)) u = 0) := by
  have hX' : ∀ u ∈ U, X u = 0 * u ^ 3 + a₂ * u ^ 2 + a₃ * u + a₄ := fun u hu ↦ by
    rw [hX u hu]; ring
  obtain ⟨h1, h2, h3⟩ := deriv_cubic_on_open hU hX'
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · simpa using h1 u hu
  · simpa using h2 u hu
  · simpa using h3 u hu

private lemma eq_zero_of_quad_eq_zero_on_open {U : Set ℝ} (hU : IsOpen U) (hUne : U.Nonempty)
    {c₀ c₁ c₂ : ℝ} (h : ∀ u ∈ U, c₀ + c₁ * u + c₂ * u ^ 2 = 0) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  obtain ⟨u₀, hu₀⟩ := hUne
  have h1 : ∀ u ∈ U, c₁ + 2 * c₂ * u = 0 := fun u hu ↦ by
    have hd := (hasDerivAt_quad c₂ c₁ c₀ u).deriv
    have hev : (fun t ↦ c₂ * t ^ 2 + c₁ * t + c₀) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (hU.mem_nhds hu) fun t ht ↦ by linarith [h t ht]
    rw [hev.deriv_eq, deriv_const'] at hd
    linarith
  have hd2 : HasDerivAt (fun u ↦ c₁ + 2 * c₂ * u) (2 * c₂) u₀ := by
    simpa [add_comm] using hasDerivAt_affine (2 * c₂) c₁ u₀
  have hc2_eq : 2 * c₂ = 0 := by
    have hconst : deriv (fun u ↦ c₁ + 2 * c₂ * u) u₀ = 0 := by
      rw [deriv_eq_on_open hU h1 hu₀, deriv_const']
    linarith [hd2.deriv]
  have hc2 : c₂ = 0 := by linarith
  have hc1 : c₁ = 0 := by have := h1 u₀ hu₀; rw [hc2] at this; linarith
  have hc0 : c₀ = 0 := by have := h u₀ hu₀; rw [hc1, hc2] at this; linarith
  exact ⟨hc2, hc1, hc0⟩

private lemma div_linear_sq_const_of_ode {W₁ : Set ℝ} (hW₁ : IsOpen W₁) (hW₁c : W₁.OrdConnected)
    (hW₁ne : W₁.Nonempty) {Z : ℝ → ℝ} (hZ : ContDiffOn ℝ 4 Z W₁)
    (hZpos : ∀ w ∈ W₁, 0 < Z w) {p q : ℝ} (hp : p ≠ 0)
    (hode : ∀ w ∈ W₁, -2 * p * Z w + (p * w + q) * deriv Z w = 0) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ w ∈ W₁, Z w = c₁ * (p * w + q) ^ 2 := by
  have hlin_ne : ∀ w ∈ W₁, p * w + q ≠ 0 := fun w hw hzw ↦ by
    have h0 := hode w hw
    rw [hzw, zero_mul, add_zero] at h0
    have hne : -2 * p * Z w ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp) (hZpos w hw).ne'
    exact hne h0
  obtain ⟨c₁, hc₁⟩ := exists_const_of_hasDerivAt_zero hW₁ hW₁c
    (g := fun w ↦ Z w / (p * w + q) ^ 2) fun w hw ↦ by
      have hlin_d : HasDerivAt (fun t ↦ (p * t + q) ^ 2) (2 * (p * w + q) * p) w :=
        ((hasDerivAt_quad (p ^ 2) (2 * p * q) (q ^ 2) w).congr_deriv
          (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
      have hZd := hasDerivAt_of_cd4 hW₁ hZ hw
      have hne_sq : (p * w + q) ^ 2 ≠ 0 := pow_ne_zero 2 (hlin_ne w hw)
      refine (hZd.div hlin_d hne_sq).congr_deriv ?_
      have h0 := hode w hw
      have hnum : deriv Z w * (p * w + q) ^ 2 - Z w * (2 * (p * w + q) * p) = 0 := by
        calc deriv Z w * (p * w + q) ^ 2 - Z w * (2 * (p * w + q) * p)
            = (p * w + q) * (-2 * p * Z w + (p * w + q) * deriv Z w) := by ring
          _ = 0 := by rw [h0, mul_zero]
      rw [hnum, zero_div]
  have hZ_eq : ∀ w ∈ W₁, Z w = c₁ * (p * w + q) ^ 2 := fun w hw ↦ by
    have hsq : (p * w + q) ^ 2 ≠ 0 := pow_ne_zero 2 (hlin_ne w hw)
    exact (div_eq_iff hsq).mp (hc₁ w hw)
  obtain ⟨w₀, hw₀⟩ := hW₁ne
  have hc₁pos : 0 < c₁ := by
    have hpos : 0 < c₁ * (p * w₀ + q) ^ 2 := hZ_eq w₀ hw₀ ▸ hZpos w₀ hw₀
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  exact ⟨c₁, hc₁pos, hZ_eq⟩

private lemma deriv_linear_sq_on_open {W₁ : Set ℝ} (hW₁ : IsOpen W₁) {Z : ℝ → ℝ}
    {c₁ p q : ℝ} (hZ : ∀ w ∈ W₁, Z w = c₁ * (p * w + q) ^ 2) :
    ∀ w ∈ W₁, deriv Z w = 2 * p * c₁ * (p * w + q) := fun w hw ↦ by
  rw [deriv_eq_on_open hW₁ hZ hw]
  have hd : HasDerivAt (fun t ↦ c₁ * (p * t + q) ^ 2) (2 * p * c₁ * (p * w + q)) w :=
    ((hasDerivAt_quad (c₁ * p ^ 2) (2 * c₁ * p * q) (c₁ * q ^ 2) w).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
  exact hd.deriv

private lemma sign_const_on_ordConnected {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) (hfne : ∀ x ∈ s, f x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ s, 0 < σ * f x := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, Or.inl rfl, fun _ h ↦ h.elim⟩
  have hpre : IsPreconnected s := hsc.convex.isPreconnected
  rcases lt_or_gt_of_ne (hfne x₀ hx₀) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun x hx ↦ ?_⟩
    have hlt : f x < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨c, hc, hc0⟩ := hpre.intermediate_value hx₀ hx hf ⟨hneg.le, hge⟩
      exact hfne c hc hc0
    linarith
  · refine ⟨1, Or.inl rfl, fun x hx ↦ ?_⟩
    have hgt : 0 < f x := by
      by_contra hle; push Not at hle
      obtain ⟨c, hc, hc0⟩ := hpre.intermediate_value hx hx₀ hf ⟨hle, hpos.le⟩
      exact hfne c hc hc0
    linarith

private lemma rpow_three_halves_sq {z : ℝ} (hz : 0 ≤ z) :
    (z ^ (3 / 2 : ℝ)) ^ 2 = z ^ 3 := by
  rw [← Real.rpow_natCast (z ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hz,
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma sq_rpow_three_halves_of_pos {M : ℝ} (hM : 0 < M) :
    (M ^ 2) ^ (3 / 2 : ℝ) = M ^ 3 := by
  rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le,
    show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

end Helpers

/-! ### Part 1: Eq. (mm) and polynomial ODE integration (`X'''' = 0`) -/

section SeparationEqMM

/-- **Separation equation `\eqref{mm}`**: under `PlaneSectionZero`, if `U, V` are nonempty and
`X'' ≠ 0` on `U`, `Y'' ≠ 0` on `V`, then Eq. `\eqref{eq4}` implies there exists a separation
constant `m : ℝ` such that `X'''' = m X''` on `U` and `Y'''' = m Y''` on `V`. -/
theorem eq_mm_of_planeSectionZero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hX'' : ∀ u ∈ U, deriv (deriv X) u ≠ 0) (hY'' : ∀ v ∈ V, deriv (deriv Y) v ≠ 0) :
    ∃ m : ℝ,
      (∀ u ∈ U, deriv (deriv (deriv (deriv X))) u = m * deriv (deriv X) u) ∧
      (∀ v ∈ V, deriv (deriv (deriv (deriv Y))) v = m * deriv (deriv Y) v) := by
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨v₀, hv₀⟩ := hVne
  let m : ℝ := deriv (deriv (deriv (deriv X))) u₀ / deriv (deriv X) u₀
  have hmX : deriv (deriv (deriv (deriv X))) u₀ = m * deriv (deriv X) u₀ :=
    (div_mul_cancel₀ _ (hX'' u₀ hu₀)).symm
  have hY : ∀ v ∈ V, deriv (deriv (deriv (deriv Y))) v = m * deriv (deriv Y) v := fun v hv ↦ by
    have he4 := eq4_of_planeSectionZero h hu₀ hv
    have hmul : deriv (deriv (deriv (deriv Y))) v * deriv (deriv X) u₀ =
        (m * deriv (deriv Y) v) * deriv (deriv X) u₀ := by
      calc deriv (deriv (deriv (deriv Y))) v * deriv (deriv X) u₀
          = deriv (deriv (deriv (deriv X))) u₀ * deriv (deriv Y) v := by linarith
        _ = (m * deriv (deriv X) u₀) * deriv (deriv Y) v := by rw [hmX]
        _ = (m * deriv (deriv Y) v) * deriv (deriv X) u₀ := by ring
    exact mul_right_cancel₀ (hX'' u₀ hu₀) hmul
  have hX : ∀ u ∈ U, deriv (deriv (deriv (deriv X))) u = m * deriv (deriv X) u := fun u hu ↦ by
    have he4 := eq4_of_planeSectionZero h hu hv₀
    have hmY₀ := hY v₀ hv₀
    have hmul : deriv (deriv (deriv (deriv X))) u * deriv (deriv Y) v₀ =
        (m * deriv (deriv X) u) * deriv (deriv Y) v₀ := by
      calc deriv (deriv (deriv (deriv X))) u * deriv (deriv Y) v₀
          = deriv (deriv (deriv (deriv Y))) v₀ * deriv (deriv X) u := by linarith
        _ = (m * deriv (deriv Y) v₀) * deriv (deriv X) u := by rw [hmY₀]
        _ = (m * deriv (deriv X) u) * deriv (deriv Y) v₀ := by ring
    exact mul_right_cancel₀ (hY'' v₀ hv₀) hmul
  exact ⟨m, hX, hY⟩

/-- **Fourth-derivative ODE integration**: on an open interval `U`, any `C^4` function satisfying
`X'''' = 0` throughout `U` is a cubic polynomial `a₁ u³ + a₂ u² + a₃ u + a₄` on `U`. -/
theorem exists_cubic_of_deriv4_eq_zero {U : Set ℝ} (hU : IsOpen U) (hUc : U.OrdConnected)
    {X : ℝ → ℝ} (hX : ContDiffOn ℝ 4 X U)
    (hX4 : ∀ u ∈ U, deriv (deriv (deriv (deriv X))) u = 0) :
    ∃ a₁ a₂ a₃ a₄ : ℝ, ∀ u ∈ U, X u = a₁ * u ^ 3 + a₂ * u ^ 2 + a₃ * u + a₄ := by
  have hX' : ContDiffOn ℝ 3 (deriv X) U := hX.deriv_of_isOpen hU (m := 3) (by norm_num)
  have hX'' : ContDiffOn ℝ 2 (deriv (deriv X)) U :=
    hX'.deriv_of_isOpen hU (m := 2) (by norm_num)
  have hX''' : ContDiffOn ℝ 1 (deriv (deriv (deriv X))) U :=
    hX''.deriv_of_isOpen hU (m := 1) (by norm_num)
  obtain ⟨c₃, hc₃⟩ := exists_const_of_hasDerivAt_zero hU hUc
    (g := deriv (deriv (deriv X))) fun u hu ↦ by
      simpa [hX4 u hu] using hasDerivAt_of_cd1 hU le_rfl hX''' hu
  obtain ⟨c₂, hc₂⟩ := exists_const_of_hasDerivAt_zero hU hUc
    (g := fun u ↦ deriv (deriv X) u - c₃ * u) fun u hu ↦
      ((hasDerivAt_of_cd1 hU (by norm_num) hX'' hu).sub
        ((hasDerivAt_id u).const_mul c₃)).congr_deriv (by rw [hc₃ u hu]; ring)
  obtain ⟨c₁, hc₁⟩ := exists_const_of_hasDerivAt_zero hU hUc
    (g := fun u ↦ deriv X u - ((c₃ / 2) * u ^ 2 + c₂ * u)) fun u hu ↦ by
      have hX''u : deriv (deriv X) u = c₃ * u + c₂ := by linarith [hc₂ u hu]
      have hd_poly : HasDerivAt (fun t ↦ (c₃ / 2) * t ^ 2 + c₂ * t) (c₃ * u + c₂) u :=
        ((((hasDerivAt_id u).pow 2).const_mul (c₃ / 2)).add
          ((hasDerivAt_id u).const_mul c₂)).congr_deriv (by simp only [id_eq]; ring)
      exact ((hasDerivAt_of_cd1 hU (by norm_num) hX' hu).sub hd_poly).congr_deriv
        (by rw [hX''u]; ring)
  obtain ⟨c₀, hc₀⟩ := exists_const_of_hasDerivAt_zero hU hUc
    (g := fun u ↦ X u - ((c₃ / 6) * u ^ 3 + (c₂ / 2) * u ^ 2 + c₁ * u)) fun u hu ↦ by
      have hX'u : deriv X u = (c₃ / 2) * u ^ 2 + c₂ * u + c₁ := by linarith [hc₁ u hu]
      have hd_poly : HasDerivAt (fun t ↦ (c₃ / 6) * t ^ 3 + (c₂ / 2) * t ^ 2 + c₁ * t)
          ((c₃ / 2) * u ^ 2 + c₂ * u + c₁) u :=
        (((((hasDerivAt_id u).pow 3).const_mul (c₃ / 6)).add
          (((hasDerivAt_id u).pow 2).const_mul (c₂ / 2))).add
            ((hasDerivAt_id u).const_mul c₁)).congr_deriv (by simp only [id_eq]; ring)
      exact ((hasDerivAt_of_cd4 hU hX hu).sub hd_poly).congr_deriv (by rw [hX'u]; ring)
  exact ⟨c₃ / 6, c₂ / 2, c₁, c₀, fun u hu ↦ by linarith [hc₀ u hu]⟩

/-- If `X` agrees with a cubic `a₁ u³ + a₂ u² + a₃ u + a₄` on a nonempty open set `U` and
`X'' ≠ 0` on `U`, then `a₁ ^ 2 + a₂ ^ 2 ≠ 0`. -/
theorem cubic_coeff_ne_zero_of_deriv2_ne_zero {U : Set ℝ} (hU : IsOpen U) (hUne : U.Nonempty)
    {X : ℝ → ℝ} {a₁ a₂ a₃ a₄ : ℝ}
    (hX_eq : ∀ u ∈ U, X u = a₁ * u ^ 3 + a₂ * u ^ 2 + a₃ * u + a₄)
    (hX'' : ∀ u ∈ U, deriv (deriv X) u ≠ 0) :
    a₁ ^ 2 + a₂ ^ 2 ≠ 0 := by
  obtain ⟨u₀, hu₀⟩ := hUne
  have h2 := (deriv_cubic_on_open hU hX_eq).2.1 u₀ hu₀
  intro hsq
  have ha₁ : a₁ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
  have ha₂ : a₂ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
  exact hX'' u₀ hu₀ (by rw [h2, ha₁, ha₂]; ring)

end SeparationEqMM

/-! ### Part 2: Algebraic identity for Eq. (eq33) on cubics -/

section Eq33OnCubics

/-- **Algebraic form of Eq. `\eqref{eq33}` on cubic solutions**:
if `X(u) = a₁ u³ + a₂ u² + a₃ u + a₄` on open `U` and `Y(v) = b₁ v³ + b₂ v² + b₃ v + b₄` on open
`V`, then on `U × V`,
`(X''(u))² - (Y''(v))² - (X'(u) - Y'(v))(X'''(u) + Y'''(v)) = A₀ + A₁ u + B₁ v + A₂ u² + B₂ v²`,
where `A₂ = 18 a₁ (a₁ - b₁)`, `B₂ = 18 b₁ (a₁ - b₁)`, `A₁ = 12 a₂ (a₁ - b₁)`,
`B₁ = 12 b₂ (a₁ - b₁)`, and `A₀ = 4 (a₂² - b₂²) - 6 (a₁ + b₁)(a₃ - b₃)`. -/
theorem eq33_cubic_identity {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    {X Y : ℝ → ℝ} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (hX_eq : ∀ u ∈ U, X u = a₁ * u ^ 3 + a₂ * u ^ 2 + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = b₁ * v ^ 3 + b₂ * v ^ 2 + b₃ * v + b₄) :
    ∀ u ∈ U, ∀ v ∈ V,
      (deriv (deriv X) u) ^ 2 - (deriv (deriv Y) v) ^ 2 -
        (deriv X u - deriv Y v) * (deriv (deriv (deriv X)) u + deriv (deriv (deriv Y)) v) =
      (4 * (a₂ ^ 2 - b₂ ^ 2) - 6 * (a₁ + b₁) * (a₃ - b₃)) +
        (12 * a₂ * (a₁ - b₁)) * u + (12 * b₂ * (a₁ - b₁)) * v +
        (18 * a₁ * (a₁ - b₁)) * u ^ 2 + (18 * b₁ * (a₁ - b₁)) * v ^ 2 := by
  obtain ⟨hX', hX'', hX'''⟩ := deriv_cubic_on_open hU hX_eq
  obtain ⟨hY', hY'', hY'''⟩ := deriv_cubic_on_open hV hY_eq
  intro u hu v hv
  rw [hX' u hu, hX'' u hu, hX''' u hu, hY' v hv, hY'' v hv, hY''' v hv]
  ring

/-- **Coefficient vanishing for `\eqref{eq33}` on cubics**: under `PlaneSectionZero` on nonempty
open `U, V`, if `X` and `Y` are cubic polynomials on `U` and `V`, then all five coefficients
`A₂, B₂, A₁, B₁, A₀` vanish. -/
theorem eq33_cubic_coeffs_zero_of_planeSectionZero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (hX_eq : ∀ u ∈ U, X u = a₁ * u ^ 3 + a₂ * u ^ 2 + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = b₁ * v ^ 3 + b₂ * v ^ 2 + b₃ * v + b₄) :
    18 * a₁ * (a₁ - b₁) = 0 ∧ 18 * b₁ * (a₁ - b₁) = 0 ∧
    12 * a₂ * (a₁ - b₁) = 0 ∧ 12 * b₂ * (a₁ - b₁) = 0 ∧
    4 * (a₂ ^ 2 - b₂ ^ 2) - 6 * (a₁ + b₁) * (a₃ - b₃) = 0 := by
  have hP := h
  rw [planeSectionZero_iff] at h
  obtain ⟨hU, _, hV, _, _, _, _, _, _, _, _, _⟩ := h
  have hid := eq33_cubic_identity hU hV hX_eq hY_eq
  have hvan : ∀ u ∈ U, ∀ v ∈ V,
      (4 * (a₂ ^ 2 - b₂ ^ 2) - 6 * (a₁ + b₁) * (a₃ - b₃)) +
        (12 * a₂ * (a₁ - b₁)) * u + (12 * b₂ * (a₁ - b₁)) * v +
        (18 * a₁ * (a₁ - b₁)) * u ^ 2 + (18 * b₁ * (a₁ - b₁)) * v ^ 2 = 0 :=
    fun u hu v hv ↦ by linarith [hid u hu v hv, eq33_of_planeSectionZero hP hu hv]
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨v₀, hv₀⟩ := hVne
  have hquad_u : ∀ u ∈ U,
      ((4 * (a₂ ^ 2 - b₂ ^ 2) - 6 * (a₁ + b₁) * (a₃ - b₃)) +
        (12 * b₂ * (a₁ - b₁)) * v₀ + (18 * b₁ * (a₁ - b₁)) * v₀ ^ 2) +
      (12 * a₂ * (a₁ - b₁)) * u + (18 * a₁ * (a₁ - b₁)) * u ^ 2 = 0 :=
    fun u hu ↦ by linarith [hvan u hu v₀ hv₀]
  obtain ⟨hA₂, hA₁, -⟩ := eq_zero_of_quad_eq_zero_on_open hU ⟨u₀, hu₀⟩ hquad_u
  have hquad_v : ∀ v ∈ V,
      ((4 * (a₂ ^ 2 - b₂ ^ 2) - 6 * (a₁ + b₁) * (a₃ - b₃)) +
        (12 * a₂ * (a₁ - b₁)) * u₀ + (18 * a₁ * (a₁ - b₁)) * u₀ ^ 2) +
      (12 * b₂ * (a₁ - b₁)) * v + (18 * b₁ * (a₁ - b₁)) * v ^ 2 = 0 :=
    fun v hv ↦ by linarith [hvan u₀ hu₀ v hv]
  obtain ⟨hB₂, hB₁, hrest⟩ := eq_zero_of_quad_eq_zero_on_open hV ⟨v₀, hv₀⟩ hquad_v
  rw [hA₁, hA₂] at hrest
  exact ⟨hA₂, hB₂, hA₁, hB₁, by linarith⟩

end Eq33OnCubics

/-! ### Part 3: Section 4.1 (`m = 0`) subcases and complete classification -/

section CaseMZero

/-- **Impossibility of the genuine cubic `m = 0` branch (`a₁ = b₁ ≠ 0`)**:
Eq. `\eqref{eq32}` forces `Z(w) = c₁ (a₂ + b₂ - 3 a₁ w)²` (`c₁ > 0`) on `negSumSet U V`, and
substituting into `\eqref{eq0}` and squaring produces a degree-8 polynomial in `u` with leading
coefficient `81 a₁⁶ c₁² ≠ 0`, contradiction. -/
theorem not_planeSectionZero_m_eq_zero_cubic {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    {a₁ a₂ a₃ a₄ b₂ b₃ b₄ : ℝ} (ha₁ : a₁ ≠ 0)
    (hX_eq : ∀ u ∈ U, X u = a₁ * u ^ 3 + a₂ * u ^ 2 + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = a₁ * v ^ 3 + b₂ * v ^ 2 + b₃ * v + b₄) : False := by
  have hP := h
  rw [planeSectionZero_iff] at h
  obtain ⟨hU, hUc, hV, hVc, _, _, _, _, hZ, hZpos, hsum, heq0⟩ := h
  obtain ⟨hX', hX'', hX'''⟩ := deriv_cubic_on_open hU hX_eq
  obtain ⟨hY', hY'', hY'''⟩ := deriv_cubic_on_open hV hY_eq
  let W₁ : Set ℝ := negSumSet U V
  have hW₁ : IsOpen W₁ := isOpen_negSumSet hV
  have hW₁c : W₁.OrdConnected := ordConnected_negSumSet hUc hVc
  have hW₁ne : W₁.Nonempty := nonempty_negSumSet hUne hVne
  have hW₁sub : W₁ ⊆ W := negSumSet_subset hsum
  have hZ_ode : ∀ w ∈ W₁,
      -2 * (-3 * a₁) * Z w + ((-3 * a₁) * w + (a₂ + b₂)) * deriv Z w = 0 := by
    intro w hw
    rw [mem_negSumSet_iff] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    have he32 := eq32_of_planeSectionZero hP hu hv
    rw [hX'' u hu, hX''' u hu, hY'' v hv, hY''' v hv] at he32
    dsimp only at he32
    linarith
  obtain ⟨c₁, hc₁pos, hZ_eq⟩ := div_linear_sq_const_of_ode hW₁ hW₁c hW₁ne (hZ.mono hW₁sub)
    (fun w hw ↦ hZpos w (hW₁sub hw)) (mul_ne_zero (by norm_num) ha₁) hZ_ode
  have hZ'_eq := deriv_linear_sq_on_open hW₁ hZ_eq
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨v₀, hv₀⟩ := hVne
  let L : ℝ → ℝ := fun u ↦ 3 * a₁ * u + (a₂ + b₂ + 3 * a₁ * v₀)
  let P₁ : ℝ → ℝ := fun u ↦
    (3 * a₁ * u ^ 2 + 2 * a₂ * u + (a₃ + deriv Y v₀)) * (c₁ * L u ^ 2) +
      (a₁ * u ^ 3 + a₂ * u ^ 2 + a₃ * u + (a₄ + Y v₀)) * (-6 * a₁ * c₁ * L u)
  let Q : ℝ → ℝ := fun u ↦ P₁ u ^ 2 - Λ' ^ 2 * c₁ ^ 3 * L u ^ 6
  have hQ_van : ∀ u ∈ U, Q u = 0 := fun u hu ↦ by
    have hw : -u - v₀ ∈ W₁ := (mem_negSumSet_iff U V (-u - v₀)).mpr ⟨u, hu, v₀, hv₀, rfl⟩
    have hLw : (-3 * a₁) * (-u - v₀) + (a₂ + b₂) = L u := by dsimp [L]; ring
    have hZw : Z (-u - v₀) = c₁ * L u ^ 2 := by rw [hZ_eq (-u - v₀) hw, hLw]
    have hZ'w : deriv Z (-u - v₀) = -6 * a₁ * c₁ * L u := by
      rw [hZ'_eq (-u - v₀) hw, hLw]; ring
    have he0 := heq0 u hu v₀ hv₀
    rw [hX' u hu, hX_eq u hu, hZw, hZ'w] at he0
    have hP₁ : P₁ u = -Λ' * ((c₁ * L u ^ 2) ^ (3 / 2 : ℝ)) := by
      dsimp [P₁]
      linarith
    have hsq : P₁ u ^ 2 = Λ' ^ 2 * (c₁ * L u ^ 2) ^ 3 := by
      calc P₁ u ^ 2 = (-Λ' * ((c₁ * L u ^ 2) ^ (3 / 2 : ℝ))) ^ 2 := by rw [hP₁]
        _ = Λ' ^ 2 * ((c₁ * L u ^ 2) ^ (3 / 2 : ℝ)) ^ 2 := by ring
        _ = Λ' ^ 2 * (c₁ * L u ^ 2) ^ 3 := by
            rw [rpow_three_halves_sq (by positivity)]
    dsimp [Q]
    rw [hsq]
    ring
  have hL_an : AnalyticOnNhd ℝ L univ :=
    ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const)
  have hP₁_an : AnalyticOnNhd ℝ P₁ univ := by
    have h1 : AnalyticOnNhd ℝ (fun u ↦ 3 * a₁ * u ^ 2 + 2 * a₂ * u + (a₃ + deriv Y v₀)) univ :=
      (((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).add
        (analyticOnNhd_const.mul analyticOnNhd_id)).add analyticOnNhd_const)
    have h2 : AnalyticOnNhd ℝ (fun u ↦ c₁ * L u ^ 2) univ :=
      analyticOnNhd_const.mul (hL_an.pow 2)
    have h3 : AnalyticOnNhd ℝ (fun u ↦ a₁ * u ^ 3 + a₂ * u ^ 2 + a₃ * u + (a₄ + Y v₀)) univ :=
      ((((analyticOnNhd_const.mul (analyticOnNhd_id.pow 3)).add
        (analyticOnNhd_const.mul (analyticOnNhd_id.pow 2))).add
        (analyticOnNhd_const.mul analyticOnNhd_id)).add analyticOnNhd_const)
    have h4 : AnalyticOnNhd ℝ (fun u ↦ -6 * a₁ * c₁ * L u) univ :=
      analyticOnNhd_const.mul hL_an
    exact (h1.mul h2).add (h3.mul h4)
  have hQ_an : AnalyticOnNhd ℝ Q univ :=
    (hP₁_an.pow 2).sub ((analyticOnNhd_const.mul (hL_an.pow 6)))
  have hQ_zero : ∀ u : ℝ, Q u = 0 := fun u ↦
    hQ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ u₀)
      (eventually_of_mem (hU.mem_nhds hu₀) hQ_van) (mem_univ u)
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hL_lim : Tendsto (fun u : ℝ ↦ L u / u) atTop (𝓝 (3 * a₁)) := by
    have hlim : Tendsto (fun u : ℝ ↦ 3 * a₁ + (a₂ + b₂ + 3 * a₁ * v₀) * u⁻¹) atTop
        (𝓝 (3 * a₁ + (a₂ + b₂ + 3 * a₁ * v₀) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    rw [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp [L]; field_simp [hu.ne']
  have hP₁_lim : Tendsto (fun u : ℝ ↦ P₁ u / u ^ 4) atTop (𝓝 (9 * a₁ ^ 3 * c₁)) := by
    have hA : Tendsto (fun u : ℝ ↦ (3 * a₁ * u ^ 2 + 2 * a₂ * u + (a₃ + deriv Y v₀)) / u ^ 2)
        atTop (𝓝 (3 * a₁)) := by
      have hlim : Tendsto (fun u : ℝ ↦
          3 * a₁ + 2 * a₂ * u⁻¹ + (a₃ + deriv Y v₀) * (u⁻¹) ^ 2) atTop
          (𝓝 (3 * a₁ + 2 * a₂ * 0 + (a₃ + deriv Y v₀) * (0 : ℝ) ^ 2)) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
          (tendsto_const_nhds.mul (hinv.pow 2))
      rw [mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      field_simp [hu.ne']
    have hB : Tendsto (fun u : ℝ ↦ c₁ * L u ^ 2 / u ^ 2) atTop (𝓝 (c₁ * (3 * a₁) ^ 2)) := by
      have hlim : Tendsto (fun u : ℝ ↦ c₁ * (L u / u) ^ 2) atTop (𝓝 (c₁ * (3 * a₁) ^ 2)) :=
        tendsto_const_nhds.mul (hL_lim.pow 2)
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      field_simp [hu.ne']
    have hC : Tendsto (fun u : ℝ ↦ (a₁ * u ^ 3 + a₂ * u ^ 2 + a₃ * u + (a₄ + Y v₀)) / u ^ 3)
        atTop (𝓝 a₁) := by
      have hlim : Tendsto (fun u : ℝ ↦
          a₁ + a₂ * u⁻¹ + a₃ * (u⁻¹) ^ 2 + (a₄ + Y v₀) * (u⁻¹) ^ 3) atTop
          (𝓝 (a₁ + a₂ * 0 + a₃ * (0 : ℝ) ^ 2 + (a₄ + Y v₀) * (0 : ℝ) ^ 3)) :=
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
          (tendsto_const_nhds.mul (hinv.pow 2))).add (tendsto_const_nhds.mul (hinv.pow 3))
      rw [mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_pow (by norm_num),
        mul_zero, add_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      field_simp [hu.ne']
    have hD : Tendsto (fun u : ℝ ↦ -6 * a₁ * c₁ * L u / u) atTop
        (𝓝 (-6 * a₁ * c₁ * (3 * a₁))) := by
      have hlim : Tendsto (fun u : ℝ ↦ (-6 * a₁ * c₁) * (L u / u)) atTop
          (𝓝 (-6 * a₁ * c₁ * (3 * a₁))) := tendsto_const_nhds.mul hL_lim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      field_simp [hu.ne']
    have hcomb := (hA.mul hB).add (hC.mul hD)
    rw [show 3 * a₁ * (c₁ * (3 * a₁) ^ 2) + a₁ * (-6 * a₁ * c₁ * (3 * a₁)) =
      9 * a₁ ^ 3 * c₁ by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp [P₁]
    field_simp [hu.ne']
  have hQ_lim : Tendsto (fun u : ℝ ↦ Q u / u ^ 8) atTop (𝓝 (81 * a₁ ^ 6 * c₁ ^ 2)) := by
    have htail : Tendsto (fun u : ℝ ↦ Λ' ^ 2 * c₁ ^ 3 * (L u / u) ^ 6 * (u⁻¹) ^ 2) atTop
        (𝓝 (Λ' ^ 2 * c₁ ^ 3 * (3 * a₁) ^ 6 * (0 : ℝ) ^ 2)) :=
      ((tendsto_const_nhds.mul (hL_lim.pow 6)).mul (hinv.pow 2))
    rw [zero_pow two_ne_zero, mul_zero] at htail
    have hlim := (hP₁_lim.pow 2).sub htail
    rw [show (9 * a₁ ^ 3 * c₁) ^ 2 - 0 = 81 * a₁ ^ 6 * c₁ ^ 2 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp [Q]
    field_simp [hu.ne']
  have hQ_zero_lim : Tendsto (fun u : ℝ ↦ Q u / u ^ 8) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr fun u ↦ by rw [hQ_zero u, zero_div]
  have hlead : 81 * a₁ ^ 6 * c₁ ^ 2 = 0 := tendsto_nhds_unique hQ_lim hQ_zero_lim
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 ha₁))
    (pow_ne_zero 2 hc₁pos.ne') hlead

/-- **Impossibility of the same-sign quadratic `m = 0` branch (`a₁ = b₁ = 0`, `b₂ = a₂ ≠ 0`)**:
Eq. `\eqref{eq32}` gives `4 a₂ Z' = 0` on `negSumSet U V`, so `Z = c₁ > 0` is constant; Eq.
`\eqref{eq0}` then becomes `(2 a₂ u + a₃ + 2 a₂ v + b₃) c₁ + \Lambda' c₁^{3/2} = 0`, whose
`u`-derivative gives `2 a₂ c₁ = 0`, contradiction. -/
theorem not_planeSectionZero_m_eq_zero_eq_quad {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    {a₂ a₃ a₄ b₃ b₄ : ℝ} (ha₂ : a₂ ≠ 0)
    (hX_eq : ∀ u ∈ U, X u = a₂ * u ^ 2 + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = a₂ * v ^ 2 + b₃ * v + b₄) : False := by
  have hP := h
  rw [planeSectionZero_iff] at h
  obtain ⟨hU, hUc, hV, hVc, _, _, _, _, hZ, hZpos, hsum, heq0⟩ := h
  obtain ⟨hX', hX'', hX'''⟩ := deriv_quad_on_open hU hX_eq
  obtain ⟨_, hY'', hY'''⟩ := deriv_quad_on_open hV hY_eq
  let W₁ : Set ℝ := negSumSet U V
  have hW₁ : IsOpen W₁ := isOpen_negSumSet hV
  have hW₁c : W₁.OrdConnected := ordConnected_negSumSet hUc hVc
  have hW₁sub : W₁ ⊆ W := negSumSet_subset hsum
  have hZ'zero : ∀ w ∈ W₁, deriv Z w = 0 := by
    intro w hw
    rw [mem_negSumSet_iff] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    have he32 := eq32_of_planeSectionZero hP hu hv
    rw [hX'' u hu, hX''' u hu, hY'' v hv, hY''' v hv] at he32
    dsimp only at he32
    exact (mul_eq_zero.mp (by linarith : 4 * a₂ * deriv Z (-u - v) = 0)).resolve_left
      (mul_ne_zero (by norm_num) ha₂)
  obtain ⟨c₁, hc₁⟩ := exists_const_of_hasDerivAt_zero hW₁ hW₁c (g := Z) fun w hw ↦ by
    simpa [hZ'zero w hw] using hasDerivAt_of_cd4 hW₁ (hZ.mono hW₁sub) hw
  obtain ⟨w₀, hw₀⟩ := nonempty_negSumSet hUne hVne
  have hc₁pos : 0 < c₁ := hc₁ w₀ hw₀ ▸ hZpos w₀ (hW₁sub hw₀)
  obtain ⟨v₀, hv₀⟩ := hVne
  have haff : ∀ u ∈ U,
      ((a₃ + deriv Y v₀) * c₁ + Λ' * c₁ ^ (3 / 2 : ℝ)) + (2 * a₂ * c₁) * u + 0 * u ^ 2 = 0 :=
    fun u hu ↦ by
      have hw : -u - v₀ ∈ W₁ := (mem_negSumSet_iff U V (-u - v₀)).mpr ⟨u, hu, v₀, hv₀, rfl⟩
      have he0 := heq0 u hu v₀ hv₀
      rw [hX' u hu, hc₁ (-u - v₀) hw, hZ'zero (-u - v₀) hw] at he0
      linarith
  obtain ⟨-, hlin, -⟩ := eq_zero_of_quad_eq_zero_on_open hU hUne haff
  exact mul_ne_zero (mul_ne_zero two_ne_zero ha₂) hc₁pos.ne' hlin

/-- **Complete Section 4.1 (`m = 0`) classification**:
under `PlaneSectionZero U V W X Y Z Λ'` with `U, V` nonempty, `X'' ≠ 0` on `U`, `Y'' ≠ 0` on `V`,
and `X'''' = 0` on `U`, `Y'''' = 0` on `V`, both cubic branches and the same-sign quadratic branch
are impossible; necessarily `\Lambda' = 0` and there exist `a₂ ≠ 0`, `c₁ > 0`, and constants
`a₃, a₄, b₃, b₄` with `a₃² - b₃² = 4 a₂ (a₄ + b₄)` such that:
- `X(u) = a₂ u² + a₃ u + a₄` on `U`,
- `Y(v) = -a₂ v² + b₃ v + b₄` on `V`, and
- `Z(w) = c₁ (-2 a₂ w + a₃ - b₃)²` on `negSumSet U V`. -/
theorem classification_step2_m_eq_zero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hX'' : ∀ u ∈ U, deriv (deriv X) u ≠ 0) (hY'' : ∀ v ∈ V, deriv (deriv Y) v ≠ 0)
    (hX4 : ∀ u ∈ U, deriv (deriv (deriv (deriv X))) u = 0)
    (hY4 : ∀ v ∈ V, deriv (deriv (deriv (deriv Y))) v = 0) :
    Λ' = 0 ∧ ∃ a₂ a₃ a₄ b₃ b₄ c₁ : ℝ, a₂ ≠ 0 ∧ 0 < c₁ ∧
      a₃ ^ 2 - b₃ ^ 2 = 4 * a₂ * (a₄ + b₄) ∧
      (∀ u ∈ U, X u = a₂ * u ^ 2 + a₃ * u + a₄) ∧
      (∀ v ∈ V, Y v = -a₂ * v ^ 2 + b₃ * v + b₄) ∧
      (∀ w ∈ negSumSet U V, Z w = c₁ * (-2 * a₂ * w + a₃ - b₃) ^ 2) := by
  have hP := h
  rw [planeSectionZero_iff] at h
  obtain ⟨hU, hUc, hV, hVc, _, _, hX, hY, hZ, hZpos, hsum, heq0⟩ := h
  obtain ⟨a₁, a₂, a₃, a₄, hX_eq⟩ := exists_cubic_of_deriv4_eq_zero hU hUc hX hX4
  obtain ⟨b₁, b₂, b₃, b₄, hY_eq⟩ := exists_cubic_of_deriv4_eq_zero hV hVc hY hY4
  have ha_nz := cubic_coeff_ne_zero_of_deriv2_ne_zero hU hUne hX_eq hX''
  have hb_nz := cubic_coeff_ne_zero_of_deriv2_ne_zero hV hVne hY_eq hY''
  obtain ⟨hA₂, hB₂, -, -, hA₀⟩ :=
    eq33_cubic_coeffs_zero_of_planeSectionZero hP hUne hVne hX_eq hY_eq
  have ha₁b₁ : a₁ = b₁ := by
    by_contra hne
    have hdiff : a₁ - b₁ ≠ 0 := sub_ne_zero.mpr hne
    have ha₁0 : a₁ = 0 := (mul_eq_zero.mp hA₂).resolve_right hdiff |> fun hz ↦ by linarith
    have hb₁0 : b₁ = 0 := (mul_eq_zero.mp hB₂).resolve_right hdiff |> fun hz ↦ by linarith
    exact hne (ha₁0.trans hb₁0.symm)
  subst ha₁b₁
  have ha₁0 : a₁ = 0 := by
    by_contra ha₁ne
    exact not_planeSectionZero_m_eq_zero_cubic hP hUne hVne ha₁ne hX_eq hY_eq
  have hX_q : ∀ u ∈ U, X u = a₂ * u ^ 2 + a₃ * u + a₄ := fun u hu ↦ by
    rw [hX_eq u hu, ha₁0]; ring
  have hY_q : ∀ v ∈ V, Y v = b₂ * v ^ 2 + b₃ * v + b₄ := fun v hv ↦ by
    rw [hY_eq v hv, ha₁0]; ring
  have ha₂ne : a₂ ≠ 0 := by
    intro h0; exact ha_nz (by rw [ha₁0, h0]; norm_num)
  have hb₂ne : b₂ ≠ 0 := by
    intro h0; exact hb_nz (by rw [ha₁0, h0]; norm_num)
  have hsq_eq : b₂ ^ 2 = a₂ ^ 2 := by rw [ha₁0] at hA₀; linarith
  have hb₂_cases : b₂ = a₂ ∨ b₂ = -a₂ := by
    have hfac : (b₂ - a₂) * (b₂ + a₂) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hb₂_eq : b₂ = -a₂ := hb₂_cases.resolve_left fun hpos ↦
    not_planeSectionZero_m_eq_zero_eq_quad hP hUne hVne ha₂ne hX_q fun v hv ↦ by
      rw [hY_q v hv, hpos]
  have hY_opp : ∀ v ∈ V, Y v = -a₂ * v ^ 2 + b₃ * v + b₄ := fun v hv ↦ by
    rw [hY_q v hv, hb₂_eq]
  obtain ⟨hX', hX''_eq, -⟩ := deriv_quad_on_open hU hX_q
  obtain ⟨hY', hY''_eq, -⟩ := deriv_quad_on_open hV hY_opp
  let W₁ : Set ℝ := negSumSet U V
  have hW₁ : IsOpen W₁ := isOpen_negSumSet hV
  have hW₁c : W₁.OrdConnected := ordConnected_negSumSet hUc hVc
  have hW₁ne : W₁.Nonempty := nonempty_negSumSet hUne hVne
  have hW₁sub : W₁ ⊆ W := negSumSet_subset hsum
  have hZ_ode : ∀ w ∈ W₁,
      -2 * (-2 * a₂) * Z w + ((-2 * a₂) * w + (a₃ - b₃)) * deriv Z w = 0 := by
    intro w hw
    rw [mem_negSumSet_iff] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    have he3 := eq3_of_planeSectionZero hP hu hv
    rw [hX''_eq u hu, hY''_eq v hv, hX' u hu, hY' v hv] at he3
    dsimp only at he3
    linarith
  have h2a₂ne : -2 * a₂ ≠ 0 := by
    rw [show -2 * a₂ = 2 * b₂ by linarith]
    exact mul_ne_zero two_ne_zero hb₂ne
  obtain ⟨c₁, hc₁pos, hZ_eq⟩ := div_linear_sq_const_of_ode hW₁ hW₁c hW₁ne (hZ.mono hW₁sub)
    (fun w hw ↦ hZpos w (hW₁sub hw)) h2a₂ne hZ_ode
  have hZ'_eq := deriv_linear_sq_on_open hW₁ hZ_eq
  obtain ⟨v₀, hv₀⟩ := hVne
  let L : ℝ → ℝ := fun u ↦ 2 * a₂ * (u + v₀) + a₃ - b₃
  have hL_ne : ∀ u ∈ U, L u ≠ 0 := fun u hu hLu ↦ by
    have hw : -u - v₀ ∈ W₁ := (mem_negSumSet_iff U V (-u - v₀)).mpr ⟨u, hu, v₀, hv₀, rfl⟩
    have hZ0 : Z (-u - v₀) = 0 := by
      rw [hZ_eq (-u - v₀) hw, show (-2 * a₂) * (-u - v₀) + (a₃ - b₃) = L u by dsimp [L]; ring,
        hLu, zero_pow two_ne_zero, mul_zero]
    exact (hZpos (-u - v₀) (hW₁sub hw)).ne' hZ0
  have hL_cont : ContinuousOn L U :=
    ((continuous_const.mul (continuous_id.add continuous_const)).add continuous_const).sub
      continuous_const |>.continuousOn
  obtain ⟨σ, hσ, hσL⟩ := sign_const_on_ordConnected hU hUc hL_cont hL_ne
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hZ_alg : ∀ u ∈ U,
      (a₃ ^ 2 - b₃ ^ 2 - 4 * a₂ * (a₄ + b₄)) + Λ' * σ * √c₁ * L u ^ 2 = 0 := fun u hu ↦ by
    have hw : -u - v₀ ∈ W₁ := (mem_negSumSet_iff U V (-u - v₀)).mpr ⟨u, hu, v₀, hv₀, rfl⟩
    have hLw : (-2 * a₂) * (-u - v₀) + (a₃ - b₃) = L u := by dsimp [L]; ring
    have hZw : Z (-u - v₀) = c₁ * L u ^ 2 := by rw [hZ_eq (-u - v₀) hw, hLw]
    have hZ'w : deriv Z (-u - v₀) = -4 * a₂ * c₁ * L u := by
      rw [hZ'_eq (-u - v₀) hw, hLw]; ring
    have hMpos : 0 < σ * √c₁ * L u := mul_pos_iff.mpr
      (Or.inl ⟨Real.sqrt_pos.mpr hc₁pos, hσL u hu⟩) |> fun _ ↦ by
        nlinarith [Real.sqrt_pos.mpr hc₁pos, hσL u hu]
    have hMsq : (σ * √c₁ * L u) ^ 2 = Z (-u - v₀) := by
      rw [hZw, mul_pow, mul_pow, hσsq, Real.sq_sqrt hc₁pos.le, one_mul]
    have hZrpow : (Z (-u - v₀)) ^ (3 / 2 : ℝ) = σ * c₁ * √c₁ * L u ^ 3 := by
      calc (Z (-u - v₀)) ^ (3 / 2 : ℝ)
          = ((σ * √c₁ * L u) ^ 2) ^ (3 / 2 : ℝ) := by rw [hMsq]
        _ = (σ * √c₁ * L u) ^ 3 := sq_rpow_three_halves_of_pos hMpos
        _ = σ * (σ ^ 2) * ((√c₁) ^ 2) * √c₁ * L u ^ 3 := by ring
        _ = σ * c₁ * √c₁ * L u ^ 3 := by rw [hσsq, Real.sq_sqrt hc₁pos.le]; ring
    have he0 := heq0 u hu v₀ hv₀
    rw [hX' u hu, hX_q u hu, hY' v₀ hv₀, hY_opp v₀ hv₀, hZrpow, hZw, hZ'w] at he0
    have hfac : c₁ * L u *
        ((a₃ ^ 2 - b₃ ^ 2 - 4 * a₂ * (a₄ + b₄)) + Λ' * σ * √c₁ * L u ^ 2) = 0 := by
      calc c₁ * L u * ((a₃ ^ 2 - b₃ ^ 2 - 4 * a₂ * (a₄ + b₄)) + Λ' * σ * √c₁ * L u ^ 2)
          = (2 * a₂ * u + a₃ + (2 * (-a₂) * v₀ + b₃)) * (c₁ * L u ^ 2) +
            (a₂ * u ^ 2 + a₃ * u + a₄ + (-a₂ * v₀ ^ 2 + b₃ * v₀ + b₄)) * (-4 * a₂ * c₁ * L u) +
            Λ' * (σ * c₁ * √c₁ * L u ^ 3) := by dsimp [L]; ring
        _ = 0 := he0
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hc₁pos.ne' (hL_ne u hu))
  let K : ℝ := a₃ ^ 2 - b₃ ^ 2 - 4 * a₂ * (a₄ + b₄)
  let M : ℝ := Λ' * σ * √c₁
  let d : ℝ := 2 * a₂ * v₀ + a₃ - b₃
  have hquad_u : ∀ u ∈ U,
      (K + M * d ^ 2) + (4 * a₂ * d * M) * u + (4 * a₂ ^ 2 * M) * u ^ 2 = 0 := fun u hu ↦ by
    have h0 := hZ_alg u hu
    have hLexp : L u = 2 * a₂ * u + d := by dsimp [L, d]; ring
    rw [hLexp] at h0
    linarith
  obtain ⟨hc2, -, -⟩ := eq_zero_of_quad_eq_zero_on_open hU hUne hquad_u
  have hM0 : M = 0 :=
    (mul_eq_zero.mp hc2).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₂ne))
  have hΛ' : Λ' = 0 := by
    have h1 := (mul_eq_zero.mp hM0).resolve_right (Real.sqrt_pos.mpr hc₁pos).ne'
    exact (mul_eq_zero.mp h1).resolve_right hσne
  obtain ⟨u₀, hu₀⟩ := hUne
  have hK0 : K = 0 := by
    have h0 := hZ_alg u₀ hu₀
    have hM0' : Λ' * σ * √c₁ = 0 := hM0
    rw [hM0', zero_mul, add_zero] at h0
    exact h0
  refine ⟨hΛ', a₂, a₃, a₄, b₃, b₄, c₁, ha₂ne, hc₁pos, by linarith, hX_q, hY_opp, fun w hw ↦ ?_⟩
  rw [hZ_eq w hw]
  ring_nf

/-- **Concrete `m = 0` quadratic branch witness**:
`X(u) = u² - 1` on `(1, 2)`, `Y(v) = 1 - v²` on `(0, 1/2)`, `Z(w) = w²` on `(-3, -1/2)`, with
`\Lambda' = 0`, corresponding to the harmonic separable surface `cosh x + sin y - exp(-z) = 0`. -/
theorem planeSectionZero_m_eq_zero_quad_witness :
    PlaneSectionZero (Set.Ioo 1 2) (Set.Ioo 0 (1 / 2)) (Set.Ioo (-3) (-1 / 2))
      (fun u ↦ u ^ 2 - 1) (fun v ↦ 1 - v ^ 2) (fun w ↦ w ^ 2) 0 := by
  rw [planeSectionZero_iff]
  have hX_cd : ContDiff ℝ 4 (fun u : ℝ ↦ u ^ 2 - 1) := (contDiff_id.pow 2).sub contDiff_const
  have hY_cd : ContDiff ℝ 4 (fun v : ℝ ↦ 1 - v ^ 2) := contDiff_const.sub (contDiff_id.pow 2)
  have hZ_cd : ContDiff ℝ 4 (fun w : ℝ ↦ w ^ 2) := contDiff_id.pow 2
  have hX' : ∀ u : ℝ, deriv (fun t : ℝ ↦ t ^ 2 - 1) u = 2 * u := fun u ↦
    (hasDerivAt_quad 1 0 (-1) u).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by ring) |>.deriv.trans (by ring)
  have hY' : ∀ v : ℝ, deriv (fun s : ℝ ↦ 1 - s ^ 2) v = -2 * v := fun v ↦
    (hasDerivAt_quad (-1) 0 1 v).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring) |>.deriv.trans (by ring)
  have hZ' : ∀ w : ℝ, deriv (fun r : ℝ ↦ r ^ 2) w = 2 * w := fun w ↦
    (hasDerivAt_quad 1 0 0 w).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by ring) |>.deriv.trans (by ring)
  refine ⟨isOpen_Ioo, ordConnected_Ioo, isOpen_Ioo, ordConnected_Ioo, isOpen_Ioo,
    ordConnected_Ioo, hX_cd.contDiffOn, hY_cd.contDiffOn, hZ_cd.contDiffOn, ?_, ?_, ?_⟩
  · intro w hw
    exact sq_pos_of_ne_zero (by linarith [hw.2])
  · intro u hu v hv
    exact ⟨by linarith [hu.1, hu.2, hv.1, hv.2], by linarith [hu.1, hu.2, hv.1, hv.2]⟩
  · intro u _ v _
    rw [hX' u, hY' v, hZ' (-u - v)]
    ring

/-- **Joint satisfiability witness for `classification_step2_m_eq_zero`**:
exhibits `U = (1, 2)`, `V = (0, 1/2)`, `W = (-3, -1/2)`, `X(u) = u² - 1`, `Y(v) = 1 - v²`,
`Z(w) = w²`, `\Lambda' = 0`, satisfying `PlaneSectionZero`, nonemptiness, `X > 0`, `Y > 0`,
`X'' ≠ 0`, `Y'' ≠ 0`, `X'''' = 0`, and `Y'''' = 0`. -/
theorem exists_nondegenerate_m_eq_zero_quad_planeSection :
    ∃ (U V W : Set ℝ) (X Y Z : ℝ → ℝ) (Λ' : ℝ),
      PlaneSectionZero U V W X Y Z Λ' ∧ U.Nonempty ∧ V.Nonempty ∧
      (∀ u ∈ U, 0 < X u) ∧ (∀ v ∈ V, 0 < Y v) ∧
      (∀ u ∈ U, deriv (deriv X) u ≠ 0) ∧ (∀ v ∈ V, deriv (deriv Y) v ≠ 0) ∧
      (∀ u ∈ U, deriv (deriv (deriv (deriv X))) u = 0) ∧
      (∀ v ∈ V, deriv (deriv (deriv (deriv Y))) v = 0) := by
  let U : Set ℝ := Set.Ioo 1 2
  let V : Set ℝ := Set.Ioo 0 (1 / 2)
  let W : Set ℝ := Set.Ioo (-3) (-1 / 2)
  let X : ℝ → ℝ := fun u ↦ u ^ 2 - 1
  let Y : ℝ → ℝ := fun v ↦ 1 - v ^ 2
  let Z : ℝ → ℝ := fun w ↦ w ^ 2
  have hX_q : ∀ u ∈ U, X u = 1 * u ^ 2 + 0 * u + (-1) := fun u _ ↦ by dsimp [X]; ring
  have hY_q : ∀ v ∈ V, Y v = (-1) * v ^ 2 + 0 * v + 1 := fun v _ ↦ by dsimp [Y]; ring
  obtain ⟨_, hX'', hX'''⟩ := deriv_quad_on_open isOpen_Ioo hX_q
  obtain ⟨_, hY'', hY'''⟩ := deriv_quad_on_open isOpen_Ioo hY_q
  refine ⟨U, V, W, X, Y, Z, 0, planeSectionZero_m_eq_zero_quad_witness,
    ⟨3 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩,
    fun u hu ↦ by dsimp [X]; nlinarith [hu.1],
    fun v hv ↦ by dsimp [Y]; nlinarith [hv.1, hv.2],
    fun u hu ↦ by rw [hX'' u hu]; norm_num,
    fun v hv ↦ by rw [hY'' v hv]; norm_num,
    fun u hu ↦ by rw [deriv_eq_on_open isOpen_Ioo hX''' hu, deriv_const'],
    fun v hv ↦ by rw [deriv_eq_on_open isOpen_Ioo hY''' hv, deriv_const']⟩

end CaseMZero

end Papers.arxiv_2605_13033
